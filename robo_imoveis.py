#!/usr/bin/env python3
"""
Robo Imóveis - monitoramento de anúncios de imóveis (venda) - São Paulo/SP

Instalação:
    pip install playwright
    playwright install chromium

Uso:
    python robo_imoveis.py                 # uma execução
    python robo_imoveis.py --baseline      # registra o que já existe SEM avisar (use na 1a vez)
    python robo_imoveis.py --a-cada 6      # repete a cada 6 horas
    python robo_imoveis.py --apenas zap,loft --visivel   # testar poucos sites com navegador visível
    python robo_imoveis.py --simultaneos 5    # limita a 5 sites ao mesmo tempo (padrão: todos juntos)
    python robo_imoveis.py --detalhar      # abre os anúncios de endereço repetido para achar o nº do apto

Avisos por Telegram (opcional): defina TELEGRAM_TOKEN e TELEGRAM_CHAT_ID no ambiente.
Saídas: resultados.csv (lista atual, já deduplicada) e robo_imoveis.db (histórico).
"""
import argparse, asyncio, csv, random, re, sqlite3, time, unicodedata, os, json
import urllib.parse, urllib.request
from dataclasses import dataclass
from datetime import datetime
from playwright.async_api import async_playwright

# ============================ PARÂMETROS DE BUSCA ============================
AREA_MIN = 65            # m² (a partir de)
PRECO_MAX = 600_000      # R$ (até)
MAX_PAGINAS = 5          # páginas por busca
INFERIR_BAIRRO = False   # True = usa o bairro da busca quando o card não cita bairro (menos preciso)

# (nome, slug). "Jardins" puro é aceito; "Jardins <algo>" e outros "Jardim X" NÃO.
# "Alto de Pinheiros" e "Altos de Pinheiros" também são aceitos.
BAIRROS = [
    ("Jardim Paulistano", "jardim-paulistano"), ("Jardim Europa", "jardim-europa"),
    ("Jardins", "jardins"), ("Itaim Bibi", "itaim-bibi"), ("Vila Olímpia", "vila-olimpia"),
    ("Vila Nova Conceição", "vila-nova-conceicao"), ("Jardim Paulista", "jardim-paulista"),
    ("Paraíso", "paraiso"), ("Pinheiros", "pinheiros"), ("Moema", "moema"),
    ("Vila Uberabinha", "vila-uberabinha"), ("Jardim América", "jardim-america"),
    ("Alto de Pinheiros", "alto-de-pinheiros"),
]
ZONA = {"pinheiros": "zona-oeste", "alto-de-pinheiros": "zona-oeste"}  # padrão: zona-sul (VALIDAR nos portais que usam zona na URL)

# ============================ SITES ============================
# Templates aceitam {slug}, {nome_url} e {zona}. URLs sem placeholder são usadas como estão.
# >>> VALIDAR cada URL na 1a execução (--visivel). Para as imobiliárias menores, o ideal é
# >>> abrir o site, aplicar "Comprar / São Paulo / bairro / preço" e colar aqui a URL resultante.
SITES = [
    ("Zap Imóveis", ["https://www.zapimoveis.com.br/venda/apartamentos/sp+sao-paulo+{zona}+{slug}/?transacao=venda&precoMaximo=600000&areaMinima=65"]),
    ("VivaReal", ["https://www.vivareal.com.br/venda/sp/sao-paulo/{zona}/{slug}/apartamento_residencial/"]),
    ("QuintoAndar", ["https://www.quintoandar.com.br/comprar/imovel/{slug}-sao-paulo-sp-brasil"]),
    ("Imovelweb", ["https://www.imovelweb.com.br/apartamentos-venda-{slug}-sao-paulo.html"]),
    ("OLX", ["https://www.olx.com.br/imoveis/venda/apartamentos/estado-sp/sao-paulo-e-regiao?q={nome_url}&pe=600000"]),
    ("Loft", ["https://loft.com.br/venda/apartamentos/sp/sao-paulo/{slug}"]),
    ("Mercado Livre", ["https://lista.mercadolivre.com.br/imoveis/apartamentos/venda/sao-paulo/sao-paulo/{slug}/"]),
    ("Trovit", ["https://imoveis.trovit.com.br/index.php/cod.search_homes/type.1/what_d.{nome_url}%20sao%20paulo/"]),
    ("Proprietário Direto", ["https://www.proprietariodireto.com.br/venda/apartamento/sp/sao-paulo/{slug}"]),
    ("Buskaza", ["https://www.buskaza.com.br/"]),
    ("ImovelGuide", ["https://imovelguide.com.br/"]),
    ("Qidos", ["https://qidosimoveis.com.br/"]),
    ("ITBI", ["https://itbisp.com/"]),
    ("Seteci", ["https://www.seteci.com.br/"]),
    ("Silva Ramos", ["https://www.silva-ramos.com/"]),
    ("Esquema Imóveis", ["https://www.esquemaimoveis.com.br/"]),
    ("Jardins & Co", ["https://jardins-co.com.br/"]),
    ("Taylor Imóveis", ["https://taylorimoveis.com/"]),
    ("Z Imóveis", ["https://www.zimoveis.com.br/"]),
    ("Almeida Camargo", ["https://www.almeidacamargoimoveis.com.br/"]),
    ("Anglo Americana", ["https://angloamericana.com.br/"]),
]

UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
      "Chrome/124.0 Safari/537.36")

# ============================ UTILITÁRIOS ============================
def norm(s):
    s = unicodedata.normalize("NFKD", s or "").encode("ascii", "ignore").decode().lower()
    return re.sub(r"\s+", " ", re.sub(r"[^a-z0-9]+", " ", s)).strip()

BAIRROS_OK = {norm(n) for n, _ in BAIRROS}
BAIRROS_OK.update({"vila uberabinha", "altos de pinheiros"})
_ALT = "|".join(sorted(map(re.escape, BAIRROS_OK), key=len, reverse=True))
_RE_BAIRRO = re.compile(rf"\b({_ALT})\b")
_VIAS = {"rua", "r", "av", "avenida", "al", "alameda", "tv", "travessa", "pca", "praca", "largo"}

def _alias(t):
    return re.sub(r"\bvl\b", "vila", re.sub(r"\bjd\b", "jardim", t))

def achar_bairro(texto):
    """Retorna o bairro permitido encontrado no texto, ou None. Exige correspondência exata
    (então 'Jardins das Perdizes', 'Jardim Anália Franco', 'Paraíso do Morumbi' etc. NÃO passam;
    'Alto/Altos de Pinheiros' passam)."""
    for parte in re.split(r"[,\-–|/·•\n()]+", texto):
        t = _alias(norm(parte))
        if t in BAIRROS_OK:
            return t
    t = _alias(norm(texto))
    for m in _RE_BAIRRO.finditer(t):
        antes = t[:m.start()].split()[-1:]
        if antes and antes[-1] in _VIAS:
            continue
        resto = t[m.end():].strip()
        if resto == "" or resto.startswith(("sao paulo", "sp")) or resto[0].isdigit():
            return m.group(1)
    return None

def url_canon(u):
    p = urllib.parse.urlparse(u)
    return f"{p.netloc.lower()}{p.path.rstrip('/')}"

_ABREV = {"r": "rua", "av": "avenida", "al": "alameda", "tv": "travessa", "pca": "praca",
          "dr": "doutor", "dra": "doutora", "prof": "professor", "profa": "professora",
          "eng": "engenheiro", "cel": "coronel", "gal": "general", "gen": "general",
          "min": "ministro", "pres": "presidente", "sen": "senador", "mal": "marechal",
          "des": "desembargador", "cons": "conselheiro", "sta": "santa", "sto": "santo",
          "stg": "santo", "brig": "brigadeiro", "alm": "almirante", "cap": "capitao"}

def norm_rua(tipo, nome):
    toks = norm(f"{tipo} {nome}").split()
    return " ".join(_ABREV.get(t, t) for t in toks)

# ============================ PARSE DO ANÚNCIO ============================
@dataclass
class Anuncio:
    site: str
    url: str
    texto: str
    preco: float = None
    area: float = None
    quartos: int = None
    vagas: int = None
    bairro: str = None
    bairro_confirmado: bool = False
    rua: str = None
    rua_norm: str = None
    numero: str = None
    unidade: str = None
    tipo: str = "outro"

_RE_PRECO = re.compile(r"R\$\s*([\d\.]+(?:,\d{1,2})?)(?:\s*(milh(?:ões|oes|ão|ao)|mil|mi)\b)?", re.I)

def parse_preco(t):
    """Primeiro preço de venda do card. Entende '850 mil', '1,2 milhão' e ignora
    condomínio/IPTU, valores '/mês' e valores pequenos demais para serem venda."""
    for m in _RE_PRECO.finditer(t):
        antes = t[max(0, m.start() - 18):m.start()].lower()
        if re.search(r"cond|iptu|taxa", antes):
            continue
        depois = t[m.end():m.end() + 14].lower()
        if re.search(r"m[eê]s|mensal", depois):
            continue
        num, suf = m.group(1), (m.group(2) or "").lower()
        try:
            v = float(num.replace(".", "").replace(",", ".")) if not suf else \
                float(num.replace(".", "").replace(",", "."))
        except ValueError:
            continue
        if suf.startswith("milh") or suf == "mi":
            v *= 1_000_000
        elif suf == "mil":
            v *= 1_000
        if v < 20_000:           # aluguel, taxas, entradas etc.
            continue
        return v
    return None

def parse_area(t):
    m = re.search(r"(\d{2,4}(?:[.,]\d+)?)\s*m\s*[²2]", t, re.I)
    return float(m.group(1).replace(",", ".")) if m else None

def parse_int(t, rx):
    m = re.search(rx, t, re.I)
    return int(m.group(1)) if m else None

_VIA = r"(?P<tipo>rua|r\.|avenida|av\.?|alameda|al\.|travessa|tv\.|pra[çc]a|largo)"
_RE_END_NUM = re.compile(_VIA + r"\s+(?P<nome>[^,\n–|]+?)(?:\s*,\s*|\s+-\s+|\s+n[ºo°]\s*)(?:n[ºo°]\.?\s*)?(?P<num>\d{1,5})\b", re.I)
_RE_END = re.compile(_VIA + r"\s+(?P<nome>[^,\n–|]+?)(?=\s*(?:,|-|–|\||\n|$))", re.I)
_RE_UNIDADE = re.compile(
    r"\b(?:apto|apt|ap|unidade|unid|apartamento)\.?\s*(?:n[ºo°]\.?\s*)?(\d{1,4}[a-z]?)\b"
    r"(?!\s*(?:quartos?|dorm\w*|vagas?|m\b|m²|su[ií]tes?|banheiros?|andar))", re.I)

def parse_endereco(t):
    m = _RE_END_NUM.search(t)
    if m:
        return m.group("tipo") + " " + m.group("nome").strip(), norm_rua(m.group("tipo"), m.group("nome")), m.group("num")
    m = _RE_END.search(t)
    if m:
        return m.group("tipo") + " " + m.group("nome").strip(), norm_rua(m.group("tipo"), m.group("nome")), None
    return None, None, None

def parse_unidade(t):
    m = _RE_UNIDADE.search(t)
    return m.group(1).lower() if m else None

_APTO = re.compile(r"\b(apartamentos?|apto|flat|studio|kitnet|cobertura|duplex)\b")
_COMERCIAL = re.compile(r"\b(sala comercial|salas comerciais|conjunto comercial|sala|salas|escritorio|escritorios|laje|loja|salao comercial|predio comercial|comercial)\b")
_CASA = re.compile(r"\b(casas?|sobrados?|terrenos?|lotes?|casa de condominio|chacaras?)\b")
_VAGA = re.compile(r"\b(vaga|vagas|garagem|garagens|box)\b")

def classificar(url, texto):
    u = norm(urllib.parse.unquote(url))
    head = norm(texto[:250])
    if _APTO.search(u):
        return "apartamento"          # apartamento nunca é excluído por vaga/garagem/escritório
    if _CASA.search(u) or _CASA.search(norm(texto[:80])):
        return "casa"                 # casas, sobrados e terrenos são excluídos
    if _APTO.search(head):
        return "apartamento"
    if _COMERCIAL.search(u) or re.search(r"\b(sala comercial|conjunto comercial|escritorio|loja)\b", head):
        return "comercial"
    if _VAGA.search(u) or _VAGA.search(head):
        return "vaga"                 # só se NÃO for apartamento
    return "outro"

def montar(site, url, texto, bairro_busca):
    a = Anuncio(site=site, url=url, texto=texto)
    a.preco, a.area = parse_preco(texto), parse_area(texto)
    a.quartos = parse_int(texto, r"(\d+)\s*(?:quartos?|dorm\w*)")
    a.vagas = parse_int(texto, r"(\d+)\s*vagas?")
    a.bairro = achar_bairro(texto)
    a.bairro_confirmado = a.bairro is not None
    if not a.bairro and bairro_busca and INFERIR_BAIRRO:
        a.bairro = norm(bairro_busca)
    a.rua, a.rua_norm, a.numero = parse_endereco(texto)
    a.unidade = parse_unidade(texto)
    a.tipo = classificar(url, texto)
    return a

_UFS = "AC|AL|AP|AM|BA|CE|DF|ES|GO|MA|MT|MS|MG|PA|PB|PR|PE|PI|RJ|RN|RS|RO|RR|SC|SE|TO"
_RE_UF = re.compile(rf"(?:,|-|–|/)\s*({_UFS})\b")

_OUTRAS_CIDADES = [
    "ribeirao preto", "campinas", "guarulhos", "osasco", "jundiai", "sorocaba", "barueri",
    "santo andre", "sao bernardo do campo", "sao caetano do sul", "sao jose dos campos",
    "praia grande", "guaruja", "bauru", "piracicaba", "taboao da serra", "cotia", "itapevi",
    "mogi das cruzes", "diadema", "maua", "santana de parnaiba", "alphaville", "indaiatuba",
    "valinhos", "vinhedo", "itu", "atibaia", "braganca paulista", "sao jose do rio preto",
    "franca", "araraquara", "sao carlos", "limeira", "americana", "carapicuiba",
    "embu das artes", "aruja", "santos", "sao vicente", "jacarei", "taubate", "marilia",
    "presidente prudente", "araras", "rio claro", "paulinia", "hortolandia", "sumare",
    "londrina", "curitiba", "belo horizonte", "rio de janeiro", "goiania", "brasilia",
    "porto alegre", "florianopolis", "salvador", "fortaleza", "recife", "campo grande",
]
_RE_OUTRAS = re.compile(r"\b(" + "|".join(sorted(_OUTRAS_CIDADES, key=len, reverse=True)) + r")\b")
CIDADE_IMPLICITA = False   # True = aceita card sem menção a "São Paulo" (menos seguro)

def cidade_ok(url, texto):
    """True só se houver confirmação de que o imóvel é do MUNICÍPIO de São Paulo.
    Descarta: outro estado, outra cidade (inclusive do interior de SP), e anúncios
    sem nenhuma menção a São Paulo (a menos que CIDADE_IMPLICITA)."""
    u = urllib.parse.unquote(url).lower()
    # 1) outro estado / outra cidade explícita
    for linha in texto.split("\n"):
        if _RE_UF.search(linha):
            return False
        m = re.search(r"([^,\-–/\n]+?)\s*(?:,|-|–|/)\s*SP\b", linha)
        if m:
            c = _alias(norm(m.group(1)))
            if (c and not c.isdigit() and c != "sao paulo" and c not in BAIRROS_OK
                    and not re.search(r"\b(rua|r|av|avenida|alameda|al|travessa|praca)\b", c)):
                return False
        # padrão "Bairro, <Cidade>, São Paulo/SP": a cidade é <Cidade>, e São Paulo é só o estado
        toks = [t for t in (_alias(norm(x)) for x in re.split(r"[,\-–|/·•()]+", linha)) if t]
        for i, t in enumerate(toks):
            if t in BAIRROS_OK and i + 2 < len(toks):
                if toks[i + 1] not in ("sao paulo", "sp") and toks[i + 2] in ("sao paulo", "sp") \
                        and not toks[i + 1][0].isdigit():
                    return False
    blob = norm(u) + " " + norm(texto)
    if _RE_OUTRAS.search(blob):
        return False
    if re.search(r"[a-z]-sp(?:-|/|$|\?)", u) and "sao-paulo" not in u and "sao_paulo" not in u:
        return False
    # 2) confirmação positiva de que é a capital
    confirmado = "sao paulo" in norm(texto) or "sao-paulo" in u or "sao_paulo" in u
    return confirmado or CIDADE_IMPLICITA

PRECO_MIN = 100_000   # abaixo disso, em SP, não é venda (provável aluguel/taxa)

def filtrar(a):
    """Retorna None se passa; senão o motivo da exclusão."""
    u = norm(urllib.parse.unquote(a.url))
    head = norm(a.texto[:250])
    if (re.search(r"\b(aluguel|alugar|locacao|temporada|para alugar)\b", u)
            or re.search(r"\b(aluguel|alugar|locacao|temporada)\b", head)
            or re.search(r"/\s*m[eê]s", a.texto, re.I)):
        return "aluguel"
    if a.tipo in ("comercial", "vaga", "casa"):
        return a.tipo
    if a.preco is None or a.preco < PRECO_MIN or a.preco > PRECO_MAX:
        return "preço"
    if a.area is not None and a.area < AREA_MIN:
        return "área"
    if not cidade_ok(a.url, a.texto):
        return "cidade"
    if a.bairro is None:
        return "bairro"
    return None

# ============================ COLETA ============================
JS_CARDS = r"""() => {
  const out = [], seen = new Set();
  for (const a of document.querySelectorAll('a[href]')) {
    const h = a.href;
    if (!h.startsWith('http') || /wa\.me|whatsapp|tel:|mailto:/.test(h)) continue;
    let el = a;
    for (let i = 0; i < 7 && el; i++) {
      const t = el.innerText || '';
      if (t.includes('R$') && /m\u00b2|m2/i.test(t)) {
        if (t.length < 900 && (t.match(/R\$/g) || []).length <= 4) {
          if (!seen.has(el)) { seen.add(el); out.push({href: h, text: t}); }
        }
        break;
      }
      el = el.parentElement;
    }
  }
  return out;
}"""

async def raspar(page, url):
    await page.goto(url, wait_until="domcontentloaded", timeout=60000)
    todos = {}
    for _ in range(MAX_PAGINAS):
        await page.wait_for_timeout(2000)
        for _ in range(6):
            await page.mouse.wheel(0, 2500)
            await page.wait_for_timeout(300)
        cards = await page.evaluate(JS_CARDS)
        novos = [c for c in cards if c["href"] not in todos]
        for c in novos:
            todos[c["href"]] = c["text"]
        if not novos:
            break
        prox = page.locator('a[rel="next"], a:has-text("Próxima"), button:has-text("Próxima"), '
                            'a[aria-label*="róxima"], button[aria-label*="róxima"]').first
        if await prox.count() == 0:
            break
        try:
            await prox.click(timeout=5000)
        except Exception:
            break
    return list(todos.items())

def expandir_sites(filtro):
    for nome, tmpls in SITES:
        if filtro and not any(f in nome.lower() for f in filtro):
            continue
        urls = []
        for t in tmpls:
            if "{" in t:
                for bn, slug in BAIRROS:
                    urls.append((t.format(slug=slug, nome_url=urllib.parse.quote(bn),
                                          zona=ZONA.get(slug, "zona-sul")), bn))
            else:
                urls.append((t, None))
        yield nome, urls

async def detalhar(ctx, anuncios, simultaneos=5):
    """Abre só os anúncios cujo (rua, nº) aparece 2+ vezes e que não têm nº do apto,
    tentando descobrir a unidade na página completa (várias páginas em paralelo)."""
    cont = {}
    for a in anuncios:
        if a.rua_norm and a.numero:
            cont[(a.rua_norm, a.numero)] = cont.get((a.rua_norm, a.numero), 0) + 1
    alvo = [a for a in anuncios if a.rua_norm and a.numero and not a.unidade
            and cont[(a.rua_norm, a.numero)] >= 2]
    sem = asyncio.Semaphore(simultaneos)

    async def um(a):
        async with sem:
            page = await ctx.new_page()
            try:
                await page.goto(a.url, wait_until="domcontentloaded", timeout=45000)
                await page.wait_for_timeout(1500)
                a.unidade = parse_unidade(await page.inner_text("body"))
            except Exception as e:
                print(f"   (detalhe falhou: {a.url[:70]} - {e})")
            finally:
                await page.close()

    await asyncio.gather(*(um(a) for a in alvo))

# ============================ DEDUPLICAÇÃO ============================
def deduplicar(lista):
    """1) Mesma URL -> uma só.
    2) Mesmo imóvel = mesma rua + mesmo número + MESMO número de apartamento (ambos conhecidos).
       Nesse caso fica só o anúncio mais barato.
    3) Se faltar rua, número ou unidade em qualquer dos lados, não dá para afirmar -> mantém todos."""
    por_url = {}
    for a in lista:
        k = url_canon(a.url)
        if k not in por_url or a.preco < por_url[k].preco:
            por_url[k] = a
    livres, grupos = [], {}
    for a in por_url.values():
        if a.rua_norm and a.numero and a.unidade:
            grupos.setdefault((a.rua_norm, a.numero, a.unidade), []).append(a)
        else:
            livres.append(a)
    finais = livres + [min(g, key=lambda x: x.preco) for g in grupos.values()]
    return sorted(finais, key=lambda x: x.preco)

# ============================ HISTÓRICO / AVISOS ============================
def db_conn():
    c = sqlite3.connect("robo_imoveis.db")
    c.execute("""CREATE TABLE IF NOT EXISTS anuncios(
        url TEXT PRIMARY KEY, preco REAL, preco_avisado REAL, primeira_vez TEXT, ultima_vez TEXT)""")
    return c

def novidades(conn, finais, baseline):
    agora, avisos = datetime.now().isoformat(timespec="seconds"), []
    for a in finais:
        k = url_canon(a.url)
        row = conn.execute("SELECT preco_avisado FROM anuncios WHERE url=?", (k,)).fetchone()
        if row is None:
            conn.execute("INSERT INTO anuncios VALUES(?,?,?,?,?)", (k, a.preco, a.preco, agora, agora))
            if not baseline:
                avisos.append(("NOVO", a))
        else:
            if a.preco < row[0]:
                if not baseline:
                    avisos.append((f"QUEDA (era R$ {row[0]:,.0f})".replace(",", "."), a))
                conn.execute("UPDATE anuncios SET preco_avisado=? WHERE url=?", (a.preco, k))
            conn.execute("UPDATE anuncios SET preco=?, ultima_vez=? WHERE url=?", (a.preco, agora, k))
    conn.commit()
    return avisos

def fmt(tag, a):
    p = f"R$ {a.preco:,.0f}".replace(",", ".")
    ar = f"{a.area:.0f} m²" if a.area else "área n/i"
    q = f"{a.quartos} q" if a.quartos else "- q"
    end = a.rua or "endereço n/i"
    if a.numero:
        end += f", {a.numero}"
    if a.unidade:
        end += f" apto {a.unidade}"
    b = (a.bairro or "").title() + ("" if a.bairro_confirmado else " (bairro inferido da busca)")
    return f"[{tag}] {p} | {ar} | {q} | {b} | {end} | {a.site}\n{a.url}"

def telegram(msg):
    tk, chat = os.getenv("TELEGRAM_TOKEN"), os.getenv("TELEGRAM_CHAT_ID")
    if not tk or not chat:
        return
    for i in range(0, len(msg), 3500):
        data = urllib.parse.urlencode({"chat_id": chat, "text": msg[i:i + 3500],
                                       "disable_web_page_preview": "true"}).encode()
        try:
            urllib.request.urlopen(f"https://api.telegram.org/bot{tk}/sendMessage", data, timeout=30)
        except Exception as e:
            print("Telegram falhou:", e)

def salvar_csv(finais):
    with open("resultados.csv", "w", newline="", encoding="utf-8-sig") as f:
        w = csv.writer(f, delimiter=";")
        w.writerow(["preco", "area_m2", "quartos", "vagas", "bairro", "bairro_confirmado",
                    "rua", "numero", "apto", "tipo", "site", "link"])
        for a in finais:
            w.writerow([a.preco, a.area, a.quartos, a.vagas, a.bairro, a.bairro_confirmado,
                        a.rua, a.numero, a.unidade, a.tipo, a.site, a.url])

# ============================ EXECUÇÃO ============================
async def processar_site(ctx, site, urls, candidatos, sem):
    """Varre todas as buscas de UM site (em sequência, para não sobrecarregá-lo).
    Vários sites rodam ao mesmo tempo, cada um na sua própria aba."""
    async with sem:
        page = await ctx.new_page()
        try:
            for url, bairro_busca in urls:
                try:
                    cards = await raspar(page, url)
                except Exception as e:
                    print(f"[{site}] FALHOU {url[:80]} -> {type(e).__name__}: {str(e)[:80]}")
                    continue
                motivos, ok = {}, 0
                for href, texto in cards:
                    a = montar(site, href, texto, bairro_busca)
                    m = filtrar(a)
                    if m:
                        motivos[m] = motivos.get(m, 0) + 1
                    else:
                        candidatos.append(a)
                        ok += 1
                print(f"[{site}] {url[:75]} | cards={len(cards)} aprovados={ok} descartes={motivos}")
                if not cards:
                    try:
                        await page.screenshot(path=f"debug_{norm(site).replace(' ', '_')}.png")
                    except Exception:
                        pass
                await page.wait_for_timeout(random.randint(500, 1500))
        finally:
            await page.close()

async def bloquear_midia(route):
    if route.request.resource_type in ("image", "media", "font"):
        await route.abort()
    else:
        await route.continue_()

async def executar(args):
    global INFERIR_BAIRRO, CIDADE_IMPLICITA
    INFERIR_BAIRRO = args.inferir_bairro
    CIDADE_IMPLICITA = args.cidade_implicita
    filtro = [s.strip().lower() for s in args.apenas.split(",")] if args.apenas else None
    sites = list(expandir_sites(filtro))
    candidatos = []
    inicio = time.time()
    async with async_playwright() as p:
        browser = await p.chromium.launch(headless=not args.visivel)
        ctx = await browser.new_context(locale="pt-BR", user_agent=UA,
                                        viewport={"width": 1366, "height": 900})
        if not args.com_imagens:
            await ctx.route("**/*", bloquear_midia)   # sem imagens/vídeos/fontes: carrega bem mais rápido
        sem = asyncio.Semaphore(args.simultaneos or len(sites) or 1)
        await asyncio.gather(*(processar_site(ctx, site, urls, candidatos, sem)
                               for site, urls in sites))
        if args.detalhar:
            await detalhar(ctx, candidatos)
        await browser.close()

    finais = deduplicar(candidatos)
    salvar_csv(finais)
    conn = db_conn()
    avisos = novidades(conn, finais, args.baseline)
    print(f"\n{len(candidatos)} anúncios aprovados -> {len(finais)} após deduplicação | "
          f"{len(avisos)} novidades | {time.time() - inicio:.0f}s")
    if avisos:
        msg = "\n\n".join(fmt(t, a) for t, a in avisos)
        print("\n" + msg)
        telegram(msg)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--baseline", action="store_true", help="registra tudo sem avisar")
    ap.add_argument("--detalhar", action="store_true", help="abre anúncios p/ descobrir nº do apto")
    ap.add_argument("--visivel", action="store_true", help="navegador visível (ajuda contra bloqueios)")
    ap.add_argument("--apenas", default="", help="nomes de sites separados por vírgula (teste)")
    ap.add_argument("--simultaneos", type=int, default=0,
                    help="máx. de sites ao mesmo tempo (0 = todos juntos)")
    ap.add_argument("--com-imagens", action="store_true", help="carrega imagens (mais lento)")
    ap.add_argument("--inferir-bairro", action="store_true",
                    help="usa o bairro da busca quando o anúncio não cita bairro (pode trazer ruído)")
    ap.add_argument("--cidade-implicita", action="store_true",
                    help="aceita cards sem menção a São Paulo (use só se perder anúncios válidos)")
    ap.add_argument("--a-cada", type=float, default=0, help="repetir a cada N horas")
    args = ap.parse_args()
    while True:
        print(f"\n=== {datetime.now():%d/%m/%Y %H:%M} ===")
        asyncio.run(executar(args))
        args.baseline = False
        if not args.a_cada:
            break
        time.sleep(args.a_cada * 3600)

if __name__ == "__main__":
    main()
