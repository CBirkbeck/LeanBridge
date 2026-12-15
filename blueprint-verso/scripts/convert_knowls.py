#!/usr/bin/env python3
"""Mechanical 1:1 migration of the LMFDB-knowl LaTeX blueprint into Verso chapters.

Reads blueprint/src/{structure.json, macros/common.tex, auto_*.tex, knowls/...} and emits
blueprint-verso/LeanBridgeBlueprint/Chapters/*.lean: one module per chapter and subchapter of
structure.json, where a chapter with subchapters includes theirs.  Every referenced knowl is a
single `\\begin{definition}\\label{L}\\uses{...} BODY \\end{definition}` block; it
becomes a Verso `:::definition "L"` chunk. Its `(lean := ...)` names are the Mathlib
declarations the knowl links with `DEFINES(..., mathlib=...)` (written as `\\lean{...}` by
update_knowls.py) followed by the declarations listed for it in blueprint/src/lean_links.json
(Tau Ceti and LeanBridge ones, and Mathlib ones the knowl does not link yet), whose modules the
generated Prelude imports. Those of them that have a Tau Ceti Review page (the snapshot
blueprint/src/tauceti_review.json) are linked to it in a line "Tau Ceti Review: ...". A partly formalised
knowl (blueprint/src/partial_links.json) has no `(lean := ...)`: a line "Partially formalised" lists its
declarations instead. For the knowls' own links the Prelude imports all of Mathlib: `Mathlib` itself, or,
while some module of Mathlib cannot be imported together with Tau Ceti (MATHLIB_EXCLUDED below), the
generated module LeanBridgeBlueprint/MathlibImports.lean, which is Mathlib's Mathlib.lean without it.
VersoBlueprint captures the snippet of a declaration that a node names in the module of the node, a capture
depends on what that module elaborated before it, and the site's build stops when two modules' captures of
one declaration differ (v4.37.0, December 2026): so the Prelude captures the declarations that more than one
chapter or subchapter names, once, and the chapters use its captures.
"""
import functools
import json
import re
import os
import sys
import textwrap
import unicodedata
from urllib.parse import quote, urlencode

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
SRC = os.path.join(ROOT, "blueprint", "src")
OUT = os.path.join(ROOT, "blueprint-verso", "LeanBridgeBlueprint", "Chapters")

# The chapters and their subchapters; a chapter without subchapters lists its knowls itself. Each
# such leaf has a list auto_<list>.tex of its knowls, written by update_knowls.py.
STRUCTURE = json.load(open(os.path.join(SRC, "structure.json")))["chapters"]
LEAVES = [leaf for chapter in STRUCTURE for leaf in chapter.get("subchapters", [chapter])]


def knowl_paths(autofile):
    paths = []
    with open(os.path.join(SRC, autofile)) as f:
        for line in f:
            m = re.search(r'\\input\{(knowls/[^}]+)\}', line)
            if m:
                paths.append(m.group(1))
    return paths


# ---- collect every defined label (for {uses}/hyperref filtering) ----
ALL_LABELS = set()
for leaf in LEAVES:
    for p in knowl_paths(f"auto_{leaf['list']}.tex"):
        fp = os.path.join(SRC, p)
        if not os.path.exists(fp):
            continue
        m = re.search(r'\\label\{([^}]+)\}', open(fp).read())
        if m:
            ALL_LABELS.add(m.group(1))

# Knowl links whose target the LMFDB has renamed: a link to the old id goes to the new one (2026-12-07: the
# review of 4 December found mf.siegel.family.sp8z linking two ids that no longer exist).
LABEL_ALIASES = {
    'mf.siegel.ikeda': 'mf.siegel.lift.ikeda',
    'mf.siegel.miyawaki': 'mf.siegel.lift.miyawaki',
}

# Declarations for knowls, as {label: {declaration: module}}: Tau Ceti and LeanBridge ones, which
# the knowls themselves cannot link, and Mathlib ones for knowls that do not link them yet.
_links_path = os.path.join(SRC, "lean_links.json")
LEAN_LINKS = json.load(open(_links_path)) if os.path.exists(_links_path) else {}

# The partly formalised knowls, as {label: {declaration: module}}: every such knowl of the work tracker, with the
# declarations of its latest record (blueprint/src/partial_links.json, written by the knowl-audit tracker builder). Their
# nodes list these declarations in a line of their own instead of `(lean := ...)`, which would count them formalised.
_partial_path = os.path.join(SRC, "partial_links.json")
PARTIAL_LINKS = json.load(open(_partial_path)) if os.path.exists(_partial_path) else {}
SOURCE = {"Mathlib": "Mathlib", "TauCeti": "Tau Ceti", "LeanBridge": "LeanBridge", "Init": "Lean core",
          "Std": "Lean core"}

# The Mathlib and Tau Ceti declarations that have a page on Tau Ceti Review (independent reviews of every
# statement of Tau Ceti and of the Mathlib it rests on), as a snapshot of the review data:
# blueprint/src/tauceti_review.json, written by the knowl-audit tool review_snapshot.py. A declaration's page is
# the site's address followed by its URI-encoded name.
_review_path = os.path.join(SRC, "tauceti_review.json")
REVIEW = json.load(open(_review_path)) if os.path.exists(_review_path) else {"site": "", "names": []}
REVIEW_NAMES = set(REVIEW["names"])


def review_line(decls):
    """The Tau Ceti Review links of the declarations that have a review page, as a paragraph."""
    rev = [d for d in decls if d in REVIEW_NAMES]
    if not rev:
        return ''
    links = ', '.join(f'[`{d}`]({REVIEW["site"]}{quote(d, safe="-_.~")})' for d in rev)
    return f'\nTau Ceti Review: {links}.\n'


def partial_line(decls):
    """The line of a partly formalised knowl: its declarations ({declaration: module}) by source, as in the work tracker's
    "Declarations (…):" lists."""
    srcs = []
    for mod in decls.values():
        s = SOURCE.get(mod.split('.')[0], mod.split('.')[0])
        if s not in srcs:
            srcs.append(s)
    line = '\n*Partially formalised*: the Work tracker says what is missing.'
    if decls:
        line += f' Declarations ({" · ".join(srcs)}): ' + ', '.join(f'`{d}`' for d in decls) + '.'
    return line + '\n'


def tex_prelude_block():
    """Emit macros as `\\def` (KaTeX has built-ins like \\R/\\C, so \\newcommand
    errors with 'use \\renewcommand'; \\def always overwrites)."""
    out = []
    with open(os.path.join(SRC, "macros", "common.tex")) as f:
        for line in f:
            s = line.strip()
            m = re.match(r'\\(?:new|renew)command\{(\\[A-Za-z]+)\}(?:\[(\d+)\])?\{(.*)\}$', s)
            if m:
                name, nargs, bodyx = m.group(1), m.group(2), m.group(3)
                args = ''.join(f'#{i}' for i in range(1, int(nargs) + 1)) if nargs else ''
                out.append(f'\\def{name}{args}{{{bodyx}}}')
                continue
            m = re.match(r'\\DeclareMathOperator\{(\\[A-Za-z]+)\}\{(.*)\}$', s)
            if m:
                out.append(f'\\def{m.group(1)}{{\\operatorname{{{m.group(2)}}}}}')
    # supplement: macros used in knowls but absent from common.tex
    out += [
        r'\def\Sha{\text{Ш}}',
        r'\def\smallsetminus{\setminus}',
    ]
    return "\n".join(out)


BRACED = r'([^{}]*)'  # non-nested brace content; the fixpoint loop converts inner macros first

# The citation keys the LMFDB renders, site: id -> (URL, text), as in lmfdb/knowledge/knowl.py's
# external_definition_link
CITE_SITES = {
    'arxiv': lambda x: (f'https://arxiv.org/abs/{x}', f'arXiv:{x}'),
    'doi': lambda x: (f'https://doi.org/{x}', x),
    'groupprops': lambda x: (f'https://groupprops.subwiki.org/wiki/{x}', f'groupprops:{x}'),
    'mathlib': lambda x: (f'https://leanprover-community.github.io/mathlib4_docs/Mathlib/{x}',
                          'mathlib:' + x.split('#')[-1]),
    'mathworld': lambda x: (f'https://mathworld.wolfram.com/{x}.html', f'mathworld:{x}'),
    'mr': lambda x: (f'https://www.ams.org/mathscinet-getitem?mr={x}', f'MR:{x}'),
    'nlab': lambda x: (f'https://ncatlab.org/nlab/show/{x}', f'nlab:{x}'),
    'stacks': lambda x: (f'https://stacks.math.columbia.edu/tag/{x}', f'stacks:{x}'),
    'wikidata': lambda x: (f'https://www.wikidata.org/wiki/{x}', f'wikidata:{x}'),
    'wikipedia': lambda x: (f'https://en.wikipedia.org/wiki/{x}', f'wiki:{x}'),
    'zbl': lambda x: (f'https://zbmath.org/?q={x}', f'zbl:{x}'),
}


def cite_links(keys):
    """The links of the keys of a `\\cite{...}`, as (URL, text, fragment), as the LMFDB renders them
    (lmfdb/knowledge/main.py's ref_to_link): `href{URL}{text}`, `MR:n` (also `mr:n`, `MRn`), `arXiv:id`,
    `doi:id` and the other sites of CITE_SITES, a key `site:id@fragment` adding the fragment. A key the
    LMFDB cannot render is dropped, as on the site, except a bare URL, which links to itself. An umlaut
    written in TeX, as in `G\\"ott.`, becomes the letter MathJax shows."""
    keys = re.sub(r'\{?\\"\{?([aeiouAEIOU])\}?\}?', lambda m: m.group(1) + '̈', keys)
    keys = unicodedata.normalize('NFC', keys).replace('\\', '')
    hrefs = []

    def stash(m):  # (a few knowls write `https//`, without the colon)
        hrefs.append((re.sub(r'^(https?)//', r'\1://', m.group(1).strip()), m.group(2).strip()))
        return f'\x01{len(hrefs) - 1}\x01'
    keys = re.sub(r'href:?\{([^{}]*)\}\{([^{}]*)\}', stash, keys)
    links = []
    for ref in keys.split(','):
        ref = ref.strip()
        h = re.fullmatch(r'\x01(\d+)\x01', ref)
        if h:
            links.append(hrefs[int(h.group(1))] + ('',))
            continue
        d = re.fullmatch(r'(?:https?://)?(?:dx\.)?doi\.org/(\S+)', ref)
        if d:
            links.append(CITE_SITES['doi'](d.group(1)) + ('',))
            continue
        if re.fullmatch(r'https?://\S+', ref):
            links.append((ref, ref.split('://', 1)[1], ''))
            continue
        if ref.lower().startswith('mr'):
            site, xid = 'mr', re.sub(r'^(?:[Mm][Rr]:?)+', '', ref)
        elif ':' in ref:  # the LMFDB drops a key with a second colon, as in doi:10.1023/A:1017553432375
            site, xid = ref.split(':', 1)
            site = site.lower()
        else:
            continue
        xid, _, frag = xid.partition('@') if xid.count('@') == 1 else (xid, '', '')
        if site in CITE_SITES and xid.strip():
            links.append(CITE_SITES[site](xid.strip()) + (frag.strip(),))
    return links


# The LMFDB pages that knowls link with Flask's url_for, by endpoint (lmfdb/groups/abstract/main.py and
# lmfdb/modular_curves/main.py, with their blueprints' URL prefixes)
URL_FOR_ROUTES = {
    'abstract.index': '/Groups/Abstract/',
    'modcurve.index_Q': '/ModularCurve/Q/',
}


def transform_body(body):
    """LaTeX knowl body -> Verso markup. Both math and generated inline markup
    (links, {bpref}, bold) are stashed into placeholders; literal brackets in the
    residual plain text are then escaped, and finally everything is restored. This
    keeps Verso from misreading literal `[...]` as a link or `{...}` as a directive."""
    tokens = []

    def tok(s):
        tokens.append(s)
        return f"\x00{len(tokens) - 1}\x00"

    # --- \cite{...} (balanced braces) -> its links in brackets, as the LMFDB shows them ("[MR:2302669,
    # arXiv:1809.10195]"; an optional argument follows them, as in LaTeX). Before 2026-12-07 a citation was
    # dropped unless it embedded a URL, which lost the sources of av.fq.class_number_1 among others ---
    def cite_link(url, text, frag):
        url = url.replace('(', '%28').replace(')', '%29').replace(' ', '%20')
        return tok(f'[{text.replace("_", chr(92) + "_")}]({url})') + (f' ({frag})' if frag else '')

    out, i = [], 0
    while True:
        m = re.search(r'\\cite(?:\[([^\]]*)\])?\{', body[i:])
        if not m:
            out.append(body[i:])
            break
        out.append(body[i:i + m.start()])
        j = i + m.end()
        depth, k = 1, j
        while k < len(body) and depth:
            depth += {'{': 1, '}': -1}.get(body[k], 0)
            k += 1
        links = [cite_link(*c) for c in cite_links(body[j:k - 1])]
        if links:
            out.append('[' + ', '.join(links + ([m.group(1).strip()] if m.group(1) else [])) + ']')
        i = k
    body = ''.join(out)

    # --- collapse `$R$` nested inside \text{...} (which would break the outer
    # $...$ split); KaTeX renders \text{R-module} fine ---
    for _ in range(4):
        new = re.sub(r'(\\text\{[^{}$]*)\$([^$}]*)\$', r'\1\2', body)
        if new == body:
            break
        body = new

    # --- strip leanblueprint-only commands (status/link markers, not math content) ---
    body = re.sub(r'\\(leanok|notready|mathlibok|leanchapter)\b', '', body)
    body = re.sub(r'\\(lean|proves|alsoin|discussion)\s*\{[^}]*\}', '', body)

    # --- raw HTML links whose URL is a url_for call (the modular curve families' remarks, which write
    # `href = "{{url_for('modcurve.index_Q',level='11',family="Xspplus")}}"`): the page's absolute URL, its
    # keyword arguments as the query string ---
    def url_for_link(m):
        call = m.group(1).replace('\\_', '_')
        endpoint = re.match(r"\s*['\"]([^'\"]*)['\"]", call)
        if not endpoint or endpoint.group(1) not in URL_FOR_ROUTES:
            return m.group(0)
        args = [(a, b or c) for a, b, c in
                re.findall(r"""(\w+)\s*=\s*(?:'([^']*)'|"([^"]*)")""", call)]
        url = ('https://beta.lmfdb.org' + URL_FOR_ROUTES[endpoint.group(1)] + ('?' + urlencode(args) if args else '')
               + m.group(2).replace('\\_', '_'))
        return tok(f'[{m.group(3)}]({url})')
    body = re.sub(r'<a\s+href\s*=\s*"\{\{\s*url\\?_for\(([^)]*)\)\s*\}\}([^"\s]*)"[^>]*>([^<]*)</a>',
                  url_for_link, body)

    # --- raw HTML links, which update_knowls.py leaves when the URL has quotes or other
    # attributes follow it; LMFDB-internal URLs become absolute ---
    def html_link(m):
        url = m.group(1).replace('\\_', '_')
        url = url.replace("{{url_for('abstract.index')}}", 'https://beta.lmfdb.org/Groups/Abstract/')
        if url.startswith('/'):
            url = 'https://beta.lmfdb.org' + url
        return tok(f'[{m.group(2)}]({url})')
    body = re.sub(r'<a\s+href="?([^"\s>]+)"?[^>]*>([^<]*)</a>', html_link, body)
    # --- Markdown headings, which Verso does not allow inside a definition, become bold lines. As in the
    # LMFDB's Markdown, the space after the hashes is optional (rcs.rigor.ec.q writes `####Equation`) ---
    body = re.sub(r'(?m)^[ \t]*#{1,6}[ \t]*([^#\s].*?)[ \t]*$', r'\\textbf{\1}', body)

    # --- math -> tokens ---
    def stash_math(content, display):
        c = content.strip()
        return tok(f'\n$$`{c}`\n' if display else f'$`{c}`')
    # MathJax script tags, whose underscores update_knowls.py escaped as in prose
    body = re.sub(r'<script type="math/tex(; mode=display)?">(.+?)</script>',
                  lambda m: stash_math(m.group(2).replace('\\_', '_'), bool(m.group(1))), body, flags=re.S)
    body = re.sub(r'\$\$(.+?)\$\$', lambda m: stash_math(m.group(1), True), body, flags=re.S)
    body = re.sub(r'\\\[(.+?)\\\]', lambda m: stash_math(m.group(1), True), body, flags=re.S)
    body = re.sub(r'\\\((.+?)\\\)', lambda m: stash_math(m.group(1), False), body, flags=re.S)
    body = re.sub(r'\$(.+?)\$', lambda m: stash_math(m.group(1), False), body, flags=re.S)

    # --- references and emphasis -> tokens, looped to a fixpoint so nested
    # constructs (e.g. \textbf{\hyperref[..]{..}}) fully convert; placeholders
    # contain no braces/brackets, so the inner-most match converts first. ---
    def knowl(m):
        lbl = m.group(1).replace('\\_', '_').strip()
        lbl = LABEL_ALIASES.get(lbl, lbl)
        txt = re.sub(r"\\'?", '', m.group(2)).replace('\\_', '_').replace(';', '')
        return tok(f'{{bpref "{lbl}"}}[{txt}]' if lbl in ALL_LABELS else txt)

    def hyperref(m):
        lbl, txt = LABEL_ALIASES.get(m.group(1), m.group(1)), m.group(2)
        return tok(f'{{bpref "{lbl}"}}[{txt}]' if lbl in ALL_LABELS else txt)

    # An included knowl (KNOWL_INC) becomes a reference to it, titled by the reference itself; one
    # outside the blueprint becomes a link titled by its id, whose underscores are escaped (in
    # Verso's markup an underscore starts an emphasis)
    def knowl_inc(m):
        lbl = m.group(1).replace('\\_', '_').strip()
        text = lbl.replace('_', '\\_')
        return tok(f'{{bpref "{lbl}"}}[]' if lbl in ALL_LABELS
                   else f'[{text}](https://beta.lmfdb.org/knowledge/show/{lbl})')

    # Raw knowl links <a ... knowl="ID">text</a>, which update_knowls.py leaves as they are
    def knowl_anchor(m):
        lbl = m.group(1).replace('\\_', '_').strip()
        txt = m.group(2).replace('\\_', '_').strip()
        return tok(f'{{bpref "{lbl}"}}[{txt}]') if lbl in ALL_LABELS else txt

    for _ in range(8):
        before = body
        body = re.sub(r"\{\{\s*KNOWL\('((?:[^'\\]|\\.)*)',\s*'((?:[^'\\]|\\.)*)'\)\s*\}\}", knowl, body)
        body = re.sub(r"\{\{\s*KNOWL\\?_INC\('((?:[^'\\]|\\.)*)'[^}]*\)\s*\}\}", knowl_inc, body)
        body = re.sub(r'<a\s[^>]*?\bknowl="([^"]+)"[^>]*>([^<]*)</a>', knowl_anchor, body)
        body = re.sub(r'\\hyperref\[([^\]]+)\]\{' + BRACED + r'\}', hyperref, body)
        body = re.sub(r'\\ref\{([^}]+)\}',
                      lambda m: tok(f'{{bpref "{m.group(1)}"}}[]') if m.group(1) in ALL_LABELS else '',
                      body)
        body = re.sub(r'\\href\{([^}]+)\}\{' + BRACED + r'\}',
                      lambda m: tok(f'[{m.group(2)}]({m.group(1)})'), body)
        # Verso convention: bold = *...*, emphasis = _..._  (NOT Markdown's **/*)
        body = re.sub(r'\\textbf\{' + BRACED + r'\}', lambda m: tok(f'*{m.group(1).strip()}*'), body)
        body = re.sub(r'\\(?:emph|textit)\{' + BRACED + r'\}', lambda m: tok(f'_{m.group(1).strip()}_'), body)
        # some knowls embed Markdown links [text](url) directly; preserve them
        # (Verso uses the same syntax), unescaping LaTeX escapes in the URL
        def mdlink(m):
            url = re.sub(r'\\([_#&%~])', r'\1', m.group(2))
            return tok(f'[{m.group(1)}]({url})')
        body = re.sub(r'\[([^\[\]]*)\]\(([^)\s]+)\)', mdlink, body)
        if body == before:
            break

    # --- lists, spacing macros ---
    body = re.sub(r'\\(begin|end)\{(itemize|enumerate)\}', '', body)
    body = re.sub(r'[ \t]*\\item\s*', '\n- ', body)
    body = body.replace('\\,', ' ').replace('\\ ', ' ').replace('\\!', '')

    # --- LaTeX accent macros in prose (author names etc.): keep the base letter ---
    body = re.sub(r"\\[vkHurcdb=.]\{([A-Za-z])\}", r'\1', body)
    body = re.sub(r"\\['\"^~`=.]\{?([A-Za-z])\}?", r'\1', body)

    # --- LaTeX quotes -> straight quotes (backtick is special in Verso) ---
    body = body.replace('``', '"').replace("''", '"').replace('`', "'")

    # --- LaTeX's escaped underscore is a literal underscore, which Verso escapes the same way;
    # without this, the escape below would turn it into an escaped backslash and an emphasis mark
    body = body.replace('\\_', tok('\\_'))

    # --- escape residual Verso/Markdown specials in plain text. All generated
    # markup ({bpref}/links/math/*bold*/_emph_) is tokenised placeholders with no
    # such chars, so every residual []{}*_ here is a literal from the source. ---
    for ch in '[]{}*_':
        body = body.replace(ch, '\\' + ch)

    # --- restore tokens (iteratively: a token may reference another) ---
    for _ in range(12):
        new = re.sub(r'\x00(\d+)\x00', lambda m: tokens[int(m.group(1))], body)
        if new == body:
            break
        body = new

    body = re.sub(r'[ \t]+\n', '\n', body)
    body = re.sub(r'\n{3,}', '\n\n', body)
    return body.strip()


def convert_knowl(path):
    txt = open(os.path.join(SRC, path)).read()
    title_m = re.search(r'\\subsection\{\\href\{([^}]+)\}\{([^}]*)\}\}', txt)
    url = title_m.group(1) if title_m else None
    title = title_m.group(2) if title_m else None
    label_m = re.search(r'\\label\{([^}]+)\}', txt)
    label = label_m.group(1)
    uses_m = re.search(r'\\uses\{([^}]*)\}', txt)
    uses = [u.strip() for u in uses_m.group(1).split(',')] if uses_m else []
    uses = [u for u in uses if u in ALL_LABELS and u != label]
    lean_m = re.search(r'\\lean\{([^}]*)\}', txt)
    decls = [d.strip() for d in lean_m.group(1).split(',') if d.strip()] if lean_m else []
    decls += [d for d in LEAN_LINKS.get(label, {}) if d not in decls]
    # body = between the (label/uses) header and \end{definition}
    body = txt.split(r'\begin{definition}', 1)[1]
    body = body.rsplit(r'\end{definition}', 1)[0]
    body = re.sub(r'\\label\{[^}]+\}', '', body, count=1)
    body = re.sub(r'\\uses\{[^}]*\}', '', body, count=1)
    body = transform_body(body)

    lead = ''
    if title:
        t = transform_body(title)
        link = f' ([LMFDB]({url}))' if url else ''
        lead = f'*{t}.*{link}\n\n'
    uses_line = ' '.join(f'{{uses "{u}"}}[]' for u in uses)
    partial = ''
    if label in PARTIAL_LINKS:
        # The knowl's own links (`\lean{...}`) are Mathlib declarations; its Lean links keep their modules.
        mods = {d: LEAN_LINKS.get(label, {}).get(d, 'Mathlib') for d in decls}
        for d, mod in PARTIAL_LINKS[label].items():
            mods.setdefault(d, mod)
        decls, partial = list(mods), partial_line(mods)
    lean = f' (lean := "{", ".join(decls)}")' if decls and not partial else ''
    chunk = f':::definition "{label}"{lean}\n{lead}{body}\n' + partial + review_line(decls)
    if uses_line:
        chunk += f'\nDepends on: {uses_line}\n'
    chunk += ':::\n'
    return chunk


def names(xs):
    """The items as inline code: `a`, `b` and `c`."""
    xs = [f"`{x}`" for x in xs]
    return xs[0] if len(xs) == 1 else ", ".join(xs[:-1]) + " and " + xs[-1]


def leaf_intro(leaf, is_chapter):
    """The introduction of a chapter without subchapters or of a subchapter: its LMFDB categories (the
    part of the ids before the first or second dot), the knowls placed there despite their ids, and
    the knowls about the LMFDB's data on its subject."""
    cats = leaf["categories"]
    kind = ("subcategor" if all("." in c for c in cats) else "categor") + ("y" if len(cats) == 1 else "ies")
    # subcategories that have a subchapter of their own
    others = [c for other in LEAVES for c in other["categories"] if any(c.startswith(x + ".") for x in cats)]
    intro = (f"This {'chapter' if is_chapter else 'section'} lists the LMFDB definitions in the {kind} "
             f"{names(cats)}" + (f", apart from those in {names(others)}" if others else "")
             + ". Each definition links back to its LMFDB knowl.")
    wrong = leaf.get("wrong_labels", [])
    if wrong:
        intro += (f" {names(wrong)} also {'belongs' if len(wrong) == 1 else 'belong'} here, although "
                  f"{'its id puts it' if len(wrong) == 1 else 'their ids put them'} in another LMFDB category.")
    site = leaf.get("site_labels", [])
    if site:
        site_cats = sorted({kid.split(".")[0] for kid in site})
        intro += (f" It also lists the {'knowl' if len(site) == 1 else 'knowls'} about the LMFDB's data on this "
                  f"subject that {'has' if len(site) == 1 else 'have'} mathematical content, from the "
                  f"{'category' if len(site_cats) == 1 else 'categories'} {names(site_cats)}.")
    return intro


def chapter_intro(chapter):
    cats = [c for sub in chapter["subchapters"] for c in sub["categories"]]
    return (f"This chapter lists the LMFDB definitions in the categories {names(cats)}, with a section "
            "for each. Each definition links back to its LMFDB knowl.")


def verso_title(title):
    """A title as the contents of a Lean string literal holding Verso markup: Verso's markup characters
    are escaped (titles are parsed as markup, so `𝔽_q` would start an emphasis), then backslashes and
    quotes for Lean."""
    markup = re.sub(r'([_*\[\]{}`])', r'\\\1', title)
    return markup.replace('\\', '\\\\').replace('"', '\\"')


def metadata(part):
    """Verso part metadata: a tag and a page name, where structure.json gives them."""
    fields = [f'{key} := "{part[key]}"' for key in ("tag", "file") if key in part]
    return ["%%%", *fields, "%%%"] if fields else []


# The modules of Mathlib that the blueprint cannot import, with the reason. While this is not empty, the Prelude
# imports LeanBridgeBlueprint.MathlibImports in place of `Mathlib`: Mathlib's own Mathlib.lean without these modules.
# Each must be a leaf of Mathlib (imported by Mathlib.lean only) that no link names; once the list is empty again,
# delete MathlibImports.lean. The environment variable MATHLIB_SRC names the Mathlib package whose Mathlib.lean is
# read (default: the blueprint's own, blueprint-verso/.lake/packages/mathlib).
MATHLIB_EXCLUDED = {
    "Mathlib.NumberTheory.NumberField.Ostrowski":
        "it declares IsNonarchimedean.apply_le_one_of_isIntegral (Mathlib PR 41975, 2026-11-29), which Tau Ceti's "
        "TauCeti.Analysis.AbsoluteValue.Nonarchimedean also declares (Mathlib 9a422c5b, Tau Ceti f98bd9c3), and "
        "LeanBridge and the links import that module of Tau Ceti",
}
MATHLIB_SRC = os.environ.get("MATHLIB_SRC") or os.path.join(ROOT, "blueprint-verso", ".lake", "packages", "mathlib")
IMPORT = re.compile(r"(?:public )?(?:meta )?import ([\w.'«»]+)$")


def lean_imports():
    """All of Mathlib for the knowls' links (`Mathlib`, or LeanBridgeBlueprint.MathlibImports while MATHLIB_EXCLUDED is
    not empty), then the modules of the mapped declarations in the chapters."""
    mods = {mod for label, links in LEAN_LINKS.items() if label in ALL_LABELS and label not in PARTIAL_LINKS
            for mod in links.values()}
    named = sorted(mods & set(MATHLIB_EXCLUDED))
    if named:
        raise SystemExit(f"links name modules of Mathlib that the blueprint cannot import: {named}")
    return ["LeanBridgeBlueprint.MathlibImports" if MATHLIB_EXCLUDED else "Mathlib"] + sorted(mods)


def emit_mathlib_imports():
    """The module LeanBridgeBlueprint.MathlibImports: Mathlib's Mathlib.lean (a header `module`, then one import of each
    module of Mathlib) without the imports of MATHLIB_EXCLUDED, checked to be leaves of Mathlib."""
    lines = open(os.path.join(MATHLIB_SRC, "Mathlib.lean"), encoding="utf-8").read().splitlines()
    rest = [line for line in lines if line.strip() and not IMPORT.match(line)]
    if len(rest) != 1 or not rest[0].startswith("module"):
        raise SystemExit(f"Mathlib.lean is not a header `module` and imports: {rest[:3]}")
    found = [IMPORT.match(line).group(1) for line in lines if IMPORT.match(line)]
    missing = [mod for mod in MATHLIB_EXCLUDED if found.count(mod) != 1]
    if missing:
        raise SystemExit(f"Mathlib.lean does not import these exactly once: {missing}")
    for root, _, files in os.walk(os.path.join(MATHLIB_SRC, "Mathlib")):
        for name in files:
            if name.endswith(".lean"):
                with open(os.path.join(root, name), encoding="utf-8") as f:
                    for line in f:
                        m = "import" in line and IMPORT.match(line.strip())
                        if m and m.group(1) in MATHLIB_EXCLUDED:
                            raise SystemExit(f"{os.path.join(root, name)} imports {m.group(1)}, which is excluded")
    reasons = [line for mod, why in MATHLIB_EXCLUDED.items()
               for line in textwrap.wrap(f"* {mod}: {why}.", 100, subsequent_indent="  ")]
    parts = [
        "/-",
        "Generated by blueprint-verso/scripts/convert_knowls.py: Mathlib's Mathlib.lean without the modules",
        "that the blueprint cannot import, for the Prelude to import in place of `Mathlib`. These modules",
        "are leaves of Mathlib:",
        *reasons,
        "-/",
        "module -- deprecated_module: ignore",
        "",
        *[line for line in lines if IMPORT.match(line) and IMPORT.match(line).group(1) not in MATHLIB_EXCLUDED],
        "",
    ]
    out = os.path.join(os.path.dirname(OUT), "MathlibImports.lean")
    with open(out, "w") as f:
        f.write("\n".join(parts))
    return out


@functools.cache
def leaf_chunks(module):
    """The definition chunks of the chapter without subchapters or the subchapter `module`."""
    leaf = next(leaf for leaf in LEAVES if leaf["module"] == module)
    autofile = f"auto_{leaf['list']}.tex"
    return tuple(convert_knowl(p) for p in knowl_paths(autofile) if os.path.exists(os.path.join(SRC, p)))


LEAN_ATTRIBUTE = re.compile(r'^:::definition "[^"]*" \(lean := "([^"]*)"\)$', re.M)


def shared_declarations():
    """The declarations that the `(lean := ...)` of more than one chapter or subchapter name."""
    leaves = {}
    for leaf in LEAVES:
        for chunk in leaf_chunks(leaf["module"]):
            for m in LEAN_ATTRIBUTE.finditer(chunk):
                for decl in m.group(1).split(", "):
                    leaves.setdefault(decl, set()).add(leaf["module"])
    return sorted(decl for decl, mods in leaves.items() if len(mods) > 1)


def shared_captures():
    """The Prelude's captures of the snippets of the shared declarations (see the module docstring)."""
    decls = shared_declarations()
    if not decls:
        return []
    return [
        "-- Several chapters name each of these declarations. VersoBlueprint captures the snippet of a declaration",
        "-- that a node names in the module of the node, a capture depends on what that module elaborated before",
        "-- it, and the site's build stops when two modules' captures of one declaration differ: so each of these",
        "-- is captured here, once, and the chapters use this capture. Names that are not declarations are left to",
        "-- the chapters.",
        "run_meta do",
        "  let names := #[",
        *[f'    "{decl}"' + ("," if i < len(decls) - 1 else "]") for i, decl in enumerate(decls)],
        "  for name in names do",
        "    if let .ok decl := Informal.LeanNameParsing.parseE name then",
        "      if let some cinfo := (← Lean.getEnv).find? decl then",
        "        match ← Informal.DeclSnippet.captureDeclPayload decl cinfo with",
        "        | .ok payload => Informal.recordExternalDeclSnippet decl payload",
        "        | .error _ => pure ()",
        "",
    ]


def emit_prelude():
    out = os.path.join(os.path.dirname(OUT), "Prelude.lean")
    parts = [
        "import Verso",
        "import VersoManual",
        "import VersoBlueprint",
        *[f"import {mod}" for mod in lean_imports()],
        "",
        "open Verso Verso.Genre Verso.Genre.Manual Informal",
        "",
        'tex_prelude r#"' + tex_prelude_block() + '"#',
        "",
        *shared_captures(),
    ]
    with open(out, "w") as f:
        f.write("\n".join(parts))
    return out


def emit_leaf(leaf, is_chapter):
    """The module of a chapter without subchapters or of a subchapter, with its definitions."""
    chunks = list(leaf_chunks(leaf["module"]))
    parts = [
        "import Verso",
        "import VersoManual",
        "import VersoBlueprint",
        "import LeanBridgeBlueprint.Prelude",
        "",
        "open Verso.Genre",
        "open Verso.Genre.Manual",
        "open Informal",
        "",
        f'#doc (Manual) "{verso_title(leaf["title"])}" =>',
        *metadata(leaf),
        "",
        leaf_intro(leaf, is_chapter),
        "",
    ]
    parts += chunks
    out = os.path.join(OUT, f"{leaf['module']}.lean")
    with open(out, "w") as f:
        f.write("\n".join(parts))
    return out, len(chunks)


def emit_parent(chapter):
    """The module of a chapter with subchapters, which includes theirs."""
    subs = chapter["subchapters"]
    parts = [
        "import Verso",
        "import VersoManual",
        "import VersoBlueprint",
        *[f"import LeanBridgeBlueprint.Chapters.{sub['module']}" for sub in subs],
        "",
        "open Verso.Genre",
        "open Verso.Genre.Manual",
        "open Informal",
        "",
        f'#doc (Manual) "{verso_title(chapter["title"])}" =>',
        *metadata(chapter),
        "",
        chapter_intro(chapter),
        "",
        *[f"{{include 1 LeanBridgeBlueprint.Chapters.{sub['module']}}}\n" for sub in subs],
    ]
    out = os.path.join(OUT, f"{chapter['module']}.lean")
    with open(out, "w") as f:
        f.write("\n".join(parts))
    return out


if __name__ == "__main__":
    only = sys.argv[1] if len(sys.argv) > 1 else None
    os.makedirs(OUT, exist_ok=True)
    print(f"prelude -> {emit_prelude()}")
    if MATHLIB_EXCLUDED:
        print(f"Mathlib without {len(MATHLIB_EXCLUDED)} modules -> {emit_mathlib_imports()}")
    for chapter in STRUCTURE:
        for leaf in chapter.get("subchapters", []):
            if not only or only == leaf["module"]:
                out, n = emit_leaf(leaf, False)
                print(f"{leaf['module']}: {n} definitions -> {out}")
        if not only or only == chapter["module"]:
            if "subchapters" in chapter:
                print(f"{chapter['module']}: {len(chapter['subchapters'])} sections -> {emit_parent(chapter)}")
            else:
                out, n = emit_leaf(chapter, True)
                print(f"{chapter['module']}: {n} definitions -> {out}")
    print(f"total labels defined: {len(ALL_LABELS)}")
