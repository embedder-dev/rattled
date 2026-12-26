"""Pull pseudocode and encodings out of the Armv8-M Architecture Reference Manual (DDI0553).

Arm publishes M-profile only as a PDF, so this works on `pdftotext -layout` output:

- **Shared pseudocode**: every definition starts with a banner, `// Name()` then `// =====`. The
  code runs to the next banner or heading.
- **Instructions**: a section per instruction (heading regex `--insn-heading`), with encodings
  `T1`, `T2`, ... Each has a bit diagram (a row of bit numbers, then a row of fields), and the
  "Decode for this encoding" pseudocode. One "Operation" block follows for the instruction.

Layout heuristics are fragile, so every encoding records how sure the diagram parse is, and
`overrides.json` can fix any encoding by hand. Output is JSON for `asl2lean.py`.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import subprocess
import sys
from pathlib import Path

FURNITURE = [
    r"Copyright ©", r"DDI ?0553", r"Non-Confidential", r"^\s*ID\d{6,8}\b",
    r"^\s*[A-Z]\d+-\d+\s*$", r"Armv8-M Architecture Reference Manual",
    r"^Chapter [A-Z]\d+\. ", r"^[A-Z]\d+\.\d+\. [A-Z]",
]
LINE_NO = re.compile(r"^( {0,12})(\d{1,4})(?= {3}|$)")
HEADING = re.compile(r"^\s*[A-Z]\d+(\.\d+)+\s+\S")
BANNER = re.compile(r"^\s*//\s*(?P<name>[A-Za-z_][\w.]*(\[\])?(\(\))?)\s*$")
RULE = re.compile(r"^\s*//\s*={3,}\s*$")
ENC = re.compile(r"^\s*(?P<id>T\d+)\b(?P<rest>.*)$")
STOP_WORDS = ("Assembler symbols", "Notes", "Operation", "Exceptions", "Decode for", "Restrictions")


def pdf_text(path: Path) -> str:
    if path.suffix == ".txt":
        return path.read_text()
    out = subprocess.run(["pdftotext", "-layout", str(path), "-"], check=True, capture_output=True, text=True)
    return out.stdout


PAGE_OF: list[int] = []
NUMBERED: list[bool] = []


def clean(text: str) -> list[str]:
    pats = [re.compile(p) for p in FURNITURE]
    lines = []
    PAGE_OF.clear()
    NUMBERED.clear()
    numbered = []
    for page, chunk in enumerate(text.split("\f")):
        numbered += [(page, ln) for ln in chunk.splitlines()]
    for page, ln in numbered:
        if any(p.search(ln) for p in pats):
            continue
        # Pseudocode lines carry a line number in the margin; keep the columns, drop the number.
        numbered = bool(LINE_NO.match(ln))
        ln = LINE_NO.sub(lambda m: " " * (len(m.group(1)) + len(m.group(2))), ln)
        ln = ln.replace("\u2018", "'").replace("\u2019", "'")
        lines.append(ln.rstrip())
        PAGE_OF.append(page)
        NUMBERED.append(numbered)
    if not any(NUMBERED):  # a listing without margin numbers: every line is code
        NUMBERED[:] = [True] * len(NUMBERED)
    return lines


def dedent(block: list[str]) -> str:
    """Remove the common indent, then snap indents to the code's own steps."""
    code = [ln for ln in block if ln.strip()]
    if not code:
        return ""
    base = min(len(ln) - len(ln.lstrip()) for ln in code)
    return "\n".join(ln[base:] if ln.strip() else "" for ln in block).strip("\n") + "\n"


# ---------------------------------------------------------------- shared pseudocode


def shared_functions(lines: list[str]) -> list[dict]:
    out = []
    i = 0
    while i < len(lines):
        m = BANNER.match(lines[i])
        if m and i + 1 < len(lines) and RULE.match(lines[i + 1]):
            name = m.group("name")
            j = i + 2
            body = []
            while j < len(lines):
                if BANNER.match(lines[j]) and j + 1 < len(lines) and RULE.match(lines[j + 1]):
                    break
                if HEADING.match(lines[j]):
                    break
                if NUMBERED and not NUMBERED[j] and lines[j].strip():
                    if body and body[-1].strip() and "//" not in body[-1]:
                        body[-1] = body[-1].rstrip() + " " + lines[j].strip()
                    j += 1
                    continue
                body.append(lines[j])
                j += 1
            out.append({"banner": name, "source": dedent(body)})
            i = j
        else:
            i += 1
    return out


# ---------------------------------------------------------------- encodings


def bit_columns(header: str) -> list[tuple[int, int]] | None:
    """[(bit, x)] for a header row of bit numbers, one or two halfwords."""
    nums = [(int(m.group()), (m.start() + m.end()) / 2) for m in re.finditer(r"\d+", header)]
    bits = [n for n, _ in nums]
    if bits == list(range(15, -1, -1)):
        return [(b, x) for b, x in nums]
    if bits == list(range(15, -1, -1)) * 2:
        return [(b + 16 if k < 16 else b, x) for k, (b, x) in enumerate(nums)]
    return None


REG_FIELDS = {"Rd", "Rn", "Rm", "Rt", "Rdn", "Rdm", "Rt2", "RdLo", "RdHi", "Ra", "Rs"}


def field_width(name: str, wide: bool) -> int | None:
    m = re.fullmatch(r"(imm|sh|rotate|cond|firstcond|mask|op|sz|size|type|register_list|sat_imm|widthm|msb|lsb|SYSm|imm)(\d+)", name)
    if m and m.group(2):
        return int(m.group(2))
    if name in ("type", "op2", "sh2"):
        return 2
    if name in REG_FIELDS:
        return 4 if wide else 3
    if len(name) == 1:
        return 1
    return None


def tile(s: int, e: int, named: list[tuple[str, float]], extra: list[str]):
    """Split cells s..e among fields whose labels are centred at the given cell positions.

    A label sits at the middle of its field, so a field that starts at cell a with its label at c
    ends near 2c - a. Search the roundings that tile s..e exactly. A label the layout drew below
    the row may fill one hole. None if nothing fits.
    """
    def go(k: int, a: int):
        if k == len(named):
            return [] if a == e + 1 else None
        n, c = named[k]
        b = 2 * c - a
        for cand in sorted({int(b // 1), int(b // 1) + 1}, key=lambda v: abs(v - b)):
            if abs(cand - b) > 0.6 or cand < a or cand > e:
                continue
            rest = go(k + 1, cand + 1)
            if rest is not None:
                return [(n, a, cand)] + rest
        return None

    spans = go(0, s)
    if spans is None and extra:
        for k in range(len(named) + 1):
            for w in range(1, e - s + 2):
                trial = go_with_hole(named, s, e, k, w)
                if trial is not None:
                    return insert_hole(trial, k, extra[0], w)
    return spans


def go_with_hole(named, s, e, k, w):
    before, after = named[:k], named[k:]
    for split in range(s, e + 2):
        left = tile(s, split - 1, before, []) if before else ([] if split == s else None)
        if left is None:
            continue
        right = tile(split + w, e, after, []) if after else ([] if split + w == e + 1 else None)
        if right is not None:
            return left, (split, split + w - 1), right
    return None


def insert_hole(trial, k, name, w):
    left, (a, b), right = trial
    return left + [(name, a, b)] + right


def merge_rows(a: str, b: str) -> str:
    out = list(a.ljust(len(b)))
    for m in re.finditer(r"\S+", b):
        if all(c == " " for c in out[m.start():m.end()]):
            out[m.start():m.end()] = list(m.group())
    return "".join(out)


def parse_diagram(header, row, extra=None, cols=None, tokens=None) -> dict:
    fixed = {t[1]: t[2] for t in (extra or []) if isinstance(t, tuple)}
    extra = [n for n in (extra or []) if isinstance(n, str) and n not in ("variant",) and not re.fullmatch(r"T\d+", n)]
    extra_used: set[str] = set()
    if cols is None:
        row = re.sub(r"!=\s*[01x]+", lambda m: " " * len(m.group()), row)
        cols = bit_columns(header)
        tokens = [(m.group(), (m.start() + m.end()) / 2) for m in re.finditer(r"\(?[01]\)?|[A-Za-z_][\w<>:]*", row)]
    if cols is None:
        return {"ok": False, "why": "bit header not recognised"}
    wide = len(cols) == 32
    xs = [x for _, x in cols]
    nbits = len(cols)

    def nearest(x: float) -> int:
        return min(range(nbits), key=lambda k: abs(xs[k] - x))

    pattern = ["?"] * nbits  # index 0 = highest bit
    names = []
    for tok, x in tokens:
        if re.fullmatch(r"\(?[01]\)?", tok):
            k = nearest(x)
            pattern[k] = "x" if tok.startswith("(") else tok  # (0)/(1): should-be bits
        else:
            names.append((tok, x))
    fields = []
    # Gaps of '?' between constants, each owned by the names whose centres fall inside.
    k = 0
    gaps = []
    while k < nbits:
        if pattern[k] == "?":
            s = k
            while k < nbits and pattern[k] == "?":
                k += 1
            gaps.append((s, k - 1))
        else:
            k += 1
    confident = True

    def frac(x: float) -> float:
        """Fractional cell index of x (0 = highest bit), between column centres."""
        for k in range(nbits - 1):
            a, b = xs[k], xs[k + 1]
            if (a - x) * (b - x) <= 0 and a != b:
                return k + (x - a) / (b - a)
        return 0.0 if x < xs[0] else float(nbits - 1)

    owners: dict[tuple[int, int], list] = {g: [] for g in gaps}
    for n, x in names:
        k = nearest(x)
        best = min(gaps, key=lambda g: 0 if g[0] <= k <= g[1] else min(abs(k - g[0]), abs(k - g[1])), default=None)
        if best is None:
            confident = False
            continue
        owners[best].append((n, x))
    for (s, e), inside in owners.items():
        inside.sort(key=lambda t: t[1])
        spans = tile(s, e, [(n, frac(x)) for n, x in inside], [n for n in extra if n not in extra_used])
        if spans is None:
            confident = False
            continue
        for n, a, b in spans:
            if n in extra:
                extra_used.add(n)
            fields.append({"name": n, "hi": nbits - 1 - a, "lo": nbits - 1 - b})
            value = fixed.get(n)
            for z in range(a, b + 1):
                pattern[z] = value[z - a] if value and len(value) == b - a + 1 else "x"
    pat = "".join(pattern)
    if wide:
        pat = pat[:16] + " " + pat[16:]
    return {"ok": "?" not in pat, "confident": confident, "pattern": pat, "fields": fields}


WORD_RE = re.compile(r'<word xMin="([\d.]+)" yMin="([\d.]+)" xMax="([\d.]+)" yMax="([\d.]+)">([^<]*)</word>')


def bbox_diagrams(pdf: Path) -> list[tuple[list[tuple[int, float]], list[tuple[str, float]]]]:
    """Encoding diagrams from word positions, in document order: (bit columns, row words)."""
    out = subprocess.run(["pdftotext", "-bbox", str(pdf), "-"], check=True, capture_output=True, text=True).stdout
    diagrams = []
    for pno, page in enumerate(out.split("<page ")[1:]):
        words = [(float(a), float(b), float(c), float(d), html.unescape(t)) for a, b, c, d, t in WORD_RE.findall(page)]
        lines: list[list] = []
        for w in sorted(words, key=lambda w: (round(w[1]), w[0])):
            if lines and abs(lines[-1][0][1] - w[1]) < 2:
                lines[-1].append(w)
            else:
                lines.append([w])
        for k, ln in enumerate(lines):
            ln.sort(key=lambda w: w[0])
            texts = [w[4] for w in ln]
            seq = [str(b) for b in range(15, -1, -1)]
            if texts not in (seq, seq * 2):
                continue
            cols = [((b + 16) if (len(texts) == 32 and j < 16) else b, (w[0] + w[2]) / 2)
                    for j, (w, b) in enumerate(zip(ln, [int(t) for t in texts]))]
            y0 = ln[0][3]
            x_lo, x_hi = ln[0][0] - 10, ln[-1][2] + 10
            row, extra = [], []
            for nxt in lines[k + 1:k + 4]:
                if nxt[0][1] - y0 > 32:
                    break
                ws = [w for w in sorted(nxt, key=lambda w: w[0]) if x_lo <= w[0] <= x_hi]
                if ws and not row:
                    row = ws
                elif ws and all(re.fullmatch(r"[A-Za-z_]\w*", w[4]) for w in ws):
                    row += ws  # names pushed below the row
                y0 = nxt[0][3]
            tokens, spans, skip, fixed = [], [], None, {}
            for w in row:
                if skip:
                    spans[-1][1] = w[2]
                    if skip == "=" and tokens:
                        fixed[tokens[-1]] = w[4]
                    skip = None
                    continue
                if w[4] in ("!=", "="):
                    skip = w[4]
                    spans[-1][1] = w[2] if spans else None
                    continue
                tokens.append(w[4])
                spans.append([w[0], w[2]])
            tokens = [(t, (a + b) / 2) for t, (a, b) in zip(tokens, spans)
                      if t != "variant" and not re.fullmatch(r"T\d+", t) and (a + b) / 2 >= cols[0][1] - 6]
            diagrams.append((pno, cols, tokens, extra + [("=", k, v) for k, v in fixed.items()]))
    return diagrams


def diagram_from_tokens(cols: list[tuple[int, float]], tokens: list[tuple[str, float]], extra: list[str]) -> dict:
    return parse_diagram(None, None, extra, cols=cols, tokens=tokens)


def code_after(lines: list[str], i: int, offset: int = 0) -> tuple[str, int]:
    """Code from line i to the end of the numbered listing.

    Listing lines carry a line number in the margin. An unnumbered line right after one is the
    layout wrapping it; after a blank line it is prose, which ends the block."""
    body: list[str] = []
    blank = False
    seen = False
    while i < len(lines):
        s = lines[i].strip()
        numbered = NUMBERED[offset + i] if NUMBERED else True
        if HEADING.match(lines[i]) or ENC.match(lines[i]) or s.startswith(STOP_WORDS):
            break
        if not s:
            blank = True
            body.append("")
        elif numbered:
            body.append(lines[i])
            blank = False
            seen = True
        elif seen and not blank and body:
            if "//" not in body[-1]:
                body[-1] = body[-1].rstrip() + " " + s
        elif seen:
            break
        i += 1
    return dedent(body), i


def instructions(lines: list[str], heading: re.Pattern, diagrams=None) -> list[dict]:
    out = []
    by_page: dict[int, list] = {}
    for pno, cols, toks, extra in diagrams or []:
        by_page.setdefault(pno, []).append((cols, toks, extra))
    starts = [k for k, ln in enumerate(lines) if heading.match(ln)]
    for n, st in enumerate(starts):
        end = starts[n + 1] if n + 1 < len(starts) else len(lines)
        sec = lines[st:end]
        pages = PAGE_OF[st:end] if PAGE_OF else [None] * len(sec)
        name = heading.match(sec[0]).group("name").strip()
        insn = {"name": name, "encodings": [], "operation": ""}
        i = 1
        cur = None
        while i < len(sec):
            ln = sec[i]
            s = ln.strip()
            m = ENC.match(ln)
            if m and not m.group("rest").strip():
                cur = {"id": m.group("id"), "note": m.group("rest").strip(), "decode": ""}
                insn["encodings"].append(cur)
                i += 1
                continue
            if cur is not None and re.search(r"15\s+14\s+13\s+12", ln) and "pattern" not in cur:
                k = i + 1
                while k < len(sec) and not sec[k].strip():
                    k += 1
                row = sec[k] if k < len(sec) else ""
                # Field names that the layout pushed onto a line of their own below the row.
                q = k + 1
                while q < len(sec) and q <= k + 3:
                    t = sec[q].strip()
                    if t and re.fullmatch(r"[A-Za-z_][\w]*(\s+[A-Za-z_][\w]*)*", t) and "variant" not in t:
                        row = merge_rows(row, sec[q])
                    elif t:
                        break
                    q += 1
                queue = by_page.get(pages[i])
                if queue:
                    cur.update(diagram_from_tokens(*queue.pop(0)))
                else:
                    cur.update(parse_diagram(ln, row))
                i = k + 1
                continue
            if s.startswith("Decode for") and cur is not None:
                cur["decode"], i = code_after(sec, i + 1, st)
                continue
            if s.startswith("Operation"):
                insn["operation"], i = code_after(sec, i + 1, st)
                continue
            i += 1
        out.append(insn)
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source", type=Path, help="DDI0553 PDF, or its pdftotext -layout .txt")
    ap.add_argument("-o", "--out", type=Path, default=Path("spec.json"))
    ap.add_argument("--insn-heading", default=r"^\s*C2\.4\.\d+\s+(?P<name>[A-Z][A-Z0-9]*(\s*\([^)]*\))?(,\s*[A-Z0-9]+)*)\s*$")
    ap.add_argument("--overrides", type=Path, default=Path(__file__).with_name("overrides.json"))
    args = ap.parse_args(argv)
    lines = clean(pdf_text(args.source))
    diagrams = bbox_diagrams(args.source) if args.source.suffix == ".pdf" else None
    if diagrams is not None:
        print(f"{len(diagrams)} diagrams read by word position", file=sys.stderr)
    spec = {
        "functions": shared_functions(lines),
        "instructions": instructions(lines, re.compile(args.insn_heading), diagrams),
    }
    if args.overrides.exists():
        fix = json.loads(args.overrides.read_text())
        for insn in spec["instructions"]:
            for enc in insn["encodings"]:
                key = f"{insn['name']} {enc['id']}"
                if key in fix:
                    enc.update(fix[key], ok=True, confident=True, overridden=True)
    args.out.write_text(json.dumps(spec, indent=1))
    encs = [e for i in spec["instructions"] for e in i["encodings"]]
    shaky = sum(1 for e in encs if not e.get("confident"))
    print(f"{len(spec['functions'])} shared definitions, {len(spec['instructions'])} instructions, "
          f"{len(encs)} encodings ({shaky} to check by hand) -> {args.out}", file=sys.stderr)


if __name__ == "__main__":
    main()
