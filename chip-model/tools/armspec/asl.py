"""A parser for the subset of Arm's ASL pseudocode used by the Armv8-M Architecture Reference Manual.

Input is pseudocode text, either as `extract.py` recovers it from the manual's PDF or as Arm ships
it in the machine-readable bundle (`bundle.py`). Output is a small AST of dataclasses. Blocks are
indentation-based, as in the manual. Statements end with `;`.

Text from the PDF goes through `repair` first, to undo what the page layout did to it. Text from the
bundle is already clean, and repairing it would do harm, so `run.py` sets `REPAIR = False` for it.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field


class ASLError(Exception):
    pass


REPAIR = True


# ---------------------------------------------------------------- lexer

TOKEN_RE = re.compile(
    r"""
    (?P<ws>[ \t]+)
  | (?P<comment>//[^\n]*)
  | (?P<bits>'[01xX ]*')
  | (?P<string>"[^"]*")
  | (?P<hex>0x[0-9A-Fa-f_]+)
  | (?P<num>\d+(\.\d+)?)
  | (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
  | (?P<op>==|!=|<=|>=|&&|\|\||<<|>>|\+:|\.\.|[-+*/<>=!:;,.()\[\]{}^])
    """,
    re.VERBOSE,
)

KEYWORDS = {
    "if", "then", "elsif", "else", "case", "of", "when", "otherwise", "for", "to", "downto",
    "while", "do", "repeat", "until", "return", "assert", "UNPREDICTABLE", "UNDEFINED", "SEE",
    "IMPLEMENTATION_DEFINED", "UNKNOWN", "constant", "DIV", "MOD", "AND", "OR", "EOR", "NOT", "IN",
    "TRUE", "FALSE", "try", "catch",
}


@dataclass
class Tok:
    kind: str  # ident kw num hex bits string op NEWLINE INDENT DEDENT EOF
    text: str
    line: int


WORDY = re.compile(r"^[A-Za-z][A-Za-z ,.'()-]*$")
CONT_START = ("then", "&&", "||", "+", "-", "*", ":", "==", "!=", "AND", "OR", "EOR", "DIV", "MOD")
CONT_END = ("&&", "||", "=", ",", "(", "+", "-", "*", ":", "==", "!=", "AND", "OR", "EOR", "if")


def repair(src: str) -> str:
    """Undo what the PDF layout did to pseudocode: comment text wrapped onto its own line, and
    statements broken across lines. Indents snap to steps of 4."""
    out: list[str] = []
    prev_comment = False
    for raw in src.splitlines():
        code, _, comment = raw.partition("//")
        text = code.strip()
        if not text:
            prev_comment = bool(comment) or (prev_comment and not raw.strip() == "")
            if not raw.strip():
                prev_comment = False
            continue
        if prev_comment and WORDY.match(text) and not text.endswith(";") and text.split()[0] not in KEYWORDS:
            continue  # the rest of a wrapped comment
        prev_comment = bool(comment)
        indent = len(code) - len(code.lstrip())
        if out:
            last = out[-1].rstrip()
            if text.split()[0] in CONT_START or last.split()[-1] in CONT_END and not last.endswith("then"):
                out[-1] = last + " " + text
                continue
        out.append(" " * indent + text)
    return "\n".join(snap_indents(out))


CLEAN_CONT_START = ("then", "&&", "||", "+", "*", ":", "==", "!=", "AND", "OR", "EOR", "DIV", "MOD")


def join_continuations(src: str) -> str:
    """Clean text breaks a long statement after an operator or before `then`/`&&`/...: join it."""
    out: list[str] = []
    for raw in src.splitlines():
        code = re.sub(r"//.*", "", raw.expandtabs(4)).rstrip()
        text = code.strip()
        if not text:
            out.append(raw if not out or not raw.strip() else "")
            continue
        last = next((k for k in range(len(out) - 1, -1, -1) if out[k].strip()), None)
        if last is not None:
            prev = re.sub(r"//.*", "", out[last]).rstrip()
            words = prev.split()
            if text.split()[0] in CLEAN_CONT_START or (words and words[-1] in CONT_END):
                out[last] = prev + " " + text
                continue
        out.append(code)
    return "\n".join(out)


def opens_block(text: str) -> bool:
    code = re.sub(r"//.*", "", text).strip()
    if not code:
        return False
    if code.endswith(("then", "else", "do", "of", "otherwise")) or code in ("repeat", "else"):
        return True
    if code.startswith(("for ", "while ")) or code == "repeat":
        return True
    if code.startswith("when ") and not code.endswith(";"):
        return True
    return not code.endswith(";") and re.search(r"[)\]]\s*$|^[\w() ,]+\s+[A-Za-z_]\w*$|=\s*[\w()]+\s+\w+$", code) is not None


def snap_indents(lines: list[str]) -> list[str]:
    """Indents in a PDF are approximate: a deeper indent counts only after a line that opens a
    block, and a shallower one snaps to an enclosing level."""
    out, stack, prev_opens = [], [], True
    for ln in lines:
        indent = len(ln) - len(ln.lstrip())
        text = ln.strip()
        if not stack:
            stack = [indent]
        elif indent > stack[-1]:
            if prev_opens:
                stack.append(indent)
            indent = stack[-1]
        else:
            while len(stack) > 1 and indent < stack[-1] - 1:
                stack.pop()
            indent = stack[-1]
        out.append("    " * (len(stack) - 1) + text)
        prev_opens = opens_block(text)
    return out


def strip_block_comments(src: str) -> str:
    """Blank out `/* ... */`, keeping line breaks so line numbers stay right."""
    return re.sub(r"/\*.*?\*/", lambda m: re.sub(r"[^\n]", " ", m.group()), src, flags=re.S)


def logical_lines(src: str):
    """Yield (indent, text, lineno), joining lines while brackets are open."""
    buf, depth, start, indent = "", 0, 0, 0
    src = strip_block_comments(src)
    text = repair(src) if REPAIR else join_continuations(src)
    for no, raw in enumerate(text.splitlines(), 1):
        line = raw.rstrip()
        code = re.sub(r"//.*", "", line)
        if not buf:
            if not code.strip():
                continue
            indent = len(line) - len(line.lstrip(" "))
            start = no
            buf = code.strip()
        else:
            buf += " " + code.strip()
        depth += sum(code.count(c) for c in "([{") - sum(code.count(c) for c in ")]}")
        if depth <= 0:
            yield indent, buf, start
            buf, depth = "", 0
    if buf:
        yield indent, buf, start


def tokenize(src: str) -> list[Tok]:
    toks: list[Tok] = []
    stack = [0]
    for indent, text, no in logical_lines(src):
        if indent > stack[-1]:
            stack.append(indent)
            toks.append(Tok("INDENT", "", no))
        while indent < stack[-1]:
            stack.pop()
            toks.append(Tok("DEDENT", "", no))
        if indent != stack[-1]:
            raise ASLError(f"line {no}: inconsistent indentation")
        pos = 0
        while pos < len(text):
            m = TOKEN_RE.match(text, pos)
            if not m:
                raise ASLError(f"line {no}: cannot read {text[pos:pos + 20]!r}")
            pos = m.end()
            kind = m.lastgroup
            if kind in ("ws", "comment"):
                continue
            s = m.group()
            if kind == "ident" and s in KEYWORDS:
                kind = "kw"
            toks.append(Tok(kind, s, no))
        toks.append(Tok("NEWLINE", "", no))
    while len(stack) > 1:
        stack.pop()
        toks.append(Tok("DEDENT", "", 0))
    toks.append(Tok("EOF", "", 0))
    return toks


# ---------------------------------------------------------------- AST


@dataclass
class Expr:
    pass


@dataclass
class Lit(Expr):
    kind: str  # int bits string bool
    value: object


@dataclass
class Var(Expr):
    name: str


@dataclass
class Field(Expr):
    base: Expr
    name: str


@dataclass
class Call(Expr):
    name: str
    args: list[Expr]


@dataclass
class Index(Expr):  # R[n], MemU[a, 4]; x[hi:lo] when `colon`
    name: str
    args: list[Expr]
    colon: bool = False


@dataclass
class Slice(Expr):  # x<hi:lo> or x<i>
    base: Expr
    hi: Expr
    lo: Expr


@dataclass
class Bin(Expr):
    op: str
    l: Expr
    r: Expr


@dataclass
class Un(Expr):
    op: str
    e: Expr


@dataclass
class IfE(Expr):
    c: Expr
    t: Expr
    e: Expr


@dataclass
class Tuple(Expr):
    items: list[Expr]


@dataclass
class InSet(Expr):
    e: Expr
    items: list[Expr]


@dataclass
class Range(Expr):  # `lo .. hi` in a set, as in `x IN {0..3}`
    lo: Expr
    hi: Expr


@dataclass
class Unknown(Expr):
    ty: str


@dataclass
class Dash(Expr):  # `-` in a tuple target
    pass


@dataclass
class Stmt:
    line: int = field(default=0, kw_only=True)


@dataclass
class Assign(Stmt):
    lhs: Expr
    rhs: Expr


@dataclass
class Decl(Stmt):
    ty: str
    names: list[str]
    init: Expr | None


@dataclass
class If(Stmt):
    arms: list[tuple[Expr, list[Stmt]]]
    orelse: list[Stmt]


@dataclass
class Case(Stmt):
    subject: Expr
    arms: list[tuple[list[Expr], list[Stmt]]]
    otherwise: list[Stmt] | None


@dataclass
class For(Stmt):
    var: str
    lo: Expr
    hi: Expr
    down: bool
    body: list[Stmt]


@dataclass
class While(Stmt):
    cond: Expr
    body: list[Stmt]


@dataclass
class Repeat(Stmt):
    body: list[Stmt]
    cond: Expr


@dataclass
class Return(Stmt):
    value: Expr | None


@dataclass
class CallS(Stmt):
    call: Expr


@dataclass
class Throw(Stmt):
    kind: str  # UNPREDICTABLE UNDEFINED SEE IMPLEMENTATION_DEFINED
    arg: str | None = None


@dataclass
class Assert(Stmt):
    cond: Expr


@dataclass
class Try(Stmt):  # try ... catch name, with `when cond` arms
    body: list[Stmt]
    name: str
    arms: list[tuple[Expr, list[Stmt]]]
    otherwise: list[Stmt] | None


@dataclass
class Param:
    ty: str
    name: str
    ref: bool = False  # `bits(N) &vector`: the callee's writes reach the caller's variable


@dataclass
class FuncDef:
    name: str
    kind: str  # function getter setter
    ret: str | None
    params: list[Param]
    body: list[Stmt]
    value_param: Param | None = None  # for setters: R[n] = bits(32) value


# ---------------------------------------------------------------- parser

BINARY_PREC = [
    ["||"],
    ["&&"],
    ["==", "!=", "<", "<=", ">", ">=", "IN"],
    ["+", "-", "OR", "EOR"],
    ["*", "/", "DIV", "MOD", "AND", "<<", ">>", "^"],
    [":"],
]


class Parser:
    def __init__(self, toks: list[Tok]):
        self.t = toks
        self.i = 0
        self.in_slice = 0

    # helpers
    def peek(self, k=0) -> Tok:
        return self.t[self.i + k]

    def at(self, text: str, k=0) -> bool:
        tok = self.peek(k)
        return tok.text == text and tok.kind in ("kw", "op")

    def next(self) -> Tok:
        tok = self.t[self.i]
        self.i += 1
        return tok

    def expect(self, text: str) -> Tok:
        tok = self.next()
        if tok.text != text:
            raise ASLError(f"line {tok.line}: expected {text!r}, found {tok.text or tok.kind!r}")
        return tok

    def expect_kind(self, kind: str) -> Tok:
        tok = self.next()
        if tok.kind != kind:
            raise ASLError(f"line {tok.line}: expected {kind}, found {tok.text or tok.kind!r}")
        return tok

    def skip_newlines(self):
        while self.peek().kind == "NEWLINE":
            self.i += 1

    # types
    def parse_type(self) -> str:
        tok = self.next()
        if tok.text == "(":
            parts = [self.parse_type()]
            while self.at(","):
                self.next()
                parts.append(self.parse_type())
            self.expect(")")
            return "(" + ", ".join(parts) + ")"
        if tok.text == "bits" and self.at("("):
            self.next()
            width = self.parse_expr()
            self.expect(")")
            return f"bits({render(width)})"
        return tok.text

    def looks_like_decl(self) -> bool:
        tok = self.peek()
        if tok.kind != "ident":
            return False
        if tok.text == "bits" and self.at("(", 1):
            return True
        return self.peek(1).kind == "ident"

    # blocks
    def parse_block(self) -> list[Stmt]:
        """After `then`/`else`/...: either an indented block, or statements on the same line."""
        if self.peek().kind == "NEWLINE":
            self.next()
            if self.peek().kind != "INDENT":
                return []  # a block holding only a comment
            self.next()
            body = []
            while self.peek().kind not in ("DEDENT", "EOF"):
                body.extend(self.parse_stmt())
                self.skip_newlines()
            self.expect_kind("DEDENT")
            return body
        if self.at("if") or self.at("case"):
            return self.parse_stmt()
        body = []
        while self.peek().kind != "NEWLINE" and not self.at("else") and not self.at("elsif"):
            body.extend(self.parse_simple())
        if self.peek().kind == "NEWLINE" and not (self.at("else", 1) or self.at("elsif", 1)):
            self.next()
        elif self.peek().kind == "NEWLINE":
            self.next()
        return body

    def parse_stmts(self) -> list[Stmt]:
        out = []
        self.skip_newlines()
        while self.peek().kind != "EOF":
            out.extend(self.parse_stmt())
            self.skip_newlines()
        return out

    def parse_stmt(self) -> list[Stmt]:
        tok = self.peek()
        line = tok.line
        if self.at("if"):
            self.next()
            arms = []
            cond = self.parse_expr()
            self.expect("then")
            arms.append((cond, self.parse_block()))
            orelse: list[Stmt] = []
            while True:
                self.skip_newlines_before_else()
                if self.at("elsif"):
                    self.next()
                    c = self.parse_expr()
                    self.expect("then")
                    arms.append((c, self.parse_block()))
                elif self.at("else"):
                    self.next()
                    if self.at("if"):  # else if
                        orelse = self.parse_stmt()
                    else:
                        orelse = self.parse_block()
                    break
                else:
                    break
            return [If(arms, orelse, line=line)]
        if self.at("case"):
            self.next()
            subj = self.parse_expr()
            self.expect("of")
            self.expect_kind("NEWLINE")
            self.expect_kind("INDENT")
            arms, other = [], None
            while self.peek().kind != "DEDENT":
                if self.at("when"):
                    self.next()
                    pats = self.parse_patterns()
                    arms.append((pats, self.parse_block()))
                elif self.at("otherwise"):
                    self.next()
                    other = self.parse_block()
                else:
                    raise ASLError(f"line {self.peek().line}: expected when/otherwise")
                self.skip_newlines()
            self.expect_kind("DEDENT")
            return [Case(subj, arms, other, line=line)]
        if self.at("try"):
            self.next()
            body = self.parse_block()
            self.skip_newlines()
            self.expect("catch")
            name = self.expect_kind("ident").text
            self.expect_kind("NEWLINE")
            self.expect_kind("INDENT")
            arms, other = [], None
            while self.peek().kind != "DEDENT":
                if self.at("when"):
                    self.next()
                    cond = self.parse_expr()
                    arms.append((cond, self.parse_block()))
                elif self.at("otherwise"):
                    self.next()
                    other = self.parse_block()
                else:
                    raise ASLError(f"line {self.peek().line}: expected when/otherwise")
                self.skip_newlines()
            self.expect_kind("DEDENT")
            return [Try(body, name, arms, other, line=line)]
        if self.at("for"):
            self.next()
            var = self.expect_kind("ident").text
            self.expect("=")
            lo = self.parse_expr()
            down = self.next().text == "downto"
            hi = self.parse_expr()
            return [For(var, lo, hi, down, self.parse_block(), line=line)]
        if self.at("while"):
            self.next()
            cond = self.parse_expr()
            self.expect("do")
            return [While(cond, self.parse_block(), line=line)]
        if self.at("repeat"):
            self.next()
            body = self.parse_block()
            self.expect("until")
            cond = self.parse_expr()
            self.expect(";")
            return [Repeat(body, cond, line=line)]
        stmts = self.parse_simple()
        if self.peek().kind == "NEWLINE":
            self.next()
        return stmts

    def skip_newlines_before_else(self):
        k = 0
        while self.peek(k).kind == "NEWLINE":
            k += 1
        if self.peek(k).text in ("else", "elsif") and self.peek(k).kind == "kw":
            self.i += k

    def parse_simple(self) -> list[Stmt]:
        line = self.peek().line
        if self.at("return"):
            self.next()
            val = None if self.at(";") else self.parse_expr()
            self.expect(";")
            return [Return(val, line=line)]
        if self.at("UNPREDICTABLE") or self.at("UNDEFINED"):
            kind = self.next().text
            self.expect(";")
            return [Throw(kind, line=line)]
        if self.at("SEE"):
            self.next()
            arg = []
            while not self.at(";"):
                arg.append(self.next().text)
            self.expect(";")
            return [Throw("SEE", " ".join(arg).strip('"'), line=line)]
        if self.at("IMPLEMENTATION_DEFINED"):
            self.next()
            arg = []
            while not self.at(";"):
                arg.append(self.next().text)
            self.expect(";")
            return [Throw("IMPLEMENTATION_DEFINED", " ".join(arg), line=line)]
        if self.at("assert"):
            self.next()
            c = self.parse_expr()
            self.expect(";")
            return [Assert(c, line=line)]
        if self.at("constant"):
            self.next()
        if self.looks_like_decl():
            ty = self.parse_type()
            names = [self.expect_kind("ident").text]
            while self.at(","):
                self.next()
                names.append(self.expect_kind("ident").text)
            init = None
            if self.at("="):
                self.next()
                init = self.parse_expr()
            self.expect(";")
            return [Decl(ty, names, init, line=line)]
        if self.at("-") and self.at("=", 1):
            self.next()
            self.next()
            rhs = self.parse_expr()
            self.expect(";")
            return [Assign(Dash(), rhs, line=line)]
        lhs = self.parse_expr()
        if self.at("="):
            self.next()
            rhs = self.parse_expr()
            self.expect(";")
            return [Assign(lhs, rhs, line=line)]
        self.expect(";")
        return [CallS(lhs, line=line)]

    # expressions
    def parse_expr(self) -> Expr:
        if self.at("if"):
            self.next()
            c = self.parse_expr()
            self.expect("then")
            t = self.parse_expr()
            if self.at("elsif"):
                self.i += 0
                self.t[self.i] = Tok("kw", "if", self.peek().line)
                return IfE(c, t, self.parse_expr())
            self.expect("else")
            e = self.parse_expr()
            return IfE(c, t, e)
        return self.parse_bin(0)

    def parse_bin(self, level: int) -> Expr:
        if level == len(BINARY_PREC):
            return self.parse_unary()
        left = self.parse_bin(level + 1)
        while True:
            tok = self.peek()
            if tok.kind not in ("op", "kw") or tok.text not in BINARY_PREC[level]:
                return left
            if self.in_slice and tok.text == ":":
                return left
            self.next()
            if tok.text == "IN":
                left = InSet(left, self.parse_set())
                continue
            right = self.parse_bin(level + 1)
            left = Bin(tok.text, left, right)

    def parse_set_item(self) -> Expr:
        e = self.parse_expr()
        if self.at(".."):
            self.next()
            return Range(e, self.parse_expr())
        return e

    def parse_set(self) -> list[Expr]:
        """`{a, b, lo..hi}`."""
        self.expect("{")
        items = [self.parse_set_item()]
        while self.at(","):
            self.next()
            items.append(self.parse_set_item())
        self.expect("}")
        return items

    def parse_patterns(self) -> list[Expr]:
        """A `when` arm's patterns: `a, b`, or a set `{a, b}`."""
        pats: list[Expr] = []
        while True:
            pats += self.parse_set() if self.at("{") else [self.parse_set_item()]
            if not self.at(","):
                return pats
            self.next()

    def parse_unary(self) -> Expr:
        if self.at("-"):
            self.next()
            return Un("-", self.parse_unary())
        if self.at("!") or self.at("NOT"):
            op = self.next().text
            return Un("NOT" if op == "NOT" else "!", self.parse_unary())
        return self.parse_postfix(self.parse_atom())

    def parse_atom(self) -> Expr:
        tok = self.next()
        if tok.kind == "num":
            return Lit("int", int(tok.text)) if "." not in tok.text else Lit("real", tok.text)
        if tok.kind == "hex":
            return Lit("int", int(tok.text.replace("_", ""), 16))
        if tok.kind == "bits":
            return Lit("bits", tok.text.strip("'").replace(" ", ""))
        if tok.kind == "string":
            return Lit("string", tok.text.strip('"'))
        if tok.text == "UNKNOWN":
            return Unknown("?")
        if tok.kind == "ident" and self.at("IMPLEMENTATION_DEFINED"):
            tok = self.next()
        if tok.text == "IMPLEMENTATION_DEFINED":
            label = self.next().text.strip('"') if self.peek().kind == "string" else ""
            return Call("IMPLEMENTATION_DEFINED " + label, [])
        if tok.text in ("TRUE", "FALSE"):
            return Lit("bool", tok.text == "TRUE")
        if tok.text == "(":
            if self.at(")"):
                self.next()
                return Tuple([])
            saved, self.in_slice = self.in_slice, 0  # a ':' inside brackets is concatenation again
            items = [self.parse_tuple_item()]
            while self.at(","):
                self.next()
                items.append(self.parse_tuple_item())
            self.expect(")")
            self.in_slice = saved
            return items[0] if len(items) == 1 else Tuple(items)
        if tok.text == "bits" and self.at("("):
            self.i -= 1
            ty = self.parse_type()
            self.expect("UNKNOWN")
            return Unknown(ty)
        if tok.kind == "ident" and self.at("UNKNOWN"):
            self.next()
            return Unknown(tok.text)
        if tok.kind == "ident" or (tok.kind == "kw" and tok.text in ("DIV", "MOD")):
            name = tok.text
            while self.at(".") and self.peek(1).kind == "ident" and self.peek(2).text == "(":
                self.next()
                name += "." + self.next().text
            if self.at("("):
                self.next()
                saved, self.in_slice = self.in_slice, 0
                args = []
                if not self.at(")"):
                    args.append(self.parse_expr())
                    while self.at(","):
                        self.next()
                        args.append(self.parse_expr())
                self.expect(")")
                self.in_slice = saved
                return Call(name, args)
            if self.at("["):
                self.next()
                self.in_slice += 1
                args = [self.parse_expr()]
                colon = False
                if self.at(":"):
                    self.next()
                    args.append(self.parse_expr())
                    colon = True
                while self.at(","):
                    self.next()
                    args.append(self.parse_expr())
                self.in_slice -= 1
                self.expect("]")
                return Index(name, args, colon)
            return Var(name)
        raise ASLError(f"line {tok.line}: unexpected {tok.text or tok.kind!r}")

    def parse_tuple_item(self) -> Expr:
        if self.at("-") and (self.at(",", 1) or self.at(")", 1)):
            self.next()
            return Dash()
        return self.parse_expr()

    def parse_postfix(self, e: Expr) -> Expr:
        while True:
            if self.at(".") and self.peek(1).kind == "ident":
                self.next()
                e = Field(e, self.next().text)
            elif self.at("[") and not isinstance(e, Var):
                self.next()
                self.in_slice += 1
                hi = self.parse_expr()
                lo = hi
                if self.at(":"):
                    self.next()
                    lo = self.parse_expr()
                self.in_slice -= 1
                self.expect("]")
                e = Slice(e, hi, lo)
            elif self.at("<") and self.slice_follows():
                self.next()
                self.in_slice += 1
                hi = self.parse_bin(3)
                lo = hi
                if self.at(":"):
                    self.next()
                    lo = self.parse_bin(3)
                elif self.at("+:"):
                    self.next()
                    width = self.parse_bin(3)
                    lo = hi
                    hi = Bin("-", Bin("+", lo, width), Lit("int", 1))
                self.in_slice -= 1
                self.expect(">")
                e = Slice(e, hi, lo)
            else:
                return e

    def slice_follows(self) -> bool:
        """`x<` starts a slice if a matching `>` follows before anything that ends an expression."""
        depth = 0
        k = 1
        while True:
            tok = self.peek(k)
            if tok.kind in ("NEWLINE", "EOF") or tok.text in (";", "then", "else", "=", "==", "&&", "||"):
                return False
            if tok.text in ("(", "["):
                depth += 1
            elif tok.text in (")", "]"):
                if depth == 0:
                    return False
                depth -= 1
            elif tok.text == ">" and depth == 0:
                return k > 1
            k += 1


def parse_stmts(src: str) -> list[Stmt]:
    return Parser(tokenize(src)).parse_stmts()


def parse_expr(src: str) -> Expr:
    p = Parser(tokenize(src))
    return p.parse_expr()


# ---------------------------------------------------------------- function definitions

HEADER_RE = re.compile(r"^(?P<ret>.*?)\b(?P<name>[A-Za-z_][\w.]*)\s*(?P<open>[\(\[])(?P<params>.*)[\)\]]\s*(?P<setter>=\s*(?P<vty>.+)\s+(?P<vname>\w+))?$")


def parse_params(text: str) -> list[Param]:
    params = []
    depth = 0
    cur = ""
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            params.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        params.append(cur)
    out = []
    for p in params:
        m = re.fullmatch(r"(.*?)\s*(&?[A-Za-z_]\w*)", p.strip())  # `bits(4)inCell` has no space
        if not m:
            raise ASLError(f"cannot read parameter {p.strip()!r}")
        out.append(Param(m.group(1).strip(), m.group(2).lstrip("&"), m.group(2).startswith("&")))
    return out


def parse_definitions(src: str) -> tuple[list[FuncDef], list[str]]:
    """All definitions in one banner's code: (functions, prototypes declared without a body).

    A definition starts at a line with no indent; a header may wrap over several lines. A constant
    such as `constant integer NoFault = 0;` becomes a function of no arguments."""
    funcs, protos, _ = parse_declarations(src)
    return funcs, protos


def parse_declarations(src: str) -> tuple[list[FuncDef], list[str], list[str]]:
    """As `parse_definitions`, plus the members of every `enumeration`."""
    lines = [ln for ln in src.splitlines() if ln.strip() and not ln.strip().startswith("//")]
    base = min((len(l) - len(l.lstrip()) for l in lines), default=0)
    lines = [l[base:] for l in lines]
    chunks: list[list[str]] = []
    for ln in lines:
        if not ln[0].isspace() and not (chunks and open_brackets("\n".join(chunks[-1]), "([{") > 0):
            chunks.append([ln])
        elif chunks:
            chunks[-1].append(ln)
    funcs, protos, members = [], [], []
    for ch in chunks:
        head = [ch[0]]
        k = 1
        while open_brackets(" ".join(head)) > 0 and k < len(ch):
            head.append(ch[k].strip())
            k += 1
        header = re.sub(r"^__overloaded\s+", "", " ".join(h.strip() for h in head))
        if header.startswith("enumeration "):
            text = re.sub(r"//.*", "", "\n".join(ch))
            body = text[text.find("{") + 1:text.rfind("}")]
            members += [m.strip() for m in body.split(",") if m.strip()]
            continue
        m = re.fullmatch(r"constant\s+(?P<ty>.+?)\s+(?P<name>[A-Za-z_]\w*)\s*=\s*(?P<value>.+);", re.sub(r"//.*", "", header).strip())
        if m:
            funcs.append(FuncDef(m.group("name"), "function", m.group("ty"), [], [Return(parse_expr(m.group("value")))]))
            continue
        if header.startswith(("type ", "constant ", "array ")):
            continue
        if header.endswith(";") and k == len(ch):
            protos.append(header)
            continue
        funcs.append(parse_function("\n".join([header] + ch[k:])))
    return funcs, protos, members


def open_brackets(text: str, kinds: str = "([") -> int:
    code = re.sub(r"//.*", "", text)
    closing = {"(": ")", "[": "]", "{": "}"}
    return sum(code.count(c) for c in kinds) - sum(code.count(closing[c]) for c in kinds)


def parse_function(src: str) -> FuncDef:
    """A shared-pseudocode definition: a header line, then an indented body."""
    lines = [ln for ln in src.splitlines() if ln.strip() and not ln.strip().startswith("//")]
    if not lines:
        raise ASLError("empty definition")
    header = lines[0].strip()
    value = None
    kind = "function"
    depth = 0
    for k, ch in enumerate(header):
        depth += ch in "([" and 1 or ch in ")]" and -1 or 0
        if ch == "=" and depth == 0:
            vty, _, vname = header[k + 1:].strip().rpartition(" ")
            value = Param(vty.strip(), vname.strip())
            header = header[:k].strip()
            break
    bare = re.fullmatch(r"(?:(?P<ret>.+?)\s+)?(?P<name>[A-Za-z_][\w.]*)", header)
    if bare and (value or bare.group("ret")):
        import textwrap
        body_src = textwrap.dedent("\n".join(lines[1:]))
        body = parse_stmts(body_src) if body_src.strip() else []
        return FuncDef(bare.group("name"), "setter" if value else "function", bare.group("ret"), [], body, value)
    if not header or header[-1] not in ")]":
        raise ASLError(f"cannot read header {header!r}")
    close = header[-1]
    opener = "(" if close == ")" else "["
    depth = 0
    for k in range(len(header) - 1, -1, -1):
        if header[k] == close:
            depth += 1
        elif header[k] == opener:
            depth -= 1
            if depth == 0:
                break
    params_src = header[k + 1:-1]
    m = re.search(r"([A-Za-z_][\w.]*)\s*$", header[:k])
    if not m:
        raise ASLError(f"cannot read header {header!r}")
    name = m.group(1)
    ret = header[:m.start()].strip() or None
    if opener == "[":
        kind = "setter" if value else "getter"
    import textwrap
    body_src = textwrap.dedent("\n".join(lines[1:]))
    body = parse_stmts(body_src) if body_src.strip() else []
    return FuncDef(name, kind, ret, parse_params(params_src), body, value)


def render(e: Expr) -> str:
    """Back to ASL text, for messages and widths."""
    if isinstance(e, Lit):
        return f"'{e.value}'" if e.kind == "bits" else str(e.value)
    if isinstance(e, Var):
        return e.name
    if isinstance(e, Bin):
        return f"{render(e.l)} {e.op} {render(e.r)}"
    if isinstance(e, Call):
        return f"{e.name}({', '.join(render(a) for a in e.args)})"
    if isinstance(e, Un):
        return f"{e.op}{render(e.e)}"
    return type(e).__name__
