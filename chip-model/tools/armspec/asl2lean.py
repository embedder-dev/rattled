"""Translate parsed ASL (from `asl.py`) to Lean over `ASL.Prelude`.

Each ASL function becomes `asl_<Name>_<arity>` (getters `asl_get_`, setters `asl_set_`), and each
instruction encoding becomes `exec_<Insn>_<Enc>`, which binds the encoding's fields, runs its decode
pseudocode, then its operation. What the translator cannot place goes to the `ArmSem` hooks
(`getArr`, `getVar`, `callPrim`, ...), and the report lists each hook so that nothing is silently
assumed.
"""

from __future__ import annotations

import re
from collections import defaultdict
from dataclasses import dataclass, field

import asl
from asl import (
    Assert, Assign, Bin, Call, CallS, Case, Dash, Decl, Expr, Field, For, FuncDef, If, IfE, Index,
    InSet, Lit, Range, Repeat, Return, Slice, Stmt, Throw, Try, Tuple, Un, Unknown, Var, While,
)

PRIMS = {
    "UInt": 1, "SInt": 1, "ZeroExtend": 2, "SignExtend": 2, "Zeros": 1, "Ones": 1, "IsZero": 1,
    "IsZeroBit": 1, "IsOnes": 1, "NOT": 1, "Align": 2, "BitCount": 1, "CountLeadingZeroBits": 1,
    "Len": 1, "Min": 2, "Max": 2, "Abs": 1, "Replicate": 2,
}

BINOPS = {
    "+": "ASL.add", "-": "ASL.sub", "*": "ASL.mul", "DIV": "ASL.divInt", "MOD": "ASL.modInt",
    "AND": "ASL.band", "OR": "ASL.bor", "EOR": "ASL.beor", "<<": "ASL.shl", ">>": "ASL.shr",
    "^": "ASL.pow", ":": "ASL.concat", "==": "ASL.eq", "!=": "ASL.ne", "<": "ASL.lt",
    "<=": "ASL.le", ">": "ASL.gt", ">=": "ASL.ge",
}

# Names that are state, not locals, when assigned without a declaration.
GLOBALS = {"APSR", "CONTROL", "PRIMASK", "FAULTMASK", "BASEPRI", "EPSR", "IPSR", "ITSTATE",
           "EventRegistered", "_PC", "_R", "FPSCR", "FPCCR", "CurrentState"}

ENUM_RE = re.compile(r"^[A-Z][A-Za-z0-9]*_[A-Za-z0-9_]+$")


class Unsupported(Exception):
    pass


def ident(name: str) -> str:
    return "v_" + name.replace(".", "_")


def fname(kind: str, name: str, arity: int) -> str:
    prefix = {"function": "asl_", "getter": "asl_get_", "setter": "asl_set_"}[kind]
    return f"{prefix}{name.replace('.', '_')}_{arity}"


@dataclass
class Report:
    hooks: dict[str, set[str]] = field(default_factory=lambda: defaultdict(set))
    failed: dict[str, str] = field(default_factory=dict)
    done: list[str] = field(default_factory=list)

    def hook(self, kind: str, name: str):
        self.hooks[kind].add(name)


class Ctx:
    def __init__(self, known: dict[tuple[str, str, int], FuncDef], report: Report, globals_: frozenset[str] = frozenset()):
        self.known = known
        self.globals = globals_
        self.enums: frozenset[str] = frozenset()
        self.types: dict[str, Expr] = {}  # widths of the locals declared `bits(N) x` so far
        self.report = report
        self.locals: set[str] = set()
        self.tmp = 0
        self.refs: list[str] = []  # reference parameters of the definition being emitted

    def returned_refs(self) -> str:
        """What a definition with reference parameters returns: their final values."""
        if len(self.refs) == 1:
            return ident(self.refs[0])
        return f"(ASL.Val.tuple [{', '.join(ident(r) for r in self.refs)}])"

    def fresh(self) -> str:
        self.tmp += 1
        return f"t{self.tmp}"


def width_expr(ty: str) -> Expr | None:
    m = re.fullmatch(r"bits\((.*)\)", ty.strip())
    if m:
        return asl.parse_expr(m.group(1))
    if ty.strip() == "bit":
        return Lit("int", 1)
    return None


def collect_locals(stmts: list[Stmt], out: set[str], globals_: frozenset[str] = frozenset()):
    """Names that a body declares or assigns whole. Assigning only a field or a slice, as in
    `CONTROL_S.SFPA = x`, writes state, unless the name is a local for another reason."""
    for s in stmts:
        if isinstance(s, Decl):
            out.update(s.names)
        elif isinstance(s, Assign):
            targets = s.lhs.items if isinstance(s.lhs, Tuple) else [s.lhs]
            for t in targets:
                if isinstance(t, Var) and t.name not in GLOBALS and t.name not in globals_:
                    out.add(t.name)
        elif isinstance(s, Try):
            collect_locals(s.body, out, globals_)
            for _, b in s.arms:
                collect_locals(b, out, globals_)
            collect_locals(s.otherwise or [], out, globals_)
        elif isinstance(s, If):
            for _, b in s.arms:
                collect_locals(b, out, globals_)
            collect_locals(s.orelse, out, globals_)
        elif isinstance(s, Case):
            for _, b in s.arms:
                collect_locals(b, out, globals_)
            collect_locals(s.otherwise or [], out, globals_)
        elif isinstance(s, (While, For, Repeat)):
            collect_locals(s.body, out, globals_)


# ---------------------------------------------------------------- expressions


def expr(e: Expr, cx: Ctx) -> str:
    """A Lean term of type `m Val`'s result, using `(← ...)` for effects."""
    if isinstance(e, Lit):
        if e.kind == "int":
            return f"(ASL.Val.int {e.value})"
        if e.kind == "bits":
            if re.search(r"[xX]", e.value):
                return f'(ASL.Val.mask "{e.value}")'
            return f'(ASL.lit "{e.value}")'
        if e.kind == "bool":
            return f"(ASL.Val.bool {'true' if e.value else 'false'})"
        if e.kind == "string":
            return f'(ASL.Val.str "{e.value}")'
        raise Unsupported(f"literal {e.kind}")
    if isinstance(e, Var):
        if e.name in cx.locals:
            return ident(e.name)
        # Enumeration members as the source declares them, or by their shape when it declares none.
        if e.name in cx.enums or (not cx.enums and ENUM_RE.match(e.name)):
            return f'(ASL.Val.enum "{e.name}")'
        key = ("function", e.name, 0)
        if key in cx.known:
            return f"(← {fname('function', e.name, 0)})"
        cx.report.hook("getVar", e.name)
        return f'(← ASL.ArmSem.getVar "{e.name}")'
    if isinstance(e, Field):
        if isinstance(e.base, Var) and e.base.name not in cx.locals:
            cx.report.hook("getFld", f"{e.base.name}.{e.name}")
            return f'(← ASL.ArmSem.getFld "{e.base.name}" "{e.name}")'
        return f'(← ASL.getField {expr(e.base, cx)} "{e.name}")'
    if isinstance(e, Call) and e.name in ("RoundTowardsZero", "RoundDown") and len(e.args) == 1:
        q = e.args[0]
        if (isinstance(q, Bin) and q.op == "/" and all(isinstance(x, Call) and x.name == "Real" and len(x.args) == 1 for x in (q.l, q.r))):
            fn = "quotTowardsZero" if e.name == "RoundTowardsZero" else "quotDown"
            return f"(← ASL.{fn} {expr(q.l.args[0], cx)} {expr(q.r.args[0], cx)})"
        raise Unsupported(f"{e.name} of a real expression")
    if isinstance(e, Call):
        args = [expr(a, cx) for a in e.args]
        if e.name in PRIMS and PRIMS[e.name] == len(args):
            return f"(← ASL.prim_{e.name} {' '.join(args)})"
        key = ("function", e.name, len(args))
        if key in cx.known:
            return f"(← {fname('function', e.name, len(args))} {' '.join(args)})".replace("  ", " ")
        cx.report.hook("callPrim", f"{e.name}/{len(args)}")
        return f'(← ASL.ArmSem.callPrim "{e.name}" [{", ".join(args)}])'
    if isinstance(e, Index) and (e.colon or (e.name in cx.locals and len(e.args) == 1)):
        hi, lo = e.args[0], e.args[-1]
        return expr(Slice(Var(e.name), hi, lo), cx)
    if isinstance(e, Index):
        args = [expr(a, cx) for a in e.args]
        key = ("getter", e.name, len(args))
        if key in cx.known:
            return f"(← {fname('getter', e.name, len(args))} {' '.join(args)})"
        cx.report.hook("getArr", f"{e.name}/{len(args)}")
        return f'(← ASL.ArmSem.getArr "{e.name}" [{", ".join(args)}])'
    if isinstance(e, Slice):
        return f"(← ASL.slice {expr(e.base, cx)} {expr(e.hi, cx)} {expr(e.lo, cx)})"
    if isinstance(e, Bin):
        if e.op in ("&&", "||"):
            l, r = expr(e.l, cx), expr(e.r, cx)
            op = "&&" if e.op == "&&" else "||"
            # Lazy, as in ASL: the right side runs only when needed.
            if op == "&&":
                return f"(← (do if (← ASL.truthy {l}) then return ASL.Val.bool (← ASL.truthy {r}) else return ASL.Val.bool false))"
            return f"(← (do if (← ASL.truthy {l}) then return ASL.Val.bool true else return ASL.Val.bool (← ASL.truthy {r})))"
        if e.op not in BINOPS:
            raise Unsupported(f"operator {e.op}")
        return f"(← {BINOPS[e.op]} {expr(e.l, cx)} {expr(e.r, cx)})"
    if isinstance(e, Un):
        if e.op == "-":
            return f"(← ASL.neg {expr(e.e, cx)})"
        return f"(← ASL.lnot {expr(e.e, cx)})"
    if isinstance(e, IfE):
        c, t, f = expr(e.c, cx), expr(e.t, cx), expr(e.e, cx)
        return f"(← (do if (← ASL.truthy {c}) then return {t} else return {f}))"
    if isinstance(e, InSet):
        return member(expr(e.e, cx), e.items, cx)
    if isinstance(e, Tuple):
        return f"(ASL.Val.tuple [{', '.join(expr(i, cx) for i in e.items)}])"
    if isinstance(e, Dash):
        return "ASL.Val.any"
    if isinstance(e, Unknown):
        w = width_expr(e.ty)
        wl = f"(← ASL.toNat {expr(w, cx)})" if w else "0"
        return f'(← ASL.ArmSem.unknown "{e.ty}" {wl})'
    raise Unsupported(type(e).__name__)


def member(subject: str, items: list[Expr], cx: Ctx) -> str:
    """`subject IN {items}`, where an item may be a range `lo..hi`."""
    singles = ", ".join(expr(i, cx) for i in items if not isinstance(i, Range))
    ranges = ", ".join(f"({expr(i.lo, cx)}, {expr(i.hi, cx)})" for i in items if isinstance(i, Range))
    if ranges:
        return f"(← ASL.inRanges {subject} [{singles}] [{ranges}])"
    return f"(← ASL.inSet {subject} [{singles}])"


# ---------------------------------------------------------------- statements


def assign(lhs: Expr, rhs: str, cx: Ctx, ind: str) -> list[str]:
    if isinstance(lhs, Dash):
        return [f"{ind}discard <| pure {rhs}"]  # `- = f(x);` still runs f
    if isinstance(lhs, Var):
        if lhs.name in cx.locals:
            return [f"{ind}{ident(lhs.name)} := {rhs}"]
        if ("setter", lhs.name, 0) in cx.known:
            return [f"{ind}discard <| {fname('setter', lhs.name, 0)} {rhs}"]
        cx.report.hook("setVar", lhs.name)
        return [f'{ind}ASL.ArmSem.setVar "{lhs.name}" {rhs}']
    if isinstance(lhs, Field) and isinstance(lhs.base, Var) and lhs.base.name not in cx.locals:
        cx.report.hook("setFld", f"{lhs.base.name}.{lhs.name}")
        return [f'{ind}ASL.ArmSem.setFld "{lhs.base.name}" "{lhs.name}" {rhs}']
    if isinstance(lhs, Field):
        new = f'(← ASL.setField {expr(lhs.base, cx)} "{lhs.name}" {rhs})'
        return assign(lhs.base, new, cx, ind)
    if isinstance(lhs, Index) and (lhs.colon or (lhs.name in cx.locals and len(lhs.args) == 1)):
        return assign(Slice(Var(lhs.name), lhs.args[0], lhs.args[-1]), rhs, cx, ind)
    if isinstance(lhs, Index):
        args = [expr(a, cx) for a in lhs.args]
        key = ("setter", lhs.name, len(args))
        if key in cx.known:
            call = f"{fname('setter', lhs.name, len(args))} {' '.join(args)} {rhs}"
            return write_back(cx.known[key], lhs.args, call, cx, ind)
        cx.report.hook("setArr", f"{lhs.name}/{len(args)}")
        return [f'{ind}ASL.ArmSem.setArr "{lhs.name}" [{", ".join(args)}] {rhs}']
    if isinstance(lhs, Slice):
        old = expr(lhs.base, cx)
        new = f"(← ASL.setSlice {old} {expr(lhs.hi, cx)} {expr(lhs.lo, cx)} {rhs})"
        return assign(lhs.base, new, cx, ind)
    if isinstance(lhs, Tuple):
        t = cx.fresh()
        out = [f"{ind}let {t} := {rhs}"]
        for i, item in enumerate(lhs.items):
            out += assign(item, f"(← ASL.nth {t} {i})", cx, ind)
        return out
    raise Unsupported(f"assignment to {type(lhs).__name__}")


def write_back(f: FuncDef, args: list[Expr], call: str, cx: Ctx, ind: str) -> list[str]:
    """Run `call`; if `f` has reference parameters, assign their new values to the arguments."""
    refs = [k for k, p in enumerate(f.params) if p.ref]
    if not refs:
        return [f"{ind}discard <| {call}"]
    t = cx.fresh()
    out = [f"{ind}let {t} ← {call}"]
    for n, k in enumerate(refs):
        out += assign(args[k], t if len(refs) == 1 else f"(← ASL.nth {t} {n})", cx, ind)
    return out


def block(stmts: list[Stmt], cx: Ctx, ind: str) -> list[str]:
    out: list[str] = []
    for s in stmts:
        out += stmt(s, cx, ind)
    return out or [f"{ind}pure ()"]


IMPLICIT_WIDTH = {("ZeroExtend", 1), ("SignExtend", 1), ("Zeros", 0), ("Ones", 0)}


def target_width(lhs: Expr, cx: Ctx) -> Expr | None:
    """The width of what an assignment writes, where the code says it."""
    if isinstance(lhs, Var):
        return cx.types.get(lhs.name)
    if isinstance(lhs, Slice):
        return Bin("+", Bin("-", lhs.hi, lhs.lo), Lit("int", 1))
    if isinstance(lhs, Index) and lhs.colon:
        return Bin("+", Bin("-", lhs.args[0], lhs.args[-1]), Lit("int", 1))
    if isinstance(lhs, Index):
        f = cx.known.get(("setter", lhs.name, len(lhs.args)))
        w = width_expr(f.value_param.ty) if f and f.value_param else None
        return w if isinstance(w, Lit) else None
    return None


def with_width(rhs: Expr, width: Expr | None) -> Expr:
    """`ZeroExtend(x)` and `Zeros()` take their width from the target: make it explicit."""
    if width is not None and isinstance(rhs, Call) and (rhs.name, len(rhs.args)) in IMPLICIT_WIDTH:
        return Call(rhs.name, rhs.args + [width])
    return rhs


def stmt(s: Stmt, cx: Ctx, ind: str) -> list[str]:
    nxt = ind + "  "
    if isinstance(s, Assign):
        return assign(s.lhs, expr(with_width(s.rhs, target_width(s.lhs, cx)), cx), cx, ind)
    if isinstance(s, Decl):
        out = []
        for n in s.names:
            if width_expr(s.ty) is not None:
                cx.types[n] = width_expr(s.ty)
            if s.init is not None:
                out.append(f"{ind}{ident(n)} := {expr(with_width(s.init, width_expr(s.ty)), cx)}")
            elif width_expr(s.ty) is None and s.ty not in ("integer", "boolean"):
                out.append(f"{ind}{ident(n)} := ASL.Val.undef")  # a record or enum, filled in field by field
            else:
                w = width_expr(s.ty)
                wl = f"(← ASL.toNat {expr(w, cx)})" if w else "0"
                out.append(f'{ind}{ident(n)} := (← ASL.ArmSem.unknown "{s.ty}" {wl})')
        return out
    if isinstance(s, CallS):
        c = s.call
        if isinstance(c, Call) and c.name == "EncodingSpecificOperations":
            return []
        key = ("function", c.name, len(c.args)) if isinstance(c, Call) else None
        if key in cx.known and any(p.ref for p in cx.known[key].params):
            call = f"{fname('function', c.name, len(c.args))} {' '.join(expr(a, cx) for a in c.args)}"
            return write_back(cx.known[key], c.args, call, cx, ind)
        return [f"{ind}discard <| pure {expr(c, cx)}"]
    if isinstance(s, If):
        out = []
        for k, (c, b) in enumerate(s.arms):
            kw = "if" if k == 0 else "else if"
            out.append(f"{ind}{kw} (← ASL.truthy {expr(c, cx)}) then")
            out += block(b, cx, nxt)
        if s.orelse:
            out.append(f"{ind}else")
            out += block(s.orelse, cx, nxt)
        return out
    if isinstance(s, Case):
        subj = cx.fresh()
        out = [f"{ind}let {subj} := {expr(s.subject, cx)}"]
        first = True
        for pats, b in s.arms:
            kw = "if" if first else "else if"
            out.append(f"{ind}{kw} (← ASL.truthy {member(subj, pats, cx)}) then")
            out += block(b, cx, nxt)
            first = False
        out.append(f"{ind}else")
        if s.otherwise is not None:
            out += block(s.otherwise, cx, nxt)
        else:
            out.append(f'{nxt}ASL.fail (.stuck "no case matched")')
        return out
    if isinstance(s, For):
        out = [f"{ind}for {ident(s.var)} in (← ASL.range {expr(s.lo, cx)} {expr(s.hi, cx)} {'true' if s.down else 'false'}) do"]
        saved = set(cx.locals)
        cx.locals.add(s.var)
        out += block(s.body, cx, nxt)
        cx.locals = saved | (cx.locals - {s.var})
        return out
    if isinstance(s, While):
        return [f"{ind}repeat", f"{nxt}if !(← ASL.truthy {expr(s.cond, cx)}) then break"] + block(s.body, cx, nxt)
    if isinstance(s, Repeat):
        return [f"{ind}repeat"] + block(s.body, cx, nxt) + [f"{nxt}if (← ASL.truthy {expr(s.cond, cx)}) then break"]
    if isinstance(s, Return):
        if s.value is None and cx.refs:
            return [f"{ind}return {cx.returned_refs()}"]
        return [f"{ind}return {expr(s.value, cx) if s.value else 'ASL.Val.undef'}"]
    if isinstance(s, Throw):
        k = {"UNPREDICTABLE": ".unpredictable", "UNDEFINED": ".undefined"}.get(s.kind)
        if k:
            return [f"{ind}ASL.fail {k}"]
        ctor = "see" if s.kind == "SEE" else "implDefined"
        return [f'{ind}ASL.fail (.{ctor} "{(s.arg or "").replace(chr(34), "")}")']
    if isinstance(s, Assert):
        return [f"{ind}ASL.assert (← ASL.truthy {expr(s.cond, cx)})"]
    if isinstance(s, Try):
        raise Unsupported("try/catch (the fetch-execute loop, which the model supplies)")
    raise Unsupported(type(s).__name__)


# ---------------------------------------------------------------- definitions

SIG = "{m : Type → Type} [ASL.ArmSem m]"


def emit_body(params: list[str], stmts: list[Stmt], cx: Ctx, widths: dict[str, str] | None = None) -> list[str]:
    locals_: set[str] = set()
    collect_locals(stmts, locals_, cx.globals)
    widths = widths or {}
    cx.locals = set(params) | locals_ | set(widths)
    cx.types = {}
    out = []
    for w, p in widths.items():
        out.append(f"  let {ident(w)} ← ASL.prim_Len {ident(p)}")
    for p in params:
        out.append(f"  let mut {ident(p)} := {ident(p)}")
    for n in sorted(locals_ - set(params)):
        out.append(f"  let mut {ident(n)} : ASL.Val := .undef")
    out += block(stmts, cx, "  ")
    if not (stmts and isinstance(stmts[-1], Return)):
        out.append(f"  return {cx.returned_refs() if cx.refs else 'ASL.Val.undef'}")
    return out


def emit_function(f: FuncDef, cx: Ctx) -> str:
    params = [p.name for p in f.params] + ([f.value_param.name] if f.value_param else [])
    name = fname(f.kind, f.name, len(f.params))
    binders = " ".join(f"({ident(p)} : ASL.Val)" for p in params)
    calls: set = set()
    walk_calls(f.body, calls)
    rec = "partial " if (f.kind, f.name, len(f.params)) in calls else ""
    head = f"{rec}def {name} {SIG} {binders} : m ASL.Val := do"
    refs = [p.name for p in f.params if p.ref]
    if refs and f.ret and f.ret.strip():
        raise Unsupported("reference parameters in a function that also returns a value")
    cx.refs = refs
    widths: dict[str, str] = {}
    for p in f.params + ([f.value_param] if f.value_param else []):
        m = re.fullmatch(r"bits\(([A-Za-z_]\w*)\)", p.ty.replace(" ", ""))
        if m and m.group(1) not in params and m.group(1) not in widths:
            widths[m.group(1)] = p.name
    return "\n".join([f"/-- ASL `{f.name}`. -/", head] + emit_body(params, f.body, cx, widths))


def emit_encoding(insn: str, enc: dict, cx: Ctx) -> str:
    fields = [fl["name"] for fl in enc["fields"]]
    stmts = asl.parse_stmts(enc.get("decode", "")) + asl.parse_stmts(insn_op(enc))
    name = lean_insn_name(insn, enc["id"])
    lines = [f"/-- {insn}, encoding {enc['id']}: `{enc.get('pattern', '')}`. -/",
             f"def {name} {SIG} (f : String → ASL.Val) : m ASL.Val := do"]
    for fl in fields:
        lines.append(f'  let {ident(fl)} := f "{fl}"')
    locals_: set[str] = set()
    collect_locals(stmts, locals_, cx.globals)
    cx.locals = set(fields) | locals_
    cx.refs = []
    cx.types = {}
    body = []
    for fl in fields:
        if fl in locals_:
            body.append(f"  let mut {ident(fl)} := {ident(fl)}")
    for n in sorted(locals_ - set(fields)):
        body.append(f"  let mut {ident(n)} : ASL.Val := .undef")
    body += block(stmts, cx, "  ")
    body.append("  return ASL.Val.undef")
    return "\n".join(lines + body)


def insn_op(enc: dict) -> str:
    return enc.get("operation", "")


def lean_insn_name(insn: str, enc_id: str) -> str:
    base = re.sub(r"[^A-Za-z0-9]+", "_", insn).strip("_")
    return f"exec_{base}_{enc_id}"


def order_functions(funcs: list[FuncDef], report: Report) -> list[FuncDef]:
    """Definitions before uses, since Lean needs them in order. Mutual recursion is reported and
    left out; a function that calls itself becomes a `partial def`."""
    by_key = {(f.kind, f.name, len(f.params)): f for f in funcs}
    deps: dict[tuple, set[tuple]] = {}
    for k, f in by_key.items():
        found: set[tuple] = set()
        walk_calls(f.body, found)
        deps[k] = {d for d in found if d in by_key and d != k}
    out, seen, stack, bad = [], set(), set(), set()

    def visit(k):
        if k in seen:
            return
        if k in stack:
            bad.add(k)
            return
        stack.add(k)
        for d in sorted(deps[k]):
            visit(d)
        stack.discard(k)
        seen.add(k)
        out.append(by_key[k])

    for k in sorted(by_key):
        visit(k)
    for k in bad:
        report.failed[f"{k[0]} {k[1]}"] = "mutual recursion"
    return [f for f in out if (f.kind, f.name, len(f.params)) not in bad]


def walk_calls(node, found: set):
    if isinstance(node, list):
        for n in node:
            walk_calls(n, found)
        return
    if isinstance(node, Call):
        found.add(("function", node.name, len(node.args)))
    if isinstance(node, Index):
        found.add(("getter", node.name, len(node.args)))
        found.add(("function", node.name, 0))  # `NoFault[8:0]` slices a constant
    if isinstance(node, Assign):
        targets = node.lhs.items if isinstance(node.lhs, Tuple) else [node.lhs]
        for tgt in targets:
            while isinstance(tgt, (Slice, Field)):
                tgt = tgt.base
            if isinstance(tgt, Index):
                found.add(("setter", tgt.name, len(tgt.args)))
                found.add(("getter", tgt.name, len(tgt.args)))
            elif isinstance(tgt, Var):
                found.add(("setter", tgt.name, 0))
    if isinstance(node, Var):
        found.add(("function", node.name, 0))
    if hasattr(node, "__dataclass_fields__"):
        for k in node.__dataclass_fields__:
            walk_calls(getattr(node, k), found)
    elif isinstance(node, tuple):
        for n in node:
            walk_calls(n, found)


def reachable(library: list[FuncDef], instructions: list[dict]) -> tuple[list[FuncDef], set[str]]:
    """The definitions that the encodings' decode and operation code use, directly or not, and the
    names of everything they call (some of which the library may lack)."""
    by_key: dict[tuple, list[FuncDef]] = defaultdict(list)
    for f in library:
        by_key[(f.kind, f.name, len(f.params))].append(f)
    todo: set = set()
    for insn in instructions:
        for enc in insn["encodings"]:
            for src in (enc.get("decode", ""), insn.get("operation", "")):
                try:
                    walk_calls(asl.parse_stmts(src), todo)
                except asl.ASLError:
                    pass
    seen: set = set()
    while todo:
        k = todo.pop()
        if k in seen:
            continue
        seen.add(k)
        for f in by_key.get(k, []):
            found: set = set()
            walk_calls(f.body, found)
            todo |= found - seen
    return [f for f in library if (f.kind, f.name, len(f.params)) in seen], {k[1] for k in seen}


def translate(library: list[FuncDef], instructions: list[dict], module: str,
              globals_: frozenset[str] = frozenset(), enums: frozenset[str] = frozenset()) -> tuple[str, Report]:
    """`globals_` names the variables that the pseudocode declares at top level, such as
    `bits(32) _NextInstrAddr;`: assigning one writes state, not a local."""
    report = Report()
    known = {(f.kind, f.name, len(f.params)): f for f in library}
    for k in list(known):
        if k[0] == "function" and k[1] in PRIMS:
            del known[k]
    # `LR = x` calls the setter `LR`: a name with one is never a local.
    globals_ = globals_ | {f.name for f in library if f.kind == "setter" and not f.params}
    cx = Ctx(known, report, globals_)
    cx.enums = enums
    parts = [f"import ASL.Prelude", "", "set_option linter.unusedVariables false", "set_option maxRecDepth 4096", "", f"namespace {module}", ""]
    ordered = order_functions(list(known.values()), report)
    keep = {(f.kind, f.name, len(f.params)) for f in ordered}
    for k in list(known):
        if k not in keep:
            del known[k]
    # Translate until nothing more fails, so that no definition calls one that was dropped.
    while True:
        texts, dropped = [], False
        for f in [f for f in ordered if (f.kind, f.name, len(f.params)) in known]:
            try:
                texts.append(emit_function(f, cx))
            except (Unsupported, asl.ASLError) as err:
                report.failed[f"{f.kind} {f.name}"] = str(err)
                del known[(f.kind, f.name, len(f.params))]
                dropped = True
        if not dropped:
            break
    report.hooks.clear()
    texts = []
    for f in [f for f in ordered if (f.kind, f.name, len(f.params)) in known]:
        texts.append(emit_function(f, cx))
        report.done.append(f"{f.kind} {f.name}/{len(f.params)}")
    for text in texts:
        parts.append(text)
        parts.append("")
    table = []
    for insn in instructions:
        for enc in insn["encodings"]:
            label = f"{insn['name']} {enc['id']}"
            try:
                parts.append(emit_encoding(insn["name"], {**enc, "operation": insn.get("operation", "")}, cx))
                parts.append("")
                report.done.append(label)
                table.append((insn["name"], enc))
            except (Unsupported, asl.ASLError) as err:
                report.failed[label] = str(err)
    parts.append(decoder(table))
    parts.append(f"end {module}")
    return "\n".join(parts) + "\n", report


def decoder(table: list[tuple[str, dict]]) -> str:
    out = ["/-- Encodings by pattern (bit 0 last; 32-bit forms as `hw1 hw2`), with their fields as (name, high, low). -/",
           "def encodings : List (String × String × List (String × Nat × Nat)) := ["]
    rows = []
    for insn, enc in table:
        fl = ", ".join(f'("{f["name"]}", {f["hi"]}, {f["lo"]})' for f in enc["fields"])
        rows.append(f'  ("{lean_insn_name(insn, enc["id"])}", "{enc.get("pattern", "")}", [{fl}])')
    out.append(",\n".join(rows))
    out.append("]")
    out.append("")
    out.append(f"/-- Run an encoding by name, with field values from `f`. -/")
    out.append(f"def dispatch {SIG} (name : String) (f : String → ASL.Val) : m ASL.Val :=")
    out.append("  match name with")
    for insn, enc in table:
        n = lean_insn_name(insn, enc["id"])
        out.append(f'  | "{n}" => {n} f')
    out.append('  | other => ASL.fail (.stuck s!"no encoding {other}")')
    out.append("")
    return "\n".join(out)
