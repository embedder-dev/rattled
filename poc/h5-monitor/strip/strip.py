#!/usr/bin/env python3
"""Strips Rattle's contracts from a `.rt` file in the Rust-compatible subset, and checks the subset.

    strip.py [--dep DEP.rt].. [--no-std] IN.rt OUT.rs   strips one file
    strip.py [--dep DEP.rt].. --check IN.rt..           only checks the subset

A method call must name a function of the file or of a `--dep` file, or one of ALLOWED_METHODS.

The output keeps every line where it was, so a line number in rustc's output is the source's.
What is deleted: inner and outer marks (`#![total]`, `#[total]` ...), clauses (`requires`,
`ensures`, `total_if`, `panics_only_if`, `always`, `spec`, `canceled`, with or without a name),
`ghost` items, fields and members, `prove! { .. };`, and `Drop` in a derive (Rattle's types are
linear unless they derive it; Rust's are not). Anything else of Rattle's that Rust lacks
is refused, as is anything outside the subset in SUBSET.md.

This is v0, on a lexer of its own. It is trusted and only tested: the three-way differential and
the golden tests in tests/ check it. Plan M4 moves it onto the compiler's parser.
"""

import re
import sys
from dataclasses import dataclass

MARKS = {"total", "partial", "never_panics", "unconfined", "targets", "dialect"}
CLAUSES = {"requires", "ensures", "total_if", "panics_only_if", "always", "spec", "canceled"}
ALLOWED_DERIVES = {"Clone", "Copy"}
# Methods of core that the subset may call, with the same meaning in Rattle and Rust.
ALLOWED_METHODS = {"wrapping_add", "wrapping_sub"}
REFUSED_WORDS = {
    "unsafe": "unsafe code",
    "async": "async",
    "await": "async",
    "dyn": "dyn",
    "static": "statics",
    "extern": "foreign functions",
    "asm": "asm fn",
    "f32": "floats",
    "f64": "floats",
    "loop": "loops (v0 has no measures)",
    "while": "loops (v0 has no measures)",
    "for": "loops (v0 has no measures)",
    "Box": "the heap",
    "Vec": "the heap",
    "String": "the heap",
    "Seen": "Seen",
    "Slot": "Slot",
    "usize": "usize (its width differs between the proof and the MCU)",
    "isize": "isize",
}


class Refused(Exception):
    pass


@dataclass
class Token:
    kind: str  # ident, punct, literal, comment, space
    text: str
    start: int
    end: int


TOKEN = re.compile(
    r"""(?P<space>\s+)
      | (?P<comment>//[^\n]*|/\*(?:.|\n)*?\*/)
      | (?P<literal>b?"(?:\\.|[^"\\])*"|b?'(?:\\.|[^'\\])'|\d[\d_]*(?:u8|u16|u32|u64|i8|i16|i32|i64)?)
      | (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
      | (?P<punct>::|->|=>|==|!=|<=|>=|&&|\|\||\+=|-=|\*=|<<|>>|.)
    """,
    re.X,
)


def lex(text):
    tokens = []
    position = 0
    while position < len(text):
        match = TOKEN.match(text, position)
        if not match:
            raise Refused(f"line {line_of(text, position)}: can't read {text[position]!r}")
        kind = match.lastgroup
        tokens.append(Token(kind, match.group(), match.start(), match.end()))
        position = match.end()
    return tokens


def line_of(text, offset):
    return text.count("\n", 0, offset) + 1


class Stripper:
    def __init__(self, text, known=()):
        self.text = text
        self.all = lex(text)
        # Positions in self.all of the tokens that aren't space or comments.
        self.code = [i for i, t in enumerate(self.all) if t.kind not in ("space", "comment")]
        self.cuts = []  # (start, end) offsets to blank out
        self.functions = set(known)

    def tok(self, k):
        return self.all[self.code[k]] if k < len(self.code) else Token("eof", "", len(self.text), len(self.text))

    def is_(self, k, text):
        return self.tok(k).text == text

    def fail(self, k, why):
        raise Refused(f"line {line_of(self.text, self.tok(k).start)}: {why}")

    def matching(self, k):
        """The index of the bracket that closes the one at k."""
        pairs = {"{": "}", "(": ")", "[": "]"}
        opener = self.tok(k).text
        closer = pairs[opener]
        depth = 0
        j = k
        while j < len(self.code):
            t = self.tok(j).text
            if t == opener:
                depth += 1
            elif t == closer:
                depth -= 1
                if depth == 0:
                    return j
            j += 1
        self.fail(k, f"no closing {closer}")

    def cut(self, first, last):
        self.cuts.append((self.tok(first).start, self.tok(last).end))

    def run(self):
        k = 0
        for j in range(len(self.code)):
            if self.is_(j, "fn") and self.tok(j + 1).kind == "ident":
                self.functions.add(self.tok(j + 1).text)
        in_signature = False
        while k < len(self.code):
            t = self.tok(k)
            if t.text == "#":
                k = self.attribute(k)
                continue
            if t.text == "ghost":
                k = self.ghost(k)
                continue
            if t.text == "prove" and self.is_(k + 1, "!"):
                end = self.matching(k + 2)
                if not self.is_(end + 1, ";"):
                    self.fail(k, "prove! must end with ;")
                self.cut(k, end + 1)
                k = end + 2
                continue
            if t.text == "fn":
                in_signature = True
            elif in_signature and t.text in ("(", "["):
                k = self.matching(k) + 1
                continue
            elif in_signature and t.text in CLAUSES:
                k = self.clause(k)
                continue
            elif in_signature and t.text in ("{", ";"):
                in_signature = False
            k += 1
        self.check_subset()
        return self.output()

    def check_subset(self):
        cut = sorted(self.cuts)
        for k in range(len(self.code)):
            t = self.tok(k)
            if any(start <= t.start < end for start, end in cut):
                continue
            if t.text == "for" and not self.is_loop(k):
                continue
            if t.kind == "ident" and t.text in REFUSED_WORDS:
                self.fail(k, f"{REFUSED_WORDS[t.text]} are outside the subset")
            if t.text == "&" and self.is_(k + 1, "pin"):
                self.fail(k, "&pin is outside the subset")
            if t.text == "impl" and self.named_impl(k):
                self.fail(k, "named impls are outside the subset")
            if t.text == "." and self.tok(k + 1).kind == "ident" and self.is_(k + 2, "("):
                name = self.tok(k + 1).text
                if name not in ALLOWED_METHODS and name not in self.functions:
                    self.fail(k, f"the method {name} is outside the subset")
            if t.text == "as" and self.tok(k + 1).text not in {"u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"}:
                if not self.in_use(k):
                    self.fail(k, "casts to anything but an integer are outside the subset")

    def is_loop(self, k):
        """`for x in ..`, and not the `for` of `impl Trait for Type`."""
        j = k + 1
        while j < len(self.code) and not self.is_(j, "{") and not self.is_(j, ";"):
            if self.is_(j, "in"):
                return True
            j += 1
        return False

    def in_use(self, k):
        j = k
        while j > 0 and not self.is_(j, ";") and not self.is_(j, "{"):
            if self.is_(j, "use"):
                return True
            j -= 1
        return False

    def named_impl(self, k):
        depth = 0
        j = k + 1
        while j < len(self.code):
            t = self.tok(j).text
            if t == "<":
                depth += 1
            elif t == ">":
                depth -= 1
            elif t == "{" and depth <= 0:
                return False
            elif t == "as" and depth <= 0:
                return True
            j += 1
        return False

    def attribute(self, k):
        inner = self.is_(k + 1, "!")
        open_ = k + 2 if inner else k + 1
        if not self.is_(open_, "["):
            self.fail(k, "a # that starts no attribute")
        close = self.matching(open_)
        name = self.tok(open_ + 1).text
        if name in MARKS:
            if name == "dialect":
                self.fail(k, "dialects are outside the subset")
            self.cut(k, close)
        elif name == "derive":
            names = [j for j in range(open_ + 2, close) if self.tok(j).kind == "ident"]
            for j in names:
                if self.tok(j).text not in ALLOWED_DERIVES | {"Drop"}:
                    self.fail(j, f"deriving {self.tok(j).text} is outside the subset")
            kept = [j for j in names if self.tok(j).text != "Drop"]
            if not kept:
                self.cut(k, close)
            else:
                for j in names:
                    if self.tok(j).text == "Drop":
                        if self.is_(j + 1, ","):
                            self.cut(j, j + 1)
                        else:
                            self.cut(j - 1, j)
        elif name not in {"inline", "doc"}:
            self.fail(k, f"the attribute {name} is outside the subset")
        return close + 1

    def ghost(self, k):
        """`ghost { .. };`, `ghost name: { .. },` in a struct, or `ghost name = { .. };` in an impl."""
        if self.is_(k + 1, "{"):
            end = self.matching(k + 1)
            if not self.is_(end + 1, ";"):
                self.fail(k, "a ghost block must end with ;")
            self.cut(k, end + 1)
            return end + 2
        if self.tok(k + 1).kind == "ident" and self.tok(k + 2).text in (":", "=") and self.is_(k + 3, "{"):
            end = self.matching(k + 3)
            after = self.tok(end + 1).text
            last = end + 1 if after in (",", ";") else end
            self.cut(k, last)
            return last + 1
        self.fail(k, "a ghost item of a form that v0 can't strip")

    def clause(self, k):
        j = k + 1
        if self.is_(j, "*"):
            j += 1
        if self.tok(j).kind == "ident" and self.is_(j + 1, "{"):
            j += 1
        if not self.is_(j, "{"):
            self.fail(k, f"a {self.tok(k).text} clause with no braces")
        end = self.matching(j)
        self.cut(k, end)
        return end + 1

    def output(self):
        chars = list(self.text)
        for start, end in self.cuts:
            for i in range(start, end):
                if chars[i] != "\n":
                    chars[i] = " "
        lines = "".join(chars).split("\n")
        return "\n".join(line.rstrip() for line in lines)


def functions_of(paths):
    names = set()
    for path in paths:
        tokens = [t for t in lex(open(path, encoding="utf-8").read()) if t.kind not in ("space", "comment")]
        for a, b in zip(tokens, tokens[1:]):
            if a.text == "fn" and b.kind == "ident":
                names.add(b.text)
    return names


def strip(text, no_std=False, known=()):
    out = Stripper(text, known).run()
    if no_std:
        # On the first line, so that every other line keeps its number.
        first, _, rest = out.partition("\n")
        out = "#![no_std] " + first + "\n" + rest
    return out


def main(argv):
    known = set()
    while argv[:1] == ["--dep"]:
        known |= functions_of([argv[1]])
        argv = argv[2:]
    if argv[:1] == ["--check"]:
        status = 0
        for path in argv[1:]:
            try:
                Stripper(open(path, encoding="utf-8").read(), known).run()
            except Refused as error:
                print(f"{path}: {error}", file=sys.stderr)
                status = 1
        return status
    no_std = argv[:1] == ["--no-std"]
    if no_std:
        argv = argv[1:]
    if len(argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    source, target = argv
    try:
        out = strip(open(source, encoding="utf-8").read(), no_std, known)
    except Refused as error:
        print(f"{source}: {error}", file=sys.stderr)
        return 1
    with open(target, "w", encoding="utf-8") as f:
        f.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
