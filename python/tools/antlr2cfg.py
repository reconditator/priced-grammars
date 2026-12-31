#!/usr/bin/env python
"""antlr2cfg: convert the PARSER rules of an ANTLR4 grammar into a context-free grammar in the
fuzzingbook JSON form read by `scfg.Grammar.load` (`{"<rule>": [[symbol, ...], ...], ...}`).

Use as a function, `convert(text, start=None, lexer=None) -> dict` (or `convert_file(path, start, lexer)`, with paths), or
as a CLI::

    python tools/antlr2cfg.py grammars/real/antlr/CParser.g4 --lexer grammars/real/antlr/CLexer.g4 \\
        --start compilationUnit -o grammars/real/c.json
    python tools/antlr2cfg.py --regenerate            # the four grammars of grammars/real/

What is read (everything else is skipped): `parser grammar`/`grammar` headers, `options`, `tokens`,
`channels`, `import`, `@name {...}` blocks; rules `name [args] returns [...] throws ... locals [...]
options {...} @init {...} : alt | alt ;` (with optional `fragment`, `catch`/`finally` clauses);
alternatives are sequences of elements; comments are dropped.

What each element becomes:

* parser rule reference (lower-case first letter)  -> a reference `<rule>`;
* token reference (upper-case)                      -> the terminal whose text is the literal that the lexer rule of that
  name stands for (`SEMI : ';' ;` gives `";"`, one terminal with the literal `';'`), or the token's name where the lexer
  rule is more than one literal, is not at hand, or does not exist (`"IDENTIFIER"`, `"EOF"`);
* string literal `';'`                              -> the terminal whose text is the literal (`";"`; a literal that
  would read as a reference, such as `'<=>'`, keeps its quotes);
* `~set` / `~(A|B)`                                 -> ONE terminal, text `~A|B` (the set's spelling);
* `.` (wildcard)                                    -> ONE terminal, text `any token` (`"."` is the literal `'.'`);
* element labels `x=` / `x+=`, `<assoc=..>` element options, alternative labels `# Name`, rule arguments
  `foo[1]`, actions `{...}` and semantic predicates `{...}?` -> dropped (an alternative left empty is epsilon);
* lexer rules and `fragment` rules                  -> no rules of the result; those that are one literal, in the lexer
  grammar given or in a combined grammar itself, spell the tokens above.

EBNF is expanded with fresh rules (names kept readable, clashes with user rules get trailing `_`):

* `X?`  -> `x_opt: X | epsilon`;   `X*` -> `x_star: X x_star | epsilon`;   `X+` -> `x_plus: X x_star`
  for an atom X (rule, token or literal); these three are SHARED by every occurrence of the same atom;
* `( a | b )` with several alternatives -> a fresh `<rule>_group_<k>` (k counts per enclosing rule); a group
  with one alternative and no suffix is inlined (same language, one rule fewer);
* `( ... )?`, `( ... )*`, `( ... )+` -> the group rule, then a fresh `<group>_opt/_star/_plus` of its own
  (not shared: each occurrence stays separately priceable);
* non-greedy `??`, `*?`, `+?` are expanded exactly like the greedy forms (greediness is a parsing, not a
  language, matter).

The start is `start` if given (matched case-insensitively), else the first parser rule; it is written first.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

__all__ = ["convert", "convert_file", "lexer_literals", "AntlrError"]

WILDCARD = "any token"  # the terminal of the wildcard `.`; no token name has a space


class AntlrError(ValueError):
    """The grammar text could not be read."""


# -- tokenizer ------------------------------------------------------------------------------------

_TOKEN = re.compile(
    r"""(?P<ws>\s+)
      | (?P<comment>//[^\n]*|/\*.*?\*/)
      | (?P<string>'(?:[^'\\\n]|\\.)*')
      | (?P<ident>[A-Za-z_][A-Za-z0-9_]*)
      | (?P<punct>\+=|[(){}\[\]|?*+:;=#~.<>@,\-$!^&%/\\"'`])
    """,
    re.VERBOSE | re.DOTALL,
)


def _balanced(text: str, i: int, open_: str, close: str, quotes: bool) -> int:
    """Index just past the bracket pair opening at `text[i]`; strings/escapes skipped when `quotes`."""
    depth, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "\\":
            i += 2
            continue
        if quotes and c in "'\"":
            j = i + 1
            while j < n and text[j] != c:
                j += 2 if text[j] == "\\" else 1
            i = j + 1
            continue
        if quotes and text.startswith("//", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if quotes and text.startswith("/*", i):
            i = text.find("*/", i) + 2
            continue
        if c == open_:
            depth += 1
        elif c == close:
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise AntlrError(f"unbalanced {open_!r}")


def tokenize(text: str) -> list[tuple[str, str]]:
    """Tokens `(kind, value)`: ident, string (unescaped), action, pred, arg, or the punctuation itself."""
    out: list[tuple[str, str]] = []
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if c == "{":
            j = _balanced(text, i, "{", "}", True)
            k = j
            while k < n and text[k] in " \t\r\n":
                k += 1
            if k < n and text[k] == "?":
                out.append(("pred", ""))
                i = k + 1
            else:
                out.append(("action", ""))
                i = j
            continue
        if c == "[":
            i = _balanced(text, i, "[", "]", False)
            out.append(("arg", ""))
            continue
        m = _TOKEN.match(text, i)
        if m is None:
            raise AntlrError(f"cannot tokenize at offset {i}: {text[i:i + 30]!r}")
        i = m.end()
        kind = m.lastgroup
        if kind in ("ws", "comment"):
            continue
        value = m.group()
        if kind == "string":
            value = re.sub(r"\\(u[0-9a-fA-F]{4}|.)", _unescape, value[1:-1])
        out.append((kind if kind != "punct" else value, value))
    return out


def _unescape(m: re.Match) -> str:
    s = m.group(1)
    if s[0] == "u" and len(s) == 5:
        return chr(int(s[1:], 16))
    return {"n": "\n", "t": "\t", "r": "\r", "b": "\b", "f": "\f"}.get(s, s)


def lexer_literals(text: str) -> dict[str, str]:
    """`{name: literal}` of the lexer rules of `text` that are one string literal, with or without a command
    (`SEMI : ';' ;`, `LBRACE : '{' -> pushMode(M) ;`); fragments and every other lexer rule are left out."""
    t = [("", ""), *tokenize(text)]
    return {name[1]: literal[1] for before, name, colon, literal, end in zip(t, t[1:], t[2:], t[3:], t[4:], strict=False)
            if name[0] == "ident" and name[1][0].isupper() and before != ("ident", "fragment")
            and colon[0] == ":" and literal[0] == "string" and literal[1] and end[0] in (";", "-")}


# -- parser of the ANTLR surface syntax -----------------------------------------------------------
# element: ("tok", as written, terminal text) | ("ref", rule) | ("group", [alt, ...]) | ("eps",), each followed by its
# suffix or None; alt: list of elements

Alt = list


class _Reader:
    def __init__(self, tokens: list[tuple[str, str]], literals: dict[str, str]):
        self.t, self.i, self.literals = tokens, 0, literals

    def text(self, kind: str, value: str) -> str:
        """The terminal text of a token: a name that stands for one literal is that literal."""
        return self.literals.get(value, value) if kind == "ident" else value

    def peek(self, k: int = 0) -> tuple[str, str]:
        j = self.i + k
        return self.t[j] if j < len(self.t) else ("eof", "")

    def next(self) -> tuple[str, str]:
        tok = self.peek()
        self.i += 1
        return tok

    def accept(self, kind: str) -> bool:
        if self.peek()[0] == kind:
            self.i += 1
            return True
        return False

    def expect(self, kind: str) -> tuple[str, str]:
        tok = self.next()
        if tok[0] != kind:
            raise AntlrError(f"expected {kind!r}, got {tok!r} (token {self.i})")
        return tok

    def skip_to(self, kind: str) -> None:
        while self.peek()[0] not in (kind, "eof"):
            self.i += 1
        self.accept(kind)


def parse_rules(text: str, literals: dict[str, str] | None = None) -> dict[str, list[Alt]]:
    """The parser rules of `text` in order: `{name: [alt, ...]}` (lexer and fragment rules skipped); `literals` spells
    the tokens whose name stands for one literal (`lexer_literals`)."""
    r = _Reader(tokenize(text), literals or {})
    rules: dict[str, list[Alt]] = {}
    while r.peek()[0] != "eof":
        kind, val = r.peek()
        if kind == "@":                                    # @members {..}, @parser::header {..}
            while r.peek()[0] not in ("action", "eof"):
                r.i += 1
            r.i += 1
            continue
        if kind == "ident" and r.peek(1)[0] != ":":          # header statements (a rule name is followed by ':' or a header)
            if val in ("options", "tokens", "channels") and r.peek(1)[0] == "action":
                r.i += 2
                continue
            if val in ("import", "mode", "grammar"):
                r.skip_to(";")
                continue
        if kind == "ident" and val in ("parser", "lexer") and r.peek(1) == ("ident", "grammar"):
            r.skip_to(";")
            continue
        # a rule
        skipped = False
        while r.peek()[0] == "ident" and r.peek()[1] in ("fragment", "public", "private", "protected"):
            if r.peek()[1] == "fragment":
                skipped = True
            r.i += 1
        name = r.expect("ident")[1]
        lexer_rule = skipped or name[0].isupper()
        r.skip_to(":")                                      # args, returns, throws, locals, options, @init
        if lexer_rule:
            r.skip_to(";")
        else:
            alts = _alts(r)
            r.expect(";")
            if name in rules:
                raise AntlrError(f"rule {name!r} defined twice")
            rules[name] = alts
        while r.peek() in (("ident", "catch"), ("ident", "finally")):
            r.i += 1
            while r.peek()[0] in ("arg", "action"):
                r.i += 1
    return rules


def _alts(r: _Reader) -> list[Alt]:
    alts = [_alt(r)]
    while r.accept("|"):
        alts.append(_alt(r))
    return alts


def _alt(r: _Reader) -> Alt:
    seq: Alt = []
    while True:
        kind, val = r.peek()
        if kind in ("|", ")", ";", "eof"):
            return seq
        if kind == "#":                                     # alternative label
            r.i += 2
            continue
        if kind in ("action", "pred", "arg"):
            r.i += 1
            continue
        if kind == "<":                                     # element options <assoc=right>
            r.skip_to(">")
            continue
        seq.append(_element(r))


def _element(r: _Reader) -> tuple:
    kind, val = r.next()
    if kind == "ident" and r.peek()[0] in ("=", "+="):      # label x= / x+=
        r.i += 1
        kind, val = r.next()
    if kind == "ident":
        atom: tuple = ("ref", val) if val[0].islower() else ("tok", val, r.text(kind, val))
        while r.peek()[0] in ("arg", "<"):                  # rule args foo[1]; token options ID<x=y>
            if r.accept("arg"):
                continue
            r.skip_to(">")
    elif kind == "string":
        atom = ("tok", val, val) if val else ("eps",)
    elif kind == "(":
        if r.peek() == ("ident", "options") and r.peek(1)[0] == "action":   # (options {..} : alts)
            r.i += 2
            r.expect(":")
        elif r.peek()[0] == "ident" and r.peek(1)[0] == ":":                # (@init {..} : alts) / bare ':'
            r.i += 2
        alts = _alts(r)
        r.expect(")")
        atom = ("group", alts)
    elif kind == "~":
        members = _set_members(r)
        atom = ("tok", "~" + "|".join(v for _, v in members), "~" + "|".join(r.text(k, v) for k, v in members))
    elif kind == ".":
        atom = ("tok", ".", WILDCARD)
    else:
        raise AntlrError(f"unexpected {kind!r} {val!r} (token {r.i})")
    suffix = None
    if r.peek()[0] in ("?", "*", "+"):
        suffix = r.next()[0]
        r.accept("?")                                       # non-greedy form
    return atom + (suffix,)


def _set_members(r: _Reader) -> list[tuple[str, str]]:
    kind, val = r.next()
    if kind in ("ident", "string"):
        return [(kind, val)]
    if kind == "(":
        parts = []
        depth = 1
        while depth:
            k, v = r.next()
            if k == "(":
                depth += 1
            elif k == ")":
                depth -= 1
            elif k in ("ident", "string"):
                parts.append((k, v))
            elif k == "eof":
                raise AntlrError("unterminated ~( set")
        return parts
    raise AntlrError(f"bad set after '~': {kind!r}")


# -- expansion into a CFG -------------------------------------------------------------------------

_ANGLED = re.compile(r"<([^<>]+)>")


def _terminal(text: str) -> str:
    """Terminal text; one that scfg would read as a reference keeps single quotes."""
    m = _ANGLED.fullmatch(text)
    return f"'{text}'" if m and m.group(1) == m.group(1).strip() else text


def _slug(kind: str, text: str) -> str:
    if kind == "ref":
        return text
    if text.isidentifier() and kind == "tok" and text[0].isupper():
        return text.lower()
    return "lit_" + "".join(c if c.isalnum() else f"x{ord(c):02x}" for c in text)


class _Expander:
    def __init__(self, rules: dict[str, list[Alt]]):
        self.rules, self.used = rules, set(rules)
        self.out: dict[str, list[list[str]]] = {}
        self.atom_rules: dict[tuple, str] = {}
        self.pending: list[str] = []                        # fresh rules created for the current rule

    def fresh(self, base: str) -> str:
        while base in self.used:
            base += "_"
        self.used.add(base)
        return base

    def define(self, name: str, alts: list[list[str]]) -> None:
        self.out[name] = alts

    def convert(self) -> dict[str, list[list[str]]]:
        for name, alts in self.rules.items():
            self.counter = 0
            self.current = name
            self.define(name, [self.sequence(a) for a in alts])
        return self.out

    def sequence(self, alt: Alt) -> list[str]:
        body: list[str] = []
        for el in alt:
            body += self.element(el)
        return body

    def element(self, el: tuple) -> list[str]:
        kind, suffix = el[0], el[-1]
        if kind == "eps":
            return []
        if kind == "group":
            alts = el[1]
            if suffix is None and len(alts) == 1:
                return self.sequence(alts[0])
            self.counter += 1
            g = self.fresh(f"{self.current}_group_{self.counter}")
            self.define(g, [self.sequence(a) for a in alts])
            return self.suffixed(g, suffix, ref=True, shared=False) if suffix else [self.ref(g)]
        sym = self.ref(el[1]) if kind == "ref" else _terminal(el[2])
        if suffix is None:
            return [sym]
        return self.suffixed(el[:-1], suffix, ref=False, shared=True, sym=sym)

    @staticmethod
    def ref(name: str) -> str:
        return f"<{name}>"

    def suffixed(self, atom, suffix: str, ref: bool, shared: bool, sym: str | None = None) -> list[str]:
        if ref:
            base, sym = atom, self.ref(atom)
        else:
            base = _slug(*atom[:2])
        key = (atom, suffix) if shared else None
        if key in self.atom_rules:
            return [self.ref(self.atom_rules[key])]
        if suffix == "+":
            star = self.suffixed(atom, "*", ref, shared, sym)[0]
            name = self.fresh(base + "_plus")
            self.define(name, [[sym, star]])
        elif suffix == "*":
            name = self.fresh(base + "_star")
            self.define(name, [[sym, self.ref(name)], []])
        else:
            name = self.fresh(base + "_opt")
            self.define(name, [[sym], []])
        if key:
            self.atom_rules[key] = name
        return [self.ref(name)]


def convert(text: str, start: str | None = None, lexer: str | None = None) -> dict[str, list[list[str]]]:
    """The fuzzingbook-JSON dict (start rule first) of the parser rules of ANTLR4 grammar `text`. `lexer` is the text of
    its lexer grammar: a token whose lexer rule is one literal is written as that literal."""
    rules = parse_rules(text, lexer_literals(text) | lexer_literals(lexer or ""))
    if not rules:
        raise AntlrError("no parser rules found")
    if start is None:
        start = next(iter(rules))
    else:
        found = [n for n in rules if n.lower() == start.lower()]
        if not found:
            raise AntlrError(f"start rule {start!r} not found")
        start = found[0]
    undefined = sorted({v for alts in rules.values() for a in alts for e in _walk(a) if e[0] == "ref"
                        for v in [e[1]] if v not in rules})
    if undefined:
        raise AntlrError(f"undefined parser rules referenced: {undefined[:10]}")
    cfg = _Expander(rules).convert()
    order = [start] + [k for k in cfg if k != start]
    return {f"<{k}>": cfg[k] for k in order}


def _walk(alt: Alt):
    for e in alt:
        yield e
        if e[0] == "group":
            for a in e[1]:
                yield from _walk(a)


def convert_file(path: str | pathlib.Path, start: str | None = None,
                 lexer: str | pathlib.Path | None = None) -> dict[str, list[list[str]]]:
    """`convert` on files: the grammar at `path`, and its lexer grammar at `lexer`."""
    text, lexer_text = (None if f is None else pathlib.Path(f).read_text(encoding="utf-8") for f in (path, lexer))
    return convert(text, start, lexer_text)


REAL = (("CParser.g4", "CLexer.g4", "compilationUnit", "c.json"),
        ("JavaParser.g4", "JavaLexer.g4", "compilationUnit", "java.json"),
        ("PlSqlParser.g4", "PlSqlLexer.g4", "sql_script", "plsql.json"),
        ("Python314Parser.g4", "Python314Lexer.g4", "file_input", "python.json"))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("grammar", nargs="?", help="an ANTLR4 .g4 file")
    ap.add_argument("--lexer", help="its lexer grammar, an ANTLR4 .g4 file: a token that is one literal is written as it")
    ap.add_argument("--start", help="start rule (default: the first parser rule)")
    ap.add_argument("-o", "--out", help="output JSON file (default: stdout)")
    ap.add_argument("--regenerate", action="store_true", help="rebuild c.json, java.json, plsql.json, python.json in grammars/real/")
    a = ap.parse_args(argv)
    if a.regenerate:
        real = pathlib.Path(__file__).resolve().parent.parent / "grammars" / "real"
        for src, lexer, start, dst in REAL:
            cfg = convert_file(real / "antlr" / src, start, real / "antlr" / lexer)
            (real / dst).write_text(json.dumps(cfg, indent=0) + "\n", encoding="utf-8")
            print(f"{dst}: {len(cfg)} rules, {sum(map(len, cfg.values()))} productions")
        return 0
    if not a.grammar:
        ap.error("a grammar file (or --regenerate) is required")
    cfg = convert_file(a.grammar, a.start, a.lexer)
    data = json.dumps(cfg, indent=0) + "\n"
    if a.out:
        pathlib.Path(a.out).write_text(data, encoding="utf-8")
    else:
        sys.stdout.write(data)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
