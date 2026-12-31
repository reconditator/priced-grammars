"""Readers and writers: the text form and fuzzingbook-style JSON.

The text form (one rule per line, `|` continuation lines, `#` comments):

    expr -> expr "+" term | term
    term -> "x"
          | "(" expr ")"      [cost=0.5]
    opt  -> "a" opt | ε       # ε is the empty production

- A quoted string (double or single quotes, Python escapes) is one token; a bare identifier
  (letters, digits, `_`, inner `-`) is a reference to the rule of that name. A rule name that is not
  an identifier (`Simple Statement`, from a fuzzingbook file) is written between backquotes, as a
  rule head or a reference: `` `Simple Statement` -> "pass" ``; inside, a backslash escapes a
  backquote or a backslash.
- `ε` alone is the empty production; a production with nothing in it is an error.
- `[cost=…, label=…]` closes a production and sets its attributes; a label in quotes may hold any character.
- The start is `start=` if given, else the rule a line `%start name` names, else the first rule. A rule is
  defined once.

Fuzzingbook JSON: `{"<expr>": [["<expr>", "+", "<term>"], ["<term>"]], ...}`. A production is a
list of symbols, a fuzzingbook expansion string (`"<term> + <expr>"`), or a pair
`[production, {"cost": c, "label": l}]`. A symbol `"<X>"` is a reference exactly when `X` — any
characters, spaces and punctuation included — is a defined rule (a key `"<X>"` or `"<<X>>"`). A
brace-wrapped `"<{...}>"` names no rule and is a token (the attribute-action tokens some generator
files carry), as is `"< X >"` with spaces inside its brackets. Any other `"<X>"` that names no rule
is an error, unless `undefined="token"` asks to read it as a token. In an expansion string (`"<Simple Statement> = <Bool>"`) the `<X>` that name a
rule are references and the rest is token text. Two keys naming one rule (`"<a>"` and `"<<a>>"`) are
an error. The start is `start=` if given, else the key spelled `"<<Name>>"` (rule `Name`, the older
files' explicit mark), else `"<start>"` if defined, else the first key.

## Implements
I.D1 (rules, productions, tokens, references) as file formats, with production costs.

## Scope
Syntax only: every grammar read is built by `Grammar`, which runs the gate. A file that cannot be read is a
`GrammarError` naming the line or the key. The writers refuse a grammar they cannot write faithfully (a token
spelled like a reference, `<x>`, or a rule whose name has angle brackets around it, in JSON) rather than write
something that reads back differently. A rule name with a newline cannot be written in the text form.
"""

from __future__ import annotations

import ast
import json
import re
from collections.abc import Mapping
from typing import Any

from .errors import GrammarError, InvalidArgument
from .grammar import Grammar, Production, Ref

EMPTY = "ε"
NAME = r"[A-Za-z_][A-Za-z0-9_]*(?:-[A-Za-z0-9_]+)*"

_STRING = r"""(?:"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')"""
_LEXEME = re.compile(
    rf"""\s*(?:
      (?P<string>{_STRING})
    | (?P<arrow>->)
    | (?P<bar>\|)
    | (?P<attrs>\[(?:=\s*{_STRING}|[^\]=]|=(?!\s*{_STRING}))*\])  # a quoted value may hold `]`
    | (?P<start>%start\b)
    | (?P<empty>{EMPTY})
    | (?P<comment>\#.*)
    | (?P<name>{NAME})
    | (?P<quoted>`(?:[^`\\]|\\.)*`)
    )""",
    re.VERBOSE,
)
_ATTRIBUTE = re.compile(rf"\s*(?:(?P<key>[^=,]*?)\s*=\s*(?P<value>{_STRING}|[^,]*?)\s*)?(?:,|$)")


# -- text form ------------------------------------------------------------------------------------


def read_text(text: str, start: str | None = None) -> Grammar:
    """Read the text form into a `Grammar` (see the module docstring for the syntax)."""
    rules: dict[str, list[Any]] = {}
    current: str | None = None
    named: str | None = None
    # a line ends at a newline alone: `str.splitlines` would also cut a token at U+2028 or U+0085
    for number, line in enumerate(re.split(r"\r\n|\n|\r", text), start=1):
        lexemes = _lex(line, number)
        if not lexemes:
            continue
        if lexemes[0][0] == "start":
            if [kind for kind, _ in lexemes] != ["start", "name"] or named is not None:
                raise GrammarError(f"line {number}: the start is named once, by a line '%start name'")
            named = lexemes[1][1]
            continue
        if len(lexemes) >= 2 and lexemes[0][0] == "name" and lexemes[1][0] == "arrow":
            current = lexemes[0][1]
            if current in rules:
                raise GrammarError(f"line {number}: rule {current!r} is defined twice")
            rules[current] = []
            body = lexemes[2:]
        elif lexemes[0][0] == "bar" and current is not None:
            body = lexemes[1:]
        else:
            raise GrammarError(f"line {number}: expected 'name -> ...' or a '|' continuation")
        rules[current].extend(_alternatives(body, number))
    if not rules:
        raise GrammarError("the text defines no rule")
    return Grammar(rules, start=named if start is None else start)


def _lex(line: str, number: int) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    pos = 0
    while pos < len(line):
        if not line[pos:].strip():
            break
        match = _LEXEME.match(line, pos)
        if match is None or match.end() == pos:
            raise GrammarError(f"line {number}: cannot read {line[pos:].strip()!r}")
        kind = match.lastgroup
        if kind == "comment":
            break
        value = match.group(kind)
        if kind == "quoted":  # a rule name between backquotes: `\`` and `\\` are its escapes
            kind, value = "name", re.sub(r"\\(.)", r"\1", value[1:-1])
            if not value:
                raise GrammarError(f"line {number}: an empty rule name ``")
        out.append((kind, value))
        pos = match.end()
    return out


def _alternatives(lexemes: list[tuple[str, str]], number: int) -> list[Any]:
    """Split a rule's right side at `|` into productions `(symbols, attributes)`."""
    groups: list[list[tuple[str, str]]] = [[]]
    for kind, value in lexemes:
        if kind == "bar":
            groups.append([])
        else:
            groups[-1].append((kind, value))
    return [_alternative(group, number) for group in groups]


def _alternative(lexemes: list[tuple[str, str]], number: int) -> Any:
    attrs: dict[str, Any] = {}
    if lexemes and lexemes[-1][0] == "attrs":
        attrs = _attributes(lexemes.pop()[1], number)
    kinds = [kind for kind, _ in lexemes]
    if {"attrs", "arrow", "start"} & set(kinds):
        raise GrammarError(f"line {number}: misplaced '[...]', '->' or '%start'")
    if not lexemes:
        raise GrammarError(f"line {number}: empty production; write {EMPTY} for the empty body")
    if kinds == ["empty"]:
        return ((), attrs)
    if "empty" in kinds:
        raise GrammarError(f"line {number}: {EMPTY} must stand alone in its production")
    symbols = [
        _string(value, number) if kind == "string" else Ref(value) for kind, value in lexemes
    ]
    return (symbols, attrs)


def _string(literal: str, number: int) -> str:
    """The string a quoted literal spells, with Python's escapes."""
    try:
        return ast.literal_eval(literal)
    except (SyntaxError, ValueError):
        raise GrammarError(f"line {number}: cannot read the string {literal}") from None


def _attributes(text: str, number: int) -> dict[str, Any]:
    attrs: dict[str, Any] = {}
    inner, pos = text[1:-1], 0
    while pos < len(inner):
        match = _ATTRIBUTE.match(inner, pos)
        if match is None or match["key"] not in ("cost", "label", None):
            raise GrammarError(f"line {number}: attribute {inner[pos:].strip()!r}; expected cost=… or label=…")
        key, value, pos = match["key"], match["value"], match.end()
        if key in attrs:
            raise GrammarError(f"line {number}: the attribute {key} is given twice")
        if key == "cost":
            try:
                attrs["cost"] = float(value)
            except ValueError:
                raise GrammarError(f"line {number}: the cost {value!r} is not a number") from None
        elif key == "label":
            attrs["label"] = _string(value, number) if value.startswith(("'", '"')) else value
    return attrs


def write_text(grammar: Grammar) -> str:
    """The text form of `grammar`; reading it back gives an equal grammar."""
    lines = [] if grammar.start == grammar.rules[0] else [f"%start {rule_text(grammar.start)}"]
    for name in grammar.rules:
        alts = [production_text(p) for p in grammar.rule(name)]
        head = f"{rule_text(name)} -> "
        one_line = head + " | ".join(alts)
        if len(one_line) <= 100:
            lines.append(one_line)
        else:
            pad = " " * (len(head) - 2)
            lines.append(head + alts[0])
            lines.extend(f"{pad}| {alt}" for alt in alts[1:])
    return "\n".join(lines) + "\n"


def rule_text(name: str) -> str:
    """A rule name as the text form writes it: bare when an identifier, else between backquotes."""
    if re.fullmatch(NAME, name):
        return name
    if not name or "\n" in name or "\r" in name:
        raise GrammarError(f"rule name {name!r} cannot be written in the text form")
    return "`" + name.replace("\\", "\\\\").replace("`", "\\`") + "`"


def production_text(p: Production) -> str:
    """One production in the text format, with its attributes."""
    words = [
        rule_text(s.name) if isinstance(s, Ref) else _quoted(s) for s in p.body
    ] or [EMPTY]
    attrs = []
    if p.cost:
        attrs.append(f"cost={float(p.cost)!r}")
    if p.label is not None:
        if not isinstance(p.label, str):
            raise GrammarError(f"the label {p.label!r} of {p.key} is no string and cannot be written in the text form")
        attrs.append(f"label={_quoted(p.label)}")
    if attrs:
        words.append("[" + ", ".join(attrs) + "]")
    return " ".join(words)


def _quoted(value: Any) -> str:
    """`value` as JSON writes it, every character as it is but a lone surrogate, which no file can hold: escaped."""
    return re.sub("[\ud800-\udfff]", lambda m: f"\\u{ord(m[0]):04x}", json.dumps(value, ensure_ascii=False))


# -- fuzzingbook JSON -----------------------------------------------------------------------------

_ANGLED = re.compile(r"<([^<>]+)>")  # any `<X>`: a reference when `X` is a defined rule
_KEY = re.compile(r"<<(.+)>>|<(.+)>", re.DOTALL)  # a rule's key, the start's mark first


def _is_action(inner: str) -> bool:
    """`{...}`: an attribute-action token, never a rule name."""
    return inner.startswith("{") and inner.endswith("}")


def _looks_like_reference(s: str) -> bool:
    """`<X>` spelled as a rule name would be (no outer spaces, not an action `<{...}>`): an error when
    no rule `X` is defined, unless `undefined="token"`."""
    match = _ANGLED.fullmatch(s)
    return bool(match) and match.group(1) == match.group(1).strip() and not _is_action(match.group(1))


def read_json(
    data: str | Mapping[str, Any], start: str | None = None, undefined: str = "error"
) -> Grammar:
    """Read a fuzzingbook-style grammar from a JSON string or its decoded dict (see the docstring)."""
    if undefined not in ("error", "token"):
        raise InvalidArgument(f"undefined must be 'error' or 'token', got {undefined!r}")
    if isinstance(data, str):
        try:
            data = json.loads(data, object_pairs_hook=_object)
        except json.JSONDecodeError as err:
            raise GrammarError(f"line {err.lineno}: not JSON: {err.msg} (column {err.colno})") from None
    if not isinstance(data, Mapping):
        raise GrammarError(f"a JSON grammar is an object {{\"<rule>\": [productions]}}, not {type(data).__name__}")
    names, marked = _json_names(data)
    defined = set(names.values())

    def symbol(s: Any) -> str | Ref:
        if not isinstance(s, str):
            raise GrammarError(f"JSON symbol {s!r} is not a string")
        if len(s) >= 3 and s[0] == "<" and s[-1] == ">" and s[1:-1] in defined:
            return Ref(s[1:-1])
        if not _looks_like_reference(s):
            return s
        if undefined == "error":
            raise GrammarError(
                f"{s} looks like a reference but no rule {s[1:-1]!r} is defined "
                f"(pass undefined='token' to read it as a token)"
            )
        return s

    def alternative(alt: Any) -> Any:
        attrs: Mapping[str, Any] = {}
        if isinstance(alt, (list, tuple)) and len(alt) == 2 and isinstance(alt[1], Mapping):
            alt, attrs = alt
        if not isinstance(alt, (str, list, tuple)):
            raise GrammarError(f"JSON production {alt!r} is neither a list of symbols nor an expansion string")
        pieces = _expansion(alt, defined) if isinstance(alt, str) else alt
        return ([symbol(s) for s in pieces], dict(attrs, **_cost(attrs)))

    for key, alts in data.items():
        if not isinstance(alts, (list, tuple)):
            raise GrammarError(f"JSON key {key!r}: its value is the list of its productions, not {alts!r}")
    rules = {names[key]: [alternative(a) for a in alts] for key, alts in data.items()}
    if start is not None:
        start = start[1:-1] if start[1:-1] in defined and _ANGLED.fullmatch(start) else start
    elif marked is not None:
        start = marked
    elif "start" in defined:
        start = "start"
    return Grammar(rules, start=start)


def _object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    """A JSON object, refused when a key is written twice (one value would silently replace the other)."""
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise GrammarError(f"JSON key {key!r} is written twice")
        out[key] = value
    return out


def _cost(attrs: Mapping[str, Any]) -> dict[str, float]:
    if attrs.get("cost") is None:
        return {}
    try:
        return {"cost": float(attrs["cost"])}
    except (TypeError, ValueError):
        raise GrammarError(f"JSON cost {attrs['cost']!r} is not a number") from None


def _expansion(text: str, defined: set[str]) -> list[str]:
    """An expansion string cut into pieces: each `<X>` naming a rule, or of the reference spelling,
    is a piece of its own; the text between is one token per stretch."""
    pieces: list[str] = []
    last = 0
    for match in _ANGLED.finditer(text):
        whole = match.group(0)
        if match.group(1) in defined or _looks_like_reference(whole):
            pieces += [text[last:match.start()], whole]
            last = match.end()
    pieces.append(text[last:])
    return [p for p in pieces if p]


def _json_names(data: Mapping[str, Any]) -> tuple[dict[str, str], str | None]:
    """Each JSON key's rule name, and the rule marked as start by `"<<Name>>"` (else None).

    Two keys naming the same rule are an error: one would silently overwrite the other.
    """
    names: dict[str, str] = {}
    marked = None
    for key in data:
        match = _KEY.fullmatch(key) if isinstance(key, str) else None
        if match is None:
            raise GrammarError(f"JSON key {key!r} is not of the form '<name>'")
        name = match.group(1) or match.group(2)
        clash = [k for k, n in names.items() if n == name]
        if clash:
            raise GrammarError(f"JSON keys {clash[0]!r} and {key!r} both define rule {name!r}")
        names[key] = name
        if match.group(1):
            marked = name
    return names, marked


def write_json(grammar: Grammar) -> str:
    """Fuzzingbook JSON of `grammar`, its rules in order; reading it back gives an equal grammar.

    Where the reader would take another rule for the start (one named `start`, or the first when the start is
    not), the start key is written `"<<Name>>"`, the mark the reader honours first. A rule name whose key would
    read back as another name is refused.
    """
    defined = set(grammar.rules)
    default = "start" if "start" in defined else grammar.rules[0]
    marked = None if grammar.start == default else grammar.start
    entries = []
    for name in grammar.rules:
        key = f"<<{name}>>" if name == marked else f"<{name}>"
        match = _KEY.fullmatch(key)
        if match is None or match.groups() != ((name, None) if name == marked else (None, name)):
            raise GrammarError(f"rule name {name!r} would not read back from the JSON key {key!r}; write the text form "
                               "instead")
        alts = [_quoted(_json_alternative(p, defined)) for p in grammar.rule(name)]
        entries.append(f"  {json.dumps(key)}: [\n    " + ",\n    ".join(alts) + "\n  ]")
    return "{\n" + ",\n".join(entries) + "\n}\n"


def _json_alternative(p: Production, grammar_rules: set[str]) -> Any:
    symbols = []
    for s in p.body:
        if isinstance(s, Ref):
            symbols.append(f"<{s.name}>")
        elif _looks_like_reference(s) or (len(s) >= 3 and s[0] == "<" and s[-1] == ">" and s[1:-1] in grammar_rules):
            raise GrammarError(
                f"token {s!r} in {p.key} is spelled like a reference and would not read back "
                f"as a token; write the text form instead"
            )
        else:
            symbols.append(s)
    if not (p.label is None or isinstance(p.label, (str, int, float))):
        raise GrammarError(f"the label {p.label!r} of {p.key} cannot be written in JSON")
    attrs = {"cost": float(p.cost)} if p.cost else {}
    if p.label is not None:
        attrs["label"] = p.label
    return [symbols, attrs] if attrs else symbols


# -- files ----------------------------------------------------------------------------------------


def load(path: str, start: str | None = None, undefined: str = "error") -> Grammar:
    """Read a file: `.json` as fuzzingbook JSON, anything else as the text form.

    A missing file raises Python's `FileNotFoundError`.
    """
    with open(path, encoding="utf-8") as f:
        text = f.read()
    if str(path).endswith(".json"):
        return read_json(text, start, undefined=undefined)
    return read_text(text, start)


def save(grammar: Grammar, path: str) -> None:
    """Write a file: `.json` as fuzzingbook JSON, anything else as the text form."""
    text = write_json(grammar) if str(path).endswith(".json") else write_text(grammar)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
