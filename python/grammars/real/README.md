# Real-world grammars

`c.json`, `java.json`, `plsql.json`, `python.json`: the PARSER rules of four public ANTLR4 grammars (originals and licences in
`antlr/`, see `antlr/SOURCES.md`), converted to context-free grammars in the fuzzingbook JSON form read by
`scfg.Grammar.load`.

| file | source | start |
|---|---|---|
| `c.json` | `antlr/CParser.g4`, `CLexer.g4` (C11) | `compilationUnit` |
| `java.json` | `antlr/JavaParser.g4`, `JavaLexer.g4` (Java 17) | `compilationunit` (the grammar's spelling) |
| `plsql.json` | `antlr/PlSqlParser.g4`, `PlSqlLexer.g4` (Oracle PL/SQL) | `sql_script` |
| `python.json` | `antlr/Python314Parser.g4`, `Python314Lexer.g4` (Python 3.14, from the PEG grammar) | `file_input` |

Conversion (`tools/antlr2cfg.py`, documented in its docstring): rule references stay references; a string literal becomes
the terminal token with its text, and so does a token name whose rule in the lexer grammar is one literal (`SEMI` is `;`,
`IMPORT` is `import`); every other token name stays a name (`IDENTIFIER`, `STRING_LITERAL`, `EOF`), which stands for the
words its lexer rule reads. `~set` becomes one terminal, and the wildcard `.` the terminal `any token`; actions, predicates, labels, alternative labels, rule arguments and
`options`/`returns`/`@init` blocks are dropped; EBNF `?`, `*`, `+` (also non-greedy) and groups are expanded with
fresh rules (`x_opt`, `x_star`, `x_plus`, `<rule>_group_<k>`). Rules unreachable from the start are left in the JSON
and pruned (and listed in `Grammar.pruned`) by `Grammar.load`.

Regenerate, from the package's folder (the one that holds `pyproject.toml` and `tools/`): `python tools/antlr2cfg.py --regenerate`, or for one file
`python tools/antlr2cfg.py grammars/real/antlr/CParser.g4 --lexer grammars/real/antlr/CLexer.g4 --start compilationUnit -o grammars/real/c.json`.

Tests: `tests/test_real_grammars.py` (converter snippets; the four grammars load, price and sample).
Sweep these grammars from the unit base, the default of `Sweep`: it reaches 200,000 draws on all four in about 2–7 minutes (400–1,700 draws/s, one thread). The flat base is refused on C and Java, where the doubles cannot reach it, and on Python its sweep drifts into very long derivations. The times of every base are in `docs/SCALE.md`.

Python: INDENT, DEDENT and NEWLINE are lexer tokens (the lexer tracks indentation), so they are plain terminals here, and a
block is `: NEWLINE INDENT … DEDENT`; the parser grammar has no target-specific actions, only one comment-mentioned predicate and the `options` block.
