# Sources of the ANTLR originals

All files are unmodified copies from https://github.com/antlr/grammars-v4 (branch `master`), the parser grammars fetched 2026-10-05
from `https://raw.githubusercontent.com/antlr/grammars-v4/master/<path>`. Licence headers are kept in the files.

| file | path in the repository | last commit touching the path (sha, date) | licence |
|---|---|---|---|
| `CParser.g4` | `c/CParser.g4` | `8a7164e815db7976ffb5af63715726126ca26f7d`, 2026-08-08 | BSD 3-clause ("The BSD licence", Copyright (c) 2013 Sam Harwell) |
| `JavaParser.g4` | `java/java/JavaParser.g4` | `8c7680c4d28a2c84c8a1077a8b3dad4b37b300df`, 2026-09-20 | BSD 3-clause (Copyright (c) 2013 Terence Parr, Sam Harwell; 2017 Ivan Kochurkin; 2021, 2022 Michał Lorek) |
| `PlSqlParser.g4` | `sql/plsql/PlSqlParser.g4` | `a37c85ae49ca0bcbdb3b83eecb184ec2ff0833ee`, 2026-10-03 | Apache License 2.0 (Copyright (c) 2009-2011 Alexandre Porcelli; 2015-2019 Ivan Kochurkin; 2017-2018 Mark Adams) |
| `Python314Parser.g4` | `python/python3_14/PythonParser.g4` | `b8da12293f626bc561e5c05c4011f5b5b5e778a8`, 2026-08-04 | MIT (Copyright (c) 2021 Robert Einhorn) |

The lexer grammars stand beside them in the repository, and each is the file as it is at its parser's commit above, fetched
2026-12-31 from `https://raw.githubusercontent.com/antlr/grammars-v4/<sha>/<path>`; the licence is its parser's.

| file | path in the repository | copyright |
|---|---|---|
| `CLexer.g4` | `c/CLexer.g4` | (c) 2013 Sam Harwell |
| `JavaLexer.g4` | `java/java/JavaLexer.g4` | (c) 2013 Terence Parr, Sam Harwell; 2017 Ivan Kochurkin; 2021, 2022 Michał Lorek |
| `PlSqlLexer.g4` | `sql/plsql/PlSqlLexer.g4` | (c) 2009-2011 Alexandre Porcelli; 2015-2019 Ivan Kochurkin; 2017 Mark Adams |
| `Python314Lexer.g4` | `python/python3_14/PythonLexer.g4` | (c) 2021 Robert Einhorn |

Notes.

* `Python314Parser.g4` is the maintained Python 3.14.2 parser grammar (based on the official PEG grammar); saved, like its lexer, under a name that carries the version. It has no actions or predicates; INDENT/DEDENT/NEWLINE are lexer tokens and become terminals.

* The rules of the JSON files are the parser rules alone. Of a lexer grammar only the rules that are one literal are read:
  they say how a token is spelled.
* PL/SQL is Apache-2.0; its header is kept verbatim in the file.
