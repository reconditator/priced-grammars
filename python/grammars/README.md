# Example grammars

Each file is read by `scfg.Grammar.load`: `.json` is the fuzzingbook JSON form, `.cfg` the text form
([Load a grammar](../docs/GUIDE.md#load-a-grammar) describes both).

| file | what it is |
|---|---|
| `expr.json` | sums and products over the digits, with parentheses: 4 rules, unambiguous |
| `sexpr.cfg` | S-expressions, in the text form, one production with a cost of its own |
| `json_value.json` | valid JSON over the letters `a`, `b`, `c` and the digits `0` to `3` |
| `equi-probable-basic.json` | one rule that calls itself seven times or stops: the shape that explodes under equal probabilities, and does not under equal shares |
| `python_smallfunc.json` | the shape of a small Python function: assignments, tests, loops and the functions of `math` |
| `c_smallfunc.json` | the same for C |
| `real/` | C, Java, PL/SQL and Python 3.14, converted from their public ANTLR grammars; see `real/README.md` |

In the two small-function grammars every Boolean variable is written `b`, every float `x` and every integer `n`: a
context-free grammar does not know which names have been declared, so a draw has the form of a function and need not run.
The C file has plain line breaks. Python's line structure is written with the tokens `NEWLINE`, `INDENT` and `DEDENT`: in
`python_smallfunc.json` `INDENT` stands right behind the colon, before the `NEWLINE` that opens the block's first line, and
the other tokens carry their own spaces, so a draw is laid out by

```python
def layout(tokens):
    text, depth = "", 0
    for t in tokens:
        depth += (t == "INDENT") - (t == "DEDENT")
        if t not in ("INDENT", "DEDENT"):
            text += "\n" + "    " * depth if t == "NEWLINE" else t
    return text
```

In `real/python.json`, as in Python's own grammar, the `NEWLINE` comes first and `INDENT` after it, and the words are to be
separated by spaces.
