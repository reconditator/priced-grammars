"""VII.25(g)'s use and its boundary: productions forbidden at a reference (VII.D10; Lean
`PricedGrammars.Book.ChapterVII.forbidChild_isConstrainRefused_iff_admissible`).

- `precedence()`: `E → E + E | E * E | x` with `E + E` forbidden at either reference of `E * E` (`*` binds tighter)
  and at the right reference of `E + E` (`+` associates to the left), the use VII.D10 names (declared precedence and
  associativity). Some derivation avoids every forbidden pair (`x`), so CONSTRAIN is not refused.
- `refused()`: `S → A`, `A → a` with `A → a` forbidden at the one reference of `S → A`: no derivation from `S`
  avoids it, so CONSTRAIN is refused (VII.25(g), first clause).
- `refused_deep()`: `S → A`, `A → B`, `B → b` with `B → b` forbidden at the reference of `A → B`: every production
  of `S` has an allowed child one level down, yet no derivation avoids the pair (refused: the fixed point, not one
  level, decides).
- `nothing_forbidden()`: `E → E + E | x` with no pair forbidden: the constrained grammar is the grammar's copy and
  as ambiguous as it (`x + x + x` has two parses), so `G_𝒜` can be ambiguous.

The pairs are `(parent production key, reference position in the body, child production key)`.
"""

import scfg


def precedence() -> tuple[scfg.Grammar, frozenset]:
    g = scfg.Grammar.from_text('E -> E "+" E | E "*" E | "x"')
    plus, times = ("E", 0), ("E", 1)
    return g, frozenset({(times, 0, plus), (times, 1, plus), (plus, 1, plus)})


def refused() -> tuple[scfg.Grammar, frozenset]:
    g = scfg.Grammar.from_text('S -> A\nA -> "a"')
    return g, frozenset({(("S", 0), 0, ("A", 0))})


def refused_deep() -> tuple[scfg.Grammar, frozenset]:
    g = scfg.Grammar.from_text('S -> A\nA -> B\nB -> "b"')
    return g, frozenset({(("A", 0), 0, ("B", 0))})


def nothing_forbidden() -> tuple[scfg.Grammar, frozenset]:
    return scfg.Grammar.from_text('E -> E "+" E | "x"'), frozenset()
