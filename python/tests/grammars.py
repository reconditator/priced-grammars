"""The battery: one grammar per shape that matters.

Each function builds one grammar; its docstring names the shape. `BATTERY` lists them all, so a test
can run over every shape with `@pytest.mark.parametrize("make", BATTERY)`.
"""

from __future__ import annotations

from scfg import Grammar


def acyclic() -> Grammar:
    """Acyclic: no rule on a cycle; finitely many derivations (7)."""
    return Grammar.from_text('''
        S -> A B | "c"
        A -> "a1" | "a2"
        B -> "b1" | "b2" | "b3"
    ''')


def right_linear() -> Grammar:
    """Linear right recursion: S → a S | b."""
    return Grammar.from_text('S -> "a" S | "b"')


def left_linear() -> Grammar:
    """Linear left recursion: S → S a | b."""
    return Grammar.from_text('S -> S "a" | "b"')


def middle_linear() -> Grammar:
    """Linear middle recursion: S → ( S ) | x."""
    return Grammar.from_text('S -> "(" S ")" | "x"')


def branching() -> Grammar:
    """Binary branching: S → S S | a."""
    return Grammar.from_text('S -> S S | "a"')


def ternary() -> Grammar:
    """Ternary branching with two exits: S → S S S | a | b."""
    return Grammar.from_text('S -> S S S | "a" | "b"')


def mutual() -> Grammar:
    """Mutual recursion across two rules, branching: A → a B | x, B → b A | A A | y."""
    return Grammar.from_text('''
        A -> "a" B | "x"
        B -> "b" A | A A | "y"
    ''')


def mutual_linear() -> Grammar:
    """Mutual linear recursion across two rules: A → a B | x, B → b A | y."""
    return Grammar.from_text('''
        A -> "a" B | "x"
        B -> "b" A | "y"
    ''')


def chain() -> Grammar:
    """Multi-component chain: a linear cycle over a branching cycle over an acyclic rule."""
    return Grammar.from_text('''
        S -> "s" S | T
        T -> T T | "(" T ")" | D
        D -> "0" | "1"
    ''')


def costs() -> Grammar:
    """Step charge with costs on several productions (expression grammar with a priced variable)."""
    return Grammar.from_text('''
        E -> E "+" T [cost=0.5] | T
        T -> T "*" F [cost=2] | F
        F -> "(" E ")" [cost=1.25] | "x" | "y" [cost=3]
    ''')


def expression() -> Grammar:
    """The expression grammar: one branching component (Exp, Term) over an acyclic rule (Var)."""
    return Grammar.from_text('''
        Exp  -> Exp "+" Term | Exp "-" Term | Exp "*" Term | Exp "/" Term | Term
        Term -> "(" Exp ")" | Var | "-" Var
        Var  -> "x" | "y" | "z"
    ''')


def unit_chain() -> Grammar:
    """The start is re-entered only through a unit chain: L → U | E7 | E1, U → a b L."""
    return Grammar.from_text('''
        L  -> U | E7 | E1
        U  -> "a" "b" L
        E7 -> "t1" | "t2" | "t3" | "t4" | "t5" | "t6" | "t7"
        E1 -> "t"
    ''')


def wide() -> Grammar:
    """Large reference multiplicity: a seven-fold branching production over an acyclic leaf rule."""
    return Grammar.from_text('''
        Enter -> Enter Enter Enter Enter Enter Enter Enter | Leave
        Leave -> "a" | "b" | "c"
    ''')


def epsilon() -> Grammar:
    """An empty production as the only exit of a branching rule: S → S S | ε."""
    return Grammar.from_text("S -> S S | ε")


def parallel() -> Grammar:
    """Parallel identical productions kept apart (the harmonic paper's worked example)."""
    return Grammar.from_text('''
        R1 -> R1 R2 | R1 R2 | R1 R2 | R1 R2 | R2
        R2 -> R1 | R3 | R3
        R3 -> "a" | "b" | "c"
    ''')


def tangled() -> Grammar:
    """A three-rule branching component with nested multi-branching and shared exits."""
    return Grammar.from_text('''
        C -> A B B | A D | B D D
        A -> B D
        B -> ε | B B B
        D -> A | A C D | ε
    ''')


BATTERY = [
    acyclic,
    right_linear,
    left_linear,
    middle_linear,
    branching,
    ternary,
    mutual,
    mutual_linear,
    chain,
    costs,
    expression,
    unit_chain,
    wide,
    epsilon,
    parallel,
    tangled,
]
