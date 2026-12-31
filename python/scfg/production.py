"""Ref, ProductionContent, Production: the parts a grammar's productions are made of.

A production's body is a sequence of tokens (`str`) and references (`Ref`); its *content*
(`ProductionContent`: tokens, cost, label, number of references) is what a data charge reads, and
carries no rule name (I.D4). `grammar` re-exports these names.

## Scope
Values only; a `Grammar` checks and indexes them.
"""

from __future__ import annotations

from dataclasses import dataclass

ProductionKey = tuple[str, int]
Body = tuple["str | Ref", ...]


@dataclass(frozen=True)
class Ref:
    """A reference to the rule named `name` inside a production's body."""

    name: str

    def __repr__(self) -> str:
        return f"Ref({self.name!r})"


@dataclass(frozen=True)
class ProductionContent:
    """What a production says about itself, without naming any rule (I.D4's production data).

    `tokens` are the body's tokens in order, `cost` and `label` its attributes, and `ref_count` its
    number of references. A data charge reads only this, so it cannot see a rule
    name, another rule, or which references hold the same rule.
    """

    tokens: tuple[str, ...]
    cost: float
    label: str | None
    ref_count: int


@dataclass(frozen=True)
class Production:
    """Production `index` of rule `rule`: its body (tokens and references), its cost and an optional label.

    `cost` (`≥ 0`) is production data read by the step charge `1 + cost` (I.D4).
    """

    rule: str
    index: int
    body: Body
    cost: float = 0.0
    label: str | None = None

    @property
    def key(self) -> ProductionKey:
        """`(rule, index)`: how callers address a production."""
        return (self.rule, self.index)

    @property
    def text(self) -> str:
        """The production as the text form writes it: `expr "+" term [cost=0.5]`."""
        from .parse import production_text  # lazy: parse sits above this module

        try:
            return production_text(self)
        except Exception:  # a rule name the text form cannot write (a newline in it)
            return " ".join(repr(s.name) if isinstance(s, Ref) else repr(s) for s in self.body)

    def __str__(self) -> str:
        return f"{self.key!r} {self.text}"

    def __repr__(self) -> str:
        """`Production(('expr', 0): expr "+" term)`: the key callers address it by, and its text."""
        return f"Production({self.key!r}: {self.text})"

    @property
    def refs(self) -> tuple[str, ...]:
        """The referenced rule names, in body order (the children of a node expanded by it)."""
        return tuple(s.name for s in self.body if isinstance(s, Ref))

    @property
    def content(self) -> ProductionContent:
        """The production's own content: tokens, cost, label, number of references."""
        tokens = tuple(s for s in self.body if isinstance(s, str))
        return ProductionContent(tokens, self.cost, self.label, len(self.body) - len(tokens))
