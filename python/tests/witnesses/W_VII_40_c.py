"""VII.40(c)'s witness (PricedGrammars.Book.ChapterVII.witness_stayGrammar_stayChain_noCeiling): an unbounded budget keeps no ceiling.

On `s → ⟨s⟩ | e`, lifting the chain blocks of orders `2, …, L` adds `L − 1` stays at `s` (VII.7(c)), and
`ρ_sel(G[ℬ_L]) = κ(G[ℬ_L]) = L/(L + 1)` at equal shares: it tends to one as `L` grows. The chain block of order
`k` is `k` nodes of `s → ⟨s⟩`, its frontier the last node's reference.
"""

import scfg
from scfg.structure import Block


def grammar() -> scfg.Grammar:
    return scfg.Grammar.from_text('s -> s | "e"')


def priced():
    return grammar().price()


def chain_block(k: int) -> Block:
    """`k ≥ 2` nodes of `s → ⟨s⟩`, the frontier the last node's reference."""
    block = Block(("s", 0))
    for _ in range(k - 1):
        block = Block(("s", 0), {0: block})
    return block


def blocks(L: int) -> list[Block]:
    """`ℬ_L`: the chain blocks of orders `2, …, L` (empty at `L = 1`)."""
    return [chain_block(k) for k in range(2, L + 1)]


def selection_bound(L: int) -> float:
    """`ρ_sel(G[ℬ_L]) = L/(L + 1)` at equal shares."""
    return L / (L + 1)
