"""The front of ESTIMATE: a closed share vector installed on its support, and `estimate(...)`.

A closed share vector with zeros is priced by its MASK (I.D13, I.23, I.24): restrict to the
productions with positive share, precondition (a rule the start no longer reaches is an orphan,
pruned and reported), re-run the productivity gate, and read the shares as a share vector on the
restricted skeleton, rows summing to `k_R` (the survivors' count): the closed row on the survivors,
scaled by `k_R/n_R`. The restriction is IMPORT's (`Grammar.restricted`), taken through `Mask`.

`estimate(grammar, corpus, estimator, charge)` is the one-call front: price the grammar at `charge`
(equal shares), fit the corpus by the estimator, install the result. It returns an `Estimate`.

## Implements
I.24 (a closed share vector is the pricing of its mask, gated); G38 (VI.2: the count test), G86(a) (the mask of an EM
round).

At a cut pricing (a component-supplied charge, the cut arm, IV.20(d)) a closed share vector with zeros
is a closed face of the share simplex, not a change of skeleton: its re-priced grammar keeps the
frozen charge on the support (IV.20(d); no new base is solved), and its law is the cut law of the
restriction of the cut to the support (`cut.price_face`). `Estimate.change` is then the mask read as a restriction,
`Restrict(masked, keep_charge=True)` (VII.9(e)), and its `undo()` stands at the frozen charge, held as a fixed one.

## Scope
The mask is the structure change `Mask` at the GIVEN policy (the closed row on the survivors,
rescaled): the result is a pricing on a new, smaller grammar whose productions are renumbered within
each rule; `Estimate.masked` lists the productions of the original skeleton that were removed and
`Estimate.change` holds the mask with its record and `undo()`. Because of the renumbering, a derivation of the
original skeleton (one of the corpus fitted) is read on the fit through `fit.change.forward(derivation)`, a corpus
through `structure.carry_corpus(fit.change, corpus)`; both work whatever was masked, nothing included. A closed share
vector whose support fails the productivity gate (I.23) is refused on both arms (`Refused`, with the gate's reason).

**A face that passes the gate with an orphan that is not productive.** The gate reads the preconditioned
support, so a face can pass it while the mask cuts a rule off from the start and leaves it not
productive; that rule is pruned and listed in `Estimate.pruned` (as is an orphan that is still productive:
`pruned` does not separate the two). The installed pricing is right by the gate, but it is the limit of
nearby interior pricings only when the support is productive on the WHOLE skeleton (I.24(c), the
hypothesis of I.24(b)'s continuity, `PricedGrammars.Book.ChapterI.tendsto_chargedLfp_and_chart_of_productive_maskSub`). Otherwise the face is a
wall (VI.36(a), (b), `PricedGrammars.Book.ChapterVI.tendsto_iSup_chargedLfp_cutIf_of_not_productive_maskSub`, `PricedGrammars.Book.ChapterVI.realRadius_meanMatrix_eq_one_of_mapClusterPt_drawnChart`,
`PricedGrammars.Book.ChapterVI.pricingOutput_ne_of_mapClusterPt_drawnChart`):
along share vectors converging to it the largest solved charge diverges, and every limit point of the
tables is a proper table of spectral radius one, the pricing output of no share vector. Example:
`S → A | b`, `A → A c | d` at `(0, 2; 2, 0)` installs with `A` pruned, while the interior pricings near it
have `Γ̄(A) → ∞`.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

import numpy as np

from ..cut import price_face
from ..errors import InvalidArgument, NotProductive, Refused, WrongType
from ..grammar import Grammar, ProductionKey, ProductionMap
from ..moves.frame import read_pricing
from ..moves.inputs import kind_of, number_array, read_grammar
from ..priced import PricedGrammar, priced_of
from ..structure.change import Chain, Change, Steps
from ..structure.mask import Mask, Restrict
from ..structure.policy import Given, rescaled_rows
from .corpus import Corpus
from .estimators import PlugIn, ShareEstimator


@dataclass(frozen=True, eq=False)
class Estimate:
    """An estimated pricing and what the estimate did to the skeleton.

    - `priced`: the pricing on the support (the original skeleton when nothing was masked);
    - `shares`: the closed share vector on the ORIGINAL skeleton (zeros at masked productions);
    - `masked`: the productions `(rule, i)` of the original skeleton with share zero;
    - `pruned`: the rules the mask orphaned (including every rule the data never reached), whether or not
      they are still productive on the support (one that is not makes the face a VI.36 wall: see Scope);
    - `kept`: for each production of `priced.grammar`, its position in the original skeleton;
    - `change`: the `Change` from `base` to `priced`, the mask of the support (`Mask`; `Restrict` with the charge kept
      at a cut pricing; no step when nothing was masked). `change.forward(derivation)` carries a derivation of the
      original skeleton, a tree of the corpus say, to one of `priced.grammar`, and `change.undo()` puts the masked
      productions back;
    - `base`: the pricing on the original skeleton the estimate was read against (its skeleton, charge
      and fallback shares `m⁰`). With `shares` it is what `scfg.mix`, `shrink` and `assemble` take,
      and what a later EM round falls back on.
    """

    priced: PricedGrammar
    shares: ProductionMap
    masked: tuple[tuple[str, int], ...]
    pruned: tuple[str, ...]
    kept: np.ndarray
    change: Change
    base: PricedGrammar

    @property
    def grammar(self) -> Grammar:
        """The skeleton the estimate is priced on, `priced.grammar` (the support)."""
        return self.priced.grammar

    def __repr__(self) -> str:
        masked = f", {len(self.masked)} masked" if self.masked else ""
        return f"<Estimate{masked}: {self.priced!r}>"


def install(base: PricedGrammar, shares: np.ndarray) -> Estimate:
    """Price the closed share vector `shares` on `base`'s skeleton and charge, by its support mask."""
    base = read_pricing(base)
    g = base.grammar
    closed = number_array(getattr(shares, "array", shares), "a closed share vector")
    if closed.shape != (len(g.productions),) or not np.all(np.isfinite(closed)) or np.any(closed < 0):
        raise InvalidArgument("a closed share vector is nonnegative, one value per production")
    rows = np.bincount(g.prod_rule, closed, minlength=len(g.rules))
    if not np.allclose(rows, g.n, rtol=1e-9):
        raise InvalidArgument(f"the rows of a closed share vector sum to n_R; got {rows} for n = {g.n}")
    keep = closed > 0
    masked = tuple(p.key for p, k in zip(g.productions, keep) if not k)
    if keep.all():
        fitted, kept = base.with_shares(closed), np.arange(len(keep))
        unmasked = Chain(Steps(()), fitted, (), _origins(g, g, kept), Given(closed), _charging(base), source=base)
        return Estimate(fitted, g.production_map(closed), (), (), kept, unmasked, base)
    if base.cut:  # a closed face at a cut pricing: the frozen charge kept on the support (IV.20(d))
        try:
            face, G_A, kept = price_face(base, closed)
        except NotProductive as err:
            raise Refused(f"the closed share vector's support fails the gate: {err}") from err
        mask = Restrict(masked, keep_charge=True)
        record = mask.priced_record(mask.skeleton(g).record, base)
        change = Change(mask, face, record, _origins(g, G_A, kept), Given(face.shares), "fixed", source=base)
        return Estimate(face, g.production_map(closed), masked, G_A.pruned, kept, change, base)
    mask = Mask(masked)
    try:
        support = mask.skeleton(g)
    except NotProductive as err:
        raise Refused(f"the closed share vector's support fails the gate: {err}") from err
    kept = np.array([origin for (origin,) in support.correspondence], dtype=int)
    change = mask.apply(base, Given(rescaled_rows(support.grammar, closed[kept])))
    return Estimate(change.priced, g.production_map(closed), masked, change.pruned, kept, change, base)


def _origins(old: Grammar, new: Grammar, kept: np.ndarray) -> dict[ProductionKey, tuple[ProductionKey, ...]]:
    """Each production of `new` to the one of `old` it is, at the positions `kept`."""
    return {p.key: (old.productions[k].key,) for p, k in zip(new.productions, kept)}


def _charging(base: PricedGrammar) -> str:
    """How a change that keeps the charge of `base` charges its result (`Change.charging`)."""
    return "fixed" if base.family is None else base.family.law_at_change


def estimate(
    grammar: Grammar | PricedGrammar,
    corpus: Corpus | Any,
    estimator: ShareEstimator | None = None,
    charge: Any = None,
) -> Estimate:
    """Fit shares to a corpus of complete derivations and price the result.

    `grammar` is a `Grammar` (priced at `charge`, equal shares, as the base the estimator falls back on)
    or a `PricedGrammar` (the base itself; `charge` must then be None). `corpus` is a `Corpus` or an
    iterable of derivations. The default estimator is `PlugIn()`. An empty corpus gives the base back (equal shares
    for a `Grammar`), nothing masked.

    A fit that masks is priced on a smaller grammar, whose rows are renumbered, so the trees of `corpus` are not
    derivations of it as they stand: `carry_corpus(fit.change, corpus)` (`scfg.structure`) carries them, whatever was
    masked, and the result is what the next reading, count function or `estimate` on `fit.priced` takes.
    """
    grammar = priced_of(grammar)
    if isinstance(grammar, PricedGrammar):
        if charge is not None:
            raise InvalidArgument("a priced grammar carries its charge; pass charge=None")
        base = grammar
    else:
        base = read_grammar(grammar).price(charge)
    estimator = PlugIn() if estimator is None else estimator
    if not isinstance(estimator, ShareEstimator):
        example = estimator.__name__ if isinstance(estimator, type) else "PlugIn"
        raise WrongType(f"estimator is a ShareEstimator, an instance such as {example}(...), got {kind_of(estimator)}")
    return install(base, estimator.shares(base, Corpus.of(corpus)))
