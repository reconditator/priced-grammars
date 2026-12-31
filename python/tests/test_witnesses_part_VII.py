"""Chapters 7 and 13: the witness grammars against the book's statements.

Each test builds a labelled witness from `tests/witnesses/` and reproduces the numbers its statement gives:
  * VII.54(f)′ (`PricedGrammars.Book.ChapterVII.witness_yieldGraph_letter_tempered`): on VII.25(e)'s grammar at the sentence `a`, the
    parse masses `1/2` and `1/4`, the powered mass `5/16` at `θ = 2`, the tempered law `(4/5, 1/5)` against the
    posterior `(2/3, 1/3)`, and the best parse the `1/2` one; read through `parse_by_theorem`'s tempered counts and
    fit and its best parses.
The other witnesses of Chapters 7, 8 and 13 are read where their operation is tested: VII.3(c) and VII.7(g) in
`test_structure_emphasis.py`, VII.40(c) in `guarantees/test_g84_budget_ceiling.py`, VII.56 in
`guarantees/test_g102_weightings.py`, VII.57 in `guarantees/test_g104_strings.py`.
"""

import math

import numpy as np
import pytest
from witnesses import W_VII_54_f_prime as W

from scfg.draw import log_probability
from scfg.parse_by_theorem import (
    best_parse_counts,
    best_parse_fit,
    best_parses,
    k_best_parses,
    sentence_counts,
    tempered_counts,
    tempered_fit,
)


def _through(derivation) -> str:
    """The rule the root production references: `T` or `U`."""
    (child,) = derivation.children
    return child.rule


def _counts(g, law):
    """The expected uses of every production when the parse through `U` has mass `law["U"]`, through `T` `law["T"]`."""
    pos = g.production_positions
    out = np.zeros(len(g.productions))
    out[pos[("s", 0)]] = out[pos[("T", 0)]] = law["T"]
    out[pos[("s", 1)]] = out[pos[("U", 0)]] = law["U"]
    return out


def test_W_VII_54_f_prime_tempered_law_and_best_parse():
    """VII.54(f)′, witness: masses 1/2 and 1/4; powered mass 5/16 at θ = 2; tempered law (4/5, 1/5), posterior
    (2/3, 1/3); the best parse is the 1/2 one."""
    p, g = W.priced(), W.grammar()
    parses = k_best_parses(p, W.SENTENCE, 5)
    assert len(parses) == 2
    for d in parses:
        assert math.exp(log_probability(p, d)) == pytest.approx(W.MASSES[_through(d)], rel=1e-12)
    # the tempered fit is (1/θ) ln of the powered mass
    assert tempered_fit(p, [W.SENTENCE], W.THETA) == pytest.approx(math.log(W.POWERED_MASS) / W.THETA, rel=1e-12)
    assert sum(m ** W.THETA for m in W.MASSES.values()) == pytest.approx(W.POWERED_MASS, rel=1e-15)
    # the tempered law, read through its counts, against the posterior (θ = 1)
    np.testing.assert_allclose(tempered_counts(p, [W.SENTENCE], W.THETA), _counts(g, W.TEMPERED), atol=1e-12)
    np.testing.assert_allclose(sentence_counts([W.SENTENCE])(p), _counts(g, W.POSTERIOR), atol=1e-12)
    np.testing.assert_allclose(tempered_counts(p, [W.SENTENCE], 1.0), _counts(g, W.POSTERIOR), atol=1e-12)
    # the best parse
    (best,) = best_parses(p, [W.SENTENCE])
    assert _through(best) == W.BEST
    assert best_parse_fit(p, [W.SENTENCE]) == pytest.approx(math.log(W.MASSES[W.BEST]), rel=1e-12)
    np.testing.assert_allclose(best_parse_counts(p, [W.SENTENCE]), _counts(g, {"U": 1.0, "T": 0.0}), atol=1e-15)
