"""G91 -- the lap sweep's budget.

Guarantee G91 (quoted):

    "The lap sweep's budget: the head-exact measure — heavy derivations exact, the tail by pairs, the head cumulative —
    dominates the exact repeat fraction at every probability law on the derivations, zeros included (every
    per-derivation clause of a repeat measure, the stage clause as an inequality), so a stage certified under it meets
    the exact repeat fraction; along the sweep, with a cyclic component reachable and every earlier stage met, the
    budget is attainable by turning the switch on and widening every reachable component's range; a stage reporting
    `met` carries a certificate and a held stage carries none and says so; the stage law is a function of the base, the
    budget, the clock and the caps alone, so a pause and a resume are the same sweep and the call size never enters."

Chapter 12: V.38 (Lean `PricedGrammars.Book.ChapterV.exactMeasure_reading_le_headExactReading`–`PricedGrammars.Book.ChapterV.headExactTotal_stageReadHead_succ_le_and_summable`, `PricedGrammars.Book.ChapterV.repeatFraction_le_of_headExactReading_le`), V.40 (`PricedGrammars.Book.ChapterV.exists_setting_headExactReading_le`), V.40′ (the atom bound,
`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width`), V.41 (`PricedGrammars.Book.ChapterV.search_met_headExactReading_le`, `PricedGrammars.Book.ChapterV.search_read_installed_le_of_met_ne`,
`PricedGrammars.Book.ChapterV.search_cost_repeatFraction_le_read`, `PricedGrammars.Book.ChapterV.length_readList_search_le`), V.44 (`PricedGrammars.Book.ChapterV.forcedStageLaws_congr_clock`).

Oracles (mine): the EXACT expected repeat fraction of a run, `N⁻¹ Σ_τ [Σ_i n_i a_i − 1 + Π_i (1 − a_i)^{n_i}]`, by
enumeration of every derivation up to a size cap with `forced_oracle.outcomes` (the generator's decorations summed),
the enumerated tail bounded by its pairs `(Σ_i n_i tail_i)²/2` — on cyclic components with one exit rule the tail is
below `1e-12` — and on `S → a S | b` in closed form at any range (`exact_chain`); the
largest stay `ρ` read from the rows by hand; a clock of my own that agrees with the default through a checkpoint and
differs after it.
"""

import itertools
import math

import numpy as np
import pytest
from forced_oracle import outcomes

import scfg
from scfg.bases import DiversityBase, UnitBase
from scfg.sweep.clock import Clock
from scfg.sweep.laps import ForcedLaw, HeadExactMeasure, Laps, Ranges, heavy_head_forced, unite

DELTA = 0.01
CHAIN = 'S -> "a" S | "b"'
TWO = 'S -> "a" S | "b" S | "c"'


def text(t):
    return scfg.Grammar.from_text(t)


def exact(laws_and_draws, max_size):
    """`(lower, upper)` of the exact expected repeat fraction of a run with stages `(law, n)`, its last count `N`."""
    tables = [outcomes(law, max_size=max_size) for law, _ in laws_and_draws]
    n = np.array([m for _, m in laws_and_draws], dtype=float)
    keys = sorted(set().union(*tables))
    a = np.array([[t.get(k, 0.0) for t in tables] for k in keys])
    N = n.sum()
    rep = float(np.clip(a @ n - 1 + np.prod((1 - a) ** n, axis=1), 0, None).sum())
    tail = np.clip(1 - a.sum(axis=0), 0, None)
    return rep / N, (rep + float(n @ tail) ** 2 / 2) / N


def exact_chain(run, p):
    """The exact repeat fraction of a run on `S → a S | b` (stay probability `p`) in closed form: under the forced
    law at `(L, W)` the derivation `a^n b` has mass `(1/W) Σ_{L ≤ r ≤ min(n, L+W−1)} p^{n−r} (1 − p)` (`r` forced
    stays at probability one, then the caller's row), enumerated to a size past every range where the tail is below
    `1e-15`; `(lower, upper)` as `exact`."""
    top = max(law.ranges.L[0] + law.ranges.w[0] for law, _ in run)
    sizes = np.arange(top + int(40 / -math.log(p)) + 50)
    cols = []
    for law, _ in run:
        L, W = law.ranges.L[0], law.ranges.w[0]
        hi = np.minimum(sizes, L + W - 1)
        cnt = np.maximum(hi - L + 1, 0)
        geo = np.where(cnt > 0, p ** (sizes - hi) * (1 - p ** cnt) / (1 - p) * (1 - p) / W, 0.0)
        cols.append(geo)
    a = np.column_stack(cols)
    n = np.array([m for _, m in run], dtype=float)
    N = n.sum()
    rep = float(np.clip(a @ n - 1 + np.prod((1 - a) ** n, axis=1), 0, None).sum())
    tail = np.clip(1 - a.sum(axis=0), 0, None)
    return rep / N, (rep + float(n @ tail) ** 2 / 2) / N


def chain_laws():
    q = DiversityBase().build(text(CHAIN))
    return q, [ForcedLaw(q, Ranges((L,), (W,))) for L, W in ((0, 1), (2, 1), (1, 3), (4, 2), (3, 8))]


@pytest.mark.parametrize("draws", [(1, 2, 5), (3, 4, 11), (2, 9, 30)])
def test_the_head_exact_measure_dominates_the_exact_fraction_at_every_head(draws):
    """V.38: "(M1)–(M5) ... hold for ℛ ... at every law `Q` on `Der(s)` and every history of laws on `Der(s)`, zeros
    included, AT EVERY FIXED FINITE HEAD"; hence "a law meeting the budget at ℛ meets it at the exact measure". Forced
    laws with zeros (minimums above zero) as history and candidate; heads: empty, the candidate's walk, every prefix of
    it, and a cumulative union with an earlier law's walk; exact ≤ ℛ̲.. ℛ̄ ≤ ℛ̄_c, and a larger head reads no higher
    (the reading is antitone in the head)."""
    q, laws = chain_laws()
    for combo in itertools.permutations(laws, len(draws)):
        run = list(zip(combo, draws))
        N = sum(draws)
        lo, hi = exact(run, 160)
        assert hi - lo < 1e-12
        m = HeadExactMeasure(N, draws[-1], tuple(run[:-1]))
        cand = combo[-1]
        walk = heavy_head_forced(cand, 1.0 / N, 4096)
        H = walk.__class__
        empty = H((), np.zeros(0), True, 1.0, walk.counts[:0])
        cuts = sorted({k for k in (1, len(walk) // 2, len(walk) - 1) if 0 < k < len(walk)})
        prefixes = [H(walk.derivations[:k], walk.masses[:k], False, walk.threshold, walk.counts[:k]) for k in cuts]
        chain = [empty] + prefixes + [walk]  # nested heads, each a prefix of the next
        union1 = unite(None, heavy_head_forced(combo[0], 1.0 / N, 4096), cand)
        union2 = unite(union1, walk, cand)
        uppers = {}
        for name, h in [(f"chain{i}", h) for i, h in enumerate(chain)] + [("u1", union1), ("u2", union2)]:
            r = m.reading(cand, h)
            assert hi <= r.upper * (1 + 1e-12) + 1e-15
            assert r.upper <= r.collision_upper * (1 + 1e-12) + 1e-15
            uppers[name] = r.upper
        assert uppers["u2"] <= uppers["u1"] * (1 + 1e-12) + 1e-15
        for i in range(len(chain) - 1):
            assert uppers[f"chain{i + 1}"] <= uppers[f"chain{i}"] * (1 + 1e-12) + 1e-15

@pytest.mark.parametrize("t,upto", [(CHAIN, 300), (TWO, 300)])
def test_a_met_stage_meets_the_exact_repeat_fraction(t, upto):
    """V.41: "A fixed setting with `met = true` meets the budget at the head-exact measure, hence at the exact
    measure (V.38)": for every stage of the run, the exact repeat fraction through its count is at most its certified
    `ℛ̄`, and at most δ whenever the stage says `met`. On `CHAIN` the exact fraction is closed-form (its bracket is
    below 1e-9 wide) and both ends are compared. NARROWER on `TWO`: only the LOWER end of my enumeration bracket
    (derivations to size 15) is compared; its upper end adds the crude pairs bound on the tail, which does not close
    below `ℛ̄` at any size a fast test can enumerate (at size 18, 41 s, stages 3 and 4 still read above `ℛ̄`)."""
    sw = Laps(text(t), budget=DELTA)
    j, run = 0, []
    while sw.clock.end(j) <= upto:
        st = sw.stage(sw.clock.end(j))
        run.append((st.law, st.draws))
        if t == CHAIN:
            lo, hi = exact_chain(run, float(sw.base.probabilities.array[0]))
            assert hi - lo < 1e-9
        elif max(law.ranges.top(0) for law, _ in run) <= 24:
            lo, hi = exact(run, 15)
        else:
            break  # the enumeration oracle reads small ranges only
        assert lo <= st.reading.upper * (1 + 1e-12) + 1e-15
        if t == CHAIN:
            assert hi <= st.reading.upper * (1 + 1e-12) + 1e-15
        if st.met:
            assert st.reading.upper <= DELTA and lo <= DELTA
        j += 1
    assert j >= 2


def test_held_stages_carry_no_certificate_and_say_so():
    """V.41: "a hold fixes the setting of least certified upper end among those the stage read and reports
    `met = false`, carrying no certificate": a step cap of zero holds at the base's own heavy start, reports `met`
    false and `held` true; at most `step_cap + 1` settings are read (V.41, `PricedGrammars.Book.ChapterV.length_readList_search_le`)."""
    sw = Laps(text('S -> S S | "a"'), budget=DELTA, step_cap=0)
    st = sw.stage(1)
    assert st.held and st.met is False and st.reading.upper > DELTA and len(st.readings) == 1
    for cap in (1, 2, 5):
        st = Laps(text('S -> S S | "a"'), budget=1e-4, step_cap=cap).stage(30)
        assert len(st.readings) <= cap + 1
        assert st.met is (st.reading.upper <= 1e-4 and not st.held)


def _largest_stay(q):
    """`ρ` by hand: the largest caller's probability of a single stay at a rule with an exit."""
    g = q.grammar
    P = np.asarray(q.probabilities.array, dtype=float)
    comps = {r: k for k, c in enumerate(g.condensation) for r in c.rules}
    rho = 0.0
    for R in range(len(g.rules)):
        prods = [i for i, p in enumerate(g.productions) if g.rule_positions[p.rule] == R]
        stays = [i for i in prods if any(comps[g.rule_positions[s]] == comps[R] for s in g.productions[i].refs)]
        if stays and len(stays) < len(prods) and g.condensation[comps[R]].cyclic:
            rho = max(rho, float(P[stays].max()))
    return rho


@pytest.mark.parametrize("t", [CHAIN, TWO, 'S -> "a" | T\nT -> "x" T | T T | "y"', 'S -> S S | "a"'])
def test_the_budget_is_attainable_by_the_switch_and_every_width(t):
    """V.40′, the atom bound (`PricedGrammars.Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le_width`, with the
    switch on and every width at least `W`; `PricedGrammars.Laps.exists_setting_forcedLaw_singleton_le`): "turn the
    switch on and widen the range of EVERY cyclic component reachable from `s` ... every derivation's mass under the
    stage law is at most `B / W → 0` ... `1 / (1 − ρ)`" — checked against every enumerated mass (my `ρ`); and V.40,
    attainability (`PricedGrammars.Book.ChapterV.exists_setting_headExactReading_le`, which the atom bound feeds): after a met history, the
    stage's reading falls under δ at a large enough width."""
    sw = Laps(text(t), budget=DELTA, base=UnitBase())
    q = sw.base
    rho = _largest_stay(q)
    n = sum(1 for c in q.grammar.condensation if c.cyclic)
    for W in (2, 8, 32):
        law = ForcedLaw(q, Ranges((0,) * n, (W,) * n), True)
        for p in outcomes(law, max_size=8).values():
            assert p <= 1.0 / ((1.0 - rho) * W) * (1 + 1e-12)
    st = sw.stage(sw.clock.end(2))
    history = tuple((s.law, s.draws) for s in sw._stages[:3])
    assert all(s.met for s in sw._stages[:3])
    N, own = sw.clock.end(3), sw.clock.draws(3)
    m = HeadExactMeasure(N, own, history)
    for k in range(1, 22):
        law = ForcedLaw(q, Ranges((0,) * n, (2 ** k,) * n), True)
        head = unite(st.head, heavy_head_forced(law, 1.0 / N, 4096), law)
        if m.reading(law, head).upper <= DELTA:
            break
    else:
        pytest.fail("no width up to 2^21 met the budget")


class LaterClock(Clock):
    """The default clock through `N_{k}`, then a different (faster) growth."""

    def __init__(self, k):
        super().__init__()
        self.k = k

    def checkpoint(self, j):
        if j <= self.k:
            return super().checkpoint(j)
        return super().checkpoint(self.k) * 3 ** (j - self.k)


def test_the_stage_law_is_a_function_of_its_inputs_alone():
    """V.44: "stage `j`'s law is the same at any two clocks that agree through `N_{j+1}`" and V.D26: "a call of a
    thousand draws and ten calls of a hundred come out of the same stage laws in the same order of counts"; a pause
    and a resume (a fresh object, stages computed in another order) draw the same derivations."""
    t = TWO
    a, b = Laps(text(t), budget=DELTA), Laps(text(t), budget=DELTA, clock=LaterClock(4))
    for j in range(4):
        assert a.stage(a.clock.end(j)).law.setting == b.stage(b.clock.end(j)).law.setting
    c = Laps(text(t), budget=DELTA)
    counts = [1, 3, 9, 27, 81, 200]
    assert {k: a.draw(k, seed=5) for k in counts} == {k: c.draw(k, seed=5) for k in reversed(counts)}
    one = list(itertools.islice(a.draws(seed=2, start=1), 300))
    three = [x for s in (1, 101, 201) for x in itertools.islice(c.draws(seed=2, start=s), 100)]
    assert one == three
