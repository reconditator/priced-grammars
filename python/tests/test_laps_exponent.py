"""Laps and the discovery exponent (V.43(d), V.43(e)′–V.43(e)‴, G25 at Laps): the decorated law's powered sum `Ỹ_β` on the count
tower against an independent Kleene iteration of the decorated system; the finite-horizon ceiling against the
counted heavy head; the density constant `D̄` against enumerated derivations; the witnesses W-V.43 and W-V.43′ with
the numbers the book states (Book theorems `PricedGrammars.Book.ChapterV.witness_forcedExponentGrammar_lawCriticalOrder_values`, `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_lawCriticalOrder_base_value`, `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_not_noFreshOnPassLoop`,
`PricedGrammars.Book.ChapterV.witness_passLoopGrammar_lawCriticalOrder_lt`)."""

import math

import pytest
from forced_oracle import decorated_powered_sum, derivations, outcomes

import scfg
from scfg.bases import UnitBase
from scfg.errors import InvalidArgument
from scfg.sweep.laps import ForcedLaw, Ranges, heavy_head_forced


def text(t):
    return scfg.Grammar.from_text(t)


CASES = [
    ('A -> "a" B | "b" B | "x"\nB -> "c" A | "y"', [(2, 3)], False),
    ('S -> S S | "a"', [(2, 2)], False),
    ('S -> "a" | T\nT -> "x" T | "y"', [(1, 3)], True),
    ('A -> "a" B | "x"\nB -> "b" A | A A | "y"', [(1, 2)], False),
    ('S -> S A | "b"\nA -> "c" A | A A | "a"', [(1, 2), (0, 1)], False),
]


@pytest.mark.parametrize("t,rg,sw", CASES)
@pytest.mark.parametrize("beta", [0.85, 0.95, 1.0])
def test_the_decorated_powered_sum_is_the_decorated_system(t, rg, sw, beta):
    """V.43(d): "write `Ỹ_β` for the powered sum of order `β` of `μ̃` from the decorated start, mixed over the start
    labels with their entry weights" — the tower against the oracle's Kleene iteration of the same decorated system
    (read off the skeleton's tables alone); one at `β = 1` (a proper law)."""
    L, w = zip(*rg)
    law = ForcedLaw(UnitBase().build(text(t)), Ranges(L, w), sw)
    got = law.powered_sum(beta)
    ref = decorated_powered_sum(law, beta)
    assert got.lower <= got.value <= got.upper and got.lower >= 1.0
    assert got.value == pytest.approx(ref, rel=1e-10)
    assert got.lower <= ref * (1 + 1e-12) and ref <= got.upper * (1 + 1e-12)
    if beta == 1.0:
        assert got.value == pytest.approx(1.0, rel=1e-12)


@pytest.mark.parametrize("t,rg,sw", CASES[:4])
def test_the_powered_sum_bounds_the_decorations_and_the_forced_sum(t, rg, sw):
    """V.43(d): "a derivation's forced mass is the sum of its decorations' masses, a sum raised to a power `β ≤ 1` is
    at most the sum of the powers": the enumerated `Σ_τ μ(τ)^β ≤ Σ_dec μ̃^β ≤ Ỹ_β` (partial sums)."""
    L, w = zip(*rg)
    law = ForcedLaw(UnitBase().build(text(t)), Ranges(L, w), sw)
    for beta in (0.8, 0.9):
        up = law.powered_sum(beta).upper
        forced = sum(p ** beta for p in outcomes(law, max_size=10).values())
        decorated = sum(p ** beta for p in outcomes(law, max_size=10, decorated=True).values())
        assert forced <= decorated * (1 + 1e-12) and decorated <= up


@pytest.mark.parametrize("t,rg,sw", CASES[:4])
def test_the_finite_horizon_ceiling_counts_the_heavy_head(t, rg, sw):
    """V.43(d): "For every `β ∈ (0, 1]` and every `x ≥ 1`: `ν_μ(x) ≤ x^β Ỹ_β` ... hence `ζ ≤ β + ln Ỹ_β / ln x`"
    (Book theorems `PricedGrammars.Book.ChapterV.lawCountingFunction_forcedLaw_le`, `PricedGrammars.Book.ChapterV.log_lawCountingFunction_forcedLaw_div_le`; Lean `Laps.DecoratedSkeleton.lawCountingFunction_forcedLaw_le`):
    `ν_μ(x)`, the derivations of forced mass at least `1/x`, counted by a complete head walk."""
    L, w = zip(*rg)
    law = ForcedLaw(UnitBase().build(text(t)), Ranges(L, w), sw)
    for x in (10.0, 100.0, 1000.0):
        head = heavy_head_forced(law, 1.0 / x, 100_000)
        assert head.complete
        for beta in (0.85, 0.95, 1.0):
            Y = law.powered_sum(beta).upper
            assert len(head) <= x ** beta * Y
            if len(head) > 1:
                assert math.log(len(head)) / math.log(x) <= law.horizon_ceiling(beta, x)
    with pytest.raises(InvalidArgument):
        law.horizon_ceiling(0.9, 1.0)
    with pytest.raises(InvalidArgument):
        law.powered_sum(0.0)


DENSITY = [
    ('S -> "a" S | "b"', [(3, 2)], False, (1, 4)),
    ('S -> "a" S | "b" S | "c"', [(2, 3)], False, (1, 4)),
    ('A -> "a" B | "x"\nB -> "b" A | A A | "y"', [(2, 2)], False, (1, 5)),
    ('S -> "a" | T\nT -> "x" T | "y"', [(2, 2)], True, (1, 3)),
    ('S -> S S | "a"', [(2, 1)], False, (1, 3)),
    ('X -> X Y | Y\nY -> X | "e"', [(1, 1)], False, (1, 1)),
]


@pytest.mark.parametrize("t,rg,sw,kr", DENSITY)
def test_the_density_constant_bounds_every_enumerated_derivation(t, rg, sw, kr):
    """V.43(e)′: "every forced prefix in `C` carries at most `R_C` forced stays ... and `μ(τ) ≤ e^{D̄} P(τ)` for every
    derivation `τ`, with `D̄ := Σ_C K · R_C · ln(1/π_C) + S_sw`" (Book theorems `PricedGrammars.Book.ChapterV.exists_isForcedStayBound`, `PricedGrammars.Book.ChapterV.forcedLaw_singleton_le_exp_mul`; Lean
    `Laps.DecoratedSkeleton.forcedLaw_singleton_le_exp_mul`). `K` and `R_C` by hand: one entry; at a count `ℓ` a
    one-stay cyclic component takes `ℓ` forced stays, `S → S S` at count 2 takes `1 + 2·1`."""
    L, w = zip(*rg)
    q = UnitBase().build(text(t))
    law, base = ForcedLaw(q, Ranges(L, w), sw), ForcedLaw.base_law(q)
    db = law.density_bound()
    assert (db.K, max(db.forced_stays.values())) == kr
    assert (db.switch_term > 0) == law.labelled_start
    for d, p in derivations(law, outcomes(law, max_size=9)):
        assert math.log(p) <= db.value + base.log_mass(d) + 1e-12


def test_the_density_constant_is_infinite_where_a_hypothesis_fails():
    """V.43‴: the ratio's witness `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a` at minimum one on `A` enters `A` once per stay of
    `S` (no entry bound: `K = inf`); W-V.43′ at a minimum of at least 2 has a fresh reference on a pass loop (no
    forced-stay bound: `R_C = inf`, Book theorem `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_not_noFreshOnPassLoop`); either way `D̄ = inf` (no claim). On the ratio's witness at
    width one the exponent is kept anyway: `Y^f_A(β) = Y_A(β)`, an identity."""
    q = UnitBase().build(text('S -> S A | "b"\nA -> "c" A | "a"'))
    db = ForcedLaw(q, Ranges((1, 0), (1, 1))).density_bound()
    assert math.inf == db.K and db.value == math.inf
    w2 = text('X -> X Y | Y\nY -> X | "e"').import_probabilities({"X": [0.3, 0.7], "Y": [0.5, 0.5]})
    for L in (2, 3, 5):
        db = ForcedLaw(w2, Ranges((L,), (1,))).density_bound()
        assert db.K == 1 and db.forced_stays[("X", "Y")] == math.inf and db.value == math.inf
    a = text('A -> "c" A | "a"').import_probabilities({"A": [0.4, 0.6]})
    for L in (0, 1, 3, 7):
        for beta in (0.6, 0.9):
            assert ForcedLaw(a, Ranges((L,), (1,))).powered_sum(beta).value == pytest.approx(
                ForcedLaw.base_law(a).powered_sum(beta).value, rel=1e-11)


def _critical(law, lo, hi, steps=30):
    """The least order with a finite decorated powered sum, bracketed by bisection on finiteness."""
    for _ in range(steps):
        mid = (lo + hi) / 2
        if math.isfinite(law.powered_sum(mid).value):
            hi = mid
        else:
            lo = mid
    return lo, hi


def _w_v43():
    g = text('S -> S A | "b"\nA -> A | A T | "a"\nT -> "t"')
    return g.import_probabilities({"S": [0.5, 0.5], "A": [0.3, 0.3, 0.4], "T": [1.0]})


def test_w_v43_forcing_multiplies_the_powered_sum_at_the_entry():
    """W-V.43: "forcing `A` to minimum `L` at width one multiplies the powered sum at the entry into `A` by `r(β)^L`,
    `r(β) = (s_1^β + s_2^β)/(s_1 + s_2)^β > 1` for `β < 1`" (Book theorem `PricedGrammars.Book.ChapterV.witness_forcedExponentGrammar_forced_powered`; one decoration per
    derivation here, so the decorated sum is the forced one). Read from the start `A` (the same rows)."""
    g = text('A -> A | A T | "a"\nT -> "t"').import_probabilities({"A": [0.3, 0.3, 0.4], "T": [1.0]})
    for beta in (0.6, 0.85, 0.95):
        r = (2 * 0.3 ** beta) / 0.6 ** beta
        assert r > 1
        base = ForcedLaw.base_law(g).powered_sum(beta).value
        for L in (1, 2, 5):
            got = ForcedLaw(g, Ranges((L,), (1,))).powered_sum(beta).value
            assert got == pytest.approx(r ** L * base, rel=1e-10)


def test_w_v43_the_stage_law_exponent_rises_from_the_base():
    """W-V.43: "the stage law's exponent rises from the base's `0.8294…` to `0.8508…` at `L = 1` and tends to `1` as `L`
    grows" (Book theorems `PricedGrammars.Book.ChapterV.witness_forcedExponentGrammar_lawCriticalOrder_values`, `PricedGrammars.Book.ChapterV.witness_forcedExponentGrammar_lawCriticalOrder_lt`, `PricedGrammars.Book.ChapterV.witness_forcedExponentGrammar_tendsto_lawCriticalOrder`). One decoration per
    derivation on this grammar, so the decorated powered sum's critical order is the stage law's exponent; read by
    bisection on finiteness; rising in `L` (the limit is not tested)."""
    q = _w_v43()
    base = ForcedLaw.base_law(q)
    lo, hi = _critical(base, 0.5, 1.0)
    assert lo >= 0.8294 and hi < 0.8295
    pos = [i for i, k in enumerate(base.sk.cyclic) if "A" in [base.sk.grammar.rules[R] for R in base.sk.comps[k].rules]]
    crit = []
    for L in (1, 2, 4):
        Ls = [0] * len(base.sk.cyclic)
        Ls[pos[0]] = L
        crit.append(_critical(ForcedLaw(q, Ranges(tuple(Ls), (1,) * len(Ls))), 0.5, 1.0))
    assert crit[0][0] >= 0.8508 and crit[0][1] < 0.8509
    assert crit[0][1] < crit[1][0] and crit[1][1] < crit[2][0] < 1


def _w2():
    return text('X -> X Y | Y\nY -> X | "e"').import_probabilities({"X": [0.3, 0.7], "Y": [0.5, 0.5]})


def _jensen_floor(L, beta):
    """W-V.43′'s forced powered sum from below, independent of the package: Jensen over the decorations (`t ↦ t^β`
    concave, the label transitions averaged unpowered) gives the level system `Y(X, ℓ) = (3/10)^β·½·[Y(X, ℓ) F_Y +
    F_X Y(Y, ℓ)] + (7/10)^β Y(Y, ℓ)`, `Y(Y, ℓ) = Y(X, ℓ − 1)`, `F` the averages over the lower levels (Book theorem
    `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_lawCriticalOrder_lt`'s route; Lean `Laps.DecoratedSkeleton.le_tsum_decorationMass_rpow`), level 0 the caller's
    powered system; `inf` once a level's coefficient reaches one."""
    a, c, h = 0.3 ** beta, 0.7 ** beta, 0.5 ** beta
    A, B, C = a * h, a * h + c * h - 1, c * h
    disc = B * B - 4 * A * C
    if disc < 0:
        return math.inf
    X = [(-B - math.sqrt(disc)) / (2 * A)]
    Y = [h * (X[0] + 1)]
    for ell in range(1, L + 1):
        FY, FX = sum(Y) / ell, sum(X) / ell
        yy = X[ell - 1]
        den = 1 - a * 0.5 * FY
        if den <= 0:
            return math.inf
        X.append((a * 0.5 * FX * yy + c * yy) / den)
        Y.append(yy)
    return X[L]


def test_w_v43_prime_one_entry_raises_the_exponent():
    """W-V.43′: "`X → ⟨X⟩⟨Y⟩ | ⟨Y⟩` at `X`'s row `(3/10, 7/10)`, `Y → ⟨X⟩ | e` at `(1/2, 1/2)` ...: one cyclic component
    `{X, Y}`, entered once ...; every pass hands a fresh count to a new reference and the forced-stay count per
    derivation is unbounded. Forcing the component to minimum `L` at width one gives a stage law whose exponent is above the base's
    `0.9692…` for every large enough `L`" (Book theorems `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_lawCriticalOrder_base_value`, `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_not_noFreshOnPassLoop`, `PricedGrammars.Book.ChapterV.witness_passLoopGrammar_lawCriticalOrder_lt`).
    The base's exponent by bisection; at `L = 12` the Jensen floor (independent) diverges at `β = 0.974 > 0.9693`, so
    the stage law's powered sum does there, and the decorated ceiling `Ỹ_β` (which dominates it) does too; the floor
    never passes the ceiling where both are finite; the divergence order rises with `L` (24 against 12)."""
    q = _w2()
    base = ForcedLaw.base_law(q)
    lo, hi = _critical(base, 0.9, 1.0)
    assert lo >= 0.9692 and hi < 0.9693
    assert not math.isfinite(_jensen_floor(12, 0.974)) and not math.isfinite(_jensen_floor(12, 0.9693))
    law = ForcedLaw(q, Ranges((12,), (1,)))
    assert not math.isfinite(law.powered_sum(0.974).value)
    for L in (1, 4, 8, 12):
        a = ForcedLaw(q, Ranges((L,), (1,)))
        for beta in (0.97, 0.98, 0.99, 0.999):
            floor = _jensen_floor(L, beta)
            if math.isfinite(floor):
                assert floor <= a.powered_sum(beta).upper * (1 + 1e-12)

    def order(L):
        return max(b / 1000 for b in range(950, 1000) if not math.isfinite(_jensen_floor(L, b / 1000)))

    assert order(12) > 0.9693 and order(24) > order(12)
    db = law.density_bound()
    assert db.K == 1 and db.value == math.inf
