"""The field degree of W-III.21's solved charges, decided EXACTLY (III.21, `PricedGrammars.Book.ChapterIII.sqrtPrimeChainWitness_exists_degree_two_pow`).

`X_0 → ε | ε` at shares `(1, 1)`; `X_i → ⟨X_i⟩⟨X_{i−1}⟩ | ⟨X_{i−1}⟩` at shares `(2 − 2/q_i, 2/q_i)`, `q_i` the `i`-th
prime, unit charge. The statement: the solved charges generate a field of degree `2^n` over `ℚ`. No floating-point
reading decides a degree, so this file proves it for `n ≤ 5` in exact integer and rational arithmetic (no
dependency beyond the standard library):

1. In the ring `A = ℚ[x_1..x_n]/(x_i² − q_i)` (`x_i ↦ √q_i` is a ring map into `ℝ`), `Γ_0 = 1`,
   `Γ_i = x_i(1 + Γ_{i−1})` satisfies every rule's fixed-point equation EXACTLY; the fixed point is unique (I.10),
   so these are the solved charges (the package's solve agrees to 1e-12). So `ℚ(Γ) ⊆ ℚ(√q_1..√q_n)`, a space
   spanned by the `2^n` products of distinct `√q_i`: degree at most `2^n`.
2. `β = Γ_0 + … + Γ_n ∈ ℚ(Γ)`. `f(t) = Π_ε (t − σ_ε(β))` over the `2^n` sign changes `σ_ε: x_i ↦ ε_i x_i` (ring maps
   of `A`), multiplied out in `A[t]`, has every coefficient in `ℤ` (only the constant component of `A` is nonzero):
   `f` is monic in `ℤ[t]` of degree `2^n`, and `f(β) = 0` (the factor at `ε ≡ +1` vanishes).
3. `f` is irreducible over `ℚ`: a monic rational factor of a monic integer polynomial has integer coefficients
   (Gauss) and its roots are a subset `T` of `f`'s `2^n` real roots `σ_ε(β)` (each enclosed in an interval of width
   below `10^{−30}` from integer square roots). For every proper nonempty `T` a power sum `Σ_{r∈T} r^k` (`k ≤ 4`,
   an integer for an integer polynomial by Newton's identities) or else a coefficient of `Π_{r∈T}(t − r)` is
   certified not an integer: the first power sum over every subset by a meet-in-the-middle search on the
   fractional parts, the next three on the subsets that survive, the coefficients on what is left.
(`Γ_n` alone is a poor element for step 3: `σ_ε(Γ_n)` and its sign flip at `x_n` sum to zero, so millions of subsets
pass the first power sum at `n = 5`; `β` leaves about a thousand.)
So `2^n = [ℚ(β) : ℚ] ≤ [ℚ(Γ) : ℚ] ≤ 2^n`.
"""

import bisect
import itertools
import math
from fractions import Fraction

import pytest
from witnesses import W_III_21

DIGITS = 40
SCALE = 10**DIGITS


# --------------------------------------------------------------------------- the ring A = ℚ[x]/(x_i² − q_i)
def mul(a: dict, b: dict, q: tuple) -> dict:
    """Product in `A`: elements are `{mask: coefficient}`, `mask` the set of `x_i` in the monomial."""
    out: dict = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            common, c = ma & mb, ca * cb
            for i, qi in enumerate(q):
                if common >> i & 1:
                    c *= qi
            out[ma ^ mb] = out.get(ma ^ mb, 0) + c
    return {m: c for m, c in out.items() if c != 0}


def add(*xs: dict) -> dict:
    out: dict = {}
    for x in xs:
        for m, c in x.items():
            out[m] = out.get(m, 0) + c
    return {m: c for m, c in out.items() if c != 0}


def scale(a: dict, k) -> dict:
    return {m: c * k for m, c in a.items() if c * k != 0}


def conj(a: dict, eps: int) -> dict:
    """`σ_ε`: `x_i ↦ −x_i` where bit `i` of `eps` is set."""
    return {m: (-c if bin(m & eps).count("1") % 2 else c) for m, c in a.items()}


ONE = {0: Fraction(1)}


def charges(n: int):
    q = W_III_21.PRIMES[:n]
    gammas = [dict(ONE)]
    for i in range(1, n + 1):
        gammas.append(mul({1 << (i - 1): Fraction(1)}, add(ONE, gammas[-1]), q))
    return q, gammas


# --------------------------------------------------------------------------- intervals for the real roots
def sqrt_bounds(q: int) -> tuple[Fraction, Fraction]:
    r = math.isqrt(q * SCALE * SCALE)
    return Fraction(r, SCALE), Fraction(r + 1, SCALE)


def imul(a, b):
    xs = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return min(xs), max(xs)


def root_intervals(n: int):
    """`σ_ε(β)`, `β = Σ_i Γ_i`, for every `ε`, as rational intervals, by the recurrence
    `σ_ε(Γ_i) = ε_i √q_i (1 + σ_ε(Γ_{i−1}))`."""
    q = W_III_21.PRIMES[:n]
    roots = []
    for eps in range(2**n):
        g = total = (Fraction(1), Fraction(1))
        for i in range(1, n + 1):
            lo, hi = sqrt_bounds(q[i - 1])
            s = (-hi, -lo) if eps >> (i - 1) & 1 else (lo, hi)
            g = imul(s, (1 + g[0], 1 + g[1]))
            total = (total[0] + g[0], total[1] + g[1])
        roots.append(total)
    return roots


def ipow(iv, k: int):
    out = (Fraction(1), Fraction(1))
    for _ in range(k):
        out = imul(out, iv)
    return out


def power_sums_can_be_integers(roots, masks, orders=(2, 3, 4)):
    """The masks whose power sums `Σ_{r∈T} r^k` at every order in `orders` could be integers (scaled enclosures)."""
    tables = [[(math.floor(ipow(r, k)[0] * SCALE), math.ceil(ipow(r, k)[1] * SCALE)) for r in roots] for k in orders]
    out = []
    for mask in masks:
        idx = [j for j in range(len(roots)) if mask >> j & 1]
        if all(sum(t[j][1] for j in idx) // SCALE >= -(-sum(t[j][0] for j in idx) // SCALE) for t in tables):
            out.append(mask)
    return out


def contains_integer(lo: Fraction, hi: Fraction) -> bool:
    return math.floor(hi) >= math.ceil(lo)


def coefficients_can_be_integers(roots) -> bool:
    """Whether every coefficient of `Π (t − r)` over the intervals `roots` has an integer in its enclosure."""
    poly = [(Fraction(1), Fraction(1))]  # coefficients of t^0..t^k, as intervals
    for lo, hi in roots:
        nxt = [(Fraction(0), Fraction(0))] * (len(poly) + 1)
        for k, (a, b) in enumerate(poly):
            m = imul((a, b), (-hi, -lo))
            nxt[k] = (nxt[k][0] + m[0], nxt[k][1] + m[1])
            nxt[k + 1] = (nxt[k + 1][0] + a, nxt[k + 1][1] + b)
        poly = nxt
    return all(contains_integer(a, b) for a, b in poly)


def integer_sum_subsets(roots):
    """The proper nonempty subsets (as bit masks) whose root sum COULD be an integer: meet in the middle on the
    roots' scaled integer enclosures `[L, U]` (`L ≤ 10^D r ≤ U`)."""
    k = len(roots)
    lows = [math.floor(lo * SCALE) for lo, _ in roots]
    highs = [math.ceil(hi * SCALE) for _, hi in roots]
    half = k // 2

    def sums(idx):
        out = [(0, 0, 0)]
        for j in idx:
            out += [(lo + lows[j], hi + highs[j], mask | 1 << j) for lo, hi, mask in out]
        return out

    left, right = sums(range(half)), sums(range(half, k))
    width = max(h - l for l, h, _ in right)
    keyed = sorted(((lo % SCALE, lo, hi, mask) for lo, hi, mask in right))
    keys = [x[0] for x in keyed]
    found = []
    for llo, lhi, lmask in left:
        need = (-llo) % SCALE  # right's fractional part (scaled) near this, within the two widths
        span = (lhi - llo) + width
        for centre in (need, need + SCALE, need - SCALE):
            a = bisect.bisect_left(keys, centre - span)
            b = bisect.bisect_right(keys, centre + span)
            for _, rlo, rhi, rmask in keyed[a:b]:
                lo, hi = llo + rlo, lhi + rhi
                if hi // SCALE >= -(-lo // SCALE):  # [lo, hi]/10^D contains an integer
                    mask = lmask | rmask
                    if 0 < mask < (1 << k) - 1:
                        found.append(mask)
    return sorted(set(found))


# --------------------------------------------------------------------------- the tests
@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_the_closed_form_is_the_fixed_point_exactly(n):
    """Step 1: `Γ_i (m_1 γ_x(p_2) + m_2 γ_x(p_1)) = n_R γ_x(p_1) γ_x(p_2)` holds in `A` at every rule (exact), and the
    package's floating-point solve reads the same values."""
    q, G = charges(n)
    assert G[0] == ONE  # X_0: Φ = 2/(1/1 + 1/1) = 1
    shares = W_III_21.shares(n)
    for i in range(1, n + 1):
        m1, m2 = shares[f"X{i}"]
        through1 = add(ONE, G[i], G[i - 1])  # X_i → ⟨X_i⟩⟨X_{i−1}⟩
        through2 = add(ONE, G[i - 1])  # X_i → ⟨X_{i−1}⟩
        left = mul(G[i], add(scale(through2, m1), scale(through1, m2)), q)
        right = scale(mul(through1, through2, q), 2)
        assert add(left, scale(right, -1)) == {}
    p = W_III_21.priced(n)
    for i in range(n + 1):
        value = sum(float(c) * math.prod(math.sqrt(q[j]) for j in range(n) if m >> j & 1) for m, c in G[i].items())
        assert p.solved_charge[f"X{i}"] == pytest.approx(value, rel=1e-12)
    assert all(m < 2**n for g in G for m in g)  # inside ℚ(√q_1..√q_n): at most 2^n basis products


@pytest.mark.parametrize("n", [1, 2, 3, 4, 5])
def test_the_minimal_polynomial_has_degree_two_to_the_n(n):
    """Steps 2 and 3: `f = Π_ε (t − σ_ε(β))`, `β = Σ_i Γ_i`, is monic in `ℤ[t]` of degree `2^n`, vanishes at `β`, and no
    proper subset of its roots is the root set of an integer polynomial: `f` is irreducible, `[ℚ(Γ) : ℚ] = 2^n`."""
    q, G = charges(n)
    top = add(*G)
    assert all(c.denominator == 1 for c in top.values())
    poly = [dict(ONE)]  # coefficients in A of t^0..t^k
    for eps in range(2**n):
        root = conj(top, eps)
        nxt = [{} for _ in range(len(poly) + 1)]
        for k, c in enumerate(poly):
            nxt[k] = add(nxt[k], scale(mul(c, root, q), -1))
            nxt[k + 1] = add(nxt[k + 1], c)
        poly = nxt
    assert len(poly) == 2**n + 1 and poly[-1] == ONE
    for c in poly:  # every coefficient rational (the constant component alone) and an integer
        assert set(c) <= {0} and all(v.denominator == 1 for v in c.values())
    roots = root_intervals(n)
    assert all(hi - lo < Fraction(1, 10**30) for lo, hi in roots)
    full = 2 ** len(roots) - 1  # the checks are not vacuous: the whole root set (f itself) passes them all
    assert power_sums_can_be_integers(roots, [full]) == [full] and coefficients_can_be_integers(roots)
    candidates = integer_sum_subsets(roots)
    for mask in power_sums_can_be_integers(roots, candidates):
        chosen = [roots[j] for j in range(len(roots)) if mask >> j & 1]
        assert not coefficients_can_be_integers(chosen), f"a rational factor on the roots {mask:b} is not excluded"
    if n <= 3:  # the brute force over every subset agrees with the meet in the middle
        brute = [mask for mask in range(1, 2 ** len(roots) - 1)
                 if contains_integer(sum(roots[j][0] for j in range(len(roots)) if mask >> j & 1),
                                     sum(roots[j][1] for j in range(len(roots)) if mask >> j & 1))]
        assert brute == candidates


def test_square_roots_are_recovered_rationally():
    """`√q_i = Γ_i/(1 + Γ_{i−1})` (exact in `A`: `Γ_i = x_i (1 + Γ_{i−1})`), so `ℚ(Γ) = ℚ(√q_1..√q_n)`."""
    n = 4
    q, G = charges(n)
    for i in range(1, n + 1):
        assert G[i] == mul({1 << (i - 1): Fraction(1)}, add(ONE, G[i - 1]), q)
    assert len(list(itertools.product((0, 1), repeat=n))) == 2**n
