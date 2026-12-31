/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
public import PricedGrammars.Classical.InformationTheory.RelativeEntropy

/-!
# Coarse-graining a countable divergence

A divergence between two countable mass tables, built on the nonnegative
integrand `klTerm a b = a·ln(a/b) − a + b`, cannot increase when the carrier is
coarse-grained: reporting only `f(i)` in place of `i` can only lose
information. That is the **data-processing inequality**, and this file proves it
on an arbitrary countable carrier, together with the variational bound it rests
on. It also reads the inequality for pushforward measures, gives the
chain-rule identity along a map with a section, and splits a divergence along a
log-linear comparison with a third table.

## Main definitions

* `discDiv` — the divergence of two `ℝ≥0∞`-valued countable mass tables.
* `InformationTheory.coverSum` — the fiber-sum table of a many-to-one map: the pushforward mass
  of a fiber.
* `InformationTheory.discreteRelEntropy` — the relative entropy `KL(Q ‖ P)` of two measures on
  a countable space: `discDiv` of their point masses.

## Main results

* `klTerm_eq_ofReal` — the integrand as an `ENNReal.ofReal`, at a nonnegative
  numerator and a positive denominator (both boundary conventions unified).
* `klReal_nonneg`, `klReal_gibbs` — the real-valued core: nonnegativity, and
  the variational (Gibbs) bound.
* `InformationTheory.klTerm_eq_ofReal_of_pos_imp` — the integrand in closed form for `a, b ≥ 0`
  with `b > 0` whenever `a > 0`.
* `InformationTheory.sum_klTerm_eq_ofReal_sum_mul_log` — for nonnegative tables of equal sums on a
  finite type, `β` positive wherever `q` is, the summed integrands are `Σ_i q_i·log(q_i / β_i)`.
* `klTerm_gibbs`, `klTerm_gibbs_of_nonneg` — the same in `ℝ≥0∞`, signed and
  one-sided.
* `discDiv_self_eq_zero`, `klTerm_le_discDiv` — a table is at divergence zero from itself, and
  each point's term is at most the divergence.
* `discDiv_gibbs_tsum`, `discDiv_gibbs_const` — the bound, summed.
* `discDiv_eq_top` — **the divergence criterion**: for tables with finite entries, a divergent
  average of a nonnegative functional against a finite exponential moment forces `⊤`.
* `klTerm_tsum_le` — **the log-sum inequality** at countable arity, for tables of finite total.
* `tsum_coverSum_mul`, `tsum_coverSum`, `coverSum_le_tsum` — two regrouping identities and one
  fiber bound for the fiber-sum table `InformationTheory.coverSum`.
* `InformationTheory.tsum_ite_coverSum_of_comp_eq` — for a map `f` with `size (f x) = size' x`,
  the fiber sums over the points of size `n` of the target add up to the sum over the points of
  size `n` of the source.
* `discDiv_coverSum_le` — **the data-processing inequality**, for tables of finite total.
* `map_singleton_eq_coverSum`, `tsum_measure_singleton` — on a countable space with measurable
  points, the point mass of a pushforward is the fiber sum of point masses, and the point masses
  of a measure sum to its total.
* `MeasureTheory.measure_singleton_eq_div_tsum_of_eq_ofReal_div` — on a countable space with
  measurable points, a probability measure whose point masses are `g/K` (`K > 0`) on an event and
  `0` off it has the point masses `g / Σ_event g`.
* `discDiv_map_le` — the data-processing inequality for finite pushforward measures.
* `klTerm_add_eq` — the per-point identity behind the chain rule.
* `discDiv_coverSum_section`, `discDiv_map_section` — the chain-rule identity
  for a map with a section, as tables and as measures, against a second table (measure) that
  charges every point and has finite total.
* `discDiv_eq_top_of_ne_zero_of_eq_zero` — a point charged finitely by the first table
  and not by the second makes the divergence infinite.
* `InformationTheory.tsum_klTerm_eq_add` — a real table `x ≥ 0` against a table `y > 0` of total
  one: its divergence splits as the divergence from a table `z ≥ 0` of total at most one
  (positive where `x` is) plus `Σ x·L` plus the missing mass `1 − Σ z`, whenever
  `ln z − ln y = L` where `x > 0`, `x·L` is summable and `Σ x·L ≥ 0`.
* `InformationTheory.discreteRelEntropy_self`, `InformationTheory.discreteRelEntropy_eq`,
  `InformationTheory.klTerm_mul_self` — a law is at relative entropy zero from itself, the
  unfolding, and the integrand at a proportional pair `klTerm (r·p) p = p·(r ln r − r + 1)` for
  `r, p ≥ 0`.
* `InformationTheory.discreteRelEntropy_ne_top_of_finite` — on a finite set the relative entropy
  from a finite base charging every outcome is finite.
* `InformationTheory.measure_preimage_singleton_eq_coverSum` — on a countable space with
  measurable points the mass of a fiber of a map is the fiber sum of the point masses.
* `InformationTheory.tsum_negMulLog_eq_map_add` — the chain rule for **entropy** along an
  arbitrary map `f`: for a probability law `μ` on a countable set, the entropy of `μ` is the
  entropy of `f_* μ` plus the conditional entropy, an identity in `[0, ∞]`.

## Modeling decisions

* **Tables, not normalised laws.** `discDiv` compares two `ℝ≥0∞`-valued tables on a countable
  carrier; neither is required to sum to one. The integrand `a·ln(a/b) − a + b` is the
  unnormalised Kullback–Leibler term, which sums to the usual divergence when both totals agree.
* **Boundary conventions.** The integrand reads `b` at `a = 0` and `⊤` at `a > 0 = b`; entries
  enter through `toReal`, so an entry `⊤` is read as `0`, and the results that need it assume
  finite entries or finite totals.
* **Tables in `ℝ≥0∞`.** Every sum over a carrier is an `ℝ≥0∞` `tsum`, so no summability
  hypothesis appears; the row facts are finite real sums. The exception is the split
  `InformationTheory.tsum_klTerm_eq_add`, whose tables are real-valued and whose summability
  and total-mass conditions are hypotheses.
* **The fiber sum is measure-free.** `coverSum Q f b` is the `tsum` of an arbitrary
  `ℝ≥0∞`-valued `Q` over the fiber `{x // f x = b}` of an arbitrary map `f`; measures meet it
  only through their point masses (`map_singleton_eq_coverSum`).
* **Countable carriers.** The file is analysis on countable carriers; the integrand `klTerm` is
  declared in `PricedGrammars.Classical.InformationTheory.RelativeEntropy`.

## Scope

The data-processing inequality `discDiv_coverSum_le` and the log-sum inequality assume both
totals finite; at an infinite total they are not claimed. The pushforward forms need a countable
source with measurable points and finite measures, and `discDiv_map_section` needs both spaces
countable. No pointwise bound relating the mass of a point to the cover sum of its fiber is
stated. The chain rule for the divergence is proved only along a map with a section, with a
second table that charges every point and has finite total; the divergence chain rule along an
arbitrary map is not stated (the entropy chain rule `tsum_negMulLog_eq_map_add` is, along any
map). `discDiv_eq_top` is a sufficient condition for an infinite divergence, not a
characterisation. `discreteRelEntropy` is defined on any measurable space but reads only point
masses, so it is the relative entropy only on a countable space with measurable points. No
uncountable carrier is treated.

## Implementation notes

### The one inequality everything comes from

For `a ≥ 0`, `b > 0` and any real `u`,

    a·u + b ≤ (a·ln(a/b) − a + b) + b·e^u,

which is `klTerm`'s own nonnegativity read at the tilted second argument
`b·e^u` (`klReal_gibbs`). Two consequences, and they carry the file:

* **Divergence from a linear functional.** Summing the bound over the carrier
  at a nonnegative `u i` gives `discDiv_eq_top`: if the `μ`-average of `u`
  diverges while the `ν`-average of `e^u` stays finite, the divergence is `⊤`.
  No summability hypothesis is needed — every sum is an `ℝ≥0∞` `tsum`.
* **The log-sum inequality.** Taking `u = ln(A/B)` at the totals `A = Σ μ`,
  `B = Σ ν` makes the bound tight, which is `klTerm_tsum_le`:
  `klTerm (Σ μ) (Σ ν) ≤ Σ klTerm (μ i) (ν i)`. Applied fibrewise this is the
  data-processing inequality `discDiv_coverSum_le`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, ch. 2.
* S. Kullback, *Information Theory and Statistics*, Wiley, 1959.

## Tags

data-processing inequality, log-sum inequality, Kullback–Leibler divergence,
Gibbs inequality, coarse-graining, countable carrier, cover sum, pushforward, fiber

-/

@[expose] public section

section

open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### The cover sum: the fiber-sum table of a many-to-one map -/

section Cover

variable {α β : Type*}

/-- The pushforward mass of a point under a many-to-one map: the cover sum over
its fiber. -/
noncomputable def coverSum (Q : α → ℝ≥0∞) (f : α → β) (b : β) : ℝ≥0∞ :=
  ∑' a : {x : α // f x = b}, Q a

end Cover

end InformationTheory

end
section

open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

variable {ι : Type*} {α : Type*} {β : Type*}

/-! ### The integrand, and the variational bound it satisfies -/

/-- The integrand as a single `ENNReal.ofReal`, with no case split: at `a = 0`
the real expression is `b`, which is what the definition's first branch
returns. -/
theorem klTerm_eq_ofReal {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    klTerm a b = ENNReal.ofReal (a * Real.log (a / b) - a + b) := by
  rcases ha.eq_or_lt with h | h
  · rw [klTerm_of_nonpos (le_of_eq h.symm), ← h, zero_mul, sub_zero, zero_add]
  · exact klTerm_of_pos h hb

/-- The integrand is nonnegative as a real number, at a nonnegative numerator
and a positive denominator. -/
theorem klReal_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, sub_zero, zero_add]
    exact hb.le
  · exact sub_add_nonneg_of_pos h hb

/-- The divergence integrand in closed form wherever it is finite: for `a, b ≥ 0` with `b > 0`
whenever `a > 0`, `klTerm a b = ofReal (a·ln(a/b) − a + b)`, and the real number is
nonnegative. -/
theorem klTerm_eq_ofReal_of_pos_imp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b) :
    klTerm a b = ENNReal.ofReal (a * Real.log (a / b) - a + b) ∧
      0 ≤ a * Real.log (a / b) - a + b := by
  rcases ha.eq_or_lt with h | h
  · subst h
    refine ⟨?_, by simpa using hb⟩
    rw [klTerm_of_nonpos le_rfl]
    simp
  · exact ⟨klTerm_eq_ofReal ha (hab h), klReal_nonneg ha (hab h)⟩

/-- For nonnegative tables `q` and `β` on a finite type with equal sums, `β` positive
wherever `q` is, the sum of the integrands `klTerm (q i) (β i)` is `Σ_i q_i·log(q_i / β_i)`. -/
theorem sum_klTerm_eq_ofReal_sum_mul_log {ι : Type*} [Fintype ι]
    {q β : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (hβ : ∀ i, 0 ≤ β i) (hqβ : ∀ i, 0 < q i → 0 < β i)
    (hsum : ∑ i, q i = ∑ i, β i) :
    ∑ i, InformationTheory.klTerm (q i) (β i) =
      ENNReal.ofReal (∑ i, q i * Real.log (q i / β i)) := by
  have h i := InformationTheory.klTerm_eq_ofReal_of_pos_imp (hq i) (hβ i) (hqβ i)
  rw [Finset.sum_congr rfl fun i _ => (h i).1,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => (h i).2]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum]
  ring

/-- **The variational bound.** The integrand dominates every affine functional `a·u` up to the
exponential moment `b·e^u` it costs. This is the integrand's own nonnegativity, read at the tilted
denominator `b·e^u`. The log-sum inequality below comes from the choice `u = ln(A/B)` at the two
totals `A` and `B`. Here `a ≥ 0`, `b > 0` and `u` is any real. -/
theorem klReal_gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u : ℝ) :
    a * u + b ≤ (a * Real.log (a / b) - a + b) + b * Real.exp u := by
  have hbe : 0 < b * Real.exp u := mul_pos hb (Real.exp_pos u)
  have hkey : 0 ≤ a * Real.log (a / (b * Real.exp u)) - a + b * Real.exp u :=
    klReal_nonneg ha hbe
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0] at hkey ⊢
    rw [zero_mul, zero_mul, sub_zero, zero_add]
    linarith [hbe]
  · have hlog : Real.log (a / (b * Real.exp u)) = Real.log (a / b) - u := by
      rw [Real.log_div h0.ne' hbe.ne', Real.log_mul hb.ne' (Real.exp_ne_zero u),
        Real.log_exp, Real.log_div h0.ne' hb.ne']
      ring
    rw [hlog] at hkey
    nlinarith [hkey]

/-- **The variational bound in `ℝ≥0∞`**, at either sign of `u`. The tilt term `a·(−u)` is the cost
of a negative `u`; at `u ≥ 0` it vanishes. Here `a, b ≥ 0`. -/
theorem klTerm_gibbs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℝ) :
    ENNReal.ofReal (a * u) + ENNReal.ofReal b
      ≤ klTerm a b + ENNReal.ofReal (b * Real.exp u)
          + ENNReal.ofReal (a * (-u)) := by
  rcases hb.eq_or_lt with hb0 | hb0
  · rcases ha.eq_or_lt with ha0 | ha0
    · rw [← ha0, ← hb0, zero_mul, zero_mul, zero_mul]
      simp
    · rw [klTerm_of_pos_of_nonpos ha0 (le_of_eq hb0.symm)]
      simp
  · rw [klTerm_eq_ofReal ha hb0]
    have hkl : 0 ≤ a * Real.log (a / b) - a + b := klReal_nonneg ha hb0
    have hbe : 0 ≤ b * Real.exp u := mul_nonneg hb0.le (Real.exp_pos u).le
    have hreal : a * u + b ≤ (a * Real.log (a / b) - a + b) + b * Real.exp u :=
      klReal_gibbs ha hb0 u
    rcases le_or_gt 0 u with hu | hu
    · rw [ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonneg_of_nonpos ha (neg_nonpos.mpr hu)), add_zero,
        ← ENNReal.ofReal_add (mul_nonneg ha hu) hb0.le,
        ← ENNReal.ofReal_add hkl hbe]
      exact ENNReal.ofReal_le_ofReal hreal
    · rw [ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonneg_of_nonpos ha hu.le), zero_add,
        ← ENNReal.ofReal_add hkl hbe,
        ← ENNReal.ofReal_add (add_nonneg hkl hbe)
          (mul_nonneg ha (neg_nonneg.mpr hu.le))]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hreal])

/-- The variational bound at a nonnegative `u`, where the tilt term drops. Here `a, b ≥ 0`. -/
theorem klTerm_gibbs_of_nonneg {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) :
    ENNReal.ofReal (a * u) + ENNReal.ofReal b
      ≤ klTerm a b + ENNReal.ofReal (b * Real.exp u) := by
  have h := klTerm_gibbs ha hb u
  rwa [ENNReal.ofReal_eq_zero.mpr
    (mul_nonpos_of_nonneg_of_nonpos ha (neg_nonpos.mpr hu)), add_zero] at h

/-! ### The divergence of two countable mass tables -/

/-- **The divergence of two countable mass tables**, on the nonnegative integrand. Total: no
summability, integrability or support hypothesis enters the definition, and the value is `⊤` exactly
when the integrand's sum is. JUNK VALUE: an infinite mass of either table is read as `0`. -/
noncomputable def discDiv (μ ν : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i : ι, klTerm (μ i).toReal (ν i).toReal

/-- The divergence of a table from itself is `0`. -/
theorem discDiv_self_eq_zero (μ : ι → ℝ≥0∞) : discDiv μ μ = 0 := by
  rw [discDiv, ENNReal.tsum_eq_zero]
  exact fun i => klTerm_self_eq_zero ENNReal.toReal_nonneg

/-- Each pointwise term is at most the divergence, so the divergence dominates every
single-coordinate contribution. -/
theorem klTerm_le_discDiv (μ ν : ι → ℝ≥0∞) (i : ι) :
    klTerm (μ i).toReal (ν i).toReal ≤ discDiv μ ν :=
  ENNReal.le_tsum i

/-- The `ofReal`-of-`toReal` bookkeeping, once: for a table `μ` with finite entries and a real
family `c`, `Σ_i ofReal ((μ i).toReal · c i) = Σ_i μ i · ofReal (c i)`. -/
theorem tsum_ofReal_toReal_mul_eq (μ : ι → ℝ≥0∞) (hμ : ∀ i, μ i ≠ ⊤) (c : ι → ℝ) :
    ∑' i : ι, ENNReal.ofReal ((μ i).toReal * c i)
      = ∑' i : ι, μ i * ENNReal.ofReal (c i) :=
  tsum_congr fun i => by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hμ i)]

/-- For a table of finite total mass and a constant `c`, the terms `ofReal ((μ i).toReal * c)` sum
to `ofReal` of the total times `c`; at a negative `c` both sides are zero. -/
theorem tsum_ofReal_toReal_mul_const (μ : ι → ℝ≥0∞) (hμ : ∑' i : ι, μ i ≠ ⊤)
    (c : ℝ) :
    ∑' i : ι, ENNReal.ofReal ((μ i).toReal * c)
      = ENNReal.ofReal ((∑' i : ι, μ i).toReal * c) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [tsum_ofReal_toReal_mul_eq μ
      (fun i => ne_top_of_le_ne_top hμ (ENNReal.le_tsum i)) (fun _ => c),
      ENNReal.tsum_mul_right, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hμ]
  · have hnp : ∀ i : ι, (μ i).toReal * c ≤ 0 := fun _ =>
      mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hc.le
    rw [tsum_congr fun i => ENNReal.ofReal_eq_zero.mpr (hnp i), tsum_zero,
      eq_comm, ENNReal.ofReal_eq_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hc.le

/-- For a table with no infinite entry, summing the real parts and returning to
`ℝ≥0∞` recovers the original sum. -/
theorem tsum_ofReal_toReal (ν : ι → ℝ≥0∞) (hν : ∀ i, ν i ≠ ⊤) :
    ∑' i : ι, ENNReal.ofReal (ν i).toReal = ∑' i : ι, ν i :=
  tsum_congr fun i => ENNReal.ofReal_toReal (hν i)

/-- **The variational bound, summed** at a carrier-dependent nonnegative
functional. -/
theorem discDiv_gibbs_tsum (μ ν : ι → ℝ≥0∞) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑' i : ι, ENNReal.ofReal ((μ i).toReal * u i))
        + ∑' i : ι, ENNReal.ofReal (ν i).toReal
      ≤ discDiv μ ν + ∑' i : ι, ENNReal.ofReal ((ν i).toReal * Real.exp (u i)) := by
  rw [← ENNReal.tsum_add, discDiv, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun i =>
    klTerm_gibbs_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hu i)

/-- **The variational bound, summed** at a constant functional and evaluated at the two totals. Here
both totals are finite. -/
theorem discDiv_gibbs_const (μ ν : ι → ℝ≥0∞) (hμ : ∑' i : ι, μ i ≠ ⊤)
    (hν : ∑' i : ι, ν i ≠ ⊤) (u : ℝ) :
    ENNReal.ofReal ((∑' i : ι, μ i).toReal * u) + (∑' i : ι, ν i)
      ≤ discDiv μ ν + ENNReal.ofReal ((∑' i : ι, ν i).toReal * Real.exp u)
          + ENNReal.ofReal ((∑' i : ι, μ i).toReal * (-u)) := by
  have hterm : ∀ i : ι,
      ENNReal.ofReal ((μ i).toReal * u) + ENNReal.ofReal (ν i).toReal
        ≤ klTerm (μ i).toReal (ν i).toReal
            + ENNReal.ofReal ((ν i).toReal * Real.exp u)
            + ENNReal.ofReal ((μ i).toReal * (-u)) := fun i =>
    klTerm_gibbs ENNReal.toReal_nonneg ENNReal.toReal_nonneg u
  have hsum := ENNReal.tsum_le_tsum hterm
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_add,
    tsum_ofReal_toReal_mul_const μ hμ u,
    tsum_ofReal_toReal ν (fun i => ne_top_of_le_ne_top hν (ENNReal.le_tsum i)),
    tsum_ofReal_toReal_mul_const ν hν (Real.exp u),
    tsum_ofReal_toReal_mul_const μ hμ (-u)] at hsum
  exact hsum

/-- **The divergence criterion.** If the first table's average of a nonnegative functional `u`
diverges while the second table's average of `e^u` stays finite, the divergence is `⊤`. No
summability is assumed beyond the two averages. Here the entries of both tables are finite. -/
theorem discDiv_eq_top (μ ν : ι → ℝ≥0∞) (hμ : ∀ i, μ i ≠ ⊤) (hν : ∀ i, ν i ≠ ⊤)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hdiv : ∑' i : ι, μ i * ENNReal.ofReal (u i) = ⊤)
    (hfin : ∑' i : ι, ν i * ENNReal.ofReal (Real.exp (u i)) ≠ ⊤) :
    discDiv μ ν = ⊤ := by
  have h := discDiv_gibbs_tsum μ ν hu
  rw [tsum_ofReal_toReal_mul_eq μ hμ u, hdiv,
    tsum_ofReal_toReal_mul_eq ν hν (fun i => Real.exp (u i)),
    top_add, top_le_iff] at h
  rcases ENNReal.add_eq_top.mp h with h1 | h1
  · exact h1
  · exact absurd h1 hfin

/-! ### The log-sum inequality -/

/-- Cancellation of a finite common summand, in the `ofReal` letters. Here `x` and `y` are
nonnegative reals. -/
theorem ofReal_le_of_add_le {x y : ℝ} {D : ℝ≥0∞} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ENNReal.ofReal (x + y) ≤ D + ENNReal.ofReal y) :
    ENNReal.ofReal x ≤ D := by
  rw [ENNReal.ofReal_add hx hy] at h
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

/-- **The log-sum inequality at countable arity.** Aggregating the two tables before comparing them
can only lower the divergence. The two totals are finite: at `Σ μ = ⊤` the integrand's value at the
totals is a genuine indeterminate, and at `Σ ν = ⊤` the aggregated left-hand side is `⊤` by
convention while the right-hand side need not be. -/
theorem klTerm_tsum_le (μ ν : ι → ℝ≥0∞) (hμ : ∑' i : ι, μ i ≠ ⊤)
    (hν : ∑' i : ι, ν i ≠ ⊤) :
    klTerm (∑' i : ι, μ i).toReal (∑' i : ι, ν i).toReal ≤ discDiv μ ν := by
  have hμi : ∀ i : ι, μ i ≠ ⊤ := fun i => ne_top_of_le_ne_top hμ (ENNReal.le_tsum i)
  have hνi : ∀ i : ι, ν i ≠ ⊤ := fun i => ne_top_of_le_ne_top hν (ENNReal.le_tsum i)
  by_cases hA : (∑' i : ι, μ i) = 0
  · have hzero : ∀ i : ι, μ i = 0 := ENNReal.tsum_eq_zero.mp hA
    have hlhs : klTerm (∑' i : ι, μ i).toReal (∑' i : ι, ν i).toReal
        = ∑' i : ι, ν i := by
      rw [hA, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl, ENNReal.ofReal_toReal hν]
    have hrhs : discDiv μ ν = ∑' i : ι, ν i := by
      rw [discDiv]
      refine (tsum_congr fun i => ?_).trans (tsum_ofReal_toReal ν hνi)
      rw [hzero i, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl]
    rw [hlhs, hrhs]
  · by_cases hB : (∑' i : ι, ν i) = 0
    · have hzero : ∀ i : ι, ν i = 0 := ENNReal.tsum_eq_zero.mp hB
      obtain ⟨i, hi⟩ : ∃ i : ι, μ i ≠ 0 := by
        by_contra hcon
        exact hA (ENNReal.tsum_eq_zero.mpr fun i => not_not.mp (not_exists.mp hcon i))
      have htop : discDiv μ ν = ⊤ := by
        refine le_antisymm le_top ?_
        have := klTerm_le_discDiv μ ν i
        rwa [hzero i, ENNReal.toReal_zero,
          klTerm_of_pos_of_nonpos (ENNReal.toReal_pos hi (hμi i)) le_rfl] at this
      rw [htop]
      exact le_top
    · set A : ℝ := (∑' i : ι, μ i).toReal with hAdef
      set B : ℝ := (∑' i : ι, ν i).toReal with hBdef
      have hApos : 0 < A := ENNReal.toReal_pos hA hμ
      have hBpos : 0 < B := ENNReal.toReal_pos hB hν
      set u : ℝ := Real.log (A / B) with hudef
      have hexp : B * Real.exp u = A := by
        rw [hudef, Real.exp_log (div_pos hApos hBpos)]
        field_simp
      have hkl : 0 ≤ A * u - A + B := klReal_nonneg hApos.le hBpos
      have hg := discDiv_gibbs_const μ ν hμ hν u
      rw [← hAdef, ← hBdef, hexp, ← ENNReal.ofReal_toReal hν, ← hBdef] at hg
      rw [klTerm_eq_ofReal hApos.le hBpos, ← hudef]
      rcases le_or_gt 0 u with hu | hu
      · rw [ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonneg_of_nonpos hApos.le (neg_nonpos.mpr hu)),
          add_zero] at hg
        refine ofReal_le_of_add_le hkl hApos.le ?_
        rw [show A * u - A + B + A = A * u + B by ring,
          ENNReal.ofReal_add (mul_nonneg hApos.le hu) hBpos.le]
        exact hg
      · rw [ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonneg_of_nonpos hApos.le hu.le), zero_add, add_assoc,
          ← ENNReal.ofReal_add hApos.le
            (mul_nonneg hApos.le (neg_nonneg.mpr hu.le))] at hg
        refine ofReal_le_of_add_le hkl
          (add_nonneg hApos.le (mul_nonneg hApos.le (neg_nonneg.mpr hu.le))) ?_
        rw [show A * u - A + B + (A + A * (-u)) = B by ring]
        exact hg

/-! ### Coarse-graining -/

/-- **The regrouping identity.** Any functional of the coarse label averages
the same against the coarse-grained table — the fiber sum
`InformationTheory.coverSum` — as against the original. -/
theorem tsum_coverSum_mul (μ : α → ℝ≥0∞) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b : β, coverSum μ f b * g b = ∑' a : α, μ a * g (f a) := by
  have hstep : ∀ b : β, coverSum μ f b * g b
      = ∑' a : {x : α // f x = b}, μ a * g (f a) := by
    intro b
    rw [coverSum, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by rw [a.2]
  rw [tsum_congr hstep, ← ENNReal.tsum_sigma' (fun p : (b : β) × {x : α // f x = b} =>
    μ p.2 * g (f p.2))]
  exact Equiv.tsum_eq (Equiv.sigmaFiberEquiv f) fun a => μ a * g (f a)

/-- Coarse-graining preserves the total mass. -/
theorem tsum_coverSum (μ : α → ℝ≥0∞) (f : α → β) :
    ∑' b : β, coverSum μ f b = ∑' a : α, μ a := by
  have h := tsum_coverSum_mul μ f (fun _ => 1)
  simpa using h

/-- Each fiber carries at most the whole mass. -/
theorem coverSum_le_tsum (μ : α → ℝ≥0∞) (f : α → β) (b : β) :
    coverSum μ f b ≤ ∑' a : α, μ a := by
  rw [← tsum_coverSum μ f]
  exact ENNReal.le_tsum b

/-- **The data-processing inequality.** Coarse-graining the carrier along any map cannot increase
the divergence: the divergence of the fiber totals is at most the divergence of the tables
themselves. The two totals are finite. -/
theorem discDiv_coverSum_le (f : α → β) (μ ν : α → ℝ≥0∞)
    (hμ : ∑' a : α, μ a ≠ ⊤) (hν : ∑' a : α, ν a ≠ ⊤) :
    discDiv (coverSum μ f) (coverSum ν f) ≤ discDiv μ ν := by
  have hfibre : ∀ b : β,
      klTerm (coverSum μ f b).toReal (coverSum ν f b).toReal
        ≤ ∑' a : {x : α // f x = b}, klTerm (μ a).toReal (ν a).toReal := by
    intro b
    exact klTerm_tsum_le (fun a : {x : α // f x = b} => μ a)
      (fun a : {x : α // f x = b} => ν a)
      (ne_top_of_le_ne_top hμ (coverSum_le_tsum μ f b))
      (ne_top_of_le_ne_top hν (coverSum_le_tsum ν f b))
  calc discDiv (coverSum μ f) (coverSum ν f)
      ≤ ∑' b : β, ∑' a : {x : α // f x = b}, klTerm (μ a).toReal (ν a).toReal :=
        ENNReal.tsum_le_tsum hfibre
    _ = discDiv μ ν := by
        rw [discDiv, ← ENNReal.tsum_sigma'
          (fun p : (b : β) × {x : α // f x = b} => klTerm (μ p.2).toReal (ν p.2).toReal)]
        exact Equiv.tsum_eq (Equiv.sigmaFiberEquiv f)
          fun a => klTerm (μ a).toReal (ν a).toReal

open MeasureTheory in
/-- **The point mass of a pushforward is a fiber sum**: on a countable space with measurable
points, the mass `f_* μ` gives a point is the sum of the masses `μ` gives the points of its
fiber. -/
theorem map_singleton_eq_coverSum {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (f : α → β) (μ : MeasureTheory.Measure α) (b : β) : (MeasureTheory.Measure.map f μ : Set β →
    ENNReal)
    {b} = InformationTheory.coverSum (fun a ↦ (μ : Set α → ENNReal) {a}) f b := by
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton b)]
  exact (tsum_measure_preimage_singleton (Set.to_countable (f ⁻¹' {b})) (f := id)
    fun _ _ => measurableSet_singleton _).symm

open MeasureTheory in
/-- On a countable space with measurable points, the point masses of a measure sum to its total
mass. -/
theorem tsum_measure_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : MeasureTheory.Measure α) : ∑' (a : α), (μ : Set α → ENNReal)
    {a} = (μ : Set α → ENNReal) Set.univ := by
  rw [← Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ]
  exact tsum_congr fun a => (Set.indicator_of_mem (Set.mem_univ a) (fun x => μ {x})).symm

open MeasureTheory in
/-- **The data-processing inequality for pushforward measures**: on a countable space with
measurable points, pushing two finite measures forward along any map cannot increase the
divergence of their point-mass tables. -/
theorem discDiv_map_le {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (f : α → β) (μ ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] : (InformationTheory.discDiv (fun b ↦
    (MeasureTheory.Measure.map
    f μ : Set β → ENNReal) {b}) fun b ↦ (MeasureTheory.Measure.map f ν : Set β → ENNReal) {b}) ≤
    InformationTheory.discDiv (fun a ↦ (μ : Set α → ENNReal) {a}) fun a ↦ (ν :
    Set α → ENNReal) {a} := by
  have hμ : ∑' a, μ {a} ≠ ⊤ := by rw [tsum_measure_singleton]; exact measure_ne_top μ _
  have hν : ∑' a, ν {a} ≠ ⊤ := by rw [tsum_measure_singleton]; exact measure_ne_top ν _
  have hμf : (fun b => Measure.map f μ {b}) = coverSum (fun a => μ {a}) f :=
    funext (map_singleton_eq_coverSum f μ)
  have hνf : (fun b => Measure.map f ν {b}) = coverSum (fun a => ν {a}) f :=
    funext (map_singleton_eq_coverSum f ν)
  rw [hμf, hνf]
  exact discDiv_coverSum_le f _ _ hμ hν

open MeasureTheory in
/-- **The per-point chain rule.** Adding mass `r` to the second argument of the integrand trades
the added mass for the log-ratio of the two second arguments:
`klTerm p m + r = klTerm p (m + r) + p·(−ln(m/(m + r)))`, at `p ≥ 0`, `m > 0`, `r ≥ 0`. -/
theorem klTerm_add_eq {p m r : ℝ} (hp : (0 : ℝ) ≤ p) (hm : (0 : ℝ) < m)
    (hr : (0 : ℝ) ≤ r) : InformationTheory.klTerm p m + ENNReal.ofReal r =
    InformationTheory.klTerm p (m + r) + ENNReal.ofReal p * ENNReal.ofReal
    (-Real.log (m / (m + r))) := by
  have hmr : 0 < m + r := by linarith
  have hlog : 0 ≤ -Real.log (m / (m + r)) := by
    rw [neg_nonneg]
    exact Real.log_nonpos (div_nonneg hm.le hmr.le) ((div_le_one hmr).2 (by linarith))
  rw [klTerm_eq_ofReal hp hm, klTerm_eq_ofReal hp hmr, ← ENNReal.ofReal_mul hp,
    ← ENNReal.ofReal_add (klReal_nonneg hp hm) hr,
    ← ENNReal.ofReal_add (klReal_nonneg hp hmr) (mul_nonneg hp hlog)]
  congr 1
  rcases hp.eq_or_lt with h | h
  · rw [← h]
    ring
  · rw [Real.log_div h.ne' hm.ne', Real.log_div h.ne' hmr.ne', Real.log_div hm.ne' hmr.ne']
    ring

open MeasureTheory in
/-- **The chain rule for a map with a section, as tables.** Let `g` be a section of `f`
(`f ∘ g = id`), `a` a table with finite entries on the base and `ν` a strictly positive table of
finite total mass on the cover. Pushing `a` forward along `g` and comparing with `ν` costs the
comparison of `a` with the fiber totals of `ν`, plus the `a`-average of the surprise of `g x`
inside its fiber, `−ln(ν(g x) / Σ_{f y = x} ν y)`. -/
theorem discDiv_coverSum_section {α : Type*} {β : Type*} {f : β → α} {g : α → β}
    (hfg : ∀ (x : α), f (g x) = x) (a : α → ENNReal) (ν : β → ENNReal) (ha : ∀ (x : α), a x ≠ ⊤)
    (hν0 : ∀ (y : β), ν y ≠ (0 : ENNReal)) (hν : ∑' (y : β), ν y ≠ ⊤) :
    InformationTheory.discDiv (InformationTheory.coverSum a
    g) ν = InformationTheory.discDiv a
    (InformationTheory.coverSum ν f) + ∑' (x : α), a x * ENNReal.ofReal (-Real.log
    ((ν (g x)).toReal / (InformationTheory.coverSum ν f x).toReal)) := by
  classical
  have hginj : Function.Injective g := fun x y h => by rw [← hfg x, h, hfg y]
  have hνt : ∀ y, ν y ≠ ⊤ := fun y => ne_top_of_le_ne_top hν (ENNReal.le_tsum y)
  -- the pushforward along the section
  have hcov_g : ∀ x, coverSum a g (g x) = a x := by
    intro x
    unfold coverSum
    rw [tsum_eq_single (⟨x, rfl⟩ : {z // g z = g x}) fun y hy =>
      absurd (Subtype.ext (hginj y.2)) hy]
  have hcov_off : ∀ x (y : {y // f y = x}), y ≠ ⟨g x, hfg x⟩ → coverSum a g y.1 = 0 := by
    intro x y hy
    have hempty : IsEmpty {z // g z = y.1} := by
      refine ⟨fun z => hy (Subtype.ext ?_)⟩
      have h1 : f (g z.1) = x := by rw [z.2]; exact y.2
      rw [hfg] at h1
      rw [← z.2, h1]
    unfold coverSum
    exact tsum_empty
  -- the fiber remainder
  set rem : α → ℝ≥0∞ := fun x =>
    ∑' y : {y // f y = x},
      @ite _ (y = ⟨g x, hfg x⟩) (Classical.propDecidable _) 0 (ν y.1) with hrem
  have hcovν : ∀ x, coverSum ν f x = ν (g x) + rem x := fun x =>
    ENNReal.tsum_eq_add_tsum_ite (f := fun y : {y // f y = x} => ν y.1) ⟨g x, hfg x⟩
  have hremt : ∀ x, rem x ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top (ne_top_of_le_ne_top hν (coverSum_le_tsum ν f x))
      (le_add_self.trans_eq (hcovν x).symm)
  -- the divergence of the pushforward, fiber by fiber
  have hfibre : ∀ x, ∑' y : {y // f y = x}, klTerm (coverSum a g y.1).toReal (ν y.1).toReal =
      klTerm (a x).toReal (ν (g x)).toReal + rem x := by
    intro x
    rw [ENNReal.tsum_eq_add_tsum_ite (⟨g x, hfg x⟩ : {y // f y = x}), hcov_g x]
    congr 1
    refine tsum_congr fun y => ?_
    split_ifs with hy
    · rfl
    · rw [hcov_off x y hy, ENNReal.toReal_zero, klTerm_of_nonpos le_rfl,
        ENNReal.ofReal_toReal (hνt y.1)]
  have hpoint : ∀ x, klTerm (a x).toReal (ν (g x)).toReal + rem x =
      klTerm (a x).toReal (coverSum ν f x).toReal +
        a x * ENNReal.ofReal (-Real.log ((ν (g x)).toReal / (coverSum ν f x).toReal)) := by
    intro x
    have hm : 0 < (ν (g x)).toReal := ENNReal.toReal_pos (hν0 (g x)) (hνt (g x))
    have h := klTerm_add_eq (ENNReal.toReal_nonneg (a := a x)) hm
      (ENNReal.toReal_nonneg (a := rem x))
    rw [ENNReal.ofReal_toReal (hremt x), ENNReal.ofReal_toReal (ha x)] at h
    rw [hcovν x, ENNReal.toReal_add (hνt (g x)) (hremt x)]
    exact h
  calc discDiv (coverSum a g) ν
      = ∑' x, ∑' y : {y // f y = x}, klTerm (coverSum a g y.1).toReal (ν y.1).toReal := by
        rw [discDiv, ← ENNReal.tsum_sigma' (fun p : (x : α) × {y // f y = x} =>
          klTerm (coverSum a g p.2.1).toReal (ν p.2.1).toReal)]
        exact (Equiv.tsum_eq (Equiv.sigmaFiberEquiv f)
          fun y => klTerm (coverSum a g y).toReal (ν y).toReal).symm
    _ = ∑' x, (klTerm (a x).toReal (ν (g x)).toReal + rem x) := tsum_congr hfibre
    _ = ∑' x, (klTerm (a x).toReal (coverSum ν f x).toReal +
          a x * ENNReal.ofReal (-Real.log ((ν (g x)).toReal / (coverSum ν f x).toReal))) :=
        tsum_congr hpoint
    _ = _ := by rw [ENNReal.tsum_add, discDiv]

open MeasureTheory in
/-- **The chain rule for a map with a section, as measures.** On countable spaces with measurable
points, for `g` a section of `f`, a finite measure `ν` on the base and a finite measure `μ` on the
cover charging every point:
`KL(g_* ν ‖ μ) = KL(ν ‖ f_* μ) + Σ_x ν{x}·(−ln(μ{g x} / (f_* μ){x}))`. -/
theorem discDiv_map_section {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [Countable β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] {f : β → α} {g : α → β} (hfg : ∀ (x : α), f (g x) = x)
    (ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure ν] (μ : MeasureTheory.Measure β)
    [MeasureTheory.IsFiniteMeasure μ] (hμ : ∀ (y : β), (μ : Set β → ENNReal) {y} ≠ (0 : ENNReal)) :
    (InformationTheory.discDiv (fun y ↦ (MeasureTheory.Measure.map g ν : Set β
    → ENNReal) {y}) fun y ↦ (μ : Set β → ENNReal) {y}) =
    (InformationTheory.discDiv (fun x ↦ (ν : Set α → ENNReal) {x}) fun x ↦
    (MeasureTheory.Measure.map
    f μ : Set α → ENNReal) {x}) + ∑' (x : α), (ν : Set α → ENNReal) {x} * ENNReal.ofReal (-Real.log
    (((μ : Set β → ENNReal) {g x}).toReal / ((MeasureTheory.Measure.map f μ : Set α → ENNReal)
    {x}).toReal)) := by
  have htot : ∑' y, μ {y} ≠ ⊤ := by rw [tsum_measure_singleton]; exact measure_ne_top μ _
  simp only [map_singleton_eq_coverSum g ν, map_singleton_eq_coverSum f μ]
  exact discDiv_coverSum_section hfg (fun x => ν {x}) (fun y => μ {y})
    (fun x => measure_ne_top ν _) hμ htot

open MeasureTheory in
/-- **A point charged finitely by the first table and not by the second makes the divergence
infinite.** -/
theorem discDiv_eq_top_of_ne_zero_of_eq_zero {ι : Type*} (μ ν : ι → ENNReal) (i : ι)
    (hμ : μ i ≠ (0 : ENNReal)) (hμt : μ i ≠ ⊤) (hν : ν i = (0 : ENNReal)) :
    InformationTheory.discDiv μ ν = ⊤ := by
  have h := klTerm_le_discDiv μ ν i
  rwa [hν, ENNReal.toReal_zero, klTerm_of_pos_of_nonpos (ENNReal.toReal_pos hμ hμt) le_rfl,
    top_le_iff] at h

open MeasureTheory in
/-- **Splitting the divergence along a log-linear comparison**: the integrands of `x` against `y`
sum to those of `x` against `z`, plus `Σ x·L`, plus the missing mass `1 − Σ z`. Here `x`, `y`, `z`
and `L` are real tables, `x ≥ 0`, `y > 0` with sum one, `z ≥ 0` is summable with total at most one
and positive where `x` is, `ln z − ln y = L` where `x > 0`, and `x·L` is summable with `Σ x·L ≥ 0`.
-/
theorem tsum_klTerm_eq_add {T : Type*} {x y z L : T → ℝ}
    (hx : ∀ (t : T), (0 : ℝ) ≤ x t) (hy : ∀ (t : T), (0 : ℝ) < y t) (hys : HasSum y (1 : ℝ))
    (hz : ∀ (t : T), (0 : ℝ) ≤ z t) (hzs : Summable z) (hz1 : ∑' (t : T), z t ≤ (1 : ℝ))
    (hxz : ∀ (t : T), (0 : ℝ) < x t → (0 : ℝ) < z t)
    (hL : ∀ (t : T), (0 : ℝ) < x t → Real.log (z t) - Real.log (y t) = L t)
    (hxL : Summable fun t ↦ x t * L t) (hS : (0 : ℝ) ≤ ∑' (t : T), x t * L t) : ∑' (t : T),
    InformationTheory.klTerm (x t) (y t) = ∑' (t : T),
    InformationTheory.klTerm (x t) (z t) + ENNReal.ofReal (∑' (t : T), x t *
    L t) + ENNReal.ofReal ((1 : ℝ) - ∑' (t : T), z t) := by
  set k : T → ℝ := fun t => x t * Real.log (x t / y t) - x t + y t with hkdef
  set k1 : T → ℝ := fun t => x t * Real.log (x t / z t) - x t + z t with hk1def
  have hk : ∀ t, klTerm (x t) (y t) = ENNReal.ofReal (k t) := fun t =>
    InformationTheory.klTerm_eq_ofReal (hx t) (hy t)
  have hk1 : ∀ t, klTerm (x t) (z t) = ENNReal.ofReal (k1 t) := by
    intro t
    rcases (hx t).eq_or_lt with h | h
    · rw [klTerm_of_nonpos h.symm.le]
      simp [k1, ← h]
    · exact InformationTheory.klTerm_eq_ofReal (hx t) (hxz t h)
  have hk1nn : ∀ t, 0 ≤ k1 t := by
    intro t
    rcases (hx t).eq_or_lt with h | h
    · simp [k1, ← h, hz t]
    · exact InformationTheory.klReal_nonneg (hx t) (hxz t h)
  have hknn : ∀ t, 0 ≤ k t := fun t => InformationTheory.klReal_nonneg (hx t) (hy t)
  have hsplit : ∀ t, k t = k1 t + x t * L t + (y t - z t) := by
    intro t
    rcases (hx t).eq_or_lt with h | h
    · simp [k, k1, ← h]
    · have hz' := hxz t h
      rw [← hL t h]
      simp only [k, k1]
      rw [Real.log_div h.ne' (hy t).ne', Real.log_div h.ne' hz'.ne']
      ring
  simp only [hk, hk1]
  by_cases hs1 : Summable k1
  · have hs : Summable k :=
      ((hs1.add hxL).add (hys.summable.sub hzs)).congr fun t => (hsplit t).symm
    rw [← ENNReal.ofReal_tsum_of_nonneg hknn hs, ← ENNReal.ofReal_tsum_of_nonneg hk1nn hs1,
      ← ENNReal.ofReal_add (tsum_nonneg hk1nn) hS,
      ← ENNReal.ofReal_add (add_nonneg (tsum_nonneg hk1nn) hS) (sub_nonneg.2 hz1)]
    congr 1
    rw [tsum_congr hsplit, (hs1.add hxL).tsum_add (hys.summable.sub hzs),
      hs1.tsum_add hxL, hys.summable.tsum_sub hzs, hys.tsum_eq]
  · have hns : ¬ Summable k := fun hs =>
      hs1 (((hs.sub hxL).sub (hys.summable.sub hzs)).congr fun t => by rw [hsplit t]; ring)
    have htop : ∀ f : T → ℝ, (∀ t, 0 ≤ f t) → ¬ Summable f →
        ∑' t, ENNReal.ofReal (f t) = ⊤ := by
      intro f hf hnf
      by_contra hne
      exact hnf ((ENNReal.summable_toReal hne).congr fun t => ENNReal.toReal_ofReal (hf t))
    rw [htop k hknn hns, htop k1 hk1nn hs1, top_add, top_add]

open MeasureTheory in
/-- **The chain rule for the entropy of a countable law along a map.** For a probability law `μ`
on a countable set and any map `f`, the entropy of `μ` is the entropy of `f_* μ` plus the
conditional entropy `Σ_a μ{a}·(−ln(μ{a} / (f_* μ){f a}))`, an identity in `[0, ∞]`. -/
theorem tsum_negMulLog_eq_map_add {α : Type*} {β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable α] [Countable β] [DiscreteMeasurableSpace α]
    [MeasurableSingletonClass β] (f : α → β) (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ] : ∑' (a : α), ENNReal.ofReal ((μ : Set α → ENNReal)
    {a}).toReal.negMulLog =
      ∑' (b : β), ENNReal.ofReal ((MeasureTheory.Measure.map f μ : Set β → ENNReal)
    {b}).toReal.negMulLog + ∑' (a : α), (μ : Set α → ENNReal) {a} * ENNReal.ofReal (-Real.log (((μ :
    Set α → ENNReal) {a}).toReal / ((MeasureTheory.Measure.map f μ : Set β → ENNReal) {f
    a}).toReal)) := by
  have hf : Measurable f := Measurable.of_discrete
  have : IsProbabilityMeasure (Measure.map f μ) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hle : ∀ a, μ {a} ≤ Measure.map f μ {f a} := fun a => by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    exact measure_mono (Set.singleton_subset_iff.2 rfl)
  have hone : ∀ b, (Measure.map f μ {b}).toReal ≤ 1 := fun b => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Measure.map f μ))
  have hterm : ∀ a, ENNReal.ofReal (Real.negMulLog (μ {a}).toReal) =
      μ {a} * ENNReal.ofReal (-Real.log (Measure.map f μ {f a}).toReal) +
        μ {a} * ENNReal.ofReal (-Real.log ((μ {a}).toReal /
          (Measure.map f μ {f a}).toReal)) := fun a => by
    by_cases hx : μ {a} = 0
    · simp [hx]
    have hx0 : 0 < (μ {a}).toReal := ENNReal.toReal_pos hx (measure_ne_top μ _)
    have hxy : (μ {a}).toReal ≤ (Measure.map f μ {f a}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hle a)
    have hy0 : 0 < (Measure.map f μ {f a}).toReal := hx0.trans_le hxy
    have hA : 0 ≤ -Real.log (Measure.map f μ {f a}).toReal :=
      neg_nonneg.2 (Real.log_nonpos hy0.le (hone _))
    have hB : 0 ≤ -Real.log ((μ {a}).toReal / (Measure.map f μ {f a}).toReal) :=
      neg_nonneg.2 (Real.log_nonpos (div_nonneg hx0.le hy0.le) (div_le_one_of_le₀ hxy hy0.le))
    have hsplit : Real.negMulLog (μ {a}).toReal =
        (μ {a}).toReal * -Real.log (Measure.map f μ {f a}).toReal +
          (μ {a}).toReal * -Real.log ((μ {a}).toReal / (Measure.map f μ {f a}).toReal) := by
      rw [Real.negMulLog, Real.log_div hx0.ne' hy0.ne']
      ring
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg hx0.le hA) (mul_nonneg hx0.le hB),
      ENNReal.ofReal_mul hx0.le, ENNReal.ofReal_mul hx0.le, ENNReal.ofReal_toReal
        (measure_ne_top μ _)]
  rw [tsum_congr hterm, ENNReal.tsum_add]
  congr 1
  have hmap : ∑' a, μ {a} * ENNReal.ofReal (-Real.log (Measure.map f μ {f a}).toReal) =
      ∫⁻ b, ENNReal.ofReal (-Real.log (Measure.map f μ {b}).toReal) ∂(Measure.map f μ) := by
    rw [lintegral_map (measurable_of_countable _) hf, lintegral_countable']
    exact tsum_congr fun a => mul_comm _ _
  rw [hmap, lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [Real.negMulLog, neg_mul, ← mul_neg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

open MeasureTheory in
/-- **The relative entropy** `KL(Q ‖ P)` of two laws on a countable set: the total
divergence `InformationTheory.discDiv` of their point masses, in `ℝ≥0∞`. It is `⊤` when the
divergence is infinite, never a junk `0`; for probability laws the integrand's `− a + b` terms add
up to zero and it is `Σ_τ Q{τ} ln(Q{τ}/P{τ})` (a theorem not proved here). -/
noncomputable def discreteRelEntropy {T : Type*} [MeasurableSpace T]
    (Q P : MeasureTheory.Measure T) : ENNReal :=
  InformationTheory.discDiv (fun τ => Q {τ}) (fun τ => P {τ})

/-- Unfolding the relative entropy. -/
lemma discreteRelEntropy_eq {T : Type*} [MeasurableSpace T] (Q P : MeasureTheory.Measure T) :
    InformationTheory.discreteRelEntropy Q P =
    InformationTheory.discDiv (fun τ ↦ (Q : Set T → ENNReal) {τ}) fun τ ↦ (P :
    Set T → ENNReal) {τ} := rfl

/-- **The integrand at a proportional pair**: `klTerm (r·p) p = p·(r ln r − r + 1)` for `r, p ≥ 0`
(with `0 ln 0 = 0`). -/
lemma klTerm_mul_self {r p : ℝ} (hr : (0 : ℝ) ≤ r) (hp : (0 : ℝ) ≤ p) :
    InformationTheory.klTerm (r * p) p = ENNReal.ofReal (p * (r * Real.log r
    - r + (1 : ℝ))) := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp [InformationTheory.klTerm_of_nonpos]
  rcases hp.eq_or_lt with rfl | hp'
  · simp [InformationTheory.klTerm_of_nonpos]
  rw [InformationTheory.klTerm_of_pos (mul_pos hr' hp') hp', mul_div_cancel_right₀ r hp'.ne']
  congr 1
  ring

open MeasureTheory in
open scoped BigOperators in
/-- The mass of a class is the sum of the point masses in it. -/
lemma measure_preimage_singleton_eq_coverSum {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {ι : Type*} (μ : MeasureTheory.Measure T)
    (cls : T → ι) (c : ι) : (μ : Set T → ENNReal) (cls ⁻¹' {c}) =
    InformationTheory.coverSum (fun τ ↦ (μ : Set T → ENNReal) {τ}) cls c :=
  (tsum_measure_preimage_singleton (μ := μ) (f := (id : T → T)) (s := cls ⁻¹' {c})
      (Set.to_countable _) fun _ _ => measurableSet_singleton _).symm

open MeasureTheory in
open Filter Topology in
/-- **The relative entropy is finite on a finite set** against a base charging every outcome. Here
the base is a finite measure. -/
theorem discreteRelEntropy_ne_top_of_finite {T : Type*} [MeasurableSpace T] [Finite T]
    (P : MeasureTheory.Measure T) [MeasureTheory.IsFiniteMeasure P]
    (hP : ∀ (τ : T), (P : Set T → ENNReal) {τ} ≠ (0 : ENNReal)) (Q : MeasureTheory.Measure T) :
    InformationTheory.discreteRelEntropy Q P ≠ ⊤ := by
  have := Fintype.ofFinite T
  rw [discreteRelEntropy_eq, InformationTheory.discDiv, tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun τ _ => ?_
  have hp : 0 < (P {τ}).toReal := ENNReal.toReal_pos (hP τ) (measure_ne_top P _)
  unfold InformationTheory.klTerm
  split_ifs with h1 h2
  · exact ENNReal.ofReal_ne_top
  · exact absurd h2 (not_le.2 hp)
  · exact ENNReal.ofReal_ne_top

/-- The relative entropy of a law from itself is `0`. -/
@[simp]
lemma discreteRelEntropy_self {T : Type*} [MeasurableSpace T]
    (P : MeasureTheory.Measure T) : InformationTheory.discreteRelEntropy P
    P = (0 : ENNReal) :=
  InformationTheory.discDiv_self_eq_zero _

end InformationTheory

end

namespace MeasureTheory

open scoped BigOperators ENNReal

/-- **Masses proportional to a function on an event are that function over its total.** On a
countable space with measurable singletons, a probability measure whose mass at `t` is
`g(t)/K` on an event `p` (for some `K > 0`) and `0` off it gives `t ∈ p` the mass
`g(t) / Σ_{u ∈ p} g(u)`. -/
theorem measure_singleton_eq_div_tsum_of_eq_ofReal_div {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ : Measure T) [IsProbabilityMeasure μ]
    (p : T → Prop) [DecidablePred p] (g : T → ℝ) {K : ℝ} (hK : 0 < K)
    (h : ∀ t, μ {t} = if p t then ENNReal.ofReal (g t / K) else 0) (t : T) :
    μ {t} = if p t then
        ENNReal.ofReal (g t) / ∑' u, (if p u then ENNReal.ofReal (g u) else 0)
      else 0 := by
  have hK0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK).ne'
  have hsum : ∑' u, (if p u then ENNReal.ofReal (g u) else 0) = ENNReal.ofReal K := by
    have h1 := InformationTheory.tsum_measure_singleton μ
    rw [measure_univ] at h1
    have h2 : ∑' u, μ {u} =
        (∑' u, (if p u then ENNReal.ofReal (g u) else 0)) / ENNReal.ofReal K := by
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u => ?_
      rw [h u]
      split_ifs
      · rw [ENNReal.ofReal_div_of_pos hK, ENNReal.div_eq_inv_mul]
      · rw [mul_zero]
    rw [h2] at h1
    exact (ENNReal.div_eq_one_iff hK0 ENNReal.ofReal_ne_top).1 h1
  rw [h t, hsum]
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos hK]
  · rfl

end MeasureTheory

namespace InformationTheory

/-- **Size-restricted regrouping along a size-keeping map**: if `size (f x) = size' x` for every
`x`, the fibre sums of a table `w` over the images of size `n` add up to the sum of `w` over the
points of size `n`. -/
theorem tsum_ite_coverSum_of_comp_eq {α : Type*} {β : Type*} {f : α → β} {size : β → ℕ}
    {size' : α → ℕ} (hf : ∀ (x : α), size (f x) = size' x) (w : α → ENNReal) (n : ℕ) : (∑' (y : β),
    if size y = n then InformationTheory.coverSum w f y else (0 : ENNReal)) = ∑' (x : α), if size' x
    = n then w x else (0 : ENNReal) := by
  rw [← tsum_coverSum (fun x => if size' x = n then w x else 0) f]
  refine tsum_congr fun y => ?_
  unfold coverSum
  split_ifs with hy
  · exact tsum_congr fun a => (if_pos (by rw [← hf, a.2, hy])).symm
  · exact (ENNReal.tsum_eq_zero.mpr fun a => if_neg (by rw [← hf, a.2]; exact hy)).symm

end InformationTheory
