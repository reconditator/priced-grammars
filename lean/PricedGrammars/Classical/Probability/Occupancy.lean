/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.McDiarmid

/-!
# Occupancy under independent, non-identically distributed draws

Finitely many independent draws `ω i`, `i : ι`, are taken from a countable set `T`, draw `i`
distributed according to its own probability law `μ i` (the laws need not be equal). The
**distinct count** of a sample `ω : ι → T` is `(Set.range ω).ncard`, the number of values seen at
least once; the **occupancy event** of a value `x` is `{ω | ∃ i, ω i = x}`; and
`∑ i, μ i {x}` is the expected number of draws landing on `x`. This module proves the classical
occupancy facts for this urn scheme with unequal, unordered urn laws: the occupancy identity for
the mean distinct count, two-sided bounds on it, the variance bound `Var ≤ 𝔼` and concentration.
It states them first for an arbitrary finite index type, then reads them for `n` draws indexed by
`Fin n` through the distinct count `distinctCount` and the hit profile `hits`, and adds an
i.i.d. corollary and a refinement for draws from a finite family of laws.

## Main definitions

* `ProbabilityTheory.Occupancy.distinctCount` — the number of values a sample `ω : Fin n → T` takes
  at least once,
  `(Set.range ω).ncard`.
* `ProbabilityTheory.Occupancy.hits` — the hit profile `hits μ τ = ∑ i, μ i {τ}`, the expected
  number of draws
  landing on `τ`.

## Main results

The general statements, for draws indexed by any finite type `ι`:

* `ProbabilityTheory.measure_pi_setOf_exists_eq` — the occupancy probability
  `1 - ∏ i, (1 - μ i {x})`; `ProbabilityTheory.measure_pi_setOf_exists_eq_le_sum` — the union bound
  `≤ ∑ i, μ i {x}`; `ProbabilityTheory.ofReal_one_sub_exp_neg_one_le_measure_pi_setOf_exists_eq` —
  a value expected to be hit at least once is hit with probability at least `1 - e⁻¹`.
* `ProbabilityTheory.lintegral_ncard_range` — the occupancy identity
  `E[#range ω] = ∑' x, (1 - ∏ i, (1 - μ i {x}))`, for countable `T` with measurable points;
  `ProbabilityTheory.lintegral_ncard_range_inter` — the same for the values seen inside a set.
* `ProbabilityTheory.lintegral_ncard_range_le_tsum_min`,
  `ProbabilityTheory.lintegral_ncard_range_le_tsum_rpow` —
  `E[#range ω] ≤ ∑' x, min 1 (∑ i, μ i {x})` and, for `β ∈ (0, 1]`, `≤ ∑' x, (∑ i, μ i {x}) ^ β`;
  `ProbabilityTheory.ofReal_mul_encard_le_lintegral_ncard_range` — the lower bound
  `(1 - e⁻¹) · #{x | 1 ≤ ∑ i, μ i {x}} ≤ E[#range ω]`.
* `ProbabilityTheory.measure_pi_setOf_exists_eq_inter_le` — the occupancy events of two different
  values are negatively correlated; hence `ProbabilityTheory.lintegral_ncard_range_sq_le`,
  `E[U²] ≤ E[U] + E[U]²`, and `ProbabilityTheory.variance_ncard_range_le`, `Var[U] ≤ E[U]`.
* `ProbabilityTheory.abs_ncard_range_sub_ncard_range_update_le` — changing one draw changes the
  distinct count by at most one; `ProbabilityTheory.measure_abs_ncard_range_sub_integral_ge_le` —
  for `n` draws indexed by `Fin n`, `P(|U - E U| ≥ t) ≤ 2 · exp (-2 t² / n)`.
* `ProbabilityTheory.iIndepFun.lintegral_ncard_range`,
  `ProbabilityTheory.iIndepFun.lintegral_ncard_range_le_tsum_min`,
  `ProbabilityTheory.iIndepFun.variance_ncard_range_le` — the identity, the upper bound and the
  variance bound for independent random variables `X i : Ω → T` on any probability space.

Their reading on `n` draws indexed by `Fin n`, for countable `T` with measurable singletons and
probability laws `μ i`; the declarations carry the labels (a)–(d):

* **(a) The occupancy identity.** `𝔼[distinctCount] = ∑' τ, (1 - ∏ i, (1 - μ i {τ}))`
  (`ProbabilityTheory.Occupancy.lintegral_distinctCount`).
* **(b) Two-sided bounds.** `(1 - e⁻¹)·#{τ : hits μ τ ≥ 1} ≤ 𝔼[distinctCount]`
  (`ProbabilityTheory.Occupancy.mul_encard_le_lintegral_distinctCount`, the count read as an
  extended cardinal) and
  `𝔼[distinctCount] ≤ ∑' τ, (hits μ τ)^β` for every `β ∈ (0,1]`
  (`ProbabilityTheory.Occupancy.lintegral_distinctCount_le_tsum_rpow`); plus, when the `n` draws use
  only finitely
  many laws `law k`, `nₖ` draws each, the refinement
  `∑' τ, (hits μ τ)^β ≤ ∑ k, (nₖ)^β · ∑' τ, (law k {τ})^β`
  (`ProbabilityTheory.Occupancy.tsum_hits_rpow_le_sum_laws`, through the per-law split
  `ProbabilityTheory.Occupancy.hits_eq_sum_laws`
  and the finite subadditivity `ProbabilityTheory.Occupancy.rpow_sum_le_sum_rpow`).
* **(c) Second moment.** `Var ≤ 𝔼` for the distinct count, in real form
  (`ProbabilityTheory.Occupancy.variance_distinctCount_le`).
* **(d) Concentration.** `P(|U - 𝔼 U| ≥ t) ≤ 2e^{-2t²/n}` for `t > 0`
  (`ProbabilityTheory.Occupancy.measure_abs_sub_integral_distinctCount_ge_le`), the distinct count
  having unit
  bounded differences.
* **Corollaries.** `ProbabilityTheory.Occupancy.lintegral_distinctCount_le_sum_mult_rpow` — the
  refinement of (b)
  on the mean distinct count, for a family of laws `ν k` containing every draw law and
  multiplicities counting the draws at each entry;
  `ProbabilityTheory.Occupancy.lintegral_distinctCount_le_rpow_mul_tsum` — for `N` i.i.d. draws from
  one law
  `P` and `β ∈ (0,1]`, the mean distinct count is at most `N^β · ∑' τ, P{τ}^β`;
  `ProbabilityTheory.Occupancy.distinctCount_le` — the distinct count is at
  most `n`.
* `ProbabilityTheory.Occupancy.distinctCount_comp_le` — merging values through a map never
  raises the distinct count: `distinctCount (f ∘ ω) ≤ distinctCount ω` for every sample.
* Elementary pieces: `ENNReal.rpow_tsum_le_tsum_rpow` — `(Σ' i, f i)^β ≤ Σ' i, f i^β` in `ℝ≥0∞`
  for `0 < β ≤ 1`, the countable form of `ProbabilityTheory.Occupancy.rpow_sum_le_sum_rpow`;
  `ENNReal.tsum_indicator_one_eq_ncard`, `ENNReal.min_one_le_rpow`,
  `ENNReal.one_sub_add_le_mul_one_sub`, `MeasureTheory.measure_inter_le_mul_of_compl_inter_le`,
  `MeasureTheory.Measure.pi_eval_preimage_eq`.

## Modeling decisions

* **Product space.** The sample space is `ι → T` with `MeasureTheory.Measure.pi μ`, `ι` a
  `Fintype`; the random-variable statements transfer to it through
  `ProbabilityTheory.iIndepFun.map_fun_eq_pi_map`. The general statements index the draws by an
  arbitrary finite type; the concentration bound and the statements on `distinctCount` and `hits`
  use `Fin n`, the index type of the bounded-differences inequality
  `ProbabilityTheory.measure_abs_sub_integral_ge_le_of_unitDifferences` the concentration rests on.
  `distinctCount ω` is by definition `(Set.range ω).ncard`, so (a)–(d) are the general statements
  at `ι = Fin n`.
* **Countable outcomes.** The expectation statements assume `T` countable with measurable
  singletons, so every function of a sample is measurable and the distinct count is a countable sum
  of occupancy indicators. The single-value statements (occupancy probability, negative correlation)
  need measurable singletons only, and the marginal identity and the union bound not even that.
* **Laws fixed in advance.** Each law `μ i` is a probability measure given before sampling and
  does not depend on earlier draws; nothing else is assumed of the laws, and the caller supplies
  them.
* **Extended reals.** Means and bounds are `ℝ≥0∞`-valued, with the second moment computed by
  Tonelli; only the variance bounds and the concentration exponent are real. The concentration
  bound is a measure bound with the real tail inside `ENNReal.ofReal`.

## Scope

The number of draws is fixed and every bound is non-asymptotic. The lower and upper bounds on the
mean do not match; the mean is identified exactly only by the occupancy identity. The concentration
bound carries the number of draws in its exponent, so it is weak when the mean is small compared
with `√n`. The laws are fixed in advance: adaptive draws, whose law depends on earlier draws, are
not covered. Uncountable outcome spaces are not covered by the expectation statements.

## Implementation notes

* Measurability is never an obstruction for the expectation statements: `T` is countable with
  measurable singletons, so every occupancy event is a finite union of preimages of singletons.

## References

* N. L. Johnson and S. Kotz, *Urn Models and Their Application*, Wiley, 1977, chapter 3.
* S. Karlin, *Central limit theorems for certain infinite urn schemes*, J. Math. Mech. 17 (1967),
  373–401.
* A. Gnedin, B. Hansen and J. Pitman, *Notes on the occupancy problem with infinitely many boxes*,
  Probab. Surveys 4 (2007), 146–171, sections 1–2.
* D. Dubhashi and D. Ranjan, *Balls and bins: a study in negative dependence*, Random Structures
  Algorithms 13 (1998), 99–124.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Math. Soc. Lecture Note Series 141, Cambridge University Press, 1989, 148–188.

## Tags

occupancy, distinct count, hit profile, urn model, negative correlation, variance, concentration,
bounded differences
-/

@[expose] public section
section GeneralOccupancy

open MeasureTheory Set

open scoped ENNReal NNReal

namespace ENNReal

/-- The `tsum` of the indicator of a finite set is its cardinality. -/
theorem tsum_indicator_one_eq_ncard {α : Type*} {s : Set α} (hs : s.Finite) :
    ∑' x, s.indicator (1 : α → ℝ≥0∞) x = (s.ncard : ℝ≥0∞) := by
  classical
  rw [tsum_eq_sum (s := hs.toFinset)
    (fun x hx => Set.indicator_of_notMem (fun h => hx (hs.mem_toFinset.2 h)) _),
    Finset.sum_congr rfl (fun x hx => Set.indicator_of_mem (hs.mem_toFinset.1 hx) _)]
  simp [Set.ncard_eq_toFinset_card _ hs]

/-- `min 1 x ≤ x ^ β` for every `β ∈ (0, 1]`. -/
theorem min_one_le_rpow {x : ℝ≥0∞} {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    min 1 x ≤ x ^ β := by
  rcases le_total x 1 with h | h
  · calc min 1 x = x := min_eq_right h
      _ = x ^ (1 : ℝ) := (ENNReal.rpow_one x).symm
      _ ≤ x ^ β := ENNReal.rpow_le_rpow_of_exponent_ge h hβ1
  · calc min 1 x = 1 := min_eq_left h
      _ ≤ x ^ β := ENNReal.one_le_rpow h hβ0

/-- `1 - (p + q) ≤ (1 - p) * (1 - q)` for `p, q ≤ 1`, with truncated subtraction; no
`p + q ≤ 1` side condition is needed, since the left side vanishes otherwise. -/
theorem one_sub_add_le_mul_one_sub {p q : ℝ≥0∞} (hp : p ≤ 1) (hq : q ≤ 1) :
    1 - (p + q) ≤ (1 - p) * (1 - q) := by
  rcases le_total (p + q) 1 with h | h
  · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
    have hL : ((1 : ℝ≥0∞) - (p + q)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hR : ((1 : ℝ≥0∞) - p) * (1 - q) ≠ ⊤ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    refine (ENNReal.toReal_le_toReal hL hR).1 ?_
    rw [ENNReal.toReal_sub_of_le h ENNReal.one_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hp ENNReal.one_ne_top,
      ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top,
      ENNReal.toReal_add hpt hqt, ENNReal.toReal_one]
    nlinarith [ENNReal.toReal_nonneg (a := p), ENNReal.toReal_nonneg (a := q)]
  · rw [tsub_eq_zero_of_le h]
    exact zero_le

end ENNReal

namespace MeasureTheory

/-- Two events are negatively correlated as soon as their complements are positively correlated
(inclusion–exclusion), under a probability measure. -/
theorem measure_inter_le_mul_of_compl_inter_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : P (Aᶜ ∩ Bᶜ) ≤ P Aᶜ * P Bᶜ) : P (A ∩ B) ≤ P A * P B := by
  have hIE : (P (A ∪ B)).toReal + (P (A ∩ B)).toReal
      = (P A).toReal + (P B).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      measure_union_add_inter A hB]
  have hcompl : Aᶜ ∩ Bᶜ = (A ∪ B)ᶜ := (Set.compl_union A B).symm
  rw [hcompl] at h
  have hR := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _)) h
  rw [prob_compl_eq_one_sub (hA.union hB), prob_compl_eq_one_sub hA,
    prob_compl_eq_one_sub hB, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one] at hR
  refine (ENNReal.toReal_le_toReal (measure_ne_top P _)
    (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).1 ?_
  rw [ENNReal.toReal_mul]
  nlinarith [hIE, hR]

/-- Under a product of probability measures, the event that the `i`-th coordinate lies in `s` has
the measure `μ i s`, for every set `s`. -/
theorem Measure.pi_eval_preimage_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (s : Set (α i)) : Measure.pi μ (Function.eval i ⁻¹' s) = μ i s := by
  classical
  have hset : Function.eval i ⁻¹' s
      = Set.pi Set.univ (Function.update (fun j => (Set.univ : Set (α j))) i s) := by
    ext ω
    simp only [Set.mem_preimage, Function.eval, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    · intro h
      simpa using h i
  rw [hset, Measure.pi_pi,
    Finset.prod_eq_single i (fun j _ hj => by simp [hj])
      (fun h => absurd (Finset.mem_univ i) h)]
  simp

end MeasureTheory

namespace ProbabilityTheory

variable {ι T : Type*}

/-! ### The distinct count of a sample -/

section Deterministic

variable [Finite ι]

/-- The distinct count of a sample, read as a sum of occupancy indicators. -/
theorem ncard_range_eq_tsum_indicator (ω : ι → T) :
    ((Set.range ω).ncard : ℝ≥0∞)
      = ∑' x, {ω : ι → T | ∃ i, ω i = x}.indicator (1 : (ι → T) → ℝ≥0∞) ω := by
  have h : ∀ x, {ω : ι → T | ∃ i, ω i = x}.indicator (1 : (ι → T) → ℝ≥0∞) ω
      = (Set.range ω).indicator (1 : T → ℝ≥0∞) x := fun x => by
    by_cases hx : x ∈ Set.range ω
    · rw [Set.indicator_of_mem (show ω ∈ {ω : ι → T | ∃ i, ω i = x} from hx),
        Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω : ι → T | ∃ i, ω i = x} from hx),
        Set.indicator_of_notMem hx]
  rw [tsum_congr h, ENNReal.tsum_indicator_one_eq_ncard (Set.finite_range ω)]

omit [Finite ι] in
/-- The distinct count of a sample is at most the number of draws. -/
theorem ncard_range_le_card [Fintype ι] (ω : ι → T) : (Set.range ω).ncard ≤ Fintype.card ι := by
  have h : (Set.range ω).ncard ≤ (Set.univ : Set ι).ncard := by
    rw [← Set.image_univ]
    exact Set.ncard_image_le Set.finite_univ
  simpa [Set.ncard_univ] using h

/-- **Bounded differences of the distinct count.** Changing one draw changes the distinct count by
at most one. -/
theorem abs_ncard_range_sub_ncard_range_update_le [DecidableEq ι] (ω : ι → T) (i : ι) (s : T) :
    |((Set.range ω).ncard : ℝ) - ((Set.range (Function.update ω i s)).ncard : ℝ)| ≤ 1 := by
  have hsub₁ : Set.range (Function.update ω i s) ⊆ insert s (Set.range ω) := by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; simp
    · exact Set.mem_insert_of_mem _ ⟨j, (Function.update_of_ne hj s ω).symm⟩
  have hsub₂ : Set.range ω ⊆ insert (ω i) (Set.range (Function.update ω i s)) := by
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨j, (Function.update_of_ne hj s ω)⟩
  have h₁ : (Set.range (Function.update ω i s)).ncard ≤ (Set.range ω).ncard + 1 :=
    le_trans (Set.ncard_le_ncard hsub₁ ((Set.finite_range ω).insert s))
      (Set.ncard_insert_le _ _)
  have h₂ : (Set.range ω).ncard ≤ (Set.range (Function.update ω i s)).ncard + 1 :=
    le_trans (Set.ncard_le_ncard hsub₂
        ((Set.finite_range (Function.update ω i s)).insert (ω i)))
      (Set.ncard_insert_le _ _)
  have h₁' : ((Set.range (Function.update ω i s)).ncard : ℝ)
      ≤ ((Set.range ω).ncard : ℝ) + 1 := by exact_mod_cast h₁
  have h₂' : ((Set.range ω).ncard : ℝ)
      ≤ ((Set.range (Function.update ω i s)).ncard : ℝ) + 1 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

end Deterministic

/-! ### One value: the occupancy probability -/

section OneValue

variable [Fintype ι] [MeasurableSpace T] (μ : ι → Measure T) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The union bound.** The probability that a value is seen is at most the expected number of
draws landing on it. Here the draws `ω i` are independent, draw `i` with the probability law `μ i`.
-/
theorem measure_pi_setOf_exists_eq_le_sum (x : T) :
    Measure.pi μ {ω : ι → T | ∃ i, ω i = x} ≤ ∑ i, μ i {x} := by
  have h : {ω : ι → T | ∃ i, ω i = x} = ⋃ i, Function.eval i ⁻¹' {x} := by
    ext ω
    simp
  rw [h]
  refine le_trans (measure_iUnion_le _) ?_
  rw [tsum_fintype]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => Measure.pi_eval_preimage_eq μ i {x})

variable [MeasurableSingletonClass T]

omit [Fintype ι] in
/-- The occupancy event of a value is measurable. -/
theorem measurableSet_setOf_exists_eq [Finite ι] (x : T) :
    MeasurableSet {ω : ι → T | ∃ i, ω i = x} := by
  have h : {ω : ι → T | ∃ i, ω i = x} = ⋃ i, Function.eval i ⁻¹' {x} := by
    ext ω
    simp
  rw [h]
  exact MeasurableSet.iUnion fun i => (measurable_pi_apply i) (measurableSet_singleton x)

/-- **The miss probability factorises**: a value is missed by every draw with probability
`∏ i, (1 - μ i {x})`. Here the draws `ω i` are independent, draw `i` with the probability law `μ i`.
-/
theorem measure_pi_compl_setOf_exists_eq (x : T) :
    Measure.pi μ {ω : ι → T | ∃ i, ω i = x}ᶜ = ∏ i, (1 - μ i {x}) := by
  have h : {ω : ι → T | ∃ i, ω i = x}ᶜ = Set.pi Set.univ (fun _ : ι => ({x}ᶜ : Set T)) := by
    ext ω
    simp
  rw [h, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => prob_compl_eq_one_sub (measurableSet_singleton x)

/-- **The occupancy probability**: a value is seen with probability `1 - ∏ i, (1 - μ i {x})`. Here
the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem measure_pi_setOf_exists_eq (x : T) :
    Measure.pi μ {ω : ι → T | ∃ i, ω i = x} = 1 - ∏ i, (1 - μ i {x}) := by
  rw [← measure_pi_compl_setOf_exists_eq μ x,
    prob_compl_eq_one_sub (measurableSet_setOf_exists_eq x)]
  exact (ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one).symm

/-- **A value expected to be hit at least once is seen with probability at least `1 - e⁻¹`.** Here
the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem ofReal_one_sub_exp_neg_one_le_measure_pi_setOf_exists_eq {x : T}
    (hx : 1 ≤ ∑ i, μ i {x}) :
    ENNReal.ofReal (1 - Real.exp (-1)) ≤ Measure.pi μ {ω : ι → T | ∃ i, ω i = x} := by
  set a : ι → ℝ := fun i => (μ i {x}).toReal
  have ha1 : ∀ i, a i ≤ 1 := fun i =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hfac : ∀ i, (1 : ℝ≥0∞) - μ i {x} = ENNReal.ofReal (1 - a i) := by
    intro i
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
      ENNReal.ofReal_toReal (measure_ne_top (μ i) {x})]
  have hprodR : ∏ i, (1 - a i) ≤ Real.exp (-1) := by
    have hle : ∏ i, (1 - a i) ≤ ∏ i, Real.exp (-a i) := by
      refine Finset.prod_le_prod (fun i _ => by linarith [ha1 i]) (fun i _ => ?_)
      have := Real.add_one_le_exp (-a i)
      linarith
    have hsum : (1 : ℝ) ≤ ∑ i, a i := by
      have hne : ∑ i, μ i {x} ≠ ⊤ :=
        (ENNReal.sum_lt_top.2 fun i _ => measure_lt_top (μ i) {x}).ne
      have h1 : (1 : ℝ≥0∞).toReal ≤ (∑ i, μ i {x}).toReal := ENNReal.toReal_mono hne hx
      rw [ENNReal.toReal_sum (fun i _ => measure_ne_top (μ i) {x})] at h1
      simpa using h1
    calc ∏ i, (1 - a i) ≤ ∏ i, Real.exp (-a i) := hle
      _ = Real.exp (-∑ i, a i) := by rw [← Real.exp_sum]; congr 1; simp
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have hprod : ∏ i, ((1 : ℝ≥0∞) - μ i {x}) ≤ ENNReal.ofReal (Real.exp (-1)) := by
    calc ∏ i, ((1 : ℝ≥0∞) - μ i {x}) = ENNReal.ofReal (∏ i, (1 - a i)) := by
          rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [ha1 i])]
          exact Finset.prod_congr rfl fun i _ => hfac i
      _ ≤ ENNReal.ofReal (Real.exp (-1)) := ENNReal.ofReal_le_ofReal hprodR
  rw [measure_pi_setOf_exists_eq]
  calc ENNReal.ofReal (1 - Real.exp (-1))
      = 1 - ENNReal.ofReal (Real.exp (-1)) := by
        rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
    _ ≤ 1 - ∏ i, ((1 : ℝ≥0∞) - μ i {x}) := tsub_le_tsub_left hprod 1

/-- **Negative correlation.** The occupancy events of two different values are negatively
correlated. Here the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem measure_pi_setOf_exists_eq_inter_le {x y : T} (hxy : x ≠ y) :
    Measure.pi μ ({ω : ι → T | ∃ i, ω i = x} ∩ {ω : ι → T | ∃ i, ω i = y})
      ≤ Measure.pi μ {ω : ι → T | ∃ i, ω i = x} * Measure.pi μ {ω : ι → T | ∃ i, ω i = y} := by
  refine measure_inter_le_mul_of_compl_inter_le _ (measurableSet_setOf_exists_eq x)
    (measurableSet_setOf_exists_eq y) ?_
  have hset : {ω : ι → T | ∃ i, ω i = x}ᶜ ∩ {ω : ι → T | ∃ i, ω i = y}ᶜ
      = Set.pi Set.univ (fun _ : ι => (({x} : Set T) ∪ {y})ᶜ) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_pi,
      Set.mem_univ, forall_const, Set.mem_union, Set.mem_singleton_iff, not_or]
    exact (forall_and).symm
  rw [hset, Measure.pi_pi, measure_pi_compl_setOf_exists_eq, measure_pi_compl_setOf_exists_eq,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [prob_compl_eq_one_sub ((measurableSet_singleton x).union (measurableSet_singleton y)),
    measure_union (Set.disjoint_singleton.2 hxy) (measurableSet_singleton y)]
  exact ENNReal.one_sub_add_le_mul_one_sub prob_le_one prob_le_one

end OneValue

/-! ### The mean, the bounds and the second moment of the distinct count -/

section Moments

variable [Fintype ι] [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  (μ : ι → Measure T)

/-- The mean distinct count is the sum over the values of their occupancy probabilities. Here the
samples `ω` carry the product of the measures `μ i`. -/
theorem lintegral_ncard_range_eq_tsum_measure :
    ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)
      = ∑' x, Measure.pi μ {ω : ι → T | ∃ i, ω i = x} := by
  simp_rw [ncard_range_eq_tsum_indicator]
  rw [lintegral_tsum fun x =>
    (measurable_one.indicator (measurableSet_setOf_exists_eq (ι := ι) x)).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator_one (measurableSet_setOf_exists_eq x)

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **The occupancy identity.** `E[#range ω] = ∑' x, (1 - ∏ i, (1 - μ i {x}))`. Here the draws `ω i`
are independent, draw `i` with the probability law `μ i`. -/
theorem lintegral_ncard_range :
    ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ) = ∑' x, (1 - ∏ i, (1 - μ i {x})) := by
  rw [lintegral_ncard_range_eq_tsum_measure]
  exact tsum_congr fun x => measure_pi_setOf_exists_eq μ x

/-- **The occupancy identity inside a set.** The mean number of distinct values seen inside `S` is
`∑' x : S, (1 - ∏ i, (1 - μ i {x}))`. Here the draws `ω i` are independent, draw `i` with the
probability law `μ i`. -/
theorem lintegral_ncard_range_inter (S : Set T) :
    ∫⁻ ω, ((Set.range ω ∩ S).ncard : ℝ≥0∞) ∂(Measure.pi μ)
      = ∑' x : S, (1 - ∏ i, (1 - μ i {(x : T)})) := by
  have hpt : ∀ ω : ι → T, ((Set.range ω ∩ S).ncard : ℝ≥0∞)
      = ∑' x : S, {ω : ι → T | ∃ i, ω i = x}.indicator (1 : (ι → T) → ℝ≥0∞) ω := by
    intro ω
    calc ((Set.range ω ∩ S).ncard : ℝ≥0∞)
        = ∑' x, (S ∩ Set.range ω).indicator (1 : T → ℝ≥0∞) x := by
          rw [ENNReal.tsum_indicator_one_eq_ncard ((Set.finite_range ω).inter_of_right S),
            Set.inter_comm]
      _ = ∑' x : S, (Set.range ω).indicator (1 : T → ℝ≥0∞) (x : T) := by
          rw [← Set.indicator_indicator, tsum_subtype]
      _ = ∑' x : S, {ω : ι → T | ∃ i, ω i = x}.indicator (1 : (ι → T) → ℝ≥0∞) ω := by
          refine tsum_congr fun x => ?_
          by_cases hx : (x : T) ∈ Set.range ω
          · rw [Set.indicator_of_mem hx,
              Set.indicator_of_mem (show ω ∈ {ω : ι → T | ∃ i, ω i = x} from hx)]
            rfl
          · rw [Set.indicator_of_notMem hx,
              Set.indicator_of_notMem (show ω ∉ {ω : ι → T | ∃ i, ω i = x} from hx)]
  simp_rw [hpt]
  rw [lintegral_tsum fun x : S =>
    (measurable_one.indicator (measurableSet_setOf_exists_eq (ι := ι) (x : T))).aemeasurable]
  exact tsum_congr fun x => by
    rw [lintegral_indicator_one (measurableSet_setOf_exists_eq (x : T)),
      measure_pi_setOf_exists_eq]

/-- **The upper bound, truncated form.** `E[#range ω] ≤ ∑' x, min 1 (∑ i, μ i {x})`. Here the draws
`ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem lintegral_ncard_range_le_tsum_min :
    ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ) ≤ ∑' x, min 1 (∑ i, μ i {x}) := by
  rw [lintegral_ncard_range_eq_tsum_measure]
  exact ENNReal.tsum_le_tsum fun x =>
    le_min prob_le_one (measure_pi_setOf_exists_eq_le_sum μ x)

/-- **The upper bound, moment form.** For every `β ∈ (0, 1]`,
`E[#range ω] ≤ ∑' x, (∑ i, μ i {x}) ^ β`. Here the draws `ω i` are independent, draw `i` with the
probability law `μ i`. -/
theorem lintegral_ncard_range_le_tsum_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ) ≤ ∑' x, (∑ i, μ i {x}) ^ β :=
  le_trans (lintegral_ncard_range_le_tsum_min μ)
    (ENNReal.tsum_le_tsum fun _ => ENNReal.min_one_le_rpow hβ0 hβ1)

/-- **The lower bound.** `(1 - e⁻¹) · #{x | 1 ≤ ∑ i, μ i {x}} ≤ E[#range ω]`: every value expected
to be hit at least once contributes at least `1 - e⁻¹`. Here the draws `ω i` are independent, draw
`i` with the probability law `μ i`. -/
theorem ofReal_mul_encard_le_lintegral_ncard_range :
    ENNReal.ofReal (1 - Real.exp (-1)) * ({x | 1 ≤ ∑ i, μ i {x}} : Set T).encard
      ≤ ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ) := by
  have hcard : (({x | 1 ≤ ∑ i, μ i {x}} : Set T).encard : ℝ≥0∞)
      = ∑' x, ({x | 1 ≤ ∑ i, μ i {x}} : Set T).indicator 1 x :=
    (ENNReal.tsum_set_one _).symm.trans (tsum_subtype _ 1)
  rw [lintegral_ncard_range_eq_tsum_measure, hcard, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases h : x ∈ ({x | 1 ≤ ∑ i, μ i {x}} : Set T)
  · rw [Set.indicator_of_mem h, Pi.one_apply, mul_one]
    exact ofReal_one_sub_exp_neg_one_le_measure_pi_setOf_exists_eq μ h
  · rw [Set.indicator_of_notMem h, mul_zero]
    exact zero_le

/-- **The second moment.** `E[U²] ≤ E[U] + E[U]²` for the distinct count `U`, the `ℝ≥0∞` form of
`Var[U] ≤ E[U]`. Here the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem lintegral_ncard_range_sq_le :
    ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ^ 2 ∂(Measure.pi μ)
      ≤ (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ))
        + (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)) ^ 2 := by
  classical
  set E : T → Set (ι → T) := fun x => {ω : ι → T | ∃ i, ω i = x} with hE
  have hms : ∀ p : T × T, MeasurableSet (E p.1 ∩ E p.2) := fun p =>
    (measurableSet_setOf_exists_eq p.1).inter (measurableSet_setOf_exists_eq p.2)
  have hsq : ∀ ω : ι → T, ((Set.range ω).ncard : ℝ≥0∞) ^ 2
      = ∑' p : T × T, (E p.1 ∩ E p.2).indicator (1 : (ι → T) → ℝ≥0∞) ω := by
    intro ω
    have hdbl : ((Set.range ω).ncard : ℝ≥0∞) ^ 2
        = ∑' x, ∑' y, (E x ∩ E y).indicator (1 : (ι → T) → ℝ≥0∞) ω := by
      rw [sq, ncard_range_eq_tsum_indicator, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [Set.inter_indicator_one]
      rfl
    rw [hdbl]
    exact (ENNReal.tsum_prod (f := fun a b : T =>
      (E a ∩ E b).indicator (1 : (ι → T) → ℝ≥0∞) ω)).symm
  have hexp : ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ^ 2 ∂(Measure.pi μ)
      = ∑' x, ∑' y, Measure.pi μ (E x ∩ E y) := by
    have h1 : ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ^ 2 ∂(Measure.pi μ)
        = ∑' p : T × T, Measure.pi μ (E p.1 ∩ E p.2) := by
      simp_rw [hsq]
      rw [lintegral_tsum fun p => (measurable_one.indicator (hms p)).aemeasurable]
      exact tsum_congr fun p => lintegral_indicator_one (hms p)
    rw [h1]
    exact ENNReal.tsum_prod (f := fun a b : T => Measure.pi μ (E a ∩ E b))
  have hpt : ∀ x y : T, Measure.pi μ (E x ∩ E y)
      ≤ Measure.pi μ (E x) * Measure.pi μ (E y) + (if y = x then Measure.pi μ (E x) else 0) := by
    intro x y
    by_cases h : y = x
    · subst h
      rw [if_pos rfl, Set.inter_self]
      exact le_add_self
    · rw [if_neg h, add_zero]
      exact measure_pi_setOf_exists_eq_inter_le μ (Ne.symm h)
  rw [hexp, lintegral_ncard_range_eq_tsum_measure]
  calc ∑' x, ∑' y, Measure.pi μ (E x ∩ E y)
      ≤ ∑' x, (Measure.pi μ (E x) * (∑' y, Measure.pi μ (E y)) + Measure.pi μ (E x)) := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        calc ∑' y, Measure.pi μ (E x ∩ E y)
            ≤ ∑' y, (Measure.pi μ (E x) * Measure.pi μ (E y)
                + (if y = x then Measure.pi μ (E x) else 0)) := ENNReal.tsum_le_tsum (hpt x)
          _ = Measure.pi μ (E x) * (∑' y, Measure.pi μ (E y)) + Measure.pi μ (E x) := by
              rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, tsum_ite_eq]
    _ = (∑' x, Measure.pi μ (E x)) * (∑' y, Measure.pi μ (E y)) + ∑' x, Measure.pi μ (E x) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ = (∑' x, Measure.pi μ (E x)) + (∑' x, Measure.pi μ (E x)) ^ 2 := by
        rw [sq, add_comm]

/-- **The variance bound.** The variance of the distinct count is at most its mean. Here the draws
`ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem variance_ncard_range_le :
    variance (fun ω : ι → T => ((Set.range ω).ncard : ℝ)) (Measure.pi μ)
      ≤ ∫ ω, ((Set.range ω).ncard : ℝ) ∂(Measure.pi μ) := by
  have hmeas : Measurable fun ω : ι → T => ((Set.range ω).ncard : ℝ) := Measurable.of_discrete
  have hle : ∀ ω : ι → T, (Set.range ω).ncard ≤ Fintype.card ι := ncard_range_le_card
  have hmem : MemLp (fun ω : ι → T => ((Set.range ω).ncard : ℝ)) 2 (Measure.pi μ) :=
    (memLp_top_of_bound hmeas.aestronglyMeasurable (Fintype.card ι : ℝ)
      (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_natCast] using (Nat.cast_le (α := ℝ)).2 (hle ω))).mono_exponent le_top
  have hE : ∫ ω, ((Set.range ω).ncard : ℝ) ∂(Measure.pi μ)
      = (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg _) hmeas.aestronglyMeasurable]
    simp
  have hE2 : ∫ ω, (((fun ω : ι → T => ((Set.range ω).ncard : ℝ)) ^ 2) ω) ∂(Measure.pi μ)
      = (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ^ 2 ∂(Measure.pi μ)).toReal := by
    simp only [Pi.pow_apply]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => by positivity)
      ((hmeas.pow_const 2).aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    simp
  have hfin1 : ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by simp : ((Fintype.card ι : ℝ≥0∞)) ≠ ⊤) ?_
    calc ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)
        ≤ ∫⁻ _, (Fintype.card ι : ℝ≥0∞) ∂(Measure.pi μ) :=
          lintegral_mono fun ω => Nat.cast_le.2 (hle ω)
      _ = (Fintype.card ι : ℝ≥0∞) := by simp
  have hkey := lintegral_ncard_range_sq_le μ
  have hkeyR : (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ^ 2 ∂(Measure.pi μ)).toReal
      ≤ (∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)).toReal
        + ((∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂(Measure.pi μ)).toReal) ^ 2 := by
    have h := ENNReal.toReal_mono
      (by exact ENNReal.add_ne_top.2 ⟨hfin1, ENNReal.pow_ne_top hfin1⟩) hkey
    rwa [ENNReal.toReal_add hfin1 (ENNReal.pow_ne_top hfin1), ENNReal.toReal_pow] at h
  rw [variance_eq_sub hmem, hE2, hE]
  linarith

end Moments

/-! ### Concentration -/

/-- **Concentration of the distinct count.** For `n` independent draws,
`P(|U - E U| ≥ t) ≤ 2 · exp (-2 t² / n)`, by the bounded-differences inequality. Here `0 ≤ t` and
draw `i` has the probability law `μ i`. -/
theorem measure_abs_ncard_range_sub_integral_ge_le [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] {n : ℕ} (μ : Fin n → Measure T)
    [∀ i, IsProbabilityMeasure (μ i)] {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi μ {ω | t ≤ |((Set.range ω).ncard : ℝ)
        - ∫ x, ((Set.range x).ncard : ℝ) ∂(Measure.pi μ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / n)) :=
  measure_abs_sub_integral_ge_le_of_unitDifferences (α := fun _ => T) μ Measurable.of_discrete
    abs_ncard_range_sub_ncard_range_update_le ht

/-! ### Independent random variables -/

section RandomVariables

variable [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → T}

omit [IsProbabilityMeasure P] in
/-- The distinct count of independent random variables, read on their joint law. -/
theorem iIndepFun.lintegral_ncard_range_eq_lintegral_pi [Fintype ι] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) :
    ∫⁻ ω, ((Set.range fun i => X i ω).ncard : ℝ≥0∞) ∂P
      = ∫⁻ y, ((Set.range y).ncard : ℝ≥0∞) ∂(Measure.pi fun i => P.map (X i)) := by
  rw [← hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable),
    lintegral_map Measurable.of_discrete (measurable_pi_lambda _ hX)]

/-- **The occupancy identity for independent random variables.** -/
theorem iIndepFun.lintegral_ncard_range [Fintype ι] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) :
    ∫⁻ ω, ((Set.range fun i => X i ω).ncard : ℝ≥0∞) ∂P
      = ∑' x, (1 - ∏ i, (1 - P (X i ⁻¹' {x}))) := by
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    Measure.isProbabilityMeasure_map (hX i).aemeasurable
  rw [hind.lintegral_ncard_range_eq_lintegral_pi hX, ProbabilityTheory.lintegral_ncard_range]
  simp_rw [Measure.map_apply (hX _) (measurableSet_singleton _)]

/-- **The upper bound for independent random variables.**
`E[#range X] ≤ ∑' x, min 1 (∑ i, P (X i = x))`. -/
theorem iIndepFun.lintegral_ncard_range_le_tsum_min [Fintype ι] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) :
    ∫⁻ ω, ((Set.range fun i => X i ω).ncard : ℝ≥0∞) ∂P
      ≤ ∑' x, min 1 (∑ i, P (X i ⁻¹' {x})) := by
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    Measure.isProbabilityMeasure_map (hX i).aemeasurable
  rw [hind.lintegral_ncard_range_eq_lintegral_pi hX]
  refine (ProbabilityTheory.lintegral_ncard_range_le_tsum_min _).trans (le_of_eq ?_)
  simp_rw [Measure.map_apply (hX _) (measurableSet_singleton _)]

/-- **The variance bound for independent random variables.** The variance of the number of
distinct values among independent random variables is at most its mean. -/
theorem iIndepFun.variance_ncard_range_le [Finite ι] (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) :
    variance (fun ω => ((Set.range fun i => X i ω).ncard : ℝ)) P
      ≤ ∫ ω, ((Set.range fun i => X i ω).ncard : ℝ) ∂P := by
  have := Fintype.ofFinite ι
  have : ∀ i, IsProbabilityMeasure (P.map (X i)) := fun i =>
    Measure.isProbabilityMeasure_map (hX i).aemeasurable
  have hY : AEMeasurable (fun ω i => X i ω) P := (measurable_pi_lambda _ hX).aemeasurable
  have hV := ProbabilityTheory.variance_ncard_range_le (fun i => P.map (X i))
  rw [← hind.map_fun_eq_pi_map (fun i => (hX i).aemeasurable),
    variance_map Measurable.of_discrete.aemeasurable hY,
    integral_map hY Measurable.of_discrete.aestronglyMeasurable] at hV
  exact hV

end RandomVariables

end ProbabilityTheory

end GeneralOccupancy

section DistinctCount

open MeasureTheory Set

open scoped ENNReal NNReal

namespace ProbabilityTheory.Occupancy

variable {T : Type*} {n : ℕ}

/-! ### The model -/

/-- **The distinct count**: the number of values of `T` that the sample
`ω : Fin n → T` takes at least once. -/
noncomputable def distinctCount (ω : Fin n → T) : ℕ := (Set.range ω).ncard

/-- **The hit profile**: the expected number of draws landing on `τ`. -/
noncomputable def hits [MeasurableSpace T] (μ : Fin n → Measure T) (τ : T) : ℝ≥0∞ :=
  ∑ i, μ i {τ}

/-- The distinct count never exceeds the number of draws. -/
theorem distinctCount_le (ω : Fin n → T) : distinctCount ω ≤ n := by
  simpa [distinctCount] using ProbabilityTheory.ncard_range_le_card ω

variable [MeasurableSpace T] [MeasurableSingletonClass T]

variable (μ : Fin n → Measure T) [∀ i, IsProbabilityMeasure (μ i)]

/-! ### Clause (a) — the occupancy identity -/

variable [Countable T]

/-- **Clause (a): the occupancy identity.** `𝔼[#distinct] = ∑' τ, (1 - ∏ i, (1 - μ i τ))`. Here the
draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem lintegral_distinctCount :
    ∫⁻ ω, (distinctCount ω : ℝ≥0∞) ∂(Measure.pi μ)
      = ∑' τ, (1 - ∏ i, (1 - μ i {τ})) :=
  ProbabilityTheory.lintegral_ncard_range μ

/-! ### Clause (b) — the two-sided bounds -/

/-- **Clause (b), upper bound (moment form).** For every `β ∈ (0,1]`,
`𝔼[#distinct] ≤ ∑' τ, (hits μ τ)^β`. Here the draws `ω i` are independent, draw `i` with the
probability law `μ i`. -/
theorem lintegral_distinctCount_le_tsum_rpow {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∫⁻ ω, (distinctCount ω : ℝ≥0∞) ∂(Measure.pi μ) ≤ ∑' τ, (hits μ τ) ^ β :=
  ProbabilityTheory.lintegral_ncard_range_le_tsum_rpow μ hβ0 hβ1

/-! ### Clause (b) — the finitely-many-laws refinement -/

/-- Subadditivity of `x ↦ x^β` over a finite sum, `β ∈ (0,1]`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) : (∑ i ∈ s, f i) ^ β ≤ ∑ i ∈ s, (f i) ^ β := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ENNReal.zero_rpow_of_pos hβ0]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (ENNReal.rpow_add_le_add_rpow _ _ hβ0.le hβ1) (add_le_add le_rfl ih)

omit [MeasurableSingletonClass T] [Countable T] in
/-- With `n` draws taken from a finite family of laws, the hit profile splits
by law: how the draws are spread over the laws enters only through the per-law counts. -/
theorem hits_eq_sum_laws {K : Type*} [Fintype K] [DecidableEq K]
    (law : K → Measure T) (idx : Fin n → K) (τ : T) :
    hits (fun i => law (idx i)) τ
      = ∑ k, ((Finset.univ.filter (fun i => idx i = k)).card : ℝ≥0∞) * law k {τ} := by
  rw [hits, ← Finset.sum_fiberwise Finset.univ idx (fun i => law (idx i) {τ})]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.sum_const, nsmul_eq_mul]

omit [MeasurableSingletonClass T] [Countable T] in
/-- **Clause (b), the finitely-many-laws refinement.** When the `n` draws use only the laws `law k`,
the `β`-moment of the hit profile is controlled by the per-law `β`-moments weighted by the `β`-th
powers of the per-law counts, for `β ∈ (0,1]`. -/
theorem tsum_hits_rpow_le_sum_laws {K : Type*} [Fintype K] [DecidableEq K]
    (law : K → Measure T) (idx : Fin n → K) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∑' τ, (hits (fun i => law (idx i)) τ) ^ β
      ≤ ∑ k, ((Finset.univ.filter (fun i => idx i = k)).card : ℝ≥0∞) ^ β
              * ∑' τ, (law k {τ}) ^ β := by
  calc ∑' τ, (hits (fun i => law (idx i)) τ) ^ β
      ≤ ∑' τ, ∑ k, (((Finset.univ.filter (fun i => idx i = k)).card : ℝ≥0∞) ^ β
          * (law k {τ}) ^ β) := by
        refine ENNReal.tsum_le_tsum fun τ => ?_
        rw [hits_eq_sum_laws law idx τ]
        refine le_trans (rpow_sum_le_sum_rpow _ _ hβ0 hβ1) (le_of_eq ?_)
        exact Finset.sum_congr rfl fun k _ => ENNReal.mul_rpow_of_nonneg _ _ hβ0.le
    _ = ∑ k, ∑' τ, (((Finset.univ.filter (fun i => idx i = k)).card : ℝ≥0∞) ^ β
          * (law k {τ}) ^ β) := by
        exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = ∑ k, ((Finset.univ.filter (fun i => idx i = k)).card : ℝ≥0∞) ^ β
          * ∑' τ, (law k {τ}) ^ β :=
        Finset.sum_congr rfl fun k _ => ENNReal.tsum_mul_left

/-! ### Clause (c) — the second moment -/

/-- The distinct count is measurable — every function out of the (discrete)
product space is. -/
theorem measurable_distinctCount :
    Measurable fun ω : Fin n → T => ((distinctCount ω : ℕ) : ℝ) :=
  Measurable.of_discrete

/-- **Clause (c): `Var ≤ 𝔼`, in real form.** The variance of the distinct count is at most its mean.
Here the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem variance_distinctCount_le :
    ProbabilityTheory.variance (fun ω => ((distinctCount ω : ℕ) : ℝ)) (Measure.pi μ)
      ≤ ∫ ω, ((distinctCount ω : ℕ) : ℝ) ∂(Measure.pi μ) :=
  ProbabilityTheory.variance_ncard_range_le μ

/-! ### Clause (d) — concentration, by the bounded-differences inequality

The inequality used here is `ProbabilityTheory.measure_abs_sub_integral_ge_le_of_unitDifferences`,
the unit-difference case of McDiarmid's inequality. Reference for the classical statement:
C. McDiarmid, *On the method of bounded differences*, in Surveys in Combinatorics 1989, London
Math. Soc. Lecture Note Ser. **141**, Cambridge University Press, 1989, **Lemma 1.2**. -/

/-- **Clause (d): concentration of the distinct count.** `P(|U − 𝔼 U| ≥ t) ≤ 2·exp(−2t²/n)` for the
distinct count `U` of `n` draws and `t > 0`. Here the draws `ω i` are independent, draw `i` with the
probability law `μ i`. -/
theorem measure_abs_sub_integral_distinctCount_ge_le {t : ℝ} (ht : 0 < t) :
    Measure.pi μ {ω | t ≤ |((distinctCount ω : ℕ) : ℝ)
        - ∫ x, ((distinctCount x : ℕ) : ℝ) ∂(Measure.pi μ)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-2 * t ^ 2 / n)) :=
  ProbabilityTheory.measure_abs_ncard_range_sub_integral_ge_le μ ht.le

/-- The lower occupancy bound, with the count of expected-to-be-hit values read as an extended
cardinal: `(1 − e⁻¹)·#{τ : hits μ τ ≥ 1}` is at most the mean distinct count. Here the draws `ω i`
are independent, draw `i` with the probability law `μ i`. -/
theorem mul_encard_le_lintegral_distinctCount {T : Type*} {n : ℕ} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ : Fin n → MeasureTheory.Measure T)
    [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (μ i)] : ENNReal.ofReal ((1 : ℝ) - Real.exp
    (-1 : ℝ)) * (↑{τ | (1 : ENNReal) ≤ ProbabilityTheory.Occupancy.hits μ τ}.encard : ENNReal)
    ≤ ∫⁻ (ω : Fin n → T), (↑(ProbabilityTheory.Occupancy.distinctCount ω) : ENNReal)
    ∂MeasureTheory.Measure.pi μ :=
  ProbabilityTheory.ofReal_mul_encard_le_lintegral_ncard_range μ

/-- The per-law occupancy bound, stated for a family of laws each draw law belongs to and
multiplicities counting the draws at each family member. Here `β ∈ (0,1]` is the order of the
powered sums, and the draws `ω i` are independent, draw `i` with the probability law `μ i`. -/
theorem lintegral_distinctCount_le_sum_mult_rpow {T : Type*} {n : ℕ} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (μ : Fin n → MeasureTheory.Measure T)
    [∀ (i : Fin n), MeasureTheory.IsProbabilityMeasure (μ i)] {K : ℕ}
    (ν : Fin K → MeasureTheory.Measure T) (mult : Fin K → ℕ) (hmem : ∀ (i : Fin n), ∃ k, μ i = ν k)
    (hmult : ∀ (k : Fin K), {i | μ i = ν k}.ncard = mult k) {β : ℝ} (hβ0 : (0 : ℝ) < β)
    (hβ1 : β ≤ (1 : ℝ)) : ∫⁻ (ω : Fin n → T), (↑(ProbabilityTheory.Occupancy.distinctCount ω)
    : ENNReal) ∂MeasureTheory.Measure.pi μ ≤ ∑ k, (↑(mult k) : ENNReal) ^ β * ∑' (τ : T), (ν k : Set
    T → ENNReal) {τ} ^ β := by
  set idx : Fin n → Fin K := fun i => (hmem i).choose
  have hidx : ∀ i, μ i = ν (idx i) := fun i => (hmem i).choose_spec
  have hμ : μ = fun i => ν (idx i) := funext hidx
  have hcard : ∀ k, (((Finset.univ.filter (fun i => idx i = k)).card : ℕ) : ℝ≥0∞)
      ≤ (mult k : ℝ≥0∞) := by
    intro k
    have hsub : ((Finset.univ.filter (fun i => idx i = k) : Finset (Fin n)) : Set (Fin n))
        ⊆ {i : Fin n | μ i = ν k} := by
      intro i hi
      have hik : idx i = k := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      change μ i = ν k
      rw [hidx i, hik]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hmult k] at hle
    exact_mod_cast hle
  calc ∫⁻ ω, (distinctCount ω : ℝ≥0∞) ∂(Measure.pi μ)
      ≤ ∑' τ, (hits μ τ) ^ β := lintegral_distinctCount_le_tsum_rpow μ hβ0 hβ1
    _ ≤ ∑ k, (((Finset.univ.filter (fun i => idx i = k)).card : ℕ) : ℝ≥0∞) ^ β
          * ∑' τ, (ν k {τ}) ^ β := by
        rw [hμ]
        exact tsum_hits_rpow_le_sum_laws ν idx hβ0 hβ1
    _ ≤ ∑ k, (mult k : ℝ≥0∞) ^ β * ∑' τ, (ν k {τ}) ^ β :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_left (ENNReal.rpow_le_rpow (hcard k) hβ0.le) _

open MeasureTheory Filter Topology in
/-- **The occupancy ceiling at a batch**: at every order in `(0,1]` the expected number of distinct
values among `N` independent draws from one law is at most `N^β` times the `β`-th powered sum of the
atom weights. -/
theorem lintegral_distinctCount_le_rpow_mul_tsum {T : Type*} [MeasurableSpace T]
    [MeasurableSingletonClass T] [Countable T] (P : MeasureTheory.Measure T)
    [MeasureTheory.IsProbabilityMeasure P] {N : ℕ} {β : ℝ} (hβ0 : (0 : ℝ) < β) (hβ1 : β ≤ (1 : ℝ)) :
    (∫⁻ (ω : Fin N → T), (↑(ProbabilityTheory.Occupancy.distinctCount ω) : ENNReal)
    ∂MeasureTheory.Measure.pi fun _ ↦ P) ≤ (↑N : ENNReal) ^ β * ∑' (τ : T), (P : Set T → ENNReal)
    {τ} ^ β := by
  classical
  have hhits : ∀ τ : T, Occupancy.hits (fun _ : Fin N => P) τ = (N : ℝ≥0∞) * P {τ} := by
    intro τ
    simp [Occupancy.hits, Finset.sum_const]
  calc ∫⁻ ω : Fin N → T, (Occupancy.distinctCount ω : ℝ≥0∞) ∂(Measure.pi fun _ : Fin N => P)
      ≤ ∑' τ : T, Occupancy.hits (fun _ : Fin N => P) τ ^ β :=
        Occupancy.lintegral_distinctCount_le_tsum_rpow _ hβ0 hβ1
    _ = (N : ℝ≥0∞) ^ β * ∑' τ : T, P {τ} ^ β := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun τ => by
          rw [hhits τ, ENNReal.mul_rpow_of_nonneg _ _ hβ0.le]

end ProbabilityTheory.Occupancy

namespace ENNReal

open scoped BigOperators in
/-- **Subadditivity of a power with exponent at most one over a countable sum**: `(Σ' i, f i)^β ≤
Σ' i, f i^β` in
`ℝ≥0∞` for `0 < β ≤ 1`. -/
theorem rpow_tsum_le_tsum_rpow {ι : Type*} (f : ι → ENNReal) {β : ℝ} (hβ0 : (0 : ℝ) < β)
    (hβ1 : β ≤ (1 : ℝ)) : (∑' (i : ι), f i) ^ β ≤ ∑' (i : ι), f i ^ β := by
  rw [ENNReal.tsum_eq_iSup_sum]
  have h : (⨆ t : Finset ι, ∑ i ∈ t, f i) ^ β = ⨆ t : Finset ι, (∑ i ∈ t, f i) ^ β :=
    (ENNReal.orderIsoRpow β hβ0).map_iSup _
  rw [h]
  exact iSup_le fun t =>
    (ProbabilityTheory.Occupancy.rpow_sum_le_sum_rpow t f hβ0 hβ1).trans
      (ENNReal.sum_le_tsum t)

end ENNReal

open Filter Topology in
/-- **Merging values never raises a distinct count**: the values of `f ∘ ω` are the images of the
values of `ω`. -/
theorem ProbabilityTheory.Occupancy.distinctCount_comp_le {T : Type*} {Y : Type*} {n : ℕ}
    (f : T → Y) (ω : Fin n → T) : ProbabilityTheory.Occupancy.distinctCount (f ∘ ω) ≤
    ProbabilityTheory.Occupancy.distinctCount ω := by
  unfold distinctCount
  rw [Set.range_comp]
  exact Set.ncard_image_le (Set.finite_range ω)

end DistinctCount
