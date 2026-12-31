/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealScheffe
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.GenFun
import PricedGrammars.Classical.Probability.LaplaceContinuityPi
import PricedGrammars.Classical.Probability.LaplaceTightnessPi

/-!
# Limits of laws on vectors of counts, from their generating functions

A probability law on the vectors of counts `V → ℕ`, `V` finite, has a generating function on the
unit cube, `s ↦ Σ_j p(j) Π_S s_S ^ j_S`. If the generating functions of a sequence of laws converge
at every point of the cube, and the limit tends to one along the diagonal at `(1, …, 1)`, then the
laws converge, at every vector of counts and in total variation, to a probability law whose
generating function is the limit.

## Main results

* `exists_hasSum_one_of_tendsto_tsum_mul_prod_pow` — the convergence theorem.

## Modeling decisions

* A law is a nonnegative function on `V → ℕ` with sum one. The limits of the generating functions
  are a function on `V → ℝ`, read on the unit cube only.
* The hypothesis on the diagonal is that no mass escapes to infinity.

## Scope

* Sequences of laws and a finite index set. No rate of convergence is given.

## Tags

generating function, weak convergence, total variation, continuity theorem
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal Matrix

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- A test function that is one at the vector of counts `j` and zero at every other. -/
theorem exists_boundedContinuousFunction_natCast_eq_ite (j : V → ℕ) :
    ∃ f : BoundedContinuousFunction (V → ℝ≥0) ℝ,
      ∀ i : V → ℕ, f (fun S => (i S : ℝ≥0)) = if i = j then 1 else 0 := by
  have hc : Continuous fun x : V → ℝ≥0 => max 0 (1 - ∑ S, |(x S : ℝ) - j S|) := by fun_prop
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc 1 fun x => ?_, fun i => ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self 1 (Finset.sum_nonneg fun S _ => abs_nonneg _))
  · change max 0 (1 - ∑ S, |(((i S : ℕ) : ℝ≥0) : ℝ) - j S|) = _
    split_ifs with h
    · subst h
      simp
    · obtain ⟨S, hS⟩ := Function.ne_iff.1 h
      refine max_eq_left (sub_nonpos.2 (le_trans ?_ (Finset.single_le_sum
        (f := fun S => |(((i S : ℕ) : ℝ≥0) : ℝ) - j S|) (fun T _ => abs_nonneg _)
        (Finset.mem_univ S))))
      have h1 : (1 : ℤ) ≤ |(i S : ℤ) - j S| :=
        Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hS))
      have h2 : ((1 : ℤ) : ℝ) ≤ ((|(i S : ℤ) - j S| : ℤ) : ℝ) := Int.cast_le.2 h1
      simpa using h2

/-- **Convergent generating functions give a limit law on the vectors of counts.** The laws `p n`
on `V → ℕ` have generating functions that converge to `L s` at every `s` in the unit cube, and
`L (x, …, x)` tends to one as `x` increases to one. Then there is a probability law `ν` on `V → ℕ`
with generating function `L`, and the laws converge to it at every vector and in total variation. -/
theorem exists_hasSum_one_of_tendsto_tsum_mul_prod_pow {p : ℕ → (V → ℕ) → ℝ}
    (hp0 : ∀ n j, 0 ≤ p n j) (hp1 : ∀ n, HasSum (p n) 1) {L : (V → ℝ) → ℝ}
    (h : ∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) →
      Tendsto (fun n => ∑' j, p n j * ∏ S, s S ^ j S) atTop (𝓝 (L s)))
    (hL : Tendsto (fun x : ℝ => L fun _ => x) (𝓝[<] 1) (𝓝 1)) :
    ∃ ν : (V → ℕ) → ℝ, (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧
      (∀ j, Tendsto (fun n => p n j) atTop (𝓝 (ν j))) ∧
      Tendsto (fun n => ∑' j, |p n j - ν j|) atTop (𝓝 0) ∧
      ∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) →
        HasSum (fun j => ν j * ∏ S, s S ^ j S) (L s) := by
  classical
  have hcube : ∀ {s : V → ℝ}, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) → ∀ j : V → ℕ,
      ∏ S, s S ^ j S ∈ Set.Icc (0 : ℝ) 1 := fun hs =>
    MultitypeGaltonWatson.prod_pow_mem_Icc ⟨fun S => (hs S).1, fun S => (hs S).2⟩
  -- the laws as measures on the orthant
  let e : (V → ℕ) → V → ℝ≥0 := fun j S => (j S : ℝ≥0)
  let μ : ℕ → Measure (V → ℝ≥0) := fun n =>
    Measure.sum fun j => ENNReal.ofReal (p n j) • Measure.dirac (e j)
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := fun n => ⟨by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hp0 n) (hp1 n).summable, (hp1 n).tsum_eq,
      ENNReal.ofReal_one]⟩
  have hint : ∀ n (f : BoundedContinuousFunction (V → ℝ≥0) ℝ),
      ∫ x, f x ∂(μ n) = ∑' j, p n j * f (e j) := fun n f => by
    rw [integral_sum_measure (f.integrable (μ n))]
    refine tsum_congr fun j => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp0 n j), smul_eq_mul]
  have hexp : ∀ w : V → ℝ, 0 ≤ w → ∀ n, ∫ x, Real.exp (-(w ⬝ᵥ fun S => (x S : ℝ))) ∂(μ n) =
      ∑' j, p n j * ∏ S, Real.exp (-w S) ^ j S := fun w hw n => by
    obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_exp_neg_dotProduct hw
    have h1 := hint n f
    simp only [hf] at h1
    rw [h1]
    refine tsum_congr fun j => congrArg _ ?_
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, dotProduct, e, NNReal.coe_natCast,
      ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun S _ => by ring)
  obtain ⟨μ₀, hlim, -⟩ := ProbabilityMeasure.exists_tendsto_of_tendsto_integral_exp_neg_dotProduct
    (fun n => (⟨μ n, hμ n⟩ : ProbabilityMeasure (V → ℝ≥0))) (fun w => L fun S => Real.exp (-w S))
    (fun w hw => (h _ fun S => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
      (neg_nonpos.2 (hw S))⟩).congr fun n => (hexp w hw n).symm) (by
      refine hL.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝 0) (𝓝 (Real.exp (-0))) :=
          (Real.continuous_exp.comp continuous_neg).tendsto 0
        rw [neg_zero, Real.exp_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))
  -- the masses converge at every vector of counts
  have hpt : ∀ j, ∃ c, Tendsto (fun n => p n j) atTop (𝓝 c) := fun j => by
    obtain ⟨f, hf⟩ := exists_boundedContinuousFunction_natCast_eq_ite j
    refine ⟨_, (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f).congr fun n => ?_⟩
    change ∫ x, f x ∂(μ n) = _
    rw [hint, tsum_eq_single j fun i hi => by rw [hf, if_neg hi, mul_zero], hf, if_pos rfl,
      mul_one]
  choose ν hν using hpt
  have hν0 : ∀ j, 0 ≤ ν j := fun j => ge_of_tendsto' (hν j) fun n => hp0 n j
  have hle : ∀ A : Finset (V → ℕ), ∑ j ∈ A, ν j ≤ 1 := fun A =>
    le_of_tendsto' (tendsto_finsetSum A fun j _ => hν j) fun n =>
      sum_le_hasSum A (fun j _ => hp0 n j) (hp1 n)
  have hsum : Summable ν := summable_of_sum_le hν0 hle
  -- no mass escapes
  have hbox : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ, (L fun _ => x) - x ^ N ≤ ∑' j, ν j :=
    fun x hx N => by
    have hxs : ∀ _ : V, x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨hx.1.le, hx.2.le⟩
    set A : Finset (V → ℕ) := Fintype.piFinset fun _ => Finset.range (N + 1) with hA
    refine le_trans (le_of_tendsto_of_tendsto' ((h (fun _ => x) hxs).sub_const (x ^ N))
      (tendsto_finsetSum A fun j _ => hν j) fun n => ?_) (hsum.sum_le_tsum A fun j _ => hν0 j)
    have hsx : ∀ j : V → ℕ, p n j * ∏ S, x ^ j S ≤
        (if j ∈ A then p n j else 0) + p n j * x ^ N := fun j => by
      have hj := hcube hxs j
      split_ifs with hjA
      · exact (mul_le_of_le_one_right (hp0 n j) hj.2).trans (le_add_of_nonneg_right
          (mul_nonneg (hp0 n j) (pow_nonneg hx.1.le N)))
      · rw [zero_add]
        refine mul_le_mul_of_nonneg_left ?_ (hp0 n j)
        obtain ⟨S, hS⟩ : ∃ S, N < j S := by
          by_contra hall
          push Not at hall
          exact hjA (Fintype.mem_piFinset.2 fun S => Finset.mem_range.2
            (Nat.lt_succ_of_le (hall S)))
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_of_le_one hx.1.le hx.2.le (hS.le.trans
          (Finset.single_le_sum (fun T _ => Nat.zero_le (j T)) (Finset.mem_univ S)))
    have h1 : HasSum (fun j => (if j ∈ A then p n j else 0) + p n j * x ^ N)
        (∑ j ∈ A, p n j + 1 * x ^ N) := by
      refine HasSum.add ?_ ((hp1 n).mul_right _)
      have h2 : HasSum (fun j => if j ∈ A then p n j else 0)
          (∑ j ∈ A, if j ∈ A then p n j else 0) :=
        hasSum_sum_of_ne_finset_zero fun j hj => if_neg hj
      rwa [Finset.sum_congr rfl fun j hj => if_pos hj] at h2
    have h3 : Summable fun j => p n j * ∏ S, x ^ j S :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (hp0 n j) (hcube hxs j).1)
        (fun j => mul_le_of_le_one_right (hp0 n j) (hcube hxs j).2) (hp1 n).summable
    have h4 := hasSum_le hsx h3.hasSum h1
    linarith
  have hge : 1 ≤ ∑' j, ν j := by
    refine le_of_tendsto hL ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2).const_sub (L fun _ => x)
    rw [sub_zero] at h1
    exact le_of_tendsto' h1 (hbox x hx)
  have hone : HasSum ν 1 := by
    have h1 := hsum.hasSum
    rwa [le_antisymm (hsum.tsum_le_of_sum_le hle) hge] at h1
  have htv := tendsto_tsum_abs_sub_of_hasSum_one hν0 hone hp0 (Eventually.of_forall hp1) hν
  refine ⟨ν, hν0, hone, hν, htv, fun s hs => ?_⟩
  have hs' : ∀ q : (V → ℕ) → ℝ, (∀ j, 0 ≤ q j) → Summable q →
      Summable fun j => q j * ∏ S, s S ^ j S := fun q hq hq1 =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hq j) (hcube hs j).1)
      (fun j => mul_le_of_le_one_right (hq j) (hcube hs j).2) hq1
  have h1 := hs' ν hν0 hsum
  have h2 : Tendsto (fun n => ∑' j, p n j * ∏ S, s S ^ j S) atTop
      (𝓝 (∑' j, ν j * ∏ S, s S ^ j S)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) htv)
    have h3 := hs' (p n) (hp0 n) (hp1 n).summable
    have habs : Summable fun j => |p n j - ν j| := ((hp1 n).summable.sub hsum).abs
    rw [Real.dist_eq, ← h3.tsum_sub h1]
    have h4 : ∀ j, |p n j * ∏ S, s S ^ j S - ν j * ∏ S, s S ^ j S| ≤ |p n j - ν j| := fun j => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hcube hs j).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcube hs j).2
    have h5 : Summable fun j => |p n j * ∏ S, s S ^ j S - ν j * ∏ S, s S ^ j S| :=
      Summable.of_nonneg_of_le (fun j => abs_nonneg _) h4 habs
    exact (norm_tsum_le_tsum_norm (f := fun j => p n j * ∏ S, s S ^ j S - ν j * ∏ S, s S ^ j S)
      h5).trans (h5.tsum_le_tsum h4 habs)
  rw [tendsto_nhds_unique (h s hs) h2]
  exact h1.hasSum
