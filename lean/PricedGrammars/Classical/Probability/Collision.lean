/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The collision probability of two independent draws

Two independent draws on a countable set `T` with measurable points, the first from a law `μ` and
the second from a law `ν`, coincide with probability `∑' x, μ {x} * ν {x}`. For `ν = μ` this is
the collision probability of `μ`, the quantity whose negative logarithm is the Rényi entropy of
order two. This file proves the identity in its usual carriers and the elementary bounds.

## Main results

* `MeasureTheory.Measure.prod_setOf_fst_eq_snd` — under `μ.prod ν` the diagonal has measure
  `∑' x, μ {x} * ν {x}`.
* `ProbabilityTheory.IndepFun.measure_setOf_eq` — two independent random variables with values in
  `T` agree with probability `∑' x, P (X = x) * P (Y = x)`.
* `MeasureTheory.Measure.infinitePi_setOf_eval_eq_eval`,
  `MeasureTheory.Measure.pi_setOf_eval_eq_eval` — under a product of probability laws, two
  different coordinates `i ≠ j` agree with probability `∑' x, μ i {x} * μ j {x}`.
* `MeasureTheory.tsum_measure_singleton_mul_le_iSup` — for a probability law `μ`, the collision
  sum is at most the largest point mass `⨆ x, ν {x}`;
  `MeasureTheory.tsum_measure_singleton_mul_le_one` — for two probability laws it is at most one.
* `MeasureTheory.tendsto_tsum_measure_preimage_singleton_sq` — for probability laws `μ n` on a
  countable space with measurable points and an `ℕ`-valued map, if the masses of the values `0`
  and `2` are bounded below by sequences tending to `a` and `b` with `a + b = 1`, the collision
  probability of the image law tends to `a² + b²`.

## Modeling decisions

* **Countable outcomes.** The identities assume `T` countable with measurable singletons, so the
  diagonal is the countable disjoint union of the points `{x} ×ˢ {x}`. The two bounds need
  measurable singletons only: they hold for any outcome space.
* **Extended reals.** The collision quantities are measure values or `tsum`s in `ℝ≥0∞`; only
  `tendsto_tsum_measure_preimage_singleton_sq` takes real lower bounds and real limits `a`, `b`,
  read through `ENNReal.ofReal`.
* **Three carriers.** The identity is stated for a product measure on `T × T`, for a pair of
  independent random variables on any probability space, and for two coordinates of a product
  of probability laws (finite `MeasureTheory.Measure.pi` or arbitrary
  `MeasureTheory.Measure.infinitePi`).

## Scope

Only the collision of two draws is treated. The Cauchy–Schwarz bound `(∑' x, μ {x} * ν {x})² ≤ (∑'
x, μ {x}²) (∑' x, ν {x}²)` and the equality case for the uniform law on a finite set are not proved
here. No statement is made for laws with a diffuse part on an uncountable space.

## References

* A. Rényi, *On measures of entropy and information*, Proc. Fourth Berkeley Symp. Math. Statist.
  Prob., Vol. 1, University of California Press, 1961, 547–561.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  Lemma 2.10.1.

## Tags

collision probability, Rényi entropy, independent draws, diagonal
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace MeasureTheory

variable {T : Type*} [MeasurableSpace T]

/-- **The collision sum is at most the largest point mass.** For a probability law `μ`,
`∑' x, μ {x} * ν {x} ≤ ⨆ x, ν {x}`. -/
theorem tsum_measure_singleton_mul_le_iSup [MeasurableSingletonClass T] (μ ν : Measure T)
    [IsProbabilityMeasure μ] : ∑' x, μ {x} * ν {x} ≤ ⨆ x, ν {x} := by
  have hμ : ∑' x, μ {x} ≤ 1 := by
    have h := tsum_meas_le_meas_iUnion_of_disjoint μ (As := fun x : T => ({x} : Set T))
      (fun x => measurableSet_singleton x)
      (fun a b hab => Set.disjoint_singleton.2 hab)
    exact h.trans prob_le_one
  calc ∑' x, μ {x} * ν {x} ≤ ∑' x, μ {x} * ⨆ y, ν {y} :=
        ENNReal.tsum_le_tsum fun x => by gcongr; exact le_iSup (fun y => ν {y}) x
    _ = (∑' x, μ {x}) * ⨆ y, ν {y} := ENNReal.tsum_mul_right
    _ ≤ 1 * ⨆ y, ν {y} := by gcongr
    _ = ⨆ y, ν {y} := one_mul _

/-- **The collision sum of two probability laws is at most one.** -/
theorem tsum_measure_singleton_mul_le_one [MeasurableSingletonClass T] (μ ν : Measure T)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : ∑' x, μ {x} * ν {x} ≤ 1 :=
  (tsum_measure_singleton_mul_le_iSup μ ν).trans (iSup_le fun _ => prob_le_one)

variable [MeasurableSingletonClass T] [Countable T]

/-- **The diagonal under a product measure.** `(μ.prod ν) {p | p.1 = p.2} = ∑' x, μ {x} * ν {x}`
on a countable space with measurable points. -/
theorem Measure.prod_setOf_fst_eq_snd (μ ν : Measure T) [SFinite ν] :
    (μ.prod ν) {p : T × T | p.1 = p.2} = ∑' x, μ {x} * ν {x} := by
  have hset : {p : T × T | p.1 = p.2} = ⋃ x : T, ({x} : Set T) ×ˢ ({x} : Set T) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨p.2, h, rfl⟩, fun ⟨x, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hset, measure_iUnion]
  · exact tsum_congr fun x => Measure.prod_prod _ _
  · intro x y hxy
    refine Set.disjoint_left.2 fun p hp hp' => hxy ?_
    simp only [Set.mem_prod, Set.mem_singleton_iff] at hp hp'
    exact hp.1.symm.trans hp'.1
  · exact fun x => (measurableSet_singleton x).prod (measurableSet_singleton x)

/-- **Two coordinates of an arbitrary product of probability laws.** Under
`Measure.infinitePi μ`, the coordinates `i ≠ j` agree with probability
`∑' x, μ i {x} * μ j {x}`. -/
theorem Measure.infinitePi_setOf_eval_eq_eval {ι : Type*} (μ : ι → Measure T)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    Measure.infinitePi μ {ω | ω i = ω j} = ∑' x, μ i {x} * μ j {x} := by
  classical
  have hset : {ω : ι → T | ω i = ω j} =
      ⋃ x : T, (↑({i, j} : Finset ι) : Set ι).pi fun _ => ({x} : Set T) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_pi, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun h => ⟨ω j, h, rfl⟩, fun ⟨x, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hset, measure_iUnion]
  · refine tsum_congr fun x => ?_
    rw [Measure.infinitePi_pi μ fun _ _ => measurableSet_singleton x, Finset.prod_pair hij]
  · intro x y hne
    refine Set.disjoint_left.2 fun ω h h' => hne ?_
    have h1 := h i (by simp)
    have h2 := h' i (by simp)
    rw [Set.mem_singleton_iff] at h1 h2
    exact h1.symm.trans h2
  · exact fun x => MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton x

/-- **Two coordinates of a finite product of probability laws.** Under `Measure.pi μ`, the
coordinates `i ≠ j` agree with probability `∑' x, μ i {x} * μ j {x}`. -/
theorem Measure.pi_setOf_eval_eq_eval {ι : Type*} [Fintype ι] (μ : ι → Measure T)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    Measure.pi μ {ω | ω i = ω j} = ∑' x, μ i {x} * μ j {x} := by
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.infinitePi_setOf_eval_eq_eval μ hij

end MeasureTheory

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The collision probability of two independent random variables.** Two independent random
variables with values in a countable space with measurable points agree with probability
`∑' x, P (X = x) * P (Y = x)`. -/
theorem IndepFun.measure_setOf_eq {X Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun X Y P) :
    P {ω | X ω = Y ω} = ∑' x, P (X ⁻¹' {x}) * P (Y ⁻¹' {x}) := by
  have hset : {ω | X ω = Y ω} = ⋃ x : T, X ⁻¹' {x} ∩ Y ⁻¹' {x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨Y ω, h, rfl⟩, fun ⟨x, h1, h2⟩ => h1.trans h2.symm⟩
  rw [hset, measure_iUnion]
  · exact tsum_congr fun x => h.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton x)
      (measurableSet_singleton x)
  · intro x y hxy
    refine Set.disjoint_left.2 fun ω hω hω' => hxy ?_
    exact hω.1.symm.trans hω'.1
  · exact fun x => (hX (measurableSet_singleton x)).inter (hY (measurableSet_singleton x))

end ProbabilityTheory

namespace MeasureTheory

open Filter Topology in
open scoped BigOperators in
/-- **The collision probability of an `ℕ`-valued count converges** under probability laws `μ n` on a
countable set, when the masses of the counts `0` and `2` are bounded below by sequences converging
to `a` and `b` with `a + b = 1`: it converges to `a² + b²`. -/
theorem tendsto_tsum_measure_preimage_singleton_sq {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Countable Ω] (μ : ℕ → MeasureTheory.Measure Ω)
    [∀ (n : ℕ), MeasureTheory.IsProbabilityMeasure (μ n)] (f : Ω → ℕ) {L₀ L₂ : ℕ → ℝ} {a b : ℝ}
    (h₀ : ∀ (n : ℕ), ENNReal.ofReal (L₀ n) ≤ (μ n : Set Ω → ENNReal) (f ⁻¹' {(0 : ℕ)}))
    (h₂ : ∀ (n : ℕ), ENNReal.ofReal (L₂ n) ≤ (μ n : Set Ω → ENNReal) (f ⁻¹' {(2 : ℕ)}))
    (hL₀ : Filter.Tendsto L₀ Filter.atTop (nhds a)) (hL₂ : Filter.Tendsto L₂ Filter.atTop (nhds b))
    (hab : a + b = (1 : ℝ)) : Filter.Tendsto (fun n ↦ ∑' (k : ℕ), (μ n : Set Ω → ENNReal) (f ⁻¹'
    {k}) ^ (2 : ℕ)) Filter.atTop (nhds (ENNReal.ofReal (a ^ (2 : ℕ) + b ^ (2 : ℕ)))) := by
  set x : ℕ → ℕ → ℝ := fun n k => (μ n (f ⁻¹' {k})).toReal with hx
  have hfin : ∀ n k, μ n (f ⁻¹' {k}) ≠ ⊤ := fun n k => measure_ne_top _ _
  have hx0 : ∀ n k, 0 ≤ x n k := fun n k => ENNReal.toReal_nonneg
  have hsumE : ∀ n, ∑' k, μ n (f ⁻¹' {k}) = 1 := by
    intro n
    rw [← measure_iUnion (fun i j hij => Set.disjoint_left.2 fun ω hi hj => hij (hi.symm.trans hj))
      (fun k => MeasurableSet.of_discrete)]
    have : (⋃ k, f ⁻¹' {k}) = Set.univ := by
      ext ω; simp
    rw [this, measure_univ]
  have hhas : ∀ n, HasSum (x n) 1 := by
    intro n
    have hs : Summable (x n) := ENNReal.summable_toReal (by rw [hsumE n]; exact ENNReal.one_ne_top)
    have := hs.hasSum
    rwa [hx, ← ENNReal.tsum_toReal_eq (hfin n), hsumE n, ENNReal.toReal_one] at this
  have hx1 : ∀ n k, x n k ≤ 1 := fun n k => by
    simpa using (hhas n).summable.le_tsum k (fun j _ => hx0 n j) |>.trans_eq (hhas n).tsum_eq
  have hsq : ∀ n, Summable fun k => x n k ^ 2 := fun n =>
    (hhas n).summable.of_nonneg_of_le (fun k => sq_nonneg _)
      (fun k => by nlinarith [hx0 n k, hx1 n k])
  have hrepr : ∀ n, ∑' k : ℕ, μ n (f ⁻¹' {k}) ^ 2 = ENNReal.ofReal (∑' k, x n k ^ 2) := by
    intro n
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => sq_nonneg _) (hsq n)]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_pow (hx0 n k), hx, ENNReal.ofReal_toReal (hfin n k)]
  simp_rw [hrepr]
  refine ENNReal.tendsto_ofReal ?_
  -- the real squeeze
  set A : ℕ → ℝ := fun n => x n 0
  set B : ℕ → ℝ := fun n => x n 2
  have hA : ∀ n, L₀ n ≤ A n := fun n =>
    (ENNReal.ofReal_le_iff_le_toReal (hfin n 0)).1 (h₀ n)
  have hB : ∀ n, L₂ n ≤ B n := fun n =>
    (ENNReal.ofReal_le_iff_le_toReal (hfin n 2)).1 (h₂ n)
  have hAB : ∀ n, A n + B n ≤ 1 := by
    intro n
    have := (hhas n).summable.sum_le_tsum ({0, 2} : Finset ℕ) (fun j _ => hx0 n j)
    rw [(hhas n).tsum_eq, Finset.sum_pair (by norm_num)] at this
    exact this
  have hlow : ∀ n, A n ^ 2 + B n ^ 2 ≤ ∑' k, x n k ^ 2 := by
    intro n
    have := (hsq n).sum_le_tsum ({0, 2} : Finset ℕ) (fun j _ => sq_nonneg _)
    rwa [Finset.sum_pair (by norm_num)] at this
  have hup : ∀ n, ∑' k, x n k ^ 2 ≤ 1 - A n - B n + (A n ^ 2 + B n ^ 2) := by
    intro n
    have hd : Summable fun k => x n k - x n k ^ 2 := (hhas n).summable.sub (hsq n)
    have h1 := hd.sum_le_tsum ({0, 2} : Finset ℕ)
      (fun j _ => by nlinarith [hx0 n j, hx1 n j])
    rw [Finset.sum_pair (by norm_num)] at h1
    rw [(hhas n).summable.tsum_sub (hsq n), (hhas n).tsum_eq] at h1
    linarith
  have hAlim : Tendsto A atTop (𝓝 a) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun n => 1 - L₂ n) hL₀ ?_ hA
      (fun n => ?_)
    · have : Tendsto (fun n => 1 - L₂ n) atTop (𝓝 (1 - b)) := tendsto_const_nhds.sub hL₂
      rwa [show 1 - b = a by linarith] at this
    · linarith [hAB n, hB n]
  have hBlim : Tendsto B atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun n => 1 - L₀ n) hL₂ ?_ hB
      (fun n => ?_)
    · have : Tendsto (fun n => 1 - L₀ n) atTop (𝓝 (1 - a)) := tendsto_const_nhds.sub hL₀
      rwa [show 1 - a = b by linarith] at this
    · linarith [hAB n, hA n]
  have hsqlim : Tendsto (fun n => A n ^ 2 + B n ^ 2) atTop (𝓝 (a ^ 2 + b ^ 2)) :=
    (hAlim.pow 2).add (hBlim.pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hsqlim ?_ hlow hup
  have : Tendsto (fun n => 1 - A n - B n + (A n ^ 2 + B n ^ 2)) atTop
      (𝓝 (1 - a - b + (a ^ 2 + b ^ 2))) :=
    ((tendsto_const_nhds.sub hAlim).sub hBlim).add hsqlim
  rwa [show 1 - a - b + (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 by linarith] at this

end MeasureTheory
