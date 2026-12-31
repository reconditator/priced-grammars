/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Analysis.PolynomialScale
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
import Mathlib.Analysis.PSeries
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.BlockProcess

/-!
# A run read again from a later generation

A run is read from the array of its offspring vectors. Dropping the first `N` rows of the array
leaves an array of the same law, and the generations of the run from `N` on are the generations of
that array, started from generation `N`. A statement that holds almost surely from every start
therefore holds almost surely, for one run, from every one of its generations.

## Main definitions

* `dropRows` — an offspring array without its first `N` rows.

## Main results

* `map_dropRows` — it has the law of the offspring array.
* `generationVector_dropRows` — the generations of a run after generation `N`.
* `ae_forall_generationVector_dropRows` — what holds almost surely from every start holds almost
  surely from every generation of a run.
* `measure_generationVector_eq_and_survives_pos` — with positive probability a run passes through a
  given count vector and never dies, when it reaches the vector with positive probability and the
  vector as a start does not die out almost surely.
* `ae_exists_parent` — for the offspring laws of a monotone polynomial system, almost surely a type
  present in a generation has a positive mean number of children from some type present in the
  generation before.
* `exists_eventually_forall_le` — along sets of types in which each member of the next set is
  bounded by a member of the last, the largest value is constant from some step on.
* `ae_exists_le_pow_of_integral_le` — means of the order `n ^ j` bound the counts almost surely by
  the order `n ^ (j + 2)`.

## Modeling decisions

* The restart is stated for all generations at once; starts are vectors of counts, which are
  countably many.

## Scope

* Finitely many types; no condition on the mean matrix.

## Tags

branching process, Markov property, offspring array
-/

@[expose] public section

open Filter MeasureTheory

namespace MultitypeGaltonWatson

section

variable {V : Type*}

/-- An offspring array without its first `N` rows. -/
def dropRows (N : ℕ) (ω : ℕ → V × ℕ → V → ℕ) : ℕ → V × ℕ → V → ℕ := fun n => ω (N + n)

/-- Dropping rows of an offspring array is measurable. -/
theorem measurable_dropRows (N : ℕ) : Measurable (dropRows (V := V) N) :=
  measurable_pi_lambda _ fun n => measurable_pi_apply (N + n)

/-- **Without its first rows an offspring array has the law of an offspring array.** -/
theorem map_dropRows (μ : V → Measure (V → ℕ)) [∀ R, IsProbabilityMeasure (μ R)] (N : ℕ) :
    (offspringArrayLaw μ).map (dropRows N) = offspringArrayLaw μ := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply (measurable_dropRows N)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  have e : dropRows N ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.map (addLeftEmbedding N) : Finset ℕ) : Set ℕ) fun n => t (n - N) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, addLeftEmbedding_apply,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Nat.add_sub_cancel_left]
    exact Iff.rfl
  rw [e, offspringArrayLaw, Measure.infinitePi_pi _ fun i _ => ht _, Finset.prod_map]
  exact Finset.prod_congr rfl fun n _ => by rw [addLeftEmbedding_apply, Nat.add_sub_cancel_left]

end

section

variable {V : Type*} [Fintype V]

/-- **The generations of a run after generation `N`** are the generations of the array without its
first `N` rows, started from generation `N`. -/
theorem generationVector_dropRows (z₀ : V → ℕ) (N n : ℕ) (ω : ℕ → V × ℕ → V → ℕ) :
    generationVector z₀ (N + n) ω =
      generationVector (generationVector z₀ N ω) n (dropRows N ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext S
    rw [← Nat.add_assoc, generationVector_succ, generationVector_succ, ih]
    rfl

/-- **What holds almost surely from every start holds almost surely from every generation of a
run.** -/
theorem ae_forall_generationVector_dropRows {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)]
    {p : (V → ℕ) → (ℕ → V × ℕ → V → ℕ) → Prop} (h : ∀ z, ∀ᵐ ω ∂offspringArrayLaw μ, p z ω)
    (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∀ N, p (generationVector z₀ N ω) (dropRows N ω) := by
  rw [ae_all_iff]; intro N
  have h1 : ∀ᵐ ω ∂offspringArrayLaw μ, ∀ z, p z (dropRows N ω) :=
    ae_all_iff.2 fun z => ae_comp_of_map_eq (measurable_dropRows N) (map_dropRows μ N) (h z)
  filter_upwards [h1] with ω hω using hω _

/-- **With positive probability a run has the count vector `z` in generation `k` and never dies**,
when it has `z` there with positive probability and a run started from `z` does not die out almost
surely. -/
theorem measure_generationVector_eq_and_survives_pos {μ : V → Measure (V → ℕ)}
    [∀ R, IsProbabilityMeasure (μ R)] (z₀ z : V → ℕ) (k : ℕ)
    (hz : offspringArrayLaw μ {ω | generationVector z₀ k ω = z} ≠ 0)
    (hq : ∏ R, extinctionVector μ R ^ z R < 1) :
    0 < offspringArrayLaw μ
      {ω | generationVector z₀ k ω = z ∧ ∀ n, generationVector z₀ n ω ≠ 0} := by
  obtain ⟨A, hA⟩ : ∃ A, A = {ω | generationVector z₀ k ω = z} := ⟨_, rfl⟩
  have hAm : MeasurableSet A := hA ▸ measurable_generationVector z₀ k (measurableSet_singleton z)
  have hD : ∀ n, MeasurableSet {ω : ℕ → V × ℕ → V → ℕ | generationVector z₀ n ω = 0} := fun n =>
    measurable_generationVector z₀ n (measurableSet_singleton 0)
  rw [← hA] at hz
  have ha : 0 < (offspringArrayLaw μ).real A :=
    ENNReal.toReal_pos hz (measure_ne_top _ _)
  -- the probability of the generation followed by an empty generation
  have hle : ∀ n, (offspringArrayLaw μ).real (A ∩ {ω | generationVector z₀ n ω = 0}) ≤
      (offspringArrayLaw μ).real A * ∏ R, extinctionVector μ R ^ z R := fun n => by
    have h := setIntegral_prod_pow_generationVector_eq μ z₀ (s := 0) ⟨le_rfl, zero_le_one⟩
      (Nat.le_add_right k n) z
    have hfun : (fun ω => ∏ S, (0 : V → ℝ) S ^ generationVector z₀ (k + n) ω S) =
        {ω | generationVector z₀ (k + n) ω = 0}.indicator 1 := by
      funext ω
      rw [Set.indicator_apply]
      simp only [Pi.zero_apply, Fintype.prod_zero_pow_eq_ite, Set.mem_ofPred_eq, Pi.one_apply]
    rw [hfun, ← hA, integral_indicator_one (hD _), measureReal_restrict_apply (hD _),
      Nat.add_sub_cancel_left] at h
    have hsub : A ∩ {ω | generationVector z₀ n ω = 0} ⊆
        {ω | generationVector z₀ (k + n) ω = 0} ∩ A := fun ω hω =>
      ⟨monotone_setOf_generationVector_eq_zero z₀ (Nat.le_add_left n k) hω.2, hω.1⟩
    refine (measureReal_mono hsub).trans (h.le.trans (mul_le_mul_of_nonneg_left ?_ ha.le))
    have h0 : ∀ R, 0 ≤ (genFun μ)^[n] 0 R := fun R =>
      (iterate_genFun_mem_Icc (Set.left_mem_Icc.2 zero_le_one) n).1 R
    exact Finset.prod_le_prod (fun R _ => pow_nonneg (h0 R) _) fun R _ =>
      pow_le_pow_left₀ (h0 R) (iterate_genFun_zero_le extinctionVector_mem_Icc
        genFun_extinctionVector n R) _
  have hmono : Monotone fun n => A ∩ {ω | generationVector z₀ n ω = 0} := fun m n hmn =>
    Set.inter_subset_inter_right A (monotone_setOf_generationVector_eq_zero z₀ hmn)
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top (offspringArrayLaw μ) _)).comp
    (tendsto_measure_iUnion_atTop (μ := offspringArrayLaw μ) hmono)
  have h1 : (offspringArrayLaw μ).real (⋃ n, A ∩ {ω | generationVector z₀ n ω = 0}) ≤
      (offspringArrayLaw μ).real A * ∏ R, extinctionVector μ R ^ z R := le_of_tendsto' hlim hle
  rw [pos_iff_ne_zero]
  intro h0
  have h2 : A ≤ᵐ[offspringArrayLaw μ] ⋃ n, A ∩ {ω | generationVector z₀ n ω = 0} := by
    have h3 : ∀ᵐ ω ∂offspringArrayLaw μ,
        ¬ (generationVector z₀ k ω = z ∧ ∀ n, generationVector z₀ n ω ≠ 0) :=
      measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [h3] with ω hω hωA
    have hωA' : generationVector z₀ k ω = z := by rw [hA] at hωA; exact hωA
    obtain ⟨n, hn⟩ := not_forall_not.1 fun h => hω ⟨hωA', h⟩
    exact Set.mem_iUnion.2 ⟨n, hωA, hn⟩
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h2)
  have h4 : (offspringArrayLaw μ).real A * ∏ R, extinctionVector μ R ^ z R <
      (offspringArrayLaw μ).real A * 1 := mul_lt_mul_of_pos_left hq ha
  rw [mul_one] at h4
  exact absurd (h3.trans h1) h4.not_ge

/-- **For the offspring laws of a monotone polynomial system, almost surely a type present in a
generation has a positive mean number of children from some type present in the generation before.**
-/
theorem ae_exists_parent (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ n S, generationVector z₀ (n + 1) ω S ≠ 0 →
      ∃ R, generationVector z₀ n ω R ≠ 0 ∧ 0 < F.meanMatrix R S := by
  filter_upwards [ae_offspring_eq_zero_of_meanMatrix_eq_zero F] with ω hω n S hS
  rw [generationVector_succ] at hS
  obtain ⟨R, -, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  obtain ⟨i, hi, hiS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
  exact ⟨R, fun h0 => by rw [h0] at hi; simp at hi,
    lt_of_le_of_ne (F.meanMatrix_nonneg R S) fun h0 => hiS (hω n R i S h0.symm)⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **What a first generation of one individual leads to**: for the offspring laws of a monotone
polynomial system, almost surely, if the first generation is one `c`, a type present `n` generations
later is reached from `c` in `n` steps. -/
theorem ae_pow_pos_of_first_eq_single (F : MonotonePolySystem V)
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] (z₀ : V → ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure, ∀ c,
      generationVector z₀ 1 ω = Pi.single c 1 →
        ∀ n S, generationVector z₀ (1 + n) ω S ≠ 0 → 0 < (F.meanMatrix ^ n) c S := by
  filter_upwards
    [ae_forall_generationVector_dropRows (fun z => ae_pow_pos_of_generationVector_ne_zero F z) z₀]
    with ω hω c h n S hS
  rw [generationVector_dropRows] at hS
  obtain ⟨R, hR, hp⟩ := hω 1 n S hS
  rw [h] at hR
  have e : R = c := by_contra fun hne => hR (Pi.single_eq_of_ne hne 1)
  exact e ▸ hp

omit [DecidableEq V] in
/-- **Means of the order `n ^ j` bound the counts by the order `n ^ (j + 2)`**: under a real mean
matrix, if the mean count of the type `S` in generation `n` is at most `K (n + 1) ^ j`, then almost
surely its count is at most `C (n + 1) ^ (j + 2)` in every generation, for some `C`. -/
theorem ae_exists_le_pow_of_integral_le {μ : V → Measure (V → ℕ)} [∀ R, IsProbabilityMeasure (μ R)]
    {M : Matrix V V ℝ} (hM : HasMeanMatrix μ M) (z : V → ℕ) (S : V) {K : ℝ} {j : ℕ}
    (hK : ∀ n, ∫ ω, (generationVector z n ω S : ℝ) ∂offspringArrayLaw μ ≤ K * Real.powScale j n) :
    ∀ᵐ ω ∂offspringArrayLaw μ, ∃ C : ℝ, ∀ n,
      (generationVector z n ω S : ℝ) ≤ C * ((n : ℝ) + 1) ^ (j + 2) := by
  have hmeas : ∀ n, Measurable fun ω : ℕ → V × ℕ → V → ℕ =>
      ENNReal.ofReal ((generationVector z n ω S : ℝ) / ((n : ℝ) + 1) ^ (j + 2)) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_from_nat.comp ((measurable_pi_apply S).comp
      (measurable_generationVector z n))).div_const _)
  have hsum : Summable fun n : ℕ => K * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    exact (h.congr fun n => by rw [Nat.cast_add, Nat.cast_one]).mul_left K
  have hint : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((generationVector z n ω S : ℝ) /
      ((n : ℝ) + 1) ^ (j + 2)) ∂offspringArrayLaw μ ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hmeas n).aemeasurable]
    refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_generationVector hM z n S).div_const _)
      (Eventually.of_forall fun ω => by positivity), integral_div]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (div_le_div_of_nonneg_right (hK n) (pow_pos hn _).le).trans (le_of_eq ?_)
    unfold Real.powScale
    rw [pow_add]
    field_simp
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hint] with ω hω
  refine ⟨(∑' n : ℕ, ENNReal.ofReal ((generationVector z n ω S : ℝ) /
    ((n : ℝ) + 1) ^ (j + 2))).toReal, fun n => ?_⟩
  have h := (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (ENNReal.le_tsum (f := fun n : ℕ =>
    ENNReal.ofReal ((generationVector z n ω S : ℝ) / ((n : ℝ) + 1) ^ (j + 2))) n)
  exact (div_le_iff₀ (by positivity)).1 h

end

end MultitypeGaltonWatson

namespace Finite

variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- **The largest value settles.** `A n` are nonempty sets of types, and every member of `A (n + 1)`
has a member of `A n` of at least its value. Then from some `n` on the largest value on `A n` is
constant. -/
theorem exists_eventually_forall_le [Finite V] {α : Type*} [LinearOrder α] (g : V → α)
    {A : ℕ → Set V}
    (hne : ∀ n, (A n).Nonempty) (hstep : ∀ n, ∀ S ∈ A (n + 1), ∃ R ∈ A n, g S ≤ g R) :
    ∃ S₀, ∃ N, ∀ n, N ≤ n → (∀ S ∈ A n, g S ≤ g S₀) ∧ ∃ S ∈ A n, g S = g S₀ := by
  classical
  have hmax : ∀ n, ∃ S ∈ A n, ∀ T ∈ A n, g T ≤ g S := fun n => by
    obtain ⟨S, hS, h⟩ := Set.exists_max_image (A n) g (Set.toFinite _) (hne n)
    exact ⟨S, hS, h⟩
  obtain ⟨W, hW⟩ : ∃ W : Set V, ∀ S, S ∈ W ↔ ∃ n, ∀ T ∈ A n, g T ≤ g S :=
    ⟨{S | ∃ n, ∀ T ∈ A n, g T ≤ g S}, fun _ => Iff.rfl⟩
  obtain ⟨S₁, -, h1⟩ := hmax 0
  obtain ⟨S₀, hS₀, hmin⟩ := Set.exists_min_image W g (Set.toFinite _) ⟨S₁, (hW _).2 ⟨0, h1⟩⟩
  obtain ⟨N, hN⟩ := (hW _).1 hS₀
  have hall : ∀ n, N ≤ n → ∀ S ∈ A n, g S ≤ g S₀ := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact hN
    | succ n _ ih =>
      intro S hS
      obtain ⟨R, hR, h⟩ := hstep n S hS
      exact h.trans (ih R hR)
  refine ⟨S₀, N, fun n hn => ⟨hall n hn, ?_⟩⟩
  obtain ⟨S, hS, h⟩ := hmax n
  exact ⟨S, hS, le_antisymm (hall n hn S hS) (hmin S ((hW S).2 ⟨n, h⟩))⟩

end Finite
