/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Witness.ReducibleSurvivalRateWitness
public import PricedGrammars.Witness.YaglomWitness
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalSurvivalRates
import PricedGrammars.DerivationLaw.DepthTail.YaglomResidues
import PricedGrammars.Witness.SurvivalLawWitness

/-!
# Witnesses: the constants along the residue classes, and a tail with a power of the depth

Three small grammars on which the limits of the depth tail and of a deep generation are computed.
On `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` at `(1, 0)` and `(1/2, 1/2)` the law is critical of period two:
given a node at depth `n`, the generation at depth `n` from `A`, divided by `n`, lies in the limit
on the axis of `A` along even `n` and on the axis of `B` along odd `n`. On `A → ⟨B⟩ | a`,
`B → ⟨A⟩ | b` at `(1/2, 1/2)` and `(1/8, 7/8)` the law is subcritical of period two, and the two
constants of the depth tail are different numbers. On `A → ⟨A⟩ | ⟨B⟩ | a`, `B → ⟨B⟩ | b` at
`(1/2, 1/4, 1/4)` and `(1/2, 1/2)` the tail from `A` is of order `n (1/2) ^ n`.

## Main results

* `tendsto_derivCensus_div_alternatingPair` — the two directions lie on the two axes, given that the
  derivation law has total mass one from each rule.
* `tendsto_depthTail_div_pow_swapPair` — the two constants are `1/2` and `1`, for `v = (2, 1)`.
* `isProperLaw_swapPairLaw` — the law of the swapping pair is proper.
* `tendsto_depthTail_div_mul_pow_chainPair` — the tail from
  `A` over `n (1/2) ^ n` tends to `1/2`.

## Modeling decisions

* The skeletons and laws are `YaglomWitness.alternatingPair`, `swapPair`, and
  `ReducibleSurvivalRateWitness.chainPair`; in each, rule `0` is `A` and rule `1` is `B`.
* Along a residue class means along `n` with `c R + n = j` in `ZMod 2`, with `c A = 0`, `c B = 1`.

## Scope

* Three hand-built skeletons with one law each; nothing here is a result about every grammar.

## Tags

depth tail, periodic mean matrix, Yaglom limit, witness
-/

@[expose] public section

open Filter MeasureTheory PricedGrammars.Skeleton PricedGrammars.YaglomWitness
  PricedGrammars.ReducibleSurvivalRateWitness
open scoped Matrix Topology

namespace PricedGrammars.ResidueConstantsWitness

/-- **A two-rule matrix that swaps its rules** has period two at the first rule, and its cyclic
classes are the two rules. -/
theorem isPeriod_two_and_isCyclicClassMap {M : Matrix (Fin 2) (Fin 2) ℝ} (h00 : M 0 0 = 0)
    (h11 : M 1 1 = 0) (h01 : 0 < M 0 1) (h10 : 0 < M 1 0) :
    M.IsPeriod 0 2 ∧ M.IsCyclicClassMap 0 2 (fun R => (R.val : ZMod 2)) := by
  have hstep : ∀ k, (Even k → (M ^ k) 0 1 = 0) ∧ (Odd k → (M ^ k) 0 0 = 0) := fun k => by
    induction k with
    | zero => exact ⟨fun _ => by simp, fun h => absurd h (by decide)⟩
    | succ k ih =>
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [ih.2 (by rcases Nat.even_or_odd k with h' | h' <;> grind), h11, zero_mul, mul_zero,
          add_zero]
      · rw [ih.1 (by rcases Nat.even_or_odd k with h' | h' <;> grind), h00, zero_mul, mul_zero,
          add_zero]
  have heven : ∀ k, 0 < (M ^ k) 0 0 → 2 ∣ k := fun k hk => by
    rcases Nat.even_or_odd k with h | h
    · exact h.two_dvd
    · exact absurd ((hstep k).2 h) hk.ne'
  refine ⟨⟨two_pos, heven, fun e _ he => he 2 ?_⟩, fun j k hk => ?_⟩
  · rw [pow_two, Matrix.mul_apply, Fin.sum_univ_two, h00, zero_mul, zero_add]
    exact mul_pos h01 h10
  · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · obtain ⟨m, rfl⟩ := heven k hk
      change ((2 * m : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2)
      rw [ZMod.natCast_eq_natCast_iff']
      omega
    · have hodd : Odd k := by
        rcases Nat.even_or_odd k with h | h
        · exact absurd ((hstep k).1 h) hk.ne'
        · exact h
      obtain ⟨m, rfl⟩ := hodd
      change ((2 * m + 1 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2)
      rw [ZMod.natCast_eq_natCast_iff']
      omega

/-- The mean matrix of the alternating pair at the law `alternatingPairLaw` is `[[0, 2], [1/2, 0]]`.
-/
theorem meanMatrix_alternatingPair :
    alternatingPair.meanMatrix alternatingPairLaw = !![0, 2; 1 / 2, 0] := by
  ext R S
  rw [meanMatrix_apply]
  fin_cases R <;> fin_cases S <;> norm_num [Fin.sum_univ_two, alternatingPairLaw]

/-- **Two directions on the two axes.** On `A → ⟨B⟩⟨B⟩ | a` at `(1, 0)`, `B → ⟨A⟩ | b` at
`(1/2, 1/2)`: given a node at depth `n`, the counts of `A` and of `B` at depth `n` of a derivation
from `A`, divided by `n`, converge in law along the even `n` to `W • (1/2, 0)` and along the odd `n`
to `W • (0, 1)`, with `W` exponential of mean `1/4`. Here the grammar is the alternating pair, its
law is proper, and its derivation law has total mass one from each rule. -/
theorem tendsto_derivCensus_div_alternatingPair
    (hQ : alternatingPair.IsProperLaw alternatingPairLaw)
    (hcons : ∀ T, DerivationLaw.mass (alternatingPair.rowsLaw alternatingPairLaw hQ) T = 1) :
    let P : ℕ → Measure (alternatingPair.Derivation 0) := fun n => ProbabilityTheory.cond
      (CriticalSize.derivPMFOfConsistent (alternatingPair.rowsLaw alternatingPairLaw hQ) hcons
        0).toMeasure {τ | n < DerivationLaw.height τ}
    let Law : (Fin 2 → ℝ) → Filter ℕ → Prop := fun w l =>
      ∀ f : BoundedContinuousFunction (Fin 2 → ℝ) ℝ, Tendsto (fun n : ℕ =>
        ∫ τ, f ((n : ℝ)⁻¹ • fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ∂P n) l
          (𝓝 (∫ x, f (x • w) ∂(ProbabilityTheory.expMeasure (1 / 4 : ℝ)⁻¹)))
    Law ![1 / 2, 0] (atTop ⊓ 𝓟 {n | Even n}) ∧ Law ![0, 1] (atTop ⊓ 𝓟 {n | Odd n}) := by
  intro P Law
  obtain ⟨-, hirr, hρ, -, hnl, -⟩ := alternatingPair_witness
  have hM := meanMatrix_alternatingPair
  obtain ⟨hper, hc⟩ := isPeriod_two_and_isCyclicClassMap
    (M := alternatingPair.meanMatrix alternatingPairLaw) (by rw [hM]; rfl) (by rw [hM]; rfl)
    (by rw [hM]; norm_num) (by rw [hM]; norm_num)
  have h := fun j => tendsto_cond_lt_height_derivCensus_residue_vector hQ hirr hρ hnl hper hc
    (u := ![1 / 4, 1 / 2]) (v := ![2, 1]) (fun R => by fin_cases R <;> norm_num)
    (fun R => by fin_cases R <;> norm_num)
    (by rw [hM]; ext i; fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (by rw [hM]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [dotProduct, Fin.sum_univ_two]) 0 j
  have hB : (∑ T, (![1 / 4, 1 / 2] : Fin 2 → ℝ) T * ∑ p : alternatingPair.Production T,
      alternatingPairLaw T p * ((∑ S, (alternatingPair.mult T p S : ℝ) *
        (![2, 1] : Fin 2 → ℝ) S) ^ 2 - ∑ S, (alternatingPair.mult T p S : ℝ) *
          (![2, 1] : Fin 2 → ℝ) S ^ 2)) / 2 = 1 / 4 := by
    norm_num [Fin.sum_univ_two, alternatingPairLaw]
  simp only [hB] at h
  have hf : ∀ j : Fin 2, {n : ℕ | (((0 : Fin 2).val : ℕ) : ZMod 2) + n = ((j.val : ℕ) : ZMod 2)} =
      {n | n % 2 = j.val} := fun j => by
    ext n
    have hj := j.isLt
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Fin.val_zero, Nat.cast_zero, zero_add,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj]
  have hu : ∀ j : Fin 2, (fun S : Fin 2 => if ((S.val : ℕ) : ZMod 2) = ((j.val : ℕ) : ZMod 2) then
      ((2 : ℕ) : ℝ) * (![1 / 4, 1 / 2] : Fin 2 → ℝ) S else 0) =
        if j = 0 then ![1 / 2, 0] else ![0, 1] := fun j => by
    ext S
    simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt S.isLt]
    fin_cases j <;> fin_cases S <;> norm_num
  have h0 := h (((0 : Fin 2).val : ℕ) : ZMod 2)
  have h1 := h (((1 : Fin 2).val : ℕ) : ZMod 2)
  rw [hf, hu, if_pos rfl] at h0
  rw [hf, hu, if_neg one_ne_zero] at h1
  have e0 : {n : ℕ | Even n} = {n | n % 2 = (0 : Fin 2).val} := Set.ext fun n => Nat.even_iff
  have e1 : {n : ℕ | Odd n} = {n | n % 2 = (1 : Fin 2).val} := Set.ext fun n => Nat.odd_iff
  rw [e0, e1]
  exact ⟨h0, h1⟩

/-- **The swapping pair**: rules `0 = A` and `1 = B`, each with two productions; `A → ⟨B⟩` and
`B → ⟨A⟩` are production `0`, and production `1` calls nothing. -/
abbrev swapPair : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (p : ℕ) = 0 ∧ S ≠ R then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law `(1/2, 1/2)` on the productions of `A` and `(1/8, 7/8)` on those of `B`: the law of the
swapping pair. -/
noncomputable abbrev swapPairLaw : swapPair.ProdFun :=
  fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 / 8 else 7 / 8

/-- The law of the swapping pair is proper. -/
theorem isProperLaw_swapPairLaw : swapPair.IsProperLaw swapPairLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [swapPairLaw]
  · refine (Fin.sum_univ_two _).trans ?_
    fin_cases R <;> norm_num [swapPairLaw]

/-- The mean matrix of the swapping pair at its law is `[[0, 1/2], [1/8, 0]]`. -/
theorem meanMatrix_swapPair : swapPair.meanMatrix swapPairLaw = !![0, 1 / 2; 1 / 8, 0] := by
  ext R S
  rw [meanMatrix_apply]
  fin_cases R <;> fin_cases S <;> norm_num [Fin.sum_univ_two, swapPairLaw]

/-- **Two constants that differ.** On `A → ⟨B⟩ | a` at `(1/2, 1/2)`, `B → ⟨A⟩ | b` at `(1/8, 7/8)`
the mean matrix has radius `1/4`; it swaps the two rules, so its period is two
(`ResidueConstantsWitness.isPeriod_two_and_isCyclicClassMap`), and `v = (2, 1)` is a right vector of
it (`ResidueConstantsWitness.meanMatrix_swapPair`). With `c A = 0`, `c B = 1`, the probability of a
node at depth `n` from rule `R` over `(1/4) ^ n` tends to `κ_j v_R` along the `n` with `c R + n = j`
modulo two, with `κ_0 = 1/2` and `κ_1 = 1`. Here the grammar is the swapping pair and its law
`swapPairLaw` is proper. -/
theorem tendsto_depthTail_div_pow_swapPair (hQ : swapPair.IsProperLaw swapPairLaw) :
    (swapPair.meanMatrix swapPairLaw).realRadius = 1 / 4 ∧
    ∀ R j : Fin 2, Tendsto (fun n : ℕ => (∑' τ : swapPair.Derivation R,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (swapPair.rowsLaw swapPairLaw hQ) τ else 0).toReal / (1 / 4) ^ n)
      (atTop ⊓ 𝓟 {n : ℕ | (R.val + n) % 2 = j.val})
      (𝓝 ((![1 / 2, 1] : Fin 2 → ℝ) j * (![2, 1] : Fin 2 → ℝ) R)) := by
  obtain ⟨-, -, hirr, -, hρ, hsurv⟩ := SurvivalLawWitness.swap_survival_periodic
  change (swapPair.meanMatrix swapPairLaw).IsIrreducible at hirr
  change (swapPair.meanMatrix swapPairLaw).realRadius = 1 / 4 at hρ
  have hv := (hsurv hQ).1
  have hM := meanMatrix_swapPair
  obtain ⟨hper, hc⟩ := isPeriod_two_and_isCyclicClassMap
    (M := swapPair.meanMatrix swapPairLaw) (by rw [hM]; rfl) (by rw [hM]; rfl)
    (by rw [hM]; norm_num) (by rw [hM]; norm_num)
  obtain ⟨κ, -, hκ⟩ := tendsto_depthTail_div_pow_residue swapPairLaw hQ hirr hper hc
    (by rw [hρ]; norm_num) (by rw [hρ]; norm_num)
    (u := ![1 / 4, 1 / 2]) (v := ![2, 1]) (fun R => by fin_cases R <;> norm_num)
    (fun R => by fin_cases R <;> norm_num)
    (by rw [hρ, hM]; ext i; fin_cases i <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (by rw [hρ, hM]; ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    (by norm_num [dotProduct, Fin.sum_univ_two])
  refine ⟨hρ, ?_⟩
  have hf : ∀ R j : Fin 2, {n : ℕ | ((R.val : ℕ) : ZMod 2) + n = ((j.val : ℕ) : ZMod 2)} =
      {n | (R.val + n) % 2 = j.val} := fun R j => by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt j.isLt]
  have key : ∀ R j : Fin 2, Tendsto (fun n : ℕ => (∑' τ : swapPair.Derivation R,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (swapPair.rowsLaw swapPairLaw hQ) τ else 0).toReal / (1 / 4) ^ n)
      (atTop ⊓ 𝓟 {n : ℕ | (R.val + n) % 2 = j.val})
      (𝓝 (κ ((j.val : ℕ) : ZMod 2) * (![2, 1] : Fin 2 → ℝ) R)) := fun R j => by
    have h := hκ R ((j.val : ℕ) : ZMod 2)
    rwa [hf, hρ] at h
  have hsub : ∀ j : Fin 2, Tendsto (fun m : ℕ => 2 * m + j.val) atTop
      (atTop ⊓ 𝓟 {n : ℕ | ((0 : Fin 2).val + n) % 2 = j.val}) := fun j =>
    tendsto_inf.2 ⟨tendsto_atTop_mono (fun m => by change m ≤ 2 * m + j.val; omega) tendsto_id,
      tendsto_principal.2 (Eventually.of_forall fun m => by
        have hj := j.isLt
        rw [Set.mem_ofPred_eq, Fin.val_zero]
        omega)⟩
  have h0 : κ (((0 : Fin 2).val : ℕ) : ZMod 2) = 1 / 2 := by
    have h := tendsto_nhds_unique (((key 0 0).comp (hsub 0)).congr fun m => (hv m).1)
      tendsto_const_nhds
    norm_num at h ⊢
    linarith
  have h1 : κ (((1 : Fin 2).val : ℕ) : ZMod 2) = 1 := by
    have h := tendsto_nhds_unique (((key 0 1).comp (hsub 1)).congr fun m => (hv m).2)
      tendsto_const_nhds
    norm_num at h ⊢
    linarith
  intro R j
  have h := key R j
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
  · rwa [h0] at h
  · rwa [h1] at h

/-- **A tail with a power of the depth.** On `A → ⟨A⟩ | ⟨B⟩ | a` at `(1/2, 1/4, 1/4)`,
`B → ⟨B⟩ | b` at `(1/2, 1/2)` the probability of a node at depth `n` from `A`, divided by
`n (1/2) ^ n`, tends to `1/2`. -/
theorem tendsto_depthTail_div_mul_pow_chainPair
    (hQ : chainPair.IsProperLaw (chainPairLaw (1 / 2))) :
    Tendsto (fun n : ℕ => (∑' τ : chainPair.Derivation 0, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (chainPair.rowsLaw (chainPairLaw (1 / 2)) hQ) τ else 0).toReal /
        (n * (1 / 2 : ℝ) ^ n)) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (n : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [(tail_start_eq hQ n).1]
  field_simp
  ring

end PricedGrammars.ResidueConstantsWitness
