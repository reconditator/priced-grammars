/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.TwoLeadingClassesWitness
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.PolynomialSystem.ExtinctionCriterion
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.SingleStart
import PricedGrammars.DerivationLaw.Growth.LimitsByFirstProduction

/-!
# Witness: a class of period two entered twice from the start

The grammar `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b`, at probabilities `1/2`, `1/2` at
`s` and `3/4`, `1/4` at `A` and `B`. The rules `A` and `B` form one critical class of rate `3/2` and
period two. From `s` the counts, divided by `(3/2) ^ n`, have a limit along every residue class, and
the limit is not a random multiple of one vector; from `A` there is no limit along all generations.

## Main definitions

* `enteredPair`, `enteredPairLaw` — the skeleton and the law.
* `enteredPairMatrix` — the mean matrix over its radius.

## Main results

* `eq_iff_even_of_pow_ne_zero`: the parity of a walk.
* `exists_limits`: a random limit with no one direction along every residue class.
* `exists_limits_from_A`: from `A` the count of `A`, divided by `(3/2) ^ n`, converges almost surely
  along the even and along the odd generations.
* `not_ae_exists_tendsto_from_A`: from `A` it is not almost sure that the count of `A`, divided by
  `(3/2) ^ n`, converges along all generations.

## Modeling decisions

* The rules are `0 = s`, `1 = A`, `2 = B` in `Fin 3`; residues are read modulo two.

## Scope

* One grammar at one law.

## Tags

witness, grammar, period, direction
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix Filter MeasureTheory MultitypeGaltonWatson
  PricedGrammars.Skeleton
open scoped Topology

namespace PricedGrammars.PeriodTwoEnteredTwiceWitness

/-- The period-two witness skeleton `s → ⟨A⟩ | ⟨B⟩`, `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b` (rules
`0 = s`, `1 = A`, `2 = B`; production `0` of each rule is its first listed production). -/
@[reducible] def enteredPair : Skeleton (Fin 3) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S =>
    if R.val = 0 then (if S.val = p.val + 1 then 1 else 0)
    else if p.val = 0 ∧ S.val ≠ 0 ∧ S ≠ R then 2 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The law of the period-two witness: `(1/2, 1/2)` at `s`, `(3/4, 1/4)` at `A` and at `B`. -/
@[reducible] noncomputable def enteredPairLaw : enteredPair.ProdFun :=
  fun R p => if R.val = 0 then 1 / 2 else if p.val = 0 then 3 / 4 else 1 / 4

/-- The law of the period-two witness is proper. -/
theorem isProperLaw_enteredPairLaw : enteredPair.IsProperLaw enteredPairLaw := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [enteredPairLaw]
  · rw [Fin.sum_univ_two (fun p : Fin 2 => enteredPairLaw R p)]
    fin_cases R <;> norm_num [enteredPairLaw]

/-- The mean matrix of the law of the period-two witness. -/
theorem meanMatrix_enteredPairLaw :
    enteredPair.meanMatrix enteredPairLaw = !![0, 1 / 2, 1 / 2; 0, 0, 3 / 2; 0, 3 / 2, 0] := by
  ext i j
  have h : enteredPair.meanMatrix enteredPairLaw i j =
      enteredPairLaw i 0 * (enteredPair.mult i 0 j : ℝ) + enteredPairLaw i 1 *
        (enteredPair.mult i 1 j : ℝ) :=
    Fin.sum_univ_two (fun p : Fin 2 => enteredPairLaw i p * (enteredPair.mult i p j : ℝ))
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num [enteredPairLaw, Fin.ext_iff]

/-- The mean matrix of the law of the period-two witness has radius `3/2`. -/
theorem realRadius_enteredPairLaw : (enteredPair.meanMatrix enteredPairLaw).realRadius = 3 / 2 := by
  refine Matrix.realRadius_eq_of_mulVec_eq (v := ![2 / 3, 1, 1]) (fun i j => ?_) (fun i => ?_)
    (by norm_num) fun i => ?_
  · rw [meanMatrix_enteredPairLaw]
    fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num
  · rw [meanMatrix_enteredPairLaw]
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- The mean matrix of the law of the period-two witness over its radius. -/
noncomputable def enteredPairMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
    !![0, 1 / 3, 1 / 3; 0, 0, 1; 0, 1, 0]

/-- The mean matrix of the law of the period-two witness over `3/2` is `enteredPairMatrix`. -/
theorem inv_smul_meanMatrix_enteredPairLaw :
    (3 / 2 : ℝ)⁻¹ • enteredPair.meanMatrix enteredPairLaw = enteredPairMatrix := by
  rw [meanMatrix_enteredPairLaw]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [enteredPairMatrix, Matrix.smul_apply]

/-- The matrix `enteredPairMatrix` is nonnegative. -/
theorem enteredPairMatrix_nonneg : ∀ i j, 0 ≤ enteredPairMatrix i j := fun i j => by
  fin_cases i <;> fin_cases j <;> norm_num [enteredPairMatrix]

/-- The square of `enteredPairMatrix` is the matrix `TwoLeadingClassesWitness.sideMatrix`. -/
theorem enteredPairMatrix_sq : enteredPairMatrix ^ 2 = TwoLeadingClassesWitness.sideMatrix := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [enteredPairMatrix, TwoLeadingClassesWitness.sideMatrix, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.cons_val_two]

/-- Every positive even power of `enteredPairMatrix` is `TwoLeadingClassesWitness.sideMatrix`. -/
theorem enteredPairMatrix_pow_even {m : ℕ} (hm : 0 < m) : enteredPairMatrix ^ (2 * m) =
    TwoLeadingClassesWitness.sideMatrix := by
  rw [pow_mul, enteredPairMatrix_sq, TwoLeadingClassesWitness.sideMatrix_pow hm]

/-- In `enteredPairMatrix` no walk of positive length ends at `s`. -/
theorem enteredPairMatrix_col_zero {k : ℕ} (hk : 0 < k) (a : Fin 3) : (enteredPairMatrix ^ k) a 0 =
    0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : enteredPairMatrix b 0 = 0 := by fin_cases b <;> norm_num [enteredPairMatrix]
  rw [this, mul_zero]

/-- In `enteredPairMatrix` no rule reaches `s`. -/
theorem ne_zero_of_reachable {a b : Fin 3} (h : enteredPairMatrix.Reachable a b) : b ≠ 0 := by
  obtain ⟨k, hk, hp⟩ := h
  rintro rfl
  rw [enteredPairMatrix_col_zero hk a] at hp
  exact lt_irrefl _ hp

/-- In `enteredPairMatrix` the rules `A` and `B` reach each other and themselves. -/
theorem reachable_enteredPairMatrix {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    enteredPairMatrix.Reachable a b := by
  by_cases h : a = b
  · subst h
    refine ⟨2, two_pos, ?_⟩
    rw [enteredPairMatrix_sq]
    fin_cases a <;> first | exact absurd rfl ha | norm_num [TwoLeadingClassesWitness.sideMatrix]
  · refine Matrix.reachable_of_apply_pos ?_
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl h | norm_num
        [enteredPairMatrix]

/-- The matrix `enteredPairMatrix` has spectral radius at most one. -/
theorem spectralRadius_enteredPairMatrix_le :
    spectralRadius ℂ (enteredPairMatrix.map Complex.ofReal) ≤ 1 := by
  rw [← Matrix.realRadius_le_one_iff]
  refine Matrix.realRadius_le_of_mulVec_le (v := fun _ => 1) enteredPairMatrix_nonneg
    (fun _ => one_pos)
    zero_le_one fun i => ?_
  fin_cases i <;>
    norm_num [enteredPairMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two]

/-- Two is a period of the powers of `enteredPairMatrix`. -/
theorem hasPowerLimitsMod_enteredPairMatrix : HasPowerLimitsMod enteredPairMatrix 2 :=
  hasPowerLimitsMod_of_loop enteredPairMatrix_nonneg spectralRadius_enteredPairMatrix_le two_pos
    fun C hC c hc => by
    have hc0 := ne_zero_of_reachable (hC.1.connected c hc c hc)
    rw [enteredPairMatrix_sq]
    fin_cases c <;> first | exact absurd rfl hc0 | norm_num [TwoLeadingClassesWitness.sideMatrix]

/-- In `enteredPairMatrix` every rule has critical height at most one. -/
theorem ruleHeight_enteredPairMatrix_le_one (R : Fin 3) : ruleHeight enteredPairMatrix R ≤ 1 := by
  by_contra hh
  have h := (add_one_le_ruleHeight_iff enteredPairMatrix_nonneg (M := enteredPairMatrix) (k := 1)
    (R := R)).1 (by omega)
  obtain ⟨C, hC, c, hc, -, h1 | ⟨S, hS, hcS, -⟩⟩ := h
  · exact absurd h1 one_ne_zero
  · have hc0 := ne_zero_of_reachable (hC.1.connected c hc c hc)
    have hS0 := ne_zero_of_reachable hcS
    exact hS (hC.1.maximal S ⟨c, hc, reachable_enteredPairMatrix hS0 hc0⟩ ⟨c, hc, hcS⟩)

/-- The offspring laws of the period-two witness. -/
noncomputable abbrev offspring : Fin 3 → Measure (Fin 3 → ℕ) :=
  (enteredPair.offspringSystem enteredPairLaw isProperLaw_enteredPairLaw.1).offspringMeasure

/-- They are probability measures. -/
instance isProbabilityMeasure_offspring (R : Fin 3) : IsProbabilityMeasure (offspring R) :=
  MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
    (isProbabilistic_offspringSystem isProperLaw_enteredPairLaw) R

/-- The mean matrix of the offspring laws of the period-two witness over its radius is
`enteredPairMatrix`. -/
theorem inv_smul_meanMatrix_offspring : (3 / 2 : ℝ)⁻¹ •
    (enteredPair.offspringSystem enteredPairLaw isProperLaw_enteredPairLaw.1).meanMatrix =
      enteredPairMatrix := by
  rw [meanMatrix_offspringSystem enteredPairLaw isProperLaw_enteredPairLaw.1,
    inv_smul_meanMatrix_enteredPairLaw]

/-- **The parity of a walk** in `enteredPairMatrix`: a walk from `A` or `B` stays in `A` and `B`,
and is back at the rule where it started exactly when its length is even. -/
theorem eq_iff_even_of_pow_ne_zero {c : Fin 3} (hc : c ≠ 0) (n : ℕ) :
    ∀ S, (enteredPairMatrix ^ n) c S ≠ 0 → S ≠ 0 ∧ (S = c ↔ n % 2 = 0) := by
  induction n with
  | zero =>
    intro S hS
    rw [pow_zero, Matrix.one_apply] at hS
    have e : c = S := by_contra fun h => hS (if_neg h)
    exact ⟨e ▸ hc, iff_of_true e.symm rfl⟩
  | succ n ih =>
    intro S hS
    rw [pow_succ, Matrix.mul_apply] at hS
    obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hT
    obtain ⟨hT0, hTc⟩ := ih T h1
    have h3 : S ≠ 0 ∧ S ≠ T := by
      rcases Fin.fin3_cases T with rfl | rfl | rfl <;>
        rcases Fin.fin3_cases S with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hT0
          | exact absurd rfl h2
          | exact ⟨by decide, by decide⟩
    refine ⟨h3.1, ?_⟩
    have h4 : S = c ↔ ¬ T = c := by
      clear hS hT h1 h2 hTc ih
      revert S T c
      decide
    rw [h4, hTc]
    omega

/-- Under the law of the period-two witness, from `s` the mean counts of `A` and of `B`, over
`(3/2) ^ n`, are `1/3` in every generation after the start. -/
theorem pow_start_apply {S : Fin 3} (hS : S ≠ 0) (n : ℕ) : (enteredPairMatrix ^ (n + 1)) 0 S =
    1 / 3 := by
  have h0 : ∀ n, (enteredPairMatrix ^ (n + 1)) 0 0 = 0 := fun n =>
    enteredPairMatrix_col_zero n.succ_pos 0
  induction n generalizing S with
  | zero =>
    rw [zero_add, pow_one]
    rcases Fin.fin3_cases S with rfl | rfl | rfl
    · exact absurd rfl hS
    · rfl
    · rfl
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, h0, ih (by decide), ih (by decide)]
    rcases Fin.fin3_cases S with rfl | rfl | rfl
    · exact absurd rfl hS
    · simp [enteredPairMatrix]
    · simp [enteredPairMatrix]

/-- Under the law of the period-two witness, almost surely the first generation from `s` is one `A`
or one `B`. -/
theorem ae_first_eq : ∀ᵐ ω ∂offspringArrayLaw offspring, ∃ c : Fin 3, c ≠ 0 ∧
    generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 := by
  have h : ∀ᵐ x ∂offspring 0, ∃ c : Fin 3, c ≠ 0 ∧ x = Pi.single c 1 := by
    rw [MonotonePolySystem.ae_offspringMeasure_iff]
    intro k _
    have hk : ∀ k : Fin 2, ∃ c : Fin 3, c ≠ 0 ∧ enteredPair.mult 0 k = Pi.single c 1 := by decide
    exact hk k
  rw [← map_offspring (μ := offspring) 0 (0 : Fin 3) 0] at h
  have h1 := ae_of_ae_map ((measurable_pi_apply ((0 : Fin 3), 0)).comp
    (measurable_pi_apply 0)).aemeasurable h
  filter_upwards [h1] with ω hω
  have e : generationVector (Pi.single 0 1) 1 ω = ω 0 (0, 0) :=
    funext fun S => generationVector_single_one 0 ω S
  rw [e]
  exact hω

/-- **A random direction along every residue class.** From `s` under the law of the period-two
witness, along `n = 2 m + r` the counts of generation `n` divided by `(3/2) ^ n` converge almost
surely to a random vector `Y`. Almost surely the first generation is one rule `c`, which is `A` or
`B`, and `Y` is zero off one rule: `c` when `r` is odd, the other one of `A` and `B` when `r` is
even. `Y` is positive at `A` with positive probability and at `B` with positive probability, so it
is almost surely equal to `W • u` for no random `W` and no one vector `u`. -/
theorem exists_limits (r : ℕ) : ∃ Y : (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → Fin 3 → ℝ,
    (∀ᵐ ω ∂offspringArrayLaw offspring, ∀ S, 0 ≤ Y ω S ∧ Tendsto (fun m : ℕ =>
      (generationVector (Pi.single 0 1) (2 * m + r) ω S : ℝ) / (3 / 2) ^ (2 * m + r)) atTop
        (𝓝 (Y ω S))) ∧
    (∀ᵐ ω ∂offspringArrayLaw offspring, ∃ c : Fin 3, c ≠ 0 ∧
      generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 ∧
        ∀ S, Y ω S ≠ 0 → S ≠ 0 ∧ (S = c ↔ r % 2 = 1)) ∧
    0 < offspringArrayLaw offspring {ω | Y ω 1 ≠ 0} ∧
    0 < offspringArrayLaw offspring {ω | Y ω 2 ≠ 0} ∧
    ¬ ∃ (u : Fin 3 → ℝ) (W : (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → ℝ),
      ∀ᵐ ω ∂offspringArrayLaw offspring, ∀ S, Y ω S = W ω * u S := by
  obtain ⟨Y, -, h1, h2, h3⟩ := exists_limits_of_first_eq_single
    (F := enteredPair.offspringSystem enteredPairLaw isProperLaw_enteredPairLaw.1) (ρ := 3 / 2)
    (by norm_num) two_pos
      (by rw [inv_smul_meanMatrix_offspring]; exact hasPowerLimitsMod_enteredPairMatrix)
    (by rw [inv_smul_meanMatrix_offspring]; exact ruleHeight_enteredPairMatrix_le_one) 0 r
  simp only [inv_smul_meanMatrix_offspring] at h2
  have hzero : ∀ᵐ ω ∂offspringArrayLaw offspring, ∃ c : Fin 3, c ≠ 0 ∧
      generationVector (Pi.single 0 1) 1 ω = Pi.single c 1 ∧
        ∀ S, Y ω S ≠ 0 → S ≠ 0 ∧ (S = c ↔ r % 2 = 1) := by
    filter_upwards [ae_first_eq, h3] with ω ⟨c, hc, hfc⟩ hω
    refine ⟨c, hc, hfc, fun S hS => by_contra fun hno => hS (hω c S hfc ?_)⟩
    filter_upwards [eventually_ge_atTop 1] with m hm
    by_contra hne
    have h4 : (enteredPairMatrix ^ (2 * m + r - 1)) c S ≠ 0 := by
      rw [← inv_smul_meanMatrix_offspring, inv_smul_pow_apply]
      exact div_ne_zero hne (pow_ne_zero _ (by norm_num))
    obtain ⟨h5, h6⟩ := eq_iff_even_of_pow_ne_zero hc _ S h4
    exact hno ⟨h5, h6.trans (by omega)⟩
  have hpos : ∀ S, S ≠ 0 → 0 < offspringArrayLaw offspring {ω | Y ω S ≠ 0} := fun S hS => by
    refine measure_ne_zero_pos_of_integral_ne_zero (f := fun ω => Y ω S) ?_
    rw [h2 S (1 / 3) (tendsto_const_nhds.congr' ?_)]
    · norm_num
    · filter_upwards [eventually_ge_atTop 1] with m hm
      rw [show 2 * m + r = 2 * m + r - 1 + 1 by omega, pow_start_apply hS]
  refine ⟨Y, h1, hzero, hpos 1 (by decide), hpos 2 (by decide),
    not_exists_ae_eq_mul_of_disjoint (hpos 1 (by decide)) (hpos 2 (by decide)) ?_⟩
  filter_upwards [hzero] with ω ⟨c, hc, h0, hω⟩
  by_contra hno
  push Not at hno
  have h4 := (hω 1 hno.1).2.trans (hω 2 hno.2).2.symm
  clear hω h0
  revert c
  decide

/-- **From `A` the count of `A` converges along the even and along the odd generations**: under the
law of the period-two witness, along `n = 2 m + r` the count of `A` in generation `n`, divided by
`(3/2) ^ n`, converges almost surely to an integrable limit, of mean `1` when `r` is even and `0`
when `r` is odd. -/
theorem exists_limits_from_A (r : ℕ) : ∃ L : (ℕ → Fin 3 × ℕ → Fin 3 → ℕ) → ℝ,
    Integrable L (offspringArrayLaw offspring) ∧
    (∀ᵐ ω ∂offspringArrayLaw offspring, 0 ≤ L ω ∧ Tendsto (fun m : ℕ =>
      (generationVector (Pi.single 1 1) (2 * m + r) ω 1 : ℝ) / (3 / 2) ^ (2 * m + r)) atTop
        (𝓝 (L ω))) ∧
    ∫ ω, L ω ∂offspringArrayLaw offspring = if r % 2 = 0 then 1 else 0 := by
  obtain ⟨Y, h0, h1, h2, -⟩ := exists_limits_of_first_eq_single
    (F := enteredPair.offspringSystem enteredPairLaw isProperLaw_enteredPairLaw.1) (ρ := 3 / 2)
    (by norm_num) two_pos
      (by rw [inv_smul_meanMatrix_offspring]; exact hasPowerLimitsMod_enteredPairMatrix)
    (by rw [inv_smul_meanMatrix_offspring]; exact ruleHeight_enteredPairMatrix_le_one) 1 r
  simp only [inv_smul_meanMatrix_offspring] at h2
  refine ⟨fun ω => Y ω 1, h0 1, h1.mono fun ω hω => hω 1,
    h2 1 _ (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with m hm
  by_cases hr : r % 2 = 0
  · obtain ⟨k, hk, hk0⟩ : ∃ k, 2 * m + r = 2 * k ∧ 0 < k := ⟨m + r / 2, by omega, by omega⟩
    rw [if_pos hr, hk, enteredPairMatrix_pow_even hk0]
    rfl
  · rw [if_neg hr]
    by_contra hne
    have h := (eq_iff_even_of_pow_ne_zero (c := 1) (by decide) _ 1 (Ne.symm hne)).2.1 rfl
    omega

/-- **From `A` there is no limit along all generations**: under the law of the period-two witness it
is not almost sure that the count of `A` in generation `n`, divided by `(3/2) ^ n`, converges. -/
theorem not_ae_exists_tendsto_from_A : ¬ ∀ᵐ ω ∂offspringArrayLaw offspring, ∃ y : ℝ,
    Tendsto (fun n : ℕ => (generationVector (Pi.single 1 1) n ω 1 : ℝ) / (3 / 2) ^ n) atTop
      (𝓝 y) := by
  intro h
  obtain ⟨L₀, -, h0, m0⟩ := exists_limits_from_A 0
  obtain ⟨L₁, -, h1, m1⟩ := exists_limits_from_A 1
  have hsub : ∀ r : ℕ, Tendsto (fun m : ℕ => 2 * m + r) atTop atTop := fun r =>
    tendsto_atTop_mono (fun m => by change m ≤ 2 * m + r; omega) tendsto_id
  have e : ∫ ω, L₀ ω ∂offspringArrayLaw offspring = ∫ ω, L₁ ω ∂offspringArrayLaw offspring := by
    refine integral_congr_ae ?_
    filter_upwards [h, h0, h1] with ω ⟨y, hy⟩ a0 a1
    exact (tendsto_nhds_unique a0.2 (hy.comp (hsub 0))).trans
      (tendsto_nhds_unique (hy.comp (hsub 1)) a1.2)
  rw [m0, m1] at e
  norm_num at e

end PricedGrammars.PeriodTwoEnteredTwiceWitness
