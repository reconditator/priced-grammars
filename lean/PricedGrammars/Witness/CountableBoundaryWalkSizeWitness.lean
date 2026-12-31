/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableBoundaryWalkRootWitness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.LinearCombination
import PricedGrammars.Classical.NonnegKernel.PotentialGraded
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SolvedChargeComparison

/-!
# The boundary walk: the size of its solved charge and of its two expected charges

On the boundary walk `R_0 → a | ⟨R_1⟩ | ⟨R_2⟩`, `R_n → ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩ | ⟨R_{n+2}⟩`
(`n ≥ 1`) at equal shares and the unit charge, the least fixed point at `R_n` lies between
`(7/2)(1 + √2)^n − 1` and `6(1 + √2)^n − 3`, while the expected charge of the priced law at `R_n`
lies between `n + 1` and `7n + 4`: the solved charge is exponential in the level and what the priced
law pays is linear. The expected charge of the root-choice law conditioned on finishing is exactly
`(3(1 + √2)/4)(n + 1)`.

## Main results

* `CountableSkeleton.BoundaryWalkSizeWitness.chargedLfp_mem_Icc` — the solved charge.
* `CountableSkeleton.BoundaryWalkSizeWitness.expectedCharge_pricingOutput_mem_Icc` — the expected
  charge of the priced law.
* `CountableSkeleton.BoundaryWalkSizeWitness.expectedCharge_conditionedLaw` — the expected charge of
  the conditioned root-choice law, exactly.

## Modeling decisions

* The bounds are proved in the reals, on functions `ℕ → ℝ`, and carried to `[0, ∞]` by
  `ENNReal.ofReal`.

## Scope

* One skeleton at one share profile and the unit charge. The two-sided bounds hold at every level;
  their constants are chosen for the proof.

## Tags

witness, countable skeleton, inexact profile, solved charge, expected charge, conditioned law
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace BoundaryWalkSizeWitness

open BoundaryWalkWitness

/-! ### The operators on real functions -/

/-- The value one level below: `z(n − 1)` at `n ≥ 1`, and `0` at `n = 0`, where the first production
is the terminal. -/
def below (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => z n

/-- `below` of a nonnegative function is nonnegative. -/
theorem below_nonneg {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (n : ℕ) : 0 ≤ below z n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact hz n

/-- The charge of the three productions of `R_n` on the boundary walk, at a nonnegative real
function `z` and the unit charge: `1 + z(n − 1)` (`1` at `n = 0`), `1 + z(n + 1)` and
`1 + z(n + 2)`.
-/
theorem prodCharge_ofReal {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (n : ℕ) :
    boundaryWalk.prodCharge boundaryWalk.unitCharge (fun k => ENNReal.ofReal (z k)) (R := n)
        (0 : Fin 3) = ENNReal.ofReal (1 + below z n) ∧
      boundaryWalk.prodCharge boundaryWalk.unitCharge (fun k => ENNReal.ofReal (z k)) (R := n)
        (1 : Fin 3) = ENNReal.ofReal (1 + z (n + 1)) ∧
      boundaryWalk.prodCharge boundaryWalk.unitCharge (fun k => ENNReal.ofReal (z k)) (R := n)
        (2 : Fin 3) = ENNReal.ofReal (1 + z (n + 2)) := by
  have h1 : ∀ k, ENNReal.ofReal (1 + z k) = 1 + ENNReal.ofReal (z k) := fun k => by
    rw [ENNReal.ofReal_add zero_le_one (hz k), ENNReal.ofReal_one]
  refine ⟨?_, ?_, ?_⟩
  · cases n with
    | zero =>
      rw [prodCharge_zero_zero, unitCharge_apply]
      simp [below]
    | succ n =>
      rw [prodCharge_of_ne _ _ (fun h => Nat.succ_ne_zero n h.1), unitCharge_apply]
      exact (h1 n).symm
  · rw [prodCharge_of_ne _ _ (fun h => absurd h.2 (by decide)), unitCharge_apply]
    exact (h1 (n + 1)).symm
  · rw [prodCharge_of_ne _ _ (fun h => absurd h.2 (by decide)), unitCharge_apply]
    exact (h1 (n + 2)).symm

/-- The reciprocal sum of the charged operator at a real function `z`, with equal shares and the
unit charge built into the formula; a term whose denominator vanishes counts as zero. -/
def recip (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (1 + below z n) + 1 / (1 + z (n + 1)) + 1 / (1 + z (n + 2))) / 3

/-- The reciprocal sum is positive at a nonnegative function. -/
theorem recip_pos {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (n : ℕ) : 0 < recip z n := by
  have h0 := below_nonneg hz n
  have h1 := hz (n + 1)
  have h2 := hz (n + 2)
  unfold recip
  positivity

/-- **The charged operator at a nonnegative real function** `z`, on the boundary walk at the unit
charge and the equal shares: `Φ(z)(n) = 1/recip z n`. -/
theorem chargedPhiAtShares_ofReal {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (n : ℕ) :
    boundaryWalk.chargedPhiAtShares boundaryWalk.unitCharge third (fun k => ENNReal.ofReal (z k)) n
      = ENNReal.ofReal (1 / recip z n) := by
  have h0 := below_nonneg hz n
  have h1 := hz (n + 1)
  have h2 := hz (n + 2)
  obtain ⟨e0, e1, e2⟩ := prodCharge_ofReal hz n
  have ht : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [one_div, ENNReal.ofReal_inv_of_pos (recip_pos hz n), chargedPhiAtShares_apply]
  refine congrArg _ ((tsum_fintype _).trans ((Fin.sum_univ_three _).trans ?_))
  rw [e0, e1, e2]
  change (3⁻¹ : ℝ≥0∞) / _ + 3⁻¹ / _ + 3⁻¹ / _ = _
  rw [ht, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold recip
  ring

/-- **The affine map of the expected charge at nonnegative real rows and a nonnegative real
function, at the unit charge**, on the boundary walk. -/
theorem chargePerNode_add_meanMatrix_smul_ofReal {Q : ∀ n, boundaryWalk.Production n → ℝ≥0∞}
    {q : ℕ → Fin 3 → ℝ} (hq : ∀ n p, 0 ≤ q n p)
    (hQ : ∀ n (p : Fin 3), Q n p = ENNReal.ofReal (q n p))
    {z : ℕ → ℝ} (hz : ∀ n, 0 ≤ z n) (n : ℕ) :
    (boundaryWalk.chargePerNode boundaryWalk.unitCharge Q +
        boundaryWalk.meanMatrix Q • fun k => ENNReal.ofReal (z k)) n =
      ENNReal.ofReal (q n 0 * (1 + below z n) + q n 1 * (1 + z (n + 1)) +
        q n 2 * (1 + z (n + 2))) := by
  have h0 := below_nonneg hz n
  have h1 := hz (n + 1)
  have h2 := hz (n + 2)
  obtain ⟨e0, e1, e2⟩ := prodCharge_ofReal hz n
  rw [chargePerNode_add_meanMatrix_smul_apply]
  refine (tsum_fintype _).trans ((Fin.sum_univ_three _).trans ?_)
  rw [e0, e1, e2, hQ, hQ, hQ, ← ENNReal.ofReal_mul (hq n 0), ← ENNReal.ofReal_mul (hq n 1),
    ← ENNReal.ofReal_mul (hq n 2), ← ENNReal.ofReal_add (mul_nonneg (hq n 0) (by positivity))
      (mul_nonneg (hq n 1) (by positivity)), ← ENNReal.ofReal_add (add_nonneg
      (mul_nonneg (hq n 0) (by positivity)) (mul_nonneg (hq n 1) (by positivity)))
      (mul_nonneg (hq n 2) (by positivity))]

/-! ### The solved charge -/

/-- `b = 1 + √2` has `b² = 2b + 1`, `1/b = b − 2` and `2.4 < b < 2.42`. -/
theorem root_facts : (1 + Real.sqrt 2) ^ 2 = 2 * (1 + Real.sqrt 2) + 1 ∧
    (1 + Real.sqrt 2) * ((1 + Real.sqrt 2) - 2) = 1 ∧ 2.4 < 1 + Real.sqrt 2 ∧
      1 + Real.sqrt 2 < 2.42 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨by linear_combination h2, by linear_combination h2, ?_, ?_⟩
  · have : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  · have : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith

/-- The upper function `6 b^n − 3`. Here `b = 1 + √2`. -/
def upper (n : ℕ) : ℝ := 6 * (1 + Real.sqrt 2) ^ n - 3

/-- The lower function `(7/2) b^n − 1`. Here `b = 1 + √2`. -/
def lower (n : ℕ) : ℝ := 7 / 2 * (1 + Real.sqrt 2) ^ n - 1

/-- `b^n ≥ 1`. Here `b = 1 + √2`. -/
theorem one_le_root_pow (n : ℕ) : 1 ≤ (1 + Real.sqrt 2) ^ n :=
  one_le_pow₀ (by linarith [Real.sqrt_nonneg 2])

/-- The upper function is at least `3`. -/
theorem three_le_upper (n : ℕ) : 3 ≤ upper n := by
  have := one_le_root_pow n
  unfold upper
  linarith

/-- The lower function is at least `5/2`. -/
theorem le_lower (n : ℕ) : 5 / 2 ≤ lower n := by
  have := one_le_root_pow n
  unfold lower
  linarith

/-- For `A > 2`, `1/A + 2/A² ≤ 1/(A − 2)`. -/
theorem inv_add_le_inv_sub {A : ℝ} (hA : 2 < A) : 1 / A + 2 / A ^ 2 ≤ 1 / (A - 2) := by
  have h1 : 0 < A - 2 := sub_pos.mpr hA
  have h2 : 0 < A := by linarith
  have h3 : 1 / (A - 2) - (1 / A + 2 / A ^ 2) = 4 / (A ^ 2 * (A - 2)) := by
    field_simp
    ring
  have h4 : 0 < 4 / (A ^ 2 * (A - 2)) := by positivity
  linarith

/-- The upper function is a supersolution. Here, on the boundary walk, the shares are equal and the
charge is the unit charge. -/
theorem isSupersolution_upper : boundaryWalk.IsSupersolution boundaryWalk.unitCharge third
    fun n => ENNReal.ofReal (upper n) := by
  have hz : ∀ n, 0 ≤ upper n := fun n => by linarith [three_le_upper n]
  intro n
  rw [chargedPhiAtShares_ofReal hz]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (recip_pos hz n)]
  cases n with
  | zero =>
    have h1 := hz 1
    have h2 := hz 2
    have h3 : (1 : ℝ) / 3 ≤ recip upper 0 := by
      unfold recip
      have h4 : 0 ≤ 1 / (1 + upper (0 + 1)) := by positivity
      have h5 : 0 ≤ 1 / (1 + upper (0 + 2)) := by positivity
      simp only [below, add_zero, div_one]
      linarith
    have h6 := three_le_upper 0
    nlinarith
  | succ n =>
    obtain ⟨hb2, hbi, hbl, hbu⟩ := root_facts
    set b : ℝ := 1 + Real.sqrt 2 with hb
    have hb0 : 0 < b := by linarith
    -- `u = 6 b^(n+1)`
    set u : ℝ := 6 * b ^ (n + 1) with hu
    have hbn : 1 ≤ b ^ n := one_le_root_pow n
    have hu12 : 12 ≤ u := by
      rw [hu, pow_succ]
      nlinarith
    have hbinv : b⁻¹ = b - 2 := inv_eq_of_mul_eq_one_right hbi
    have e0 : 1 + below upper (n + 1) = u * b⁻¹ - 2 := by
      change 1 + (6 * b ^ n - 3) = _
      rw [hu, pow_succ, ← mul_assoc, mul_assoc, mul_inv_cancel₀ hb0.ne']
      ring
    have e1 : 1 + upper (n + 1 + 1) = u * b - 2 := by
      change 1 + (6 * b ^ (n + 1 + 1) - 3) = _
      rw [hu]
      ring
    have e2 : 1 + upper (n + 1 + 2) = u * b ^ 2 - 2 := by
      change 1 + (6 * b ^ (n + 1 + 2) - 3) = _
      rw [hu]
      ring
    have hupper : upper (n + 1) = u - 3 := rfl
    have hu0 : 0 < u := by linarith
    have hA0 : 2 < u * b⁻¹ := by rw [hbinv]; nlinarith
    have hA1 : 2 < u * b := by nlinarith
    have hA2 : 2 < u * b ^ 2 := by rw [hb2]; nlinarith
    have hsum : 3 / u + 12 / u ^ 2 ≤ 3 * recip upper (n + 1) := by
      have h1 := inv_add_le_inv_sub hA0
      have h2 := inv_add_le_inv_sub hA1
      have h3 := inv_add_le_inv_sub hA2
      have h4 : 3 * recip upper (n + 1) =
          1 / (u * b⁻¹ - 2) + 1 / (u * b - 2) + 1 / (u * b ^ 2 - 2) := by
        rw [recip, e0, e1, e2]
        ring
      have h5 : 1 / (u * b⁻¹) + 1 / (u * b) + 1 / (u * b ^ 2) = 3 / u := by
        have h6 : b + b⁻¹ + b⁻¹ ^ 2 = 3 := by rw [hbinv]; linear_combination hb2
        rw [← h6]
        field_simp
      have h7 : 12 / u ^ 2 ≤ 2 / (u * b⁻¹) ^ 2 + 2 / (u * b) ^ 2 + 2 / (u * b ^ 2) ^ 2 := by
        have h8 : 2 / (u * b⁻¹) ^ 2 + 2 / (u * b) ^ 2 + 2 / (u * b ^ 2) ^ 2 =
            2 * (b ^ 2 + b⁻¹ ^ 2 + b⁻¹ ^ 4) / u ^ 2 := by
          field_simp
        rw [h8]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h9 : 0 ≤ b⁻¹ ^ 4 := by positivity
        have h10 : b ^ 2 + b⁻¹ ^ 2 = 6 := by rw [hbinv]; linear_combination 2 * hb2
        linarith
      rw [h4]
      linarith
    rw [hupper]
    have h11 : 3 ≤ (u - 3) * (3 / u + 12 / u ^ 2) := by
      have h12 : (u - 3) * (3 / u + 12 / u ^ 2) = 3 + 3 * (u - 12) / u ^ 2 := by
        field_simp
        ring
      rw [h12]
      have : 0 ≤ 3 * (u - 12) / u ^ 2 := div_nonneg (by linarith) (by positivity)
      linarith
    have h13 : (u - 3) * (3 / u + 12 / u ^ 2) ≤ (u - 3) * (3 * recip upper (n + 1)) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    linarith

/-- The lower function is a subsolution. Here, on the boundary walk, the shares are equal and the
charge is the unit charge. -/
theorem isSubsolution_lower : boundaryWalk.IsSubsolution boundaryWalk.unitCharge third
    fun n => ENNReal.ofReal (lower n) := by
  have hz : ∀ n, 0 ≤ lower n := fun n => by linarith [le_lower n]
  intro n
  rw [chargedPhiAtShares_ofReal hz]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (recip_pos hz n)]
  obtain ⟨hb2, hbi, hbl, hbu⟩ := root_facts
  have e : ∀ k, 1 + lower k = 7 / 2 * (1 + Real.sqrt 2) ^ k := fun k => by unfold lower; ring
  set b : ℝ := 1 + Real.sqrt 2 with hb
  have hb0 : 0 < b := by linarith
  have hbinv : b⁻¹ = b - 2 := inv_eq_of_mul_eq_one_right hbi
  have h6 : b + b⁻¹ + b⁻¹ ^ 2 = 3 := by rw [hbinv]; linear_combination hb2
  cases n with
  | zero =>
    have h1 : recip lower 0 = (1 + 2 / 7 * (b⁻¹ + b⁻¹ ^ 2)) / 3 := by
      rw [recip, e, e]
      simp only [below, add_zero, zero_add, pow_one]
      field_simp
      ring
    have h2 : lower 0 = 5 / 2 := by unfold lower; norm_num
    have h3 : b⁻¹ + b⁻¹ ^ 2 = 3 - b := by linarith
    rw [h1, h2, h3]
    linarith
  | succ n =>
    have h1 : recip lower (n + 1) = 2 / 7 * (b ^ (n + 1))⁻¹ := by
      have h2 : recip lower (n + 1) = 2 / 7 * (b ^ (n + 1))⁻¹ * ((b + b⁻¹ + b⁻¹ ^ 2) / 3) := by
        rw [recip, e, e]
        change (1 / (1 + lower n) + _ + _) / 3 = _
        rw [e, pow_succ b n, pow_succ b (n + 1), pow_succ b n,
          show b ^ (n + 1 + 2) = b ^ n * b ^ 3 by ring]
        field_simp
      rw [h2, h6]
      ring
    rw [h1]
    have hbn : 0 < b ^ (n + 1) := by positivity
    have h3 : lower (n + 1) = 7 / 2 * b ^ (n + 1) - 1 := rfl
    have h4 : (7 / 2 * b ^ (n + 1) - 1) * (2 / 7 * (b ^ (n + 1))⁻¹) =
        1 - 2 / 7 * (b ^ (n + 1))⁻¹ := by
      field_simp
    rw [h3, h4]
    have : 0 < 2 / 7 * (b ^ (n + 1))⁻¹ := by positivity
    linarith

/-- **The solved charge of the boundary walk is of the order of `(1 + √2)^n`**: at equal shares and
the unit charge, `(7/2)(1 + √2)^n − 1 ≤ Γ̄(R_n) ≤ 6(1 + √2)^n − 3` at every `n`. -/
theorem chargedLfp_mem_Icc (n : ℕ) :
    boundaryWalk.chargedLfp boundaryWalk.unitCharge third n ∈
      Set.Icc (ENNReal.ofReal (7 / 2 * (1 + Real.sqrt 2) ^ n - 1))
        (ENNReal.ofReal (6 * (1 + Real.sqrt 2) ^ n - 3)) := by
  refine ⟨?_, chargedLfp_le_of_isSupersolution isSupersolution_upper n⟩
  refine le_chargedLfp_of_isSubsolution hasChargeFloor_unitCharge
    (fun R => (isShareProfile_third.2 R).le) isSubsolution_lower
    (fun R => ENNReal.ofReal_pos.mpr (by linarith [le_lower R])) isSupersolution_upper
    (fun R => ENNReal.ofReal_le_ofReal ?_) (fun R => ENNReal.ofReal_ne_top) n
  have := one_le_root_pow R
  unfold lower upper
  linarith

/-! ### The priced law's expected charge -/

/-- The least fixed point as a real number. Here, on the boundary walk, the shares are equal and the
charge is the unit charge. -/
def value (n : ℕ) : ℝ := (boundaryWalk.chargedLfp boundaryWalk.unitCharge third n).toReal

/-- The least fixed point is finite and is `value`. Here, on the boundary walk, the shares are equal
and the charge is the unit charge. -/
theorem chargedLfp_eq_ofReal (n : ℕ) :
    boundaryWalk.chargedLfp boundaryWalk.unitCharge third n = ENNReal.ofReal (value n) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (chargedLfp_mem_Icc n).2)).symm

/-- `(7/2) b^n − 1 ≤ value n ≤ 6 b^n − 3`. Here `b = 1 + √2`. -/
theorem value_mem_Icc (n : ℕ) : 7 / 2 * (1 + Real.sqrt 2) ^ n - 1 ≤ value n ∧
    value n ≤ 6 * (1 + Real.sqrt 2) ^ n - 3 := by
  have hb := one_le_root_pow n
  obtain ⟨h1, h2⟩ := chargedLfp_mem_Icc n
  constructor
  · exact (ENNReal.ofReal_le_iff_le_toReal (by rw [chargedLfp_eq_ofReal]
                                               exact ENNReal.ofReal_ne_top)).mp h1
  · exact ENNReal.toReal_le_of_le_ofReal (by linarith) h2

/-- `value` is nonnegative. -/
theorem value_nonneg (n : ℕ) : 0 ≤ value n := ENNReal.toReal_nonneg

/-- The rows of the priced law, as real numbers. Here, on the boundary walk, the shares are equal
and the charge is the unit charge. -/
def pricedRow (n : ℕ) (p : Fin 3) : ℝ :=
  ![value n / (3 * (1 + below value n)), value n / (3 * (1 + value (n + 1))),
    value n / (3 * (1 + value (n + 2)))] p

/-- The rows of the priced law at the equal shares and the unit charge are nonnegative. -/
theorem pricedRow_nonneg (n : ℕ) (p : Fin 3) : 0 ≤ pricedRow n p := by
  have h := value_nonneg n
  have h0 := below_nonneg value_nonneg n
  have h1 := value_nonneg (n + 1)
  have h2 := value_nonneg (n + 2)
  unfold pricedRow
  fin_cases p
  · change 0 ≤ value n / (3 * (1 + below value n)); positivity
  · change 0 ≤ value n / (3 * (1 + value (n + 1))); positivity
  · change 0 ≤ value n / (3 * (1 + value (n + 2))); positivity

/-- The priced law reads `pricedRow`. Here, on the boundary walk, the shares are equal and the
charge is the unit charge.
-/
theorem pricingOutput_eq (n : ℕ) (p : Fin 3) :
    boundaryWalk.pricingOutput boundaryWalk.unitCharge third
      (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) n p =
        ENNReal.ofReal (pricedRow n p) := by
  have hfun : boundaryWalk.chargedLfp boundaryWalk.unitCharge third =
      fun k => ENNReal.ofReal (value k) := funext chargedLfp_eq_ofReal
  have h0 := below_nonneg value_nonneg n
  have h1 := value_nonneg (n + 1)
  have h2 := value_nonneg (n + 2)
  have key : ∀ d : ℝ, 0 ≤ d → (3⁻¹ : ℝ≥0∞) * ENNReal.ofReal (value n) / ENNReal.ofReal (1 + d) =
      ENNReal.ofReal (value n / (3 * (1 + d))) := by
    intro d hd
    have ht : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [ht, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  obtain ⟨e0, e1, e2⟩ := prodCharge_ofReal value_nonneg n
  rw [hfun, pricingOutput_apply]
  change 3⁻¹ * ENNReal.ofReal (value n) / _ = _
  fin_cases p
  · exact (congrArg _ e0).trans (key _ h0)
  · exact (congrArg _ e1).trans (key _ h1)
  · exact (congrArg _ e2).trans (key _ h2)

/-- The rows of the priced law at the equal shares and the unit charge sum to one. -/
theorem pricedRow_sum (n : ℕ) : pricedRow n 0 + pricedRow n 1 + pricedRow n 2 = 1 := by
  have hpos : 0 < boundaryWalk.chargedLfp boundaryWalk.unitCharge third n :=
    (ENNReal.ofReal_pos.mpr (show 0 < lower n by linarith [le_lower n])).trans_le
      (chargedLfp_mem_Icc n).1
  have hfin : boundaryWalk.chargedLfp boundaryWalk.unitCharge third n ≠ ⊤ := by
    rw [chargedLfp_eq_ofReal]; exact ENNReal.ofReal_ne_top
  have h := tsum_pricingOutput hpos hfin
    (congrFun (chargedPhiAtShares_chargedLfp boundaryWalk.unitCharge third) n)
  have h1 := (((tsum_fintype _).trans (Fin.sum_univ_three _)).symm.trans h)
  rw [pricingOutput_eq, pricingOutput_eq, pricingOutput_eq,
    ← ENNReal.ofReal_add (pricedRow_nonneg n 0) (pricedRow_nonneg n 1),
    ← ENNReal.ofReal_add (add_nonneg (pricedRow_nonneg n 0) (pricedRow_nonneg n 1))
      (pricedRow_nonneg n 2), ENNReal.ofReal_eq_one] at h1
  exact h1

/-- The two upward steps of the priced law: `2 P(+1) + 3 P(+2) ≤ 6/7` at every level. Here the
shares are equal and the charge is the unit charge. -/
theorem pricedRow_up (n : ℕ) : 2 * pricedRow n 1 + 3 * pricedRow n 2 ≤ 6 / 7 := by
  obtain ⟨hb2, hbi, hbl, hbu⟩ := root_facts
  have hbn := one_le_root_pow n
  have hx := (value_mem_Icc n).2
  have h1 := (value_mem_Icc (n + 1)).1
  have h2 := (value_mem_Icc (n + 2)).1
  set b : ℝ := 1 + Real.sqrt 2 with hb
  have hb0 : 0 < b := by linarith
  have hbinv : b⁻¹ = b - 2 := inv_eq_of_mul_eq_one_right hbi
  have hw : 0 < b ^ n := by positivity
  have hv := value_nonneg n
  have hp1 : pricedRow n 1 ≤ 4 / 7 * b⁻¹ := by
    change value n / (3 * (1 + value (n + 1))) ≤ _
    have e : (6 * b ^ n) / (3 * (7 / 2 * b ^ (n + 1))) = 4 / 7 * b⁻¹ := by
      rw [pow_succ]
      field_simp
      norm_num
    rw [← e]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hp2 : pricedRow n 2 ≤ 4 / 7 * b⁻¹ ^ 2 := by
    change value n / (3 * (1 + value (n + 2))) ≤ _
    have e : (6 * b ^ n) / (3 * (7 / 2 * b ^ (n + 2))) = 4 / 7 * b⁻¹ ^ 2 := by
      rw [pow_add]
      field_simp
      norm_num
    rw [← e]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have h3 : 2 * b⁻¹ + 3 * b⁻¹ ^ 2 = 11 - 4 * b := by rw [hbinv]; linear_combination 3 * hb2
  linarith

/-- **The priced law's expected charge grows linearly**: on the boundary walk at equal shares and
the unit charge, the expected charge at `R_n` of the pricing output at the least fixed point lies
between `n + 1` and `7n + 4`, while the least fixed point is of the order of `(1 + √2)^n`. -/
theorem expectedCharge_pricingOutput_mem_Icc (n : ℕ) :
    boundaryWalk.expectedCharge boundaryWalk.unitCharge
        (boundaryWalk.pricingOutput boundaryWalk.unitCharge third
          (boundaryWalk.chargedLfp boundaryWalk.unitCharge third)) n ∈
      Set.Icc ((n : ℝ≥0∞) + 1) (7 * n + 4) := by
  set P := boundaryWalk.pricingOutput boundaryWalk.unitCharge third
    (boundaryWalk.chargedLfp boundaryWalk.unitCharge third) with hP
  have hcast : ∀ a : ℝ, 0 ≤ a → ∀ k : ℕ, ENNReal.ofReal (a * k) = ENNReal.ofReal a * k :=
    fun a ha k => by rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_natCast]
  constructor
  · -- the graded functions `min k (n + 1)`
    refine (NonnegKernel.le_potential_apply_iff_exists_graded _ _ n _).mpr
      ⟨fun k j => ENNReal.ofReal (min (k : ℝ) (j + 1)), ?_, fun k j => ?_, ?_⟩
    · funext j
      have : min ((0 : ℕ) : ℝ) (j + 1) = 0 := by
        rw [Nat.cast_zero]
        exact min_eq_left (by positivity)
      simp only [this, ENNReal.ofReal_zero]
      rfl
    · have hz : ∀ j : ℕ, (0 : ℝ) ≤ min (k : ℝ) (j + 1) := fun j => by positivity
      refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (chargePerNode_add_meanMatrix_smul_ofReal pricedRow_nonneg pricingOutput_eq hz j).ge
      have hs := pricedRow_sum j
      have h0 := pricedRow_nonneg j 0
      have h1 := pricedRow_nonneg j 1
      have h2 := pricedRow_nonneg j 2
      have hmin : ∀ v : ℝ, (j : ℝ) ≤ v → min ((k + 1 : ℕ) : ℝ) (j + 1) ≤ 1 + min (k : ℝ) v := by
        intro v hv
        push_cast
        rcases le_total (k : ℝ) v with h | h
        · rw [min_eq_left h]; linarith [min_le_left ((k : ℝ) + 1) (j + 1)]
        · rw [min_eq_right h]; linarith [min_le_right ((k : ℝ) + 1) (j + 1)]
      have b0 : min ((k + 1 : ℕ) : ℝ) (j + 1) ≤
          1 + below (fun j => min (k : ℝ) (j + 1)) j := by
        cases j with
        | zero =>
          simp only [below, add_zero]
          exact (min_le_right _ _).trans (by simp)
        | succ j => exact hmin _ (by push_cast; linarith)
      have b1 := hmin ((j + 1 : ℕ) + 1) (by push_cast; linarith)
      have b2 := hmin ((j + 2 : ℕ) + 1) (by push_cast; linarith)
      calc min ((k + 1 : ℕ) : ℝ) (j + 1)
          = (pricedRow j 0 + pricedRow j 1 + pricedRow j 2) * min ((k + 1 : ℕ) : ℝ) (j + 1) := by
            rw [hs, one_mul]
        _ = pricedRow j 0 * min ((k + 1 : ℕ) : ℝ) (j + 1) +
              pricedRow j 1 * min ((k + 1 : ℕ) : ℝ) (j + 1) +
              pricedRow j 2 * min ((k + 1 : ℕ) : ℝ) (j + 1) := by ring
        _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left b0 h0)
            (mul_le_mul_of_nonneg_left b1 h1)) (mul_le_mul_of_nonneg_left b2 h2)
    · refine le_trans (le_of_eq ?_) (le_iSup (fun k : ℕ =>
        ENNReal.ofReal (min (k : ℝ) ((n : ℝ) + 1))) (n + 1))
      rw [min_eq_right (by push_cast; exact le_rfl), ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  · have hz : ∀ j : ℕ, (0 : ℝ) ≤ 7 * j + 4 := fun j => by positivity
    have hle : boundaryWalk.expectedCharge boundaryWalk.unitCharge P ≤
        fun j : ℕ => ENNReal.ofReal (7 * j + 4) := by
      refine expectedCharge_le_of_le fun j => ?_
      rw [chargePerNode_add_meanMatrix_smul_ofReal pricedRow_nonneg pricingOutput_eq hz j]
      refine ENNReal.ofReal_le_ofReal ?_
      have hs := pricedRow_sum j
      have hup := pricedRow_up j
      have h1 := pricedRow_nonneg j 1
      have h2 := pricedRow_nonneg j 2
      cases j with
      | zero =>
        have h0 : 5 / 6 ≤ pricedRow 0 0 := by
          change 5 / 6 ≤ value 0 / (3 * (1 + 0))
          have := (value_mem_Icc 0).1
          rw [pow_zero] at this
          rw [le_div_iff₀ (by norm_num)]
          linarith
        simp only [below]
        push_cast
        nlinarith
      | succ j =>
        simp only [below]
        push_cast
        have h0 : pricedRow (j + 1) 0 = 1 - pricedRow (j + 1) 1 - pricedRow (j + 1) 2 := by
          linarith
        rw [h0]
        nlinarith
    refine (hle n).trans_eq ?_
    change ENNReal.ofReal (7 * (n : ℝ) + 4) = _
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), hcast 7 (by norm_num)]
    norm_num

/-! ### The conditioned law's expected charge -/

/-- The rows of the conditioned law, `b/3`, `b⁻¹/3`, `b⁻²/3` at every level. Here `b = 1 + √2`. -/
def conditionedRow (p : Fin 3) : ℝ :=
  ![(1 + Real.sqrt 2) / 3, (1 + Real.sqrt 2)⁻¹ / 3, (1 + Real.sqrt 2)⁻¹ ^ 2 / 3] p

/-- The conditioned rows are nonnegative. -/
theorem conditionedRow_nonneg (p : Fin 3) : 0 ≤ conditionedRow p := by
  have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold conditionedRow
  fin_cases p
  · change 0 ≤ (1 + Real.sqrt 2) / 3; positivity
  · change 0 ≤ (1 + Real.sqrt 2)⁻¹ / 3; positivity
  · change 0 ≤ (1 + Real.sqrt 2)⁻¹ ^ 2 / 3; positivity

/-- **The rows of the conditioned law** are `b/3`, `b⁻¹/3`, `b⁻²/3`, `b = 1 + √2`, at every level,
the terminal of `R_0` included. -/
theorem conditionedLaw_rows_eq (n : ℕ) (p : Fin 3) :
    BoundaryWalkRootWitness.conditionedLaw.rows n p = ENNReal.ofReal (conditionedRow p) := by
  have hb0 : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have ht : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hinv : growth⁻¹ = ENNReal.ofReal (1 + Real.sqrt 2)⁻¹ := by
    rw [growth, ENNReal.ofReal_inv_of_pos hb0]
  have key : boundaryWalk.extinctionDualRows third n (0 : Fin 3) = 3⁻¹ * growth ∧
      boundaryWalk.extinctionDualRows third n (1 : Fin 3) = 3⁻¹ * growth⁻¹ ∧
      boundaryWalk.extinctionDualRows third n (2 : Fin 3) = 3⁻¹ * growth⁻¹ ^ 2 := by
    cases n with
    | succ k => exact extinctionDualRows_third_succ k
    | zero =>
      set w := growth⁻¹ with hw
      have hw0 : w ≠ 0 := ENNReal.inv_ne_zero.mpr growth_ne_top
      have hwt : w ≠ ⊤ := ENNReal.inv_ne_top.mpr growth_ne_zero
      have hgw : growth = w⁻¹ := (inv_inv _).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [extinctionDualRows_apply, extinctionVector_third, hgw]
        simp [third, div_eq_mul_inv]
      · rw [extinctionDualRows_apply]
        simp only [extinctionVector_third, ← hw]
        change 3⁻¹ * ((Finsupp.single 1 1).prod fun S k => (w ^ (S + 1)) ^ k) / w ^ (0 + 1) = _
        rw [Finsupp.prod_single_index (by rw [pow_zero])]
        change 3⁻¹ * (w ^ 2) ^ 1 / w ^ 1 = _
        rw [pow_one, pow_one, sq, mul_div_assoc, ENNReal.mul_div_cancel_right hw0 hwt]
      · rw [extinctionDualRows_apply]
        simp only [extinctionVector_third, ← hw]
        change 3⁻¹ * ((Finsupp.single 2 1).prod fun S k => (w ^ (S + 1)) ^ k) / w ^ (0 + 1) = _
        rw [Finsupp.prod_single_index (by rw [pow_zero])]
        change 3⁻¹ * (w ^ 3) ^ 1 / w ^ 1 = _
        rw [pow_one, pow_one, pow_succ, mul_div_assoc, ENNReal.mul_div_cancel_right hw0 hwt]
  change boundaryWalk.extinctionDualRows third n p = _
  have h13 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  fin_cases p
  · refine key.1.trans ?_
    rw [ht, growth, ← ENNReal.ofReal_mul h13]
    exact congrArg ENNReal.ofReal (by change _ = (1 + Real.sqrt 2) / 3; ring)
  · refine key.2.1.trans ?_
    rw [ht, hinv, ← ENNReal.ofReal_mul h13]
    exact congrArg ENNReal.ofReal (by change _ = (1 + Real.sqrt 2)⁻¹ / 3; ring)
  · refine key.2.2.trans ?_
    rw [ht, hinv, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul h13]
    exact congrArg ENNReal.ofReal (by change _ = (1 + Real.sqrt 2)⁻¹ ^ 2 / 3; ring)

/-- **The conditioned law's expected charge is exactly linear**: on the boundary walk at the unit
charge, the root-choice law of the equal shares conditioned on finishing has the expected charge
`(3(1 + √2)/4)·(n + 1)` at `R_n`, at every `n`. -/
theorem expectedCharge_conditionedLaw (n : ℕ) :
    boundaryWalk.expectedCharge boundaryWalk.unitCharge
        BoundaryWalkRootWitness.conditionedLaw.rows n =
      ENNReal.ofReal (3 * (1 + Real.sqrt 2) / 4 * (n + 1)) := by
  obtain ⟨hb2, hbi, hbl, hbu⟩ := root_facts
  have r0 : conditionedRow 0 = (1 + Real.sqrt 2) / 3 := rfl
  have r1 : conditionedRow 1 = (1 + Real.sqrt 2)⁻¹ / 3 := rfl
  have r2 : conditionedRow 2 = (1 + Real.sqrt 2)⁻¹ ^ 2 / 3 := rfl
  set b : ℝ := 1 + Real.sqrt 2 with hb
  have hb0 : 0 < b := by linarith
  have hbinv : b⁻¹ = b - 2 := inv_eq_of_mul_eq_one_right hbi
  rw [hbinv] at r1 r2
  have hq := fun (_ : ℕ) p => conditionedRow_nonneg p
  set C : ℝ := 3 * b / 4 with hC
  have hC0 : 0 < C := by positivity
  -- the line solves the equation, with value `0` below level `0`
  have hline : ∀ j : ℕ, conditionedRow 0 * (1 + C * j) + conditionedRow 1 * (1 + C * (j + 2)) +
      conditionedRow 2 * (1 + C * (j + 3)) = C * (j + 1) := by
    intro j
    rw [r0, r1, r2, hC]
    linear_combination (b * j / 4 + 1 / 3 + 3 * b / 4 - 1) * hb2
  have hbelow : ∀ j : ℕ, below (fun j : ℕ => C * ((j : ℝ) + 1)) j = C * j := by
    intro j
    cases j with
    | zero => simp [below]
    | succ j => simp [below]
  refine le_antisymm ?_ ?_
  · have hz : ∀ j : ℕ, (0 : ℝ) ≤ C * (j + 1) := fun j => by positivity
    refine expectedCharge_le_of_le (y := fun j : ℕ => ENNReal.ofReal (C * (j + 1)))
      (fun j => ?_) n
    rw [chargePerNode_add_meanMatrix_smul_ofReal hq conditionedLaw_rows_eq hz j]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hbelow, ← hline j]
    push_cast
    ring
  · -- the graded functions: the line less `C r^k 2^n`, cut off at zero
    set r : ℝ := 19 / 20 with hr
    set g : ℕ → ℕ → ℝ := fun k j => max (C * (j + 1) - C * r ^ k * 2 ^ j) 0 with hg
    have hg0 : ∀ k j, 0 ≤ g k j := fun k j => le_max_right _ _
    refine (NonnegKernel.le_potential_apply_iff_exists_graded _ _ n _).mpr
      ⟨fun k j => ENNReal.ofReal (g k j), ?_, fun k j => ?_, ?_⟩
    · funext j
      have h1 : ((j : ℝ) + 1) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
      have h2 : g 0 j = 0 := max_eq_right (by rw [pow_zero, mul_one]; nlinarith)
      simp only [h2, ENNReal.ofReal_zero]
      rfl
    · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
        (chargePerNode_add_meanMatrix_smul_ofReal hq conditionedLaw_rows_eq (hg0 k) j).ge
      have q0 := conditionedRow_nonneg 0
      have q1 := conditionedRow_nonneg 1
      have q2 := conditionedRow_nonneg 2
      have hb' := below_nonneg (hg0 k) j
      refine max_le ?_ (by
        have := hg0 k (j + 1)
        have := hg0 k (j + 2)
        positivity)
      have hrk : 0 < C * r ^ k * 2 ^ j := by positivity
      have b0 : C * j - C * r ^ k * 2 ^ j / 2 ≤ below (g k) j := by
        cases j with
        | zero => simp only [below, Nat.cast_zero, mul_zero]; linarith
        | succ j =>
          refine le_trans (le_of_eq ?_) (le_max_left _ _)
          push_cast
          ring
      have b1 : C * (j + 2) - C * r ^ k * 2 ^ j * 2 ≤ g k (j + 1) := by
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        push_cast
        ring
      have b2 : C * (j + 3) - C * r ^ k * 2 ^ j * 4 ≤ g k (j + 2) := by
        refine le_trans (le_of_eq ?_) (le_max_left _ _)
        push_cast
        ring
      have hr' : conditionedRow 0 / 2 + conditionedRow 1 * 2 + conditionedRow 2 * 4 ≤ r := by
        rw [r0, r1, r2, hr]
        nlinarith
      have h3 := hline j
      have m0 := mul_le_mul_of_nonneg_left b0 q0
      have m1 := mul_le_mul_of_nonneg_left b1 q1
      have m2 := mul_le_mul_of_nonneg_left b2 q2
      have m3 := mul_le_mul_of_nonneg_left hr' hrk.le
      have h4 : C * r ^ (k + 1) * 2 ^ j = C * r ^ k * 2 ^ j * r := by ring
      rw [h4]
      linear_combination m0 + m1 + m2 + m3 - h3
    · have hlim : Tendsto (fun k => ENNReal.ofReal (g k n)) atTop
          (𝓝 (ENNReal.ofReal (C * (n + 1)))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have h1 : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num [hr]) (by norm_num [hr])
        have h2 : Tendsto (fun k : ℕ => C * ((n : ℝ) + 1) - C * r ^ k * 2 ^ n) atTop
            (𝓝 (C * (n + 1) - C * 0 * 2 ^ n)) :=
          tendsto_const_nhds.sub ((h1.const_mul C).mul_const _)
        have h3 := h2.max (tendsto_const_nhds (x := (0 : ℝ)))
        rw [mul_zero, zero_mul, sub_zero, max_eq_left (by positivity)] at h3
        exact h3
      exact le_of_tendsto' hlim fun k => le_iSup (fun k => ENNReal.ofReal (g k n)) k

end BoundaryWalkSizeWitness

end CountableSkeleton

end PricedGrammars

end

end
