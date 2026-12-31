/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Countable.WalkSkeleton
import PricedGrammars.Countable.FamilyOfALaw

/-!
# A walk on the integers whose fibre is two-dimensional

The walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`) at the unit charge and the law
`(1/4, 3/5, 3/20)` at `n > 0`, `(1/4, 3/20, 3/5)` at `n < 0`, `(1/4, 3/8, 3/8)` at `R_0`. Every
node has `3/4` children on average, so the law's expected charge is `Γ̄^γ_Q ≡ 4`. Its mean matrix
has two positive harmonic vectors, the rising `𝔥⁺` (`6^n` at `n ≤ 0`, `(7/4)(3/2)^n − (3/4)6^{−n}`
at `n ≥ 0`) and its mirror image `𝔥⁻`. For every `cp, cm ≥ 0` the vector
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻` is a solved charge of the family of the law at `y`, a share profile whose
pricing output is the law, and distinct `(cp, cm)` give distinct profiles: one law is priced by a
two-parameter family of profiles. At `y` the harmonic part is `cp·𝔥⁺ + cm·𝔥⁻` and the spine escapes
from `R_0` with probability `(cp + cm)/(4 + cp + cm)`, the part `cp/(4 + cp + cm)` along `𝔥⁺`.

## Main definitions

* `CountableSkeleton.TwoRayWalkWitness.twoRayWalk` — the walk skeleton on `ℤ`.
* `CountableSkeleton.TwoRayWalkWitness.walkLaw` — the law above.
* `CountableSkeleton.TwoRayWalkWitness.risingHarmonic`,
  `CountableSkeleton.TwoRayWalkWitness.fallingHarmonic` — `𝔥⁺` and `𝔥⁻`.
* `CountableSkeleton.TwoRayWalkWitness.fibreCharge` — `y = 4 + cp·𝔥⁺ + cm·𝔥⁻`.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.expectedCharge_walkLaw` — `Γ̄^γ_Q ≡ 4`.
* `CountableSkeleton.TwoRayWalkWitness.isHarmonic_risingHarmonic`,
  `CountableSkeleton.TwoRayWalkWitness.isHarmonic_fallingHarmonic` — both vectors are harmonic.
* `CountableSkeleton.TwoRayWalkWitness.prices_fibreCharge` — for `cp, cm ≥ 0`, the family of the
  law at `y` is a share profile, `y` a solved charge there, and the pricing output the law.
* `CountableSkeleton.TwoRayWalkWitness.lawFamily_fibreCharge_injective` — distinct nonnegative
  `(cp, cm)` give distinct profiles.
* `CountableSkeleton.TwoRayWalkWitness.harmonicPart_fibreCharge`,
  `CountableSkeleton.TwoRayWalkWitness.escapeProbability_fibreCharge`,
  `CountableSkeleton.TwoRayWalkWitness.escapeProbability_fibreCharge_zero` — the harmonic part
  `cp·𝔥⁺ + cm·𝔥⁻`, the escape probability, and its split at `R_0` along the two vectors.
* `CountableSkeleton.TwoRayWalkWitness.lawFamily_fibreCharge_zero` — the profile at `R_0` as a
  function of `(cp, cm)`.
* `CountableSkeleton.TwoRayWalkWitness.values_one_zero`,
  `CountableSkeleton.TwoRayWalkWitness.values_zero_one`,
  `CountableSkeleton.TwoRayWalkWitness.values_two_three` — at `(cp, cm) = (1, 0), (0, 1), (2, 3)`
  the profiles at `R_0` are `(1/20, 9/16, 31/80)`, `(1/20, 31/80, 9/16)`, `(1/36, 7/16, 77/144)`,
  the escape probabilities `1/5, 1/5, 5/9`, of which `1/5, 0, 2/9` along `𝔥⁺`.
* `CountableSkeleton.TwoRayWalkWitness.chartInv_walkLaw_zero` — the exact read-off at `R_0` is
  `(1/16, 15/32, 15/32)`.
* `CountableSkeleton.TwoRayWalkWitness.sizeBiased_zero` — the size-biased rows at `R_0` are
  `(0, 15/16, 1/16)` for `𝔥⁺` and `(0, 1/16, 15/16)` for `𝔥⁻`.

## Modeling decisions

* **The walk builder.** The skeleton is `CountableSkeleton.walk` with three productions at every
  level and shifts `0`, `+1`, `−1`; the mean matrix is read through
  `CountableSkeleton.walk_meanMatrix_smul_apply_of_nearest`.
* **Real coefficients.** The rows and the harmonic vectors are real functions (`upR`, `downR`,
  `hpR`, `hmR`) read in `[0, ∞]` by `ENNReal.ofReal`; every value is an exact rational,
  stated as `ENNReal.ofReal` of it.
* **Pricing by the family.** Each fibre point prices the law through the family of a law
  (`CountableSkeleton.lawFamily_prices`); share scale one is the affine identity
  `d + M y = y` (`CountableSkeleton.shareScale_lawFamily_eq_iff`).

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules; nothing here is a
result about every admissible grammar. It shows that one law of finite expected charge is priced by
a two-parameter family of profiles. It does not state that every finite nonnegative harmonic
vector is a nonnegative combination of `𝔥⁺` and `𝔥⁻`
(`CountableSkeleton.TwoRayWalkWitness.isHarmonic_iff_combination_extreme`), nor that the spine
escapes toward `+∞` with the escape share along `𝔥⁺`
(`CountableSkeleton.TwoRayWalkWitness.spinePathLaw_escape_level`), and it does not compute the
survival of the root-choice laws.

## Tags

witness, countable skeleton, walk grammar, harmonic vector, fibre, escape probability, read-off
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-! ### The real coefficients -/

/-- The probability of the step up at level `n`: `3/5` above zero, `3/20` below, `3/8` at zero. -/
def upR (n : ℤ) : ℝ := if 0 < n then 3 / 5 else if n < 0 then 3 / 20 else 3 / 8

/-- The probability of the step down at level `n`, the mirror image of the step up. -/
def downR (n : ℤ) : ℝ := upR (-n)

theorem upR_nonneg (n : ℤ) : 0 ≤ upR n := by
  unfold upR; split_ifs <;> norm_num

theorem downR_nonneg (n : ℤ) : 0 ≤ downR n := upR_nonneg _

theorem upR_of_pos {n : ℤ} (h : 0 < n) : upR n = 3 / 5 := if_pos h

theorem upR_of_neg {n : ℤ} (h : n < 0) : upR n = 3 / 20 := by
  rw [upR, if_neg (by omega), if_pos h]

theorem upR_zero : upR 0 = 3 / 8 := by norm_num [upR]

theorem downR_of_pos {n : ℤ} (h : 0 < n) : downR n = 3 / 20 := upR_of_neg (by omega)

theorem downR_of_neg {n : ℤ} (h : n < 0) : downR n = 3 / 5 := upR_of_pos (by omega)

theorem downR_zero : downR 0 = 3 / 8 := by norm_num [downR, upR]

theorem upR_add_downR (n : ℤ) : upR n + downR n = 3 / 4 := by
  rcases lt_trichotomy n 0 with h | h | h
  · rw [upR_of_neg h, downR_of_neg h]; norm_num
  · subst h; rw [upR_zero, downR_zero]; norm_num
  · rw [upR_of_pos h, downR_of_pos h]; norm_num

/-- The rising harmonic vector `𝔥⁺`: `6^n` at `n ≤ 0`, `(7/4)(3/2)^n − (3/4)6^{−n}` at `n ≥ 0`. -/
def hpR (n : ℤ) : ℝ :=
  if n ≤ 0 then (6 : ℝ) ^ n else 7 / 4 * (3 / 2 : ℝ) ^ n - 3 / 4 * (6 : ℝ) ^ (-n)

theorem hpR_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    hpR n = 7 / 4 * (3 / 2 : ℝ) ^ n - 3 / 4 * (6 : ℝ) ^ (-n) := by
  unfold hpR
  split_ifs with h
  · obtain rfl : n = 0 := le_antisymm h hn
    norm_num
  · rfl

theorem hpR_of_nonpos {n : ℤ} (hn : n ≤ 0) : hpR n = (6 : ℝ) ^ n := if_pos hn

theorem hpR_pos (n : ℤ) : 0 < hpR n := by
  rcases le_or_gt n 0 with h | h
  · rw [hpR_of_nonpos h]; positivity
  · rw [hpR_of_nonneg h.le]
    have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_zpow₀ (by norm_num) h.le
    have h2 : (6 : ℝ) ^ (-n) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    nlinarith

/-- The real harmonic identity of the walk's `𝔥⁺` at every level `n`:
`up_n·𝔥⁺(n+1) + down_n·𝔥⁺(n−1) = 𝔥⁺(n)`. -/
theorem upR_mul_hpR_add (n : ℤ) :
    upR n * hpR (n + 1) + downR n * hpR (n - 1) = hpR n := by
  have h6 : (6 : ℝ) ≠ 0 := by norm_num
  have h32 : (3 / 2 : ℝ) ≠ 0 := by norm_num
  rcases lt_trichotomy n 0 with h | h | h
  · rw [hpR_of_nonpos (by omega), hpR_of_nonpos (by omega), hpR_of_nonpos h.le,
      zpow_add_one₀ h6, zpow_sub_one₀ h6, upR_of_neg h, downR_of_neg h]
    field_simp
    ring
  · subst h
    rw [upR_zero, downR_zero, hpR_of_nonneg (by norm_num), hpR_of_nonpos (by norm_num),
      hpR_of_nonpos le_rfl]
    norm_num
  · have e1 : (6 : ℝ) ^ (-(n + 1)) = 6 ^ (-n) / 6 := by
      rw [neg_add, zpow_add₀ h6, zpow_neg_one, div_eq_mul_inv]
    have e2 : (6 : ℝ) ^ (-(n - 1)) = 6 ^ (-n) * 6 := by
      rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ h6, zpow_one]
    rw [hpR_of_nonneg (by omega), hpR_of_nonneg (by omega), hpR_of_nonneg h.le,
      zpow_add_one₀ h32, zpow_sub_one₀ h32, e1, e2, upR_of_pos h, downR_of_pos h]
    field_simp
    ring

/-- The falling harmonic vector `𝔥⁻`, the mirror image of `𝔥⁺`. -/
def hmR (n : ℤ) : ℝ := hpR (-n)

theorem hmR_pos (n : ℤ) : 0 < hmR n := hpR_pos _

/-- The real harmonic identity of the walk's `𝔥⁻` at every level `n`:
`up_n·𝔥⁻(n+1) + down_n·𝔥⁻(n−1) = 𝔥⁻(n)`. -/
theorem upR_mul_hmR_add (n : ℤ) :
    upR n * hmR (n + 1) + downR n * hmR (n - 1) = hmR n := by
  have h := upR_mul_hpR_add (-n)
  have e1 : -(n + 1) = -n - 1 := by ring
  have e2 : -(n - 1) = -n + 1 := by ring
  unfold hmR
  rw [e1, e2, ← h, downR, downR, neg_neg]
  ring

theorem upR_pos (n : ℤ) : 0 < upR n := by
  unfold upR; split_ifs <;> norm_num

theorem downR_pos (n : ℤ) : 0 < downR n := upR_pos _

theorem hpR_zero : hpR 0 = 1 := by rw [hpR_of_nonpos le_rfl, zpow_zero]

theorem hpR_one : hpR 1 = 5 / 2 := by rw [hpR_of_nonneg (by norm_num)]; norm_num

theorem hpR_neg_one : hpR (-1) = 1 / 6 := by rw [hpR_of_nonpos (by norm_num)]; norm_num

theorem hmR_zero : hmR 0 = 1 := by rw [hmR, neg_zero, hpR_zero]

theorem hmR_one : hmR 1 = 1 / 6 := hpR_neg_one

theorem hmR_neg_one : hmR (-1) = 5 / 2 := by rw [hmR, neg_neg, hpR_one]

/-! ### The skeleton and the law -/

/-- The shifts of the walk: production `0` is the terminal `a`, production `1` references
`R_{n+1}`, production `2` references `R_{n−1}`. -/
def shifts : ∀ _ : ℤ, Fin 3 → ℤ →₀ ℕ := fun _ => ![0, Finsupp.single 1 1, Finsupp.single (-1) 1]

/-- **The two-ray walk** `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` on the integers. -/
abbrev twoRayWalk : CountableSkeleton ℤ := walk (fun _ => Fin 3) shifts

/-- The real rows of the walk's law: `(1/4, 3/5, 3/20)` above zero, mirrored below,
`(1/4, 3/8, 3/8)` at zero. -/
def walkRowR (n : ℤ) : Fin 3 → ℝ := ![1 / 4, upR n, downR n]

theorem walkRowR_nonneg (n : ℤ) (p : Fin 3) : 0 ≤ walkRowR n p := by
  fin_cases p
  · norm_num [walkRowR]
  · exact upR_nonneg n
  · exact downR_nonneg n

theorem tsum_ofReal_rowR (n : ℤ) : ∑' p, ENNReal.ofReal (walkRowR n p) = 1 := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [walkRowR, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [← ENNReal.ofReal_add (by norm_num) (upR_nonneg n),
    ← ENNReal.ofReal_add (by linarith [upR_nonneg n]) (downR_nonneg n), add_assoc,
    upR_add_downR]
  norm_num

/-- **The two-ray walk's law** `(1/4, 3/5, 3/20)` at `n > 0`, `(1/4, 3/20, 3/5)` at `n < 0`, `(1/4,
3/8, 3/8)` at `R_0`. -/
def walkLaw : twoRayWalk.ProperLaw where
  productionLaw n := ⟨fun p => ENNReal.ofReal (walkRowR n p),
    ENNReal.summable.hasSum_iff.mpr (tsum_ofReal_rowR n)⟩

theorem walkLaw_rows (n : ℤ) (p : twoRayWalk.Production n) :
    walkLaw.rows n p = ENNReal.ofReal (walkRowR n p) := rfl

@[simp]
theorem walkLaw_productionLaw (n : ℤ) (p : twoRayWalk.Production n) :
    walkLaw.productionLaw n p = ENNReal.ofReal (walkRowR n p) := rfl

/-- The numbers of references of the walk's three productions: `0`, `1`, `1`. -/
theorem refCount_shifts {n : ℤ} (p : twoRayWalk.Production n) :
    twoRayWalk.refCount p = ![0, 1, 1] p := by
  match p with
  | 0 => simp [refCount, shifts]
  | 1 => simp [refCount, shifts, Finsupp.equivMapDomain_single]
  | 2 => simp [refCount, shifts, Finsupp.equivMapDomain_single]

/-- The walk's law is strictly positive. -/
theorem isPositiveLaw_walkLaw : IsPositiveLaw walkLaw := fun n p => by
  change 0 < ENNReal.ofReal (walkRowR n p)
  refine ENNReal.ofReal_pos.mpr ?_
  fin_cases p
  · norm_num [walkRowR]
  · exact upR_pos n
  · exact downR_pos n

/-- Every level of the walk is nearest-neighbour. -/
theorem isNearestLevel_shifts (n : ℤ) : IsNearestLevel shifts n := by
  intro p j hj
  match p with
  | 0 => exact absurd rfl hj
  | 1 =>
    change (Finsupp.single 1 1 : ℤ →₀ ℕ) j ≠ 0 at hj
    rw [Finsupp.single_apply] at hj
    split_ifs at hj with h
    · exact Or.inl h.symm
    · exact absurd rfl hj
  | 2 =>
    change (Finsupp.single (-1) 1 : ℤ →₀ ℕ) j ≠ 0 at hj
    rw [Finsupp.single_apply] at hj
    split_ifs at hj with h
    · exact Or.inr h.symm
    · exact absurd rfl hj

theorem walkMean_one (n : ℤ) : walkMean shifts walkLaw.rows n 1 = ENNReal.ofReal (upR n) := by
  rw [walkMean, tsum_fintype, Fin.sum_univ_three]
  simp only [walkLaw_rows]
  simp [shifts, walkRowR]

theorem walkMean_neg_one (n : ℤ) :
    walkMean shifts walkLaw.rows n (-1) = ENNReal.ofReal (downR n) := by
  rw [walkMean, tsum_fintype, Fin.sum_univ_three]
  simp only [walkLaw_rows]
  simp [shifts, walkRowR]

/-- **The mean matrix of the walk's law** at level `n`: `(M h)(n) = up_n·h(n+1) + down_n·h(n−1)`. -/
theorem meanMatrix_walkLaw_smul_apply (h : ℤ → ℝ≥0∞) (n : ℤ) :
    (twoRayWalk.meanMatrix walkLaw.rows • h) n =
      ENNReal.ofReal (upR n) * h (n + 1) + ENNReal.ofReal (downR n) * h (n - 1) := by
  rw [walk_meanMatrix_smul_apply_of_nearest (isNearestLevel_shifts n), walkMean_one,
    walkMean_neg_one]

/-- The charge per node of the walk's law at the unit charge is `1` at every rule. -/
theorem chargePerNode_walkLaw (n : ℤ) :
    twoRayWalk.chargePerNode twoRayWalk.unitCharge walkLaw.rows n = 1 := by
  rw [chargePerNode_apply]
  simp only [unitCharge, ENNReal.coe_one, mul_one]
  exact tsum_ofReal_rowR n

/-- The mean number of references of a node under the walk's law is `3/4` at every rule. -/
theorem tsum_walkLaw_mul_refCount (n : ℤ) :
    ∑' p, walkLaw.rows n p * twoRayWalk.refCount p = ENNReal.ofReal (3 / 4) := by
  rw [tsum_fintype, Fin.sum_univ_three]
  simp only [refCount_shifts, walkLaw_rows]
  simp only [walkRowR, Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
    CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one, Nat.cast_one, mul_one, zero_add,
    Matrix.cons_val]
  rw [← ENNReal.ofReal_add (upR_nonneg n) (downR_nonneg n), upR_add_downR]

/-- **The expected charge of the two-ray walk's law is `Γ̄^γ_Q ≡ 4`** at the unit charge. -/
theorem expectedCharge_walkLaw (n : ℤ) :
    twoRayWalk.expectedCharge twoRayWalk.unitCharge walkLaw.rows n = 4 := by
  rw [expectedCharge_eq_of_tsum_mul_refCount_eq tsum_walkLaw_mul_refCount
    chargePerNode_walkLaw, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-! ### The production charge of each production -/

theorem prodCharge_terminal (x : ℤ → ℝ≥0∞) (n : ℤ) :
    twoRayWalk.prodCharge twoRayWalk.unitCharge x (0 : twoRayWalk.Production n) = 1 := by
  rw [walk_prodCharge]
  simp [shifts, unitCharge]

theorem prodCharge_up (x : ℤ → ℝ≥0∞) (n : ℤ) :
    twoRayWalk.prodCharge twoRayWalk.unitCharge x (1 : twoRayWalk.Production n) =
      1 + x (n + 1) := by
  rw [walk_prodCharge]
  simp [shifts, unitCharge, Finsupp.single_apply]

theorem prodCharge_down (x : ℤ → ℝ≥0∞) (n : ℤ) :
    twoRayWalk.prodCharge twoRayWalk.unitCharge x (2 : twoRayWalk.Production n) =
      1 + x (n - 1) := by
  rw [walk_prodCharge]
  simp [shifts, unitCharge, Finsupp.single_apply, sub_eq_add_neg]

/-! ### The two harmonic vectors -/

/-- **The rising harmonic vector** `𝔥⁺(n) = 6^n` (`n ≤ 0`), `(7/4)(3/2)^n − (3/4)6^{−n}`
(`n ≥ 0`), in `[0, ∞]`. -/
def risingHarmonic : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (hpR n)

/-- **The falling harmonic vector** `𝔥⁻(n) = 𝔥⁺(−n)`, in `[0, ∞]`. -/
def fallingHarmonic : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (hmR n)

/-- A nonnegative real vector solving the walk's harmonic recurrence is harmonic for the mean matrix
of the walk's law. -/
theorem isHarmonic_ofReal {f : ℤ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n, upR n * f (n + 1) + downR n * f (n - 1) = f n) :
    (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic (fun n => ENNReal.ofReal (f n)) := by
  funext n
  rw [meanMatrix_walkLaw_smul_apply, ← ENNReal.ofReal_mul (upR_nonneg n),
    ← ENNReal.ofReal_mul (downR_nonneg n), ← ENNReal.ofReal_add
      (mul_nonneg (upR_nonneg n) (hf _)) (mul_nonneg (downR_nonneg n) (hf _)), h]

/-- **`𝔥⁺` is harmonic** for the mean matrix of the walk's law. -/
theorem isHarmonic_risingHarmonic :
    (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic risingHarmonic :=
  isHarmonic_ofReal (fun n => (hpR_pos n).le) upR_mul_hpR_add

/-- **`𝔥⁻` is harmonic** for the mean matrix of the walk's law. -/
theorem isHarmonic_fallingHarmonic :
    (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic fallingHarmonic :=
  isHarmonic_ofReal (fun n => (hmR_pos n).le) upR_mul_hmR_add

/-! ### The two-parameter fibre -/

/-- The real vector `4 + cp·𝔥⁺ + cm·𝔥⁻`. -/
def fibreChargeR (cp cm : ℝ) (n : ℤ) : ℝ := 4 + cp * hpR n + cm * hmR n

/-- **The fibre point** `y = 4 + cp·𝔥⁺ + cm·𝔥⁻`: the expected charge of the law plus a combination
of the two harmonic vectors (nonnegative at `cp, cm ≥ 0`); a negative value is read as `0`
(`ENNReal.ofReal`). -/
def fibreCharge (cp cm : ℝ) : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (fibreChargeR cp cm n)

variable {cp cm : ℝ}

theorem fibreChargeR_pos (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) : 0 < fibreChargeR cp cm n := by
  have := hpR_pos n
  have := hmR_pos n
  unfold fibreChargeR
  positivity

theorem fibreCharge_pos (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) : 0 < fibreCharge cp cm n :=
  ENNReal.ofReal_pos.mpr (fibreChargeR_pos hcp hcm n)

theorem fibreCharge_ne_top (cp cm : ℝ) (n : ℤ) : fibreCharge cp cm n ≠ ⊤ := ENNReal.ofReal_ne_top

/-- **Every point of the fibre prices the law**: for `cp, cm ≥ 0`, the family of the walk's law at
`y = 4 + cp·𝔥⁺ + cm·𝔥⁻` is a share profile, `y` is a solved charge there, and the pricing output at
`y` is that law. Here the charge is the unit charge. -/
theorem prices_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.IsShareProfile
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) ∧
      twoRayWalk.IsSolvedCharge twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) ∧
      twoRayWalk.pricingOutput twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) = walkLaw.rows := by
  obtain ⟨hpair, hout⟩ := lawFamily_prices twoRayWalk.isPositiveCharge_unitCharge
    isPositiveLaw_walkLaw (fibreCharge_pos hcp hcm) (fibreCharge_ne_top cp cm)
  refine ⟨⟨hpair.shares, ?_⟩, hpair.solved, hout⟩
  refine (shareScale_lawFamily_eq_iff walkLaw (fibreCharge_pos hcp hcm)
    (fibreCharge_ne_top cp cm) 1).mpr ?_
  rw [one_smul]
  funext n
  rw [Pi.add_apply, chargePerNode_walkLaw, meanMatrix_walkLaw_smul_apply]
  simp only [fibreCharge]
  have h0 := (fibreChargeR_pos hcp hcm (n + 1)).le
  have h1 := (fibreChargeR_pos hcp hcm (n - 1)).le
  rw [← ENNReal.ofReal_mul (upR_nonneg n), ← ENNReal.ofReal_mul (downR_nonneg n),
    ← ENNReal.ofReal_add (mul_nonneg (upR_nonneg n) h0) (mul_nonneg (downR_nonneg n) h1),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (add_nonneg (mul_nonneg (upR_nonneg n) h0) (mul_nonneg (downR_nonneg n) h1))]
  congr 1
  unfold fibreChargeR
  linear_combination (4 : ℝ) * upR_add_downR n + cp * upR_mul_hpR_add n + cm * upR_mul_hmR_add n

/-- **The profile of the walk's law at `R_0`**, read at the fibre point with `cp, cm ≥ 0`, has the
shares `1/(4(4 + cp + cm))`, `(3/8)(5 + (5/2)cp + cm/6)/(4 + cp + cm)` and
`(3/8)(5 + cp/6 + (5/2)cm)/(4 + cp + cm)`. Here the charge is the unit charge. -/
theorem lawFamily_fibreCharge_zero (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) 0 0 =
        ENNReal.ofReal (1 / 4 / (4 + cp + cm)) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) 0 1 =
        ENNReal.ofReal (3 / 8 * (5 + 5 / 2 * cp + cm / 6) / (4 + cp + cm)) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) 0 2 =
        ENNReal.ofReal (3 / 8 * (5 + cp / 6 + 5 / 2 * cm) / (4 + cp + cm)) := by
  have hY0 : fibreChargeR cp cm 0 = 4 + cp + cm := by
    simp [fibreChargeR, hpR_zero, hmR_zero]
  have hY0pos : 0 < 4 + cp + cm := hY0 ▸ fibreChargeR_pos hcp hcm 0
  have hY1 : fibreChargeR cp cm (0 + 1) = 4 + 5 / 2 * cp + cm / 6 := by
    simp only [zero_add, fibreChargeR, hpR_one, hmR_one]; ring
  have hYm : fibreChargeR cp cm (0 - 1) = 4 + cp / 6 + 5 / 2 * cm := by
    simp only [zero_sub, fibreChargeR, hpR_neg_one, hmR_neg_one]; ring
  have hY1n : 0 ≤ fibreChargeR cp cm (0 + 1) := (fibreChargeR_pos hcp hcm _).le
  have hYmn : 0 ≤ fibreChargeR cp cm (0 - 1) := (fibreChargeR_pos hcp hcm _).le
  refine ⟨?_, ?_, ?_⟩
  · rw [lawFamily_apply, walkLaw_productionLaw, prodCharge_terminal, mul_one, fibreCharge, hY0,
      ← ENNReal.ofReal_div_of_pos hY0pos]
    norm_num [walkRowR]
  · rw [lawFamily_apply, walkLaw_productionLaw, prodCharge_up, fibreCharge, fibreCharge,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hY1n,
      ← ENNReal.ofReal_mul (walkRowR_nonneg 0 1), hY0, ← ENNReal.ofReal_div_of_pos hY0pos, hY1]
    congr 1
    simp only [walkRowR, Matrix.cons_val_one, Matrix.cons_val_zero, upR_zero]
    ring
  · rw [lawFamily_apply, walkLaw_productionLaw, prodCharge_down, fibreCharge, fibreCharge,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hYmn,
      ← ENNReal.ofReal_mul (walkRowR_nonneg 0 2), hY0, ← ENNReal.ofReal_div_of_pos hY0pos, hYm]
    congr 1
    simp only [walkRowR, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, downR_zero]
    ring

/-- **Two different harmonic directions give two different profiles**: for nonnegative `(cp, cm)`
and `(cp', cm')`, equal families of the walk's law at the two fibre points force `cp = cp'` and
`cm = cm'`. Here the charge is the unit charge. -/
theorem lawFamily_fibreCharge_injective {cp' cm' : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (hcp' : 0 ≤ cp') (hcm' : 0 ≤ cm')
    (h : twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) =
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp' cm')) :
    cp = cp' ∧ cm = cm' := by
  obtain ⟨a0, a1, -⟩ := lawFamily_fibreCharge_zero hcp hcm
  obtain ⟨b0, b1, -⟩ := lawFamily_fibreCharge_zero hcp' hcm'
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  rw [a0, b0] at e0
  rw [a1, b1] at e1
  have hp : 0 < 4 + cp + cm := by linarith
  have hp' : 0 < 4 + cp' + cm' := by linarith
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at e0
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at e1
  have hs : 4 + cp + cm = 4 + cp' + cm' := by
    field_simp at e0
    linarith
  rw [hs] at e1
  have ht : 5 + 5 / 2 * cp + cm / 6 = 5 + 5 / 2 * cp' + cm' / 6 := by
    field_simp at e1
    linarith
  constructor <;> linarith

/-! ### The harmonic part, the escape probability and the values at `R_0` -/

/-- **The harmonic part at the fibre point is `cp·𝔥⁺ + cm·𝔥⁻`**, for `cp, cm ≥ 0`. Here the charge
is the unit charge and the profile is the family of the two-ray walk's law at the fibre point; `𝔥⁺`
and `𝔥⁻` are the rising and the falling harmonic vector. -/
theorem harmonicPart_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.harmonicPart twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) =
      fun n => ENNReal.ofReal (cp * hpR n + cm * hmR n) := by
  obtain ⟨-, -, hout⟩ := prices_fibreCharge hcp hcm
  have hnn : ∀ n, 0 ≤ cp * hpR n + cm * hmR n := fun n => by
    have := hpR_pos n
    have := hmR_pos n
    positivity
  have hH : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic
      (fun n => ENNReal.ofReal (cp * hpR n + cm * hmR n)) :=
    isHarmonic_ofReal hnn fun n => by
      linear_combination cp * upR_mul_hpR_add n + cm * upR_mul_hmR_add n
  have hG : ∀ n, (twoRayWalk.meanMatrix walkLaw.rows).potential
      (twoRayWalk.chargePerNode twoRayWalk.unitCharge walkLaw.rows) n ≠ ⊤ := fun n => by
    change twoRayWalk.expectedCharge twoRayWalk.unitCharge walkLaw.rows n ≠ ⊤
    rw [expectedCharge_walkLaw]
    exact ENNReal.ofNat_ne_top
  have hsplit : fibreCharge cp cm = (twoRayWalk.meanMatrix walkLaw.rows).potential
      (twoRayWalk.chargePerNode twoRayWalk.unitCharge walkLaw.rows) +
        fun n => ENNReal.ofReal (cp * hpR n + cm * hmR n) := by
    funext n
    change _ = twoRayWalk.expectedCharge twoRayWalk.unitCharge walkLaw.rows n + _
    rw [expectedCharge_walkLaw, fibreCharge, fibreChargeR, add_assoc,
      ENNReal.ofReal_add (by norm_num) (hnn n), ENNReal.ofReal_ofNat]
  unfold CountableSkeleton.harmonicPart
  rw [hout, hsplit, NonnegKernel.harmonicPart_potential_add hG hH]

/-- **The escape probability at the fibre point** is
`(cp·𝔥⁺(n) + cm·𝔥⁻(n))/(4 + cp·𝔥⁺(n) + cm·𝔥⁻(n))` at `R_n`, for `cp, cm ≥ 0`. Here the charge is the
unit charge and the profile is the family of the two-ray walk's law at the fibre point; `𝔥⁺` and
`𝔥⁻` are the rising and the falling harmonic vector. -/
theorem escapeProbability_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) :
    twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) n =
      ENNReal.ofReal ((cp * hpR n + cm * hmR n) / fibreChargeR cp cm n) := by
  rw [escapeProbability_apply, harmonicPart_fibreCharge hcp hcm, fibreCharge,
    ← ENNReal.ofReal_div_of_pos (fibreChargeR_pos hcp hcm n)]

/-- **The escape probability at `R_0` splits along the two rays**:
`esc(R_0) = cp·𝔥⁺(R_0)/y(R_0) + cm·𝔥⁻(R_0)/y(R_0) = cp/(4 + cp + cm) + cm/(4 + cp + cm)`, for
`cp, cm ≥ 0`. Here the charge is the unit charge and the profile is the family of the two-ray walk's
law at the fibre point `y = 4 + cp·𝔥⁺ + cm·𝔥⁻`; `𝔥⁺` and `𝔥⁻` are the rising and the falling
harmonic vector. -/
theorem escapeProbability_fibreCharge_zero (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm))
        (fibreCharge cp cm) 0 =
      ENNReal.ofReal cp * risingHarmonic 0 / fibreCharge cp cm 0 +
        ENNReal.ofReal cm * fallingHarmonic 0 / fibreCharge cp cm 0 ∧
    ENNReal.ofReal cp * risingHarmonic 0 / fibreCharge cp cm 0 =
      ENNReal.ofReal (cp / (4 + cp + cm)) ∧
    ENNReal.ofReal cm * fallingHarmonic 0 / fibreCharge cp cm 0 =
      ENNReal.ofReal (cm / (4 + cp + cm)) := by
  have hY0 : fibreChargeR cp cm 0 = 4 + cp + cm := by
    simp [fibreChargeR, hpR_zero, hmR_zero]
  have hY0pos : 0 < 4 + cp + cm := hY0 ▸ fibreChargeR_pos hcp hcm 0
  have h1 : ENNReal.ofReal cp * risingHarmonic 0 / fibreCharge cp cm 0 =
      ENNReal.ofReal (cp / (4 + cp + cm)) := by
    rw [risingHarmonic, fibreCharge, hpR_zero, ENNReal.ofReal_one, mul_one, hY0,
      ENNReal.ofReal_div_of_pos hY0pos]
  have h2 : ENNReal.ofReal cm * fallingHarmonic 0 / fibreCharge cp cm 0 =
      ENNReal.ofReal (cm / (4 + cp + cm)) := by
    rw [fallingHarmonic, fibreCharge, hmR_zero, ENNReal.ofReal_one, mul_one, hY0,
      ENNReal.ofReal_div_of_pos hY0pos]
  refine ⟨?_, h1, h2⟩
  rw [h1, h2, escapeProbability_fibreCharge hcp hcm, hpR_zero, hmR_zero, hY0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **The values at `(cp, cm) = (1, 0)`**: at `R_0` the profile is `(1/20, 9/16, 31/80)`, the escape
probability `1/5`, all of it along `𝔥⁺`. Here the charge is the unit charge and the profile is the
family of the two-ray walk's law at the fibre point of `(cp, cm)`, with `𝔥⁺` the rising harmonic
vector. -/
theorem values_one_zero :
    twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0) 0 0 =
        ENNReal.ofReal (1 / 20) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0) 0 1 =
        ENNReal.ofReal (9 / 16) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0) 0 2 =
        ENNReal.ofReal (31 / 80) ∧
      twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 1 0))
        (fibreCharge 1 0) 0 = ENNReal.ofReal (1 / 5) ∧
      ENNReal.ofReal 1 * risingHarmonic 0 / fibreCharge 1 0 0 = ENNReal.ofReal (1 / 5) := by
  obtain ⟨a0, a1, a2⟩ := lawFamily_fibreCharge_zero (cp := 1) (cm := 0) zero_le_one le_rfl
  obtain ⟨e, e1, e2⟩ := escapeProbability_fibreCharge_zero (cp := 1) (cm := 0) zero_le_one le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a0]; norm_num
  · rw [a1]; norm_num
  · rw [a2]; norm_num
  · rw [e, e1, e2]; norm_num
  · rw [e1]; norm_num

/-- **The values at `(cp, cm) = (0, 1)`**: at `R_0` the profile is `(1/20, 31/80, 9/16)`, the escape
probability `1/5`, none of it along `𝔥⁺`. Here the charge is the unit charge and the profile is the
family of the two-ray walk's law at the fibre point of `(cp, cm)`, with `𝔥⁺` the rising harmonic
vector. -/
theorem values_zero_one :
    twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1) 0 0 =
        ENNReal.ofReal (1 / 20) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1) 0 1 =
        ENNReal.ofReal (31 / 80) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1) 0 2 =
        ENNReal.ofReal (9 / 16) ∧
      twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 0 1))
        (fibreCharge 0 1) 0 = ENNReal.ofReal (1 / 5) ∧
      ENNReal.ofReal 0 * risingHarmonic 0 / fibreCharge 0 1 0 = 0 := by
  obtain ⟨a0, a1, a2⟩ := lawFamily_fibreCharge_zero (cp := 0) (cm := 1) le_rfl zero_le_one
  obtain ⟨e, e1, e2⟩ := escapeProbability_fibreCharge_zero (cp := 0) (cm := 1) le_rfl zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a0]; norm_num
  · rw [a1]; norm_num
  · rw [a2]; norm_num
  · rw [e, e1, e2]; norm_num
  · rw [e1]; norm_num

/-- **The profile at `(cp, cm) = (2, 3)`**: at `R_0` it is `(1/36, 7/16, 77/144)`, the escape
probability `5/9`, of which `2/9` along `𝔥⁺`. Here the charge is the unit charge and the profile is
the family of the two-ray walk's law at the fibre point of `(cp, cm)`, with `𝔥⁺` the rising harmonic
vector. -/
theorem values_two_three :
    twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3) 0 0 =
        ENNReal.ofReal (1 / 36) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3) 0 1 =
        ENNReal.ofReal (7 / 16) ∧
      twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3) 0 2 =
        ENNReal.ofReal (77 / 144) ∧
      twoRayWalk.escapeProbability twoRayWalk.unitCharge
        (twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge 2 3))
        (fibreCharge 2 3) 0 = ENNReal.ofReal (5 / 9) ∧
      ENNReal.ofReal 2 * risingHarmonic 0 / fibreCharge 2 3 0 = ENNReal.ofReal (2 / 9) := by
  obtain ⟨a0, a1, a2⟩ := lawFamily_fibreCharge_zero (cp := 2) (cm := 3) (by norm_num)
    (by norm_num)
  obtain ⟨e, e1, e2⟩ := escapeProbability_fibreCharge_zero (cp := 2) (cm := 3) (by norm_num)
    (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [a0]; norm_num
  · rw [a1]; norm_num
  · rw [a2]; norm_num
  · rw [e, e1, e2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · rw [e1]; norm_num

/-- **The exact read-off of the walk's law at `R_0`** is `(1/16, 15/32, 15/32)`. Here the charge is
the unit charge. -/
theorem chartInv_walkLaw_zero :
    twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 0 = ENNReal.ofReal (1 / 16) ∧
      twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 1 = ENNReal.ofReal (15 / 32) ∧
      twoRayWalk.chartInv twoRayWalk.unitCharge walkLaw 0 2 = ENNReal.ofReal (15 / 32) := by
  have hΓ : twoRayWalk.expectedCharge twoRayWalk.unitCharge walkLaw.rows = fibreCharge 0 0 := by
    funext n
    rw [expectedCharge_walkLaw, fibreCharge, fibreChargeR]
    norm_num
  obtain ⟨a0, a1, a2⟩ := lawFamily_fibreCharge_zero (cp := 0) (cm := 0) le_rfl le_rfl
  unfold chartInv
  rw [hΓ]
  refine ⟨?_, ?_, ?_⟩
  · rw [a0]; norm_num
  · rw [a1]; norm_num
  · rw [a2]; norm_num

/-- **The size-biased rows of the walk's law at `R_0`**:
`Q(p|R_0)·Σ_S c_p(S)𝔥⁺(S)/𝔥⁺(R_0) = (0, 15/16, 1/16)`, and for `𝔥⁻` the mirror `(0, 1/16, 15/16)`.
-/
theorem sizeBiased_zero :
    (walkLaw.rows 0 0 * (∑ S ∈ (twoRayWalk.mult 0 0).support,
        (twoRayWalk.mult 0 0 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 = 0 ∧
      walkLaw.rows 0 1 * (∑ S ∈ (twoRayWalk.mult 0 1).support,
        (twoRayWalk.mult 0 1 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 =
          ENNReal.ofReal (15 / 16) ∧
      walkLaw.rows 0 2 * (∑ S ∈ (twoRayWalk.mult 0 2).support,
        (twoRayWalk.mult 0 2 S : ℝ≥0∞) * risingHarmonic S) / risingHarmonic 0 =
          ENNReal.ofReal (1 / 16)) ∧
    (walkLaw.rows 0 0 * (∑ S ∈ (twoRayWalk.mult 0 0).support,
        (twoRayWalk.mult 0 0 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 = 0 ∧
      walkLaw.rows 0 1 * (∑ S ∈ (twoRayWalk.mult 0 1).support,
        (twoRayWalk.mult 0 1 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 =
          ENNReal.ofReal (1 / 16) ∧
      walkLaw.rows 0 2 * (∑ S ∈ (twoRayWalk.mult 0 2).support,
        (twoRayWalk.mult 0 2 S : ℝ≥0∞) * fallingHarmonic S) / fallingHarmonic 0 =
          ENNReal.ofReal (15 / 16)) := by
  have h6 : (6 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 6) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have h16 : (16 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 16) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hu : ENNReal.ofReal (3 / 8) * ENNReal.ofReal (5 / 2) = ENNReal.ofReal (15 / 16) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hd : ENNReal.ofReal (3 / 8) * (6 : ℝ≥0∞)⁻¹ = (16 : ℝ≥0∞)⁻¹ := by
    rw [h6, h16, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have key : (ENNReal.ofReal (3 / 8) * ENNReal.ofReal (5 / 2) = ENNReal.ofReal (15 / 16) ∧
      ENNReal.ofReal (3 / 8) * (6 : ℝ≥0∞)⁻¹ = (16 : ℝ≥0∞)⁻¹) ∧
      ENNReal.ofReal (3 / 8) * (6 : ℝ≥0∞)⁻¹ = (16 : ℝ≥0∞)⁻¹ ∧
      ENNReal.ofReal (3 / 8) * ENNReal.ofReal (5 / 2) = ENNReal.ofReal (15 / 16) :=
    ⟨⟨hu, hd⟩, hd, hu⟩
  simp only [risingHarmonic, fallingHarmonic, hpR_zero, hmR_zero, ENNReal.ofReal_one, div_one,
    walkLaw_rows]
  simpa [shifts, Finsupp.equivMapDomain_single, walkRowR, upR_zero, downR_zero, hpR_one,
    hpR_neg_one, hmR_one, hmR_neg_one] using key

end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars

end
