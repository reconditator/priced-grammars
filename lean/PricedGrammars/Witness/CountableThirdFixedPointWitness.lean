/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Witness.CountableSurvivingOutputWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.FixedPointCertificates
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Witness.CountableWalkFamilyRatesWitness

/-!
# A third fixed point: the outward binary walk

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩` (`n ∈ ℤ`,
the skeleton `CountableSkeleton.SurvivingOutputWitness.binaryWalk`) under the law that stops with
probability `1/4` and otherwise makes two children, each stepping away from `0` with probability
`9/10` independently (at `R_0`, up or down with probability `1/2`): `(1/4, 243/400, 27/200, 3/400)`
at `n > 0`, the mirror image at `n < 0`, and `(1/4, 3/16, 3/8, 3/16)` at `R_0`. Every rule has the
same law of the number of references (`0` with probability `1/4`, `2` with probability `3/4`), so
the law is lumpable with one class, the finishing probabilities are the constant `1/3` and `𝟙` is a
bounded Perron vector at `3/2`.

The tree system has a third fixed point in `[0, 1]^ℤ`: the local extinction probability at the
negative half line, `q(·, ℤ_{<0})`, is neither `q` nor `𝟙` (it is at least `3/4` at `R_2` and at
most `9/10` at `R_{−1}`). So the reading "the fixed points of the tree system are `q` and `𝟙`" fails
at a lumpable law with one class.

The conditioned law has the same steps, stop probability `3/4` and mean `1/2`: its rows are those of
the outward walk at mean `1/2`, and its mean matrix moves up and down with means `pw/2` and
`(1 − pw)/2`. Two positive harmonic vectors of that kernel, mirror images of each other, give a
two-parameter family of solved charges `y = 2 + cp·𝔥₁ + cm·𝔥₂`, `cp, cm ≥ 0`, at the unit charge:
the family of the conditioned law at each such `y` is a share profile whose pricing output is the
conditioned law, and distinct `(cp, cm)` give distinct profiles.

## Main definitions

* `CountableSkeleton.ThirdFixedPointWitness.outwardPw` — the upward step probability `9/10`,
  `1/10`, `1/2` at `n > 0`, `n < 0`, `n = 0`.
* `CountableSkeleton.ThirdFixedPointWitness.outwardLaw` — the outward walk law at mean `mw`.
* `CountableSkeleton.ThirdFixedPointWitness.harmonicSeq`,
  `CountableSkeleton.ThirdFixedPointWitness.harmonicR` — the harmonic vectors of the conditioned
  mean matrix.
* `CountableSkeleton.ThirdFixedPointWitness.fibreChargeR`,
  `CountableSkeleton.ThirdFixedPointWitness.fibreCharge` — `2 + cp·𝔥₁ + cm·𝔥₂`.

## Main results

* `CountableSkeleton.ThirdFixedPointWitness.isPositiveLaw_outwardLaw`,
  `CountableSkeleton.ThirdFixedPointWitness.isLumpable_outwardLaw` — lumpable with one class for
  `mw ≤ 2`, strictly positive for `0 < mw < 2`.
* `CountableSkeleton.ThirdFixedPointWitness.extinctionVector_law` — `q ≡ 1/3`.
* `CountableSkeleton.ThirdFixedPointWitness.boundedPerronVector` — `𝟙` at radius `3/2`.
* `CountableSkeleton.ThirdFixedPointWitness.third_fixedPoint` — `q(·, ℤ_{<0})` is a fixed point of
  the tree system, different from `q` and from `𝟙`.
* `CountableSkeleton.ThirdFixedPointWitness.conditionedLaw_rows` — the conditioned law's rows are
  those of the outward walk at mean `1/2` (stop `3/4`).
* `CountableSkeleton.ThirdFixedPointWitness.isHarmonic_harmonicR` — `𝔥₁ = harmonicR (35/9)` and
  `𝔥₂ = harmonicR (1/9)` (its mirror image) are harmonic vectors of the conditioned mean matrix;
  they are positive by `CountableSkeleton.ThirdFixedPointWitness.harmonicR_pos`.
* `CountableSkeleton.ThirdFixedPointWitness.prices_fibreCharge`,
  `CountableSkeleton.ThirdFixedPointWitness.lawFamily_fibreCharge_injective` — a two-parameter
  injective family of share profiles prices the conditioned law at the unit charge.

## Modeling decisions

* The skeleton and the row are `SurvivingOutputWitness.binaryWalk` and
  `SurvivingOutputWitness.familyRow`; only the upward step probability varies with the level.
* The third fixed point is the existing local extinction probability at `ℤ_{<0}`
  (`CountableSkeleton.localExtinctionProb`), read for a law as the probability that the negative
  half line is visited at finitely many depths. Its identification with "no infinite line ends
  on the negative side" is an event statement not made here.
* The harmonic vectors are given by their two-term recurrence from the values `1` at `R_0`, `a` at
  `R_1` and `4 − a` at `R_{−1}`; real values are read in `[0, ∞]` by `ENNReal.ofReal`.

## Scope

This module is a witness: one hand-built law with infinitely many rules. It does not prove that
every positive harmonic vector of the conditioned mean matrix is a combination of `𝔥₁` and `𝔥₂`
(the fibre is shown to contain a two-parameter family, not to be exactly two-dimensional), and it
does not compute the local rate of the law.

## Tags

witness, countable skeleton, binary walk, tree system, fixed point, local extinction, conditioned
law, harmonic vector, fibre, lumpable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ThirdFixedPointWitness

open SurvivingOutputWitness

/-! ### The law -/

/-- **The upward step probability** of a child: `9/10` at `n > 0`, `1/10` at `n < 0`, `1/2` at
`n = 0` — off `R_0` each child steps away from `0` with probability `9/10`. -/
def outwardPw (n : ℤ) : ℝ≥0 := if 0 < n then 9 / 10 else if n < 0 then 1 / 10 else 1 / 2

theorem outwardPw_le_one (n : ℤ) : outwardPw n ≤ 1 := by
  unfold outwardPw
  split_ifs <;> rw [← NNReal.coe_le_coe] <;> norm_num

theorem outwardPw_pos (n : ℤ) : 0 < outwardPw n := by
  unfold outwardPw
  split_ifs <;> norm_num

theorem outwardPw_lt_one (n : ℤ) : outwardPw n < 1 := by
  unfold outwardPw
  split_ifs <;> rw [← NNReal.coe_lt_coe] <;> norm_num

/-- **The outward walk law at mean `mw`**: the row `familyRow mw (outwardPw n)` at `R_n`, for
`mw ≤ 2`. -/
def outwardLaw (mw : ℝ≥0) (hmw : mw ≤ 2) : binaryWalk.ProperLaw where
  productionLaw n := ⟨fun i => (familyRow mw (outwardPw n) i : ℝ≥0∞),
    ENNReal.summable.hasSum_iff.mpr (by
      rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum,
        sum_familyRow mw _ hmw (outwardPw_le_one n), ENNReal.coe_one])⟩

variable {mw : ℝ≥0} {hmw : mw ≤ 2}

theorem outwardLaw_rows (n : ℤ) (p : Fin 4) :
    (outwardLaw mw hmw).rows n p = familyRow mw (outwardPw n) p := rfl

theorem threeHalves_le_two : (3 / 2 : ℝ≥0) ≤ 2 := by rw [← NNReal.coe_le_coe]; norm_num

theorem half_le_two : (1 / 2 : ℝ≥0) ≤ 2 := by rw [← NNReal.coe_le_coe]; norm_num

/-- **The outward walk law on the binary walk is strictly positive** for `0 < mw < 2`. -/
theorem isPositiveLaw_outwardLaw (hmw0 : 0 < mw) (hmw2 : mw < 2) :
    IsPositiveLaw (outwardLaw mw hmw2.le) := fun n p => by
  change 0 < (familyRow mw (outwardPw n) p : ℝ≥0∞)
  rw [ENNReal.coe_pos]
  have hpw0 := outwardPw_pos n
  have hpw := outwardPw_lt_one n
  have h3 : mw / 2 < 1 := by rw [div_lt_one₀ two_pos]; exact hmw2
  fin_cases p <;> simp [familyRow, h3, hmw0, hpw0, hpw]

/-- **The tree system of a row function on the binary walk**: `T(z)(R_n) = Q(ε) +
Q(++)·z(n+1)² + Q(+−)·z(n+1)z(n−1) + Q(−−)·z(n−1)²`. -/
theorem generatingMap_binaryWalk_apply (Q : ∀ R, binaryWalk.Production R → ℝ≥0∞)
    (z : ℤ → ℝ≥0∞) (n : ℤ) :
    binaryWalk.generatingMap Q z n = Q n 0 + Q n 1 * z (n + 1) ^ 2 +
      Q n 2 * (z (n + 1) * z (n - 1)) + Q n 3 * z (n - 1) ^ 2 := by
  rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four]
  change Q n 0 * (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 0)).prod (fun S k => z S ^ k) +
    Q n 1 * (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 1)).prod (fun S k => z S ^ k) +
    Q n 2 * (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 2)).prod (fun S k => z S ^ k) +
    Q n 3 * (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 3)).prod (fun S k => z S ^ k) = _
  simp only [Finsupp.prod_equivMapDomain, shift, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Finsupp.prod_zero_index, mul_one, Equiv.coe_addLeft]
  rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
    Finsupp.prod_add_index' (fun _ => by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one,
    sub_eq_add_neg]

/-- The tree system of the outward walk at mean `mw ≤ 2`, read at a constant, is the generating
function of the number of references, the same at every rule of the binary walk. -/
theorem generatingMap_outwardLaw_const (n : ℤ) (s : ℝ≥0∞) :
    binaryWalk.generatingMap (outwardLaw mw hmw).rows (fun _ => s) n = familyGen mw s := by
  rw [generatingMap_binaryWalk_apply]
  simp only [outwardLaw_rows]
  rw [show s * s = s ^ 2 by ring, add_assoc, add_assoc, ← add_assoc (_ * _), ← add_mul, ← add_mul,
    ← ENNReal.coe_add, ← ENNReal.coe_add,
    familyRow_one_add_two_add_three mw _ (outwardPw_le_one n)]
  rfl

/-- **The finishing probability of the outward walk at mean `mw`** on the binary walk is the
constant `min(1, (2 − mw)/mw)`, for `0 < mw ≤ 2`. -/
theorem extinctionVector_outwardLaw (hmw0 : 0 < mw) :
    binaryWalk.extinctionVector (outwardLaw mw hmw).rows =
      fun _ => ((min 1 ((2 - mw) / mw) : ℝ≥0) : ℝ≥0∞) := by
  rw [extinctionVector_eq_const_lfp (familyGen mw) generatingMap_outwardLaw_const]
  have hab : mw / 2 + (1 - mw / 2) = 1 :=
    add_tsub_cancel_of_le (by rw [div_le_one₀ two_pos]; exact hmw)
  rw [ENNReal.lfp_add_mul_sq_eq_min hab (by positivity) (familyGen mw) fun _ => rfl]
  funext _
  congr 2
  apply NNReal.eq
  have : (mw : ℝ) ≠ 0 := by exact_mod_cast hmw0.ne'
  have h1le : mw / 2 ≤ 1 := by rw [div_le_one₀ two_pos]; exact hmw
  simp only [NNReal.coe_div, NNReal.coe_sub h1le, NNReal.coe_sub hmw, NNReal.coe_one,
    NNReal.coe_ofNat]
  field_simp

/-- **The law of the witness**: the outward walk at mean `3/2`. -/
abbrev law : binaryWalk.ProperLaw := outwardLaw (3 / 2) threeHalves_le_two

theorem isPositiveLaw_law : IsPositiveLaw law :=
  isPositiveLaw_outwardLaw (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num)

/-- **The finishing probability of the law of the witness is `1/3` at every rule** of the binary
walk. -/
theorem extinctionVector_law : binaryWalk.extinctionVector law.rows = fun _ => 3⁻¹ := by
  rw [extinctionVector_outwardLaw (by norm_num)]
  funext _
  have h : min 1 ((2 - 3 / 2) / (3 / 2) : ℝ≥0) = 3⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_min, NNReal.coe_div, NNReal.coe_sub threeHalves_le_two]
    norm_num
  rw [h, ENNReal.coe_inv (by norm_num)]
  norm_num

/-- The number of references of a production of the binary walk depends only on the production: `0`
for `ε`, `2` otherwise. -/
theorem mapDomain_mult_unit (n : ℤ) (p : Fin 4) :
    (binaryWalk.mult n p).mapDomain (fun _ => ()) =
      if p = 0 then 0 else Finsupp.single () 2 := by
  change (Finsupp.equivMapDomain (Equiv.addLeft n) (shift p)).mapDomain (fun _ => ()) = _
  rw [Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  fin_cases p <;> simp [shift, Finsupp.mapDomain_single, Finsupp.mapDomain_add,
    ← Finsupp.single_add]

open Classical in
/-- **The outward walk at mean `mw` is lumpable with one class** on the binary walk, for `mw ≤ 2`:
at every rule the number of references is `0` with probability `1 − mw/2` and `2` with probability
`mw/2`. -/
theorem isLumpable_outwardLaw : binaryWalk.IsLumpable (outwardLaw mw hmw).rows (fun _ => ()) := by
  have key : ∀ (n : ℤ) (c : Unit →₀ ℕ),
      ∑' p, (if (binaryWalk.mult n p).mapDomain (fun _ => ()) = c then
        (outwardLaw mw hmw).rows n p else 0) =
      (if (0 : Unit →₀ ℕ) = c then ((1 - mw / 2 : ℝ≥0) : ℝ≥0∞) else 0) +
        (if Finsupp.single () 2 = c then ((mw / 2 : ℝ≥0) : ℝ≥0∞) else 0) := by
    intro n c
    rw [tsum_fintype, Fin.sum_univ_four]
    have hb : ∀ p, Finsupp.mapDomain (fun _ : ℤ => ())
        (Finsupp.equivMapDomain (Equiv.addLeft n) (shift p)) =
          if p = 0 then 0 else Finsupp.single () 2 := mapDomain_mult_unit n
    have hsum := familyRow_one_add_two_add_three mw _ (outwardPw_le_one n)
    simp only [outwardLaw_rows]
    change (if Finsupp.mapDomain (fun _ : ℤ => ())
        (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 0)) = c then _ else _) +
      (if Finsupp.mapDomain (fun _ : ℤ => ())
        (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 1)) = c then _ else _) +
      (if Finsupp.mapDomain (fun _ : ℤ => ())
        (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 2)) = c then _ else _) +
      (if Finsupp.mapDomain (fun _ : ℤ => ())
        (Finsupp.equivMapDomain (Equiv.addLeft n) (shift 3)) = c then _ else _) = _
    simp only [hb, Fin.isValue, if_true, Fin.reduceEq, if_false]
    by_cases h0 : (0 : Unit →₀ ℕ) = c
    · subst h0
      have : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ 0 := by simp
      simp [this, familyRow]
    · by_cases h2 : Finsupp.single () 2 = c
      · simp only [h0, h2, if_true, if_false, zero_add]
        rw [← hsum]; push_cast; ring
      · simp [h0, h2]
  intro R R' _ c
  convert (key R c).trans (key R' c).symm

/-- **One mean number of references**: under the outward walk at mean `mw ≤ 2` every rule of the
binary walk has mean number of references `mw`. -/
theorem tsum_outwardLaw_mul_refCount (n : ℤ) :
    ∑' p, (outwardLaw mw hmw).rows n p * binaryWalk.refCount (R := n) p = mw := by
  rw [tsum_fintype, Fin.sum_univ_four]
  simp only [outwardLaw_rows, refCount_shift]
  simp only [Fin.isValue, if_true, Fin.reduceEq, if_false, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_ofNat]
  rw [← add_mul, ← add_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
    familyRow_one_add_two_add_three mw _ (outwardPw_le_one n), ← ENNReal.coe_ofNat,
    ← ENNReal.coe_mul, div_mul_cancel₀ _ two_ne_zero]

/-- **The bounded Perron vector `𝟙` at radius `3/2`** of the mean matrix of the law of the witness,
the outward walk law at mean `3/2` on the binary walk. -/
def boundedPerronVector : (binaryWalk.meanMatrix law.rows).BoundedPerronVector where
  radius := 3 / 2
  vec := fun _ => 1
  eq := funext fun n => by
    rw [meanMatrix_smul_const_apply, tsum_outwardLaw_mul_refCount, Pi.smul_apply, smul_eq_mul,
      mul_one, ENNReal.coe_div (by norm_num)]
    norm_num
  lower := ⟨1, one_pos, fun _ => le_rfl⟩
  upper := ⟨1, fun _ => le_rfl⟩

/-! ### The third fixed point -/

/-- **The tree system of the law of the witness on the binary walk at a real vector** `σ ≥ 0`, with
the row at `R_n` read as reals `a₀, a₁, a₂, a₃ ≥ 0`:
`T(σ)(R_n) = a₀ + a₁σ(n+1)² + a₂σ(n+1)σ(n−1) + a₃σ(n−1)²`. -/
theorem generatingMap_law_ofReal_of_rows (σ : ℤ → ℝ) (hσ : ∀ n, 0 ≤ σ n) (n : ℤ)
    {a₀ a₁ a₂ a₃ : ℝ} (h₀ : law.rows n 0 = ENNReal.ofReal a₀)
    (h₁ : law.rows n 1 = ENNReal.ofReal a₁)
    (h₂ : law.rows n 2 = ENNReal.ofReal a₂) (h₃ : law.rows n 3 = ENNReal.ofReal a₃)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) :
    binaryWalk.generatingMap law.rows (fun m => ENNReal.ofReal (σ m)) n =
      ENNReal.ofReal (a₀ + a₁ * σ (n + 1) ^ 2 + a₂ * (σ (n + 1) * σ (n - 1)) +
        a₃ * σ (n - 1) ^ 2) := by
  rw [generatingMap_binaryWalk_apply, h₀, h₁, h₂, h₃]
  have h1 := hσ (n + 1)
  have h2 := hσ (n - 1)
  have t1 : 0 ≤ a₁ * σ (n + 1) ^ 2 := by positivity
  have t2 : 0 ≤ a₂ * (σ (n + 1) * σ (n - 1)) := mul_nonneg ha₂ (mul_nonneg h1 h2)
  have t3 : 0 ≤ a₃ * σ (n - 1) ^ 2 := by positivity
  rw [ENNReal.ofReal_add (by linarith) t3, ENNReal.ofReal_add (by linarith) t2,
    ENNReal.ofReal_add ha₀ t1, ENNReal.ofReal_mul ha₁, ENNReal.ofReal_mul ha₂,
    ENNReal.ofReal_mul ha₃, ENNReal.ofReal_pow h1, ENNReal.ofReal_pow h2, ENNReal.ofReal_mul h1]

theorem law_rows_eq (n : ℤ) (p : Fin 4) :
    law.rows n p = ENNReal.ofReal (![1 - 3 / 4, 3 / 4 * (outwardPw n : ℝ) ^ 2,
      3 / 2 * (outwardPw n : ℝ) * (1 - outwardPw n), 3 / 4 * (1 - (outwardPw n : ℝ)) ^ 2] p) := by
  rw [outwardLaw_rows, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  have h1 := outwardPw_le_one n
  have h34 : (3 / 2 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  fin_cases p <;> simp [familyRow, NNReal.coe_sub h1, NNReal.coe_sub h34] <;> norm_num

/-- The tree system of the law of the witness on the binary walk at a nonnegative real vector `σ`,
at a rule `R_n` with `n > 0`: `1/4 + (243/400)·σ(n+1)² + (27/200)·σ(n+1)σ(n−1) + (3/400)·σ(n−1)²`.
-/
theorem generatingMap_law_ofReal_pos (σ : ℤ → ℝ) (hσ : ∀ n, 0 ≤ σ n) {n : ℤ} (hn : 0 < n) :
    binaryWalk.generatingMap law.rows (fun m => ENNReal.ofReal (σ m)) n =
      ENNReal.ofReal (1 / 4 + 243 / 400 * σ (n + 1) ^ 2 + 27 / 200 * (σ (n + 1) * σ (n - 1)) +
        3 / 400 * σ (n - 1) ^ 2) := by
  have hp : (outwardPw n : ℝ) = 9 / 10 := by simp [outwardPw, hn]
  refine generatingMap_law_ofReal_of_rows σ hσ n ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) <;> rw [law_rows_eq, hp] <;> norm_num <;> rfl

/-- The tree system of the law of the witness on the binary walk at a nonnegative real vector `σ`,
at a rule `R_n` with `n < 0`: `1/4 + (3/400)·σ(n+1)² + (27/200)·σ(n+1)σ(n−1) + (243/400)·σ(n−1)²`.
-/
theorem generatingMap_law_ofReal_neg (σ : ℤ → ℝ) (hσ : ∀ n, 0 ≤ σ n) {n : ℤ} (hn : n < 0) :
    binaryWalk.generatingMap law.rows (fun m => ENNReal.ofReal (σ m)) n =
      ENNReal.ofReal (1 / 4 + 3 / 400 * σ (n + 1) ^ 2 + 27 / 200 * (σ (n + 1) * σ (n - 1)) +
        243 / 400 * σ (n - 1) ^ 2) := by
  have hp : (outwardPw n : ℝ) = 1 / 10 := by
    simp [outwardPw, hn, not_lt.mpr hn.le]
  refine generatingMap_law_ofReal_of_rows σ hσ n ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) <;> rw [law_rows_eq, hp] <;> norm_num <;> rfl

/-- The subsolution `1 − 2^{−n}` (`n ≥ 0`), `0` (`n < 0`) of the tree system of the law of the
witness on the binary walk with the negative half line killed. -/
theorem le_avoidanceMap_climb :
    (fun n : ℤ => ENNReal.ofReal (if 0 ≤ n then 1 - (1 / 2 : ℝ) ^ n.toNat else 0)) ≤
      binaryWalk.avoidanceMap law.rows (Set.Iio 0)
        (fun n : ℤ => ENNReal.ofReal (if 0 ≤ n then 1 - (1 / 2 : ℝ) ^ n.toNat else 0)) := by
  set σ : ℤ → ℝ := fun n => if 0 ≤ n then 1 - (1 / 2 : ℝ) ^ n.toNat else 0 with hσdef
  have hσ : ∀ n, 0 ≤ σ n := fun n => by
    simp only [σ]; split_ifs
    · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    · exact le_rfl
  intro n
  rw [avoidanceMap_apply]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_pos (Set.mem_Iio.mpr hn)]; simp [not_le.mpr hn]
  · simp
  · rw [if_neg (by simp [hn.le]), generatingMap_law_ofReal_pos σ hσ hn]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    have e0 : σ ((k : ℤ) + 1) = 1 - (1 / 2) ^ (k + 1) := by
      simp only [σ, if_pos (by omega : (0 : ℤ) ≤ (k : ℤ) + 1)]; congr
    have e1 : σ ((k : ℤ) + 1 + 1) = 1 - (1 / 2) ^ (k + 2) := by
      simp only [σ, if_pos (by omega : (0 : ℤ) ≤ (k : ℤ) + 1 + 1)]; congr
    have e2 : σ ((k : ℤ) + 1 - 1) = 1 - (1 / 2) ^ k := by
      simp only [σ, if_pos (by omega : (0 : ℤ) ≤ (k : ℤ) + 1 - 1)]; congr; omega
    change σ ((k : ℤ) + 1) ≤ _
    rw [e0, e1, e2]
    set x : ℝ := (1 / 2) ^ (k + 1) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by
      rw [hx, pow_succ]
      nlinarith [pow_le_one₀ (n := k) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    have h2 : (1 / 2 : ℝ) ^ (k + 2) = x / 2 := by rw [hx, pow_succ]; ring
    have h3 : (1 / 2 : ℝ) ^ k = 2 * x := by rw [hx, pow_succ]; ring
    rw [h2, h3]
    nlinarith

/-- **From `R_n`, `n ≥ 0`, the negative half line is avoided, under the law of the witness on the
binary walk, with probability at least `1 − 2^{−n}`.** -/
theorem le_avoidanceVector_negative (n : ℕ) :
    ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ n) ≤
      binaryWalk.avoidanceVector law.rows (Set.Iio 0) (n : ℤ) := by
  set z : ℤ → ℝ≥0∞ := fun n : ℤ => ENNReal.ofReal (if 0 ≤ n then 1 - (1 / 2 : ℝ) ^ n.toNat else 0)
  have hz : ∀ k : ℕ, z ≤ (binaryWalk.avoidanceMap law.rows (Set.Iio 0))^[k] 1 := by
    intro k
    induction k with
    | zero =>
      intro m
      simp only [Function.iterate_zero, id, Pi.one_apply, z]
      split_ifs
      · exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
      · simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_avoidanceMap_climb.trans ((binaryWalk.avoidanceMap law.rows _).monotone ih)
  have h : z (n : ℤ) ≤ binaryWalk.avoidanceVector law.rows (Set.Iio 0) (n : ℤ) := by
    rw [avoidanceVector, iInf_apply]
    exact le_iInf fun k => hz k _
  simpa [z] using h

/-- The supersolution `9/10` (`n < 0`), `1` (`n ≥ 0`) of the tree system of the law of the witness
on the binary walk.
-/
theorem generatingMap_le_negativeSupersolution :
    binaryWalk.generatingMap law.rows
        (fun n : ℤ => ENNReal.ofReal (if n < 0 then 9 / 10 else 1)) ≤
      fun n : ℤ => ENNReal.ofReal (if n < 0 then 9 / 10 else 1) := by
  set σ : ℤ → ℝ := fun n => if n < 0 then 9 / 10 else 1 with hσdef
  have hσ : ∀ n, 0 ≤ σ n := fun n => by simp only [σ]; split_ifs <;> norm_num
  have hσ1 : ∀ n, σ n ≤ 1 := fun n => by simp only [σ]; split_ifs <;> norm_num
  intro n
  by_cases hn : n < 0
  · rw [generatingMap_law_ofReal_neg σ hσ hn]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : σ (n - 1) = 9 / 10 := by simp only [σ, if_pos (by omega : n - 1 < 0)]
    rw [e, if_pos hn]
    have a0 := hσ (n + 1)
    have a1 := hσ1 (n + 1)
    nlinarith
  · have hle : (fun m => ENNReal.ofReal (σ m)) ≤ 1 := fun m =>
      ENNReal.ofReal_le_one.mpr (hσ1 m)
    calc binaryWalk.generatingMap law.rows (fun m => ENNReal.ofReal (σ m)) n
        ≤ binaryWalk.generatingMap law.rows 1 n :=
          (binaryWalk.generatingMap law.rows).monotone hle n
      _ = 1 := by rw [generatingMap_one]; rfl
      _ = ENNReal.ofReal (σ n) := by simp [σ, hn]

/-- **Under the law of the witness on the binary walk, from `R_{−1}` the negative half line is
visited at infinitely many depths with probability at least `1/10`**: `q(R_{−1}, ℤ_{<0}) ≤ 9/10`. -/
theorem localExtinctionProb_negative_le :
    binaryWalk.localExtinctionProb law.rows (Set.Iio 0) (-1) ≤ ENNReal.ofReal (9 / 10) := by
  have h := localExtinctionProb_le_of_generatingMap_le law.rows (Set.Iio 0)
    generatingMap_le_negativeSupersolution (fun n => by
      by_cases hn : n < 0
      · rw [avoidanceVector_of_mem _ (Set.mem_Iio.mpr hn)]; exact zero_le
      · simpa [hn] using avoidanceVector_le_one law.rows (Set.Iio 0) n)
  simpa using h (-1)

/-- **The third fixed point**: the local extinction probability at the negative half line is a fixed
point of the tree system of the law of the witness on the binary walk in `[0, 1]^ℤ`, and it is
neither the finishing probabilities `q ≡ 1/3` nor `𝟙`. -/
theorem third_fixedPoint :
    binaryWalk.generatingMap law.rows (binaryWalk.localExtinctionProb law.rows (Set.Iio 0)) =
        binaryWalk.localExtinctionProb law.rows (Set.Iio 0) ∧
      binaryWalk.localExtinctionProb law.rows (Set.Iio 0) ≤ 1 ∧
      binaryWalk.localExtinctionProb law.rows (Set.Iio 0) ≠
        binaryWalk.extinctionVector law.rows ∧
      binaryWalk.localExtinctionProb law.rows (Set.Iio 0) ≠ 1 := by
  refine ⟨generatingMap_localExtinctionProb law (Set.Iio 0),
    fun n => localExtinctionProb_le_one law _ n, fun h => ?_, fun h => ?_⟩
  · have h2 := (le_avoidanceVector_negative 2).trans
      (avoidanceVector_le_localExtinctionProb law.rows (Set.Iio 0) (2 : ℕ))
    rw [h, extinctionVector_law] at h2
    have : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ 2) = ENNReal.ofReal (3 / 4) := by norm_num
    have h3 : (3⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    simp only at h2
    rw [this, h3, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
    norm_num at h2
  · have h1 := localExtinctionProb_negative_le
    rw [h, Pi.one_apply, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
    norm_num at h1

/-! ### The conditioned law -/

/-- The product of a constant over the references of a production of the binary walk is the constant
to the number of references. -/
theorem prod_const_mult (n : ℤ) (p : Fin 4) (s : ℝ≥0∞) :
    (binaryWalk.mult n p).prod (fun _ k => s ^ k) = s ^ (if p = 0 then 0 else 2) := by
  rw [← refCount_shift p, Finsupp.prod, Finset.prod_pow_eq_pow_sum, refCount, Finsupp.degree_apply]

/-- **The conditioned law of the witness on the binary walk has the rows of the outward walk at mean
`1/2`**: stop probability `3/4`, the same steps. -/
theorem conditionedLaw_rows :
    binaryWalk.extinctionDualRows law.rows = (outwardLaw (1 / 2) half_le_two).rows := by
  funext n p
  rw [extinctionDualRows_apply, extinctionVector_law, prod_const_mult, outwardLaw_rows,
    outwardLaw_rows]
  fin_cases p
  · simp only [Fin.zero_eta, Fin.isValue, if_true, pow_zero, mul_one, familyRow,
      Matrix.cons_val_zero]
    rw [div_eq_mul_inv, inv_inv, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num),
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  all_goals
    simp only [Fin.isValue, familyRow]
    rw [div_eq_mul_inv, inv_inv, ← ENNReal.coe_ofNat, ← ENNReal.coe_inv (by norm_num),
      ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
    congr 1
    apply NNReal.eq
    push_cast [NNReal.coe_sub (outwardPw_le_one n)]
    ring

/-- The mean number of references one level up under the outward walk law on the binary walk:
`mw·pw`. Here `pw` is the upward step probability at `R_n`. -/
theorem walkMean_outwardLaw_one (n : ℤ) :
    walkMean (fun _ => shift) (outwardLaw mw hmw).rows n 1 =
      ((mw * outwardPw n : ℝ≥0) : ℝ≥0∞) := by
  rw [walkMean, tsum_fintype]
  have h : ∑ p : Fin 4, (outwardLaw mw hmw).rows n p * (shift p 1 : ℝ≥0∞) =
      ((∑ p : Fin 4, familyRow mw (outwardPw n) p * (shift p 1 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [h]
  congr 1
  simp only [familyRow, shift, Int.reduceNeg, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one,
    Finsupp.single_eq_same, Nat.cast_ofNat, zero_add, Matrix.cons_val, Finsupp.coe_add,
    Pi.add_apply, ne_eq, reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero,
    Nat.cast_one, mul_one]
  apply NNReal.eq
  push_cast [NNReal.coe_sub (outwardPw_le_one n)]
  ring

/-- The mean number of references one level down under the outward walk: `mw·(1 − pw)`. Here `pw` is
the upward step probability at `R_n`. -/
theorem walkMean_outwardLaw_neg_one (n : ℤ) :
    walkMean (fun _ => shift) (outwardLaw mw hmw).rows n (-1) =
      ((mw * (1 - outwardPw n) : ℝ≥0) : ℝ≥0∞) := by
  rw [walkMean, tsum_fintype]
  have h : ∑ p : Fin 4, (outwardLaw mw hmw).rows n p * (shift p (-1) : ℝ≥0∞) =
      ((∑ p : Fin 4, familyRow mw (outwardPw n) p * (shift p (-1) : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    push_cast; rfl
  rw [h]
  congr 1
  simp only [familyRow, shift, Int.reduceNeg, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Finsupp.coe_zero, Pi.zero_apply, CharP.cast_eq_zero, mul_zero, Matrix.cons_val_one, ne_eq,
    reduceCtorEq, not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Matrix.cons_val,
    Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, zero_add, Nat.cast_one, mul_one,
    Nat.cast_ofNat]
  apply NNReal.eq
  push_cast [NNReal.coe_sub (outwardPw_le_one n)]
  ring

/-- The real coefficient of the conditioned mean matrix one level up: `pw/2`, `pw` the upward step
probability. -/
def upR (n : ℤ) : ℝ := (outwardPw n : ℝ) / 2

/-- The real coefficient of the conditioned mean matrix one level down: `(1 − pw)/2`, `pw` the
upward step probability. -/
def downR (n : ℤ) : ℝ := (1 - (outwardPw n : ℝ)) / 2

theorem upR_nonneg (n : ℤ) : 0 ≤ upR n := by unfold upR; positivity

theorem downR_nonneg (n : ℤ) : 0 ≤ downR n := by
  unfold downR
  have : (outwardPw n : ℝ) ≤ 1 := by exact_mod_cast outwardPw_le_one n
  linarith

theorem upR_add_downR (n : ℤ) : upR n + downR n = 1 / 2 := by unfold upR downR; ring

/-- **The conditioned mean matrix**: `(M_fin y)(n) = (pw/2)·y(n+1) + ((1 − pw)/2)·y(n−1)`. Here
`M_fin` is the mean matrix of the conditioned law of the law of the witness on the binary walk, `y`
is any vector and `pw` is the upward step probability at `R_n`. -/
theorem meanMatrix_conditioned_smul_apply (y : ℤ → ℝ≥0∞) (n : ℤ) :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows) • y) n =
      ENNReal.ofReal (upR n) * y (n + 1) + ENNReal.ofReal (downR n) * y (n - 1) := by
  rw [conditionedLaw_rows, walk_meanMatrix_smul_apply_of_nearest
    (WalkFamilyRatesWitness.isNearestLevel_shift n), walkMean_outwardLaw_one,
    walkMean_outwardLaw_neg_one]
  congr 2
  · rw [upR, ← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; ring
  · rw [downR, ← ENNReal.ofReal_coe_nnreal]; congr 1
    push_cast [NNReal.coe_sub (outwardPw_le_one n)]; ring

/-! ### Two harmonic vectors of the conditioned mean matrix -/

/-- The solution of `9h(k+2) = 20h(k+1) − h(k)` with `h 0 = 1`, `h 1 = a`. -/
def harmonicSeq (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => a
  | k + 2 => (20 * harmonicSeq a (k + 1) - harmonicSeq a k) / 9

/-- **The two-sided solution of the harmonic recurrence** with `h 0 = 1`, `h 1 = a`:
`harmonicSeq a n` at `n ≥ 0` and `harmonicSeq (4 − a) (−n)` at `n < 0`. For `1/9 ≤ a ≤ 35/9` it is a
positive harmonic vector of the conditioned mean matrix
(`CountableSkeleton.ThirdFixedPointWitness.harmonicSeq_pos`,
`CountableSkeleton.ThirdFixedPointWitness.isHarmonic_harmonicR`). -/
def harmonicR (a : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then harmonicSeq a n.toNat else harmonicSeq (4 - a) (-n).toNat

/-- For `a ≥ 1/9` the sequence is positive and each term is at least `1/9` of the one before. -/
theorem harmonicSeq_pos {a : ℝ} (ha : 1 / 9 ≤ a) (k : ℕ) :
    0 < harmonicSeq a k ∧ harmonicSeq a k ≤ 9 * harmonicSeq a (k + 1) := by
  induction k with
  | zero => simp only [harmonicSeq]; constructor <;> linarith
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have hk1 : 0 < harmonicSeq a (k + 1) := by linarith
    refine ⟨hk1, ?_⟩
    change harmonicSeq a (k + 1) ≤ 9 * ((20 * harmonicSeq a (k + 1) - harmonicSeq a k) / 9)
    rw [mul_div_cancel₀ _ (by norm_num : (9 : ℝ) ≠ 0)]
    linarith

theorem harmonicR_pos {a : ℝ} (ha : 1 / 9 ≤ a) (ha' : a ≤ 35 / 9) (n : ℤ) : 0 < harmonicR a n := by
  unfold harmonicR
  split_ifs
  · exact (harmonicSeq_pos ha _).1
  · exact (harmonicSeq_pos (by linarith) _).1

theorem harmonicR_zero (a : ℝ) : harmonicR a 0 = 1 := by simp [harmonicR, harmonicSeq]

theorem harmonicR_one (a : ℝ) : harmonicR a 1 = a := by simp [harmonicR, harmonicSeq]

theorem harmonicR_natCast (a : ℝ) (k : ℕ) : harmonicR a (k : ℤ) = harmonicSeq a k := by
  simp [harmonicR]

theorem harmonicR_neg_natCast (a : ℝ) (k : ℕ) :
    harmonicR a (-(k : ℤ)) = harmonicSeq (4 - a) k := by
  rcases k with _ | k
  · simp [harmonicR, harmonicSeq]
  · rw [harmonicR, if_neg (by omega)]
    congr 1

/-- **The harmonic recurrence**: `(pw/2)·h(n+1) + ((1 − pw)/2)·h(n−1) = h(n)` at every `n`. -/
theorem upR_mul_harmonicR_add (a : ℝ) (n : ℤ) :
    upR n * harmonicR a (n + 1) + downR n * harmonicR a (n - 1) = harmonicR a n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have hp : outwardPw (-((k + 1 : ℕ) : ℤ)) = 1 / 10 := by
      rw [outwardPw, if_neg (by omega), if_pos (by omega)]
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring,
      show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by push_cast; ring,
      harmonicR_neg_natCast, harmonicR_neg_natCast, harmonicR_neg_natCast]
    simp only [upR, downR, hp]
    rw [show k + 2 = k + 1 + 1 by ring, harmonicSeq]
    push_cast; ring
  · have hp : outwardPw 0 = 1 / 2 := by simp [outwardPw]
    simp only [upR, downR, hp]
    rw [zero_add, zero_sub, show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, harmonicR_natCast,
      harmonicR_neg_natCast, show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num, harmonicR_natCast]
    simp only [harmonicSeq]
    push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have hp : outwardPw ((k + 1 : ℕ) : ℤ) = 9 / 10 := by
      rw [outwardPw, if_pos (by omega)]
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) by push_cast; ring,
      harmonicR_natCast, harmonicR_natCast, harmonicR_natCast]
    simp only [upR, downR, hp]
    rw [show k + 2 = k + 1 + 1 by ring, harmonicSeq]
    push_cast; ring

/-- **`harmonicR a` is a harmonic vector of the conditioned mean matrix of the law of the witness on
the binary walk**, for `1/9 ≤ a ≤ 35/9`; its values are positive (`harmonicSeq_pos`, on each half
line). -/
theorem isHarmonic_harmonicR {a : ℝ} (ha : 1 / 9 ≤ a) (ha' : a ≤ 35 / 9) :
    (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows)).IsHarmonic
      (fun n => ENNReal.ofReal (harmonicR a n)) := by
  funext n
  have hp := fun m => (harmonicR_pos ha ha' m).le
  rw [meanMatrix_conditioned_smul_apply, ← ENNReal.ofReal_mul (upR_nonneg n),
    ← ENNReal.ofReal_mul (downR_nonneg n), ← ENNReal.ofReal_add
      (mul_nonneg (upR_nonneg n) (hp _)) (mul_nonneg (downR_nonneg n) (hp _)),
    upR_mul_harmonicR_add]

/-! ### The two-parameter fibre -/

/-- The real vector `2 + cp·𝔥₁ + cm·𝔥₂`, `𝔥₁ = harmonicR (35/9)`, `𝔥₂ = harmonicR (1/9)`. -/
def fibreChargeR (cp cm : ℝ) (n : ℤ) : ℝ :=
  2 + cp * harmonicR (35 / 9) n + cm * harmonicR (1 / 9) n

/-- **The fibre point** `y = 2 + cp·𝔥₁ + cm·𝔥₂`: read in `[0, ∞]`, a negative value as `0`; for
`cp, cm ≥ 0` it is `2` plus a nonnegative combination of two harmonic vectors. -/
def fibreCharge (cp cm : ℝ) : ℤ → ℝ≥0∞ := fun n => ENNReal.ofReal (fibreChargeR cp cm n)

variable {cp cm : ℝ}

theorem fibreChargeR_pos (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) : 0 < fibreChargeR cp cm n := by
  have := harmonicR_pos (a := 35 / 9) (by norm_num) (by norm_num) n
  have := harmonicR_pos (a := 1 / 9) (by norm_num) (by norm_num) n
  unfold fibreChargeR
  positivity

/-- **The finishing probabilities of the law of the witness are positive** at every rule of the
binary walk (they are `1/3`), so it has a conditioned law. -/
theorem extinctionVector_law_pos (n : ℤ) : 0 < binaryWalk.extinctionVector law.rows n := by
  rw [extinctionVector_law]; norm_num

/-- **Every point of the fibre prices the conditioned law**: for `cp, cm ≥ 0`, at the unit charge,
the family of the conditioned law at `y = 2 + cp·𝔥₁ + cm·𝔥₂` is a share profile, `y` is a solved
charge there, and the pricing output at `y` is the conditioned law. Here the conditioned law is that
of the law of the witness on the binary walk, `𝔥₁ = harmonicR (35/9)` and `𝔥₂ = harmonicR (1/9)`. -/
theorem prices_fibreCharge (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) :
    let Qf := law.conditionedLaw extinctionVector_law_pos
    binaryWalk.IsShareProfile (binaryWalk.lawFamily binaryWalk.unitCharge Qf (fibreCharge cp cm)) ∧
      binaryWalk.IsSolvedCharge binaryWalk.unitCharge
        (binaryWalk.lawFamily binaryWalk.unitCharge Qf (fibreCharge cp cm)) (fibreCharge cp cm) ∧
      binaryWalk.pricingOutput binaryWalk.unitCharge
        (binaryWalk.lawFamily binaryWalk.unitCharge Qf (fibreCharge cp cm))
        (fibreCharge cp cm) = Qf.rows := by
  intro Qf
  have hpos : IsPositiveLaw Qf := fun n p => by
    change 0 < binaryWalk.extinctionDualRows law.rows n p
    rw [conditionedLaw_rows]
    exact isPositiveLaw_outwardLaw (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num) n p
  have hy0 : ∀ n, 0 < fibreCharge cp cm n := fun n =>
    ENNReal.ofReal_pos.mpr (fibreChargeR_pos hcp hcm n)
  have hyt : ∀ n, fibreCharge cp cm n ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  obtain ⟨hpair, hout⟩ := lawFamily_prices binaryWalk.isPositiveCharge_unitCharge hpos hy0 hyt
  refine ⟨⟨hpair.shares, ?_⟩, hpair.solved, hout⟩
  refine (shareScale_lawFamily_eq_iff Qf hy0 hyt 1).mpr ?_
  rw [one_smul, chargePerNode_unitCharge]
  funext n
  rw [Pi.add_apply, Pi.one_apply]
  change 1 + (binaryWalk.meanMatrix (binaryWalk.extinctionDualRows law.rows) •
    fibreCharge cp cm) n = _
  rw [meanMatrix_conditioned_smul_apply]
  simp only [fibreCharge]
  have h0 := (fibreChargeR_pos hcp hcm (n + 1)).le
  have h1 := (fibreChargeR_pos hcp hcm (n - 1)).le
  rw [← ENNReal.ofReal_mul (upR_nonneg n), ← ENNReal.ofReal_mul (downR_nonneg n),
    ← ENNReal.ofReal_add (mul_nonneg (upR_nonneg n) h0) (mul_nonneg (downR_nonneg n) h1),
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (add_nonneg (mul_nonneg (upR_nonneg n) h0) (mul_nonneg (downR_nonneg n) h1))]
  congr 1
  unfold fibreChargeR
  linear_combination (2 : ℝ) * upR_add_downR n + cp * upR_mul_harmonicR_add (35 / 9) n +
    cm * upR_mul_harmonicR_add (1 / 9) n

/-- **Distinct points of the fibre give distinct profiles**: for nonnegative `(cp, cm)` and
`(cp', cm')`, equal families of the conditioned law at the two fibre points force `cp = cp'` and
`cm = cm'`. Here the charge is the unit charge, and the conditioned law is that of the law of the
witness on the binary walk. -/
theorem lawFamily_fibreCharge_injective {cp' cm' : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (hcp' : 0 ≤ cp') (hcm' : 0 ≤ cm')
    (h : binaryWalk.lawFamily binaryWalk.unitCharge (law.conditionedLaw extinctionVector_law_pos)
        (fibreCharge cp cm) =
      binaryWalk.lawFamily binaryWalk.unitCharge (law.conditionedLaw extinctionVector_law_pos)
        (fibreCharge cp' cm')) :
    cp = cp' ∧ cm = cm' := by
  have hval : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d →
      binaryWalk.lawFamily binaryWalk.unitCharge (law.conditionedLaw extinctionVector_law_pos)
          (fibreCharge c d) 0 0 = ENNReal.ofReal (3 / 4 / (2 + c + d)) ∧
      binaryWalk.lawFamily binaryWalk.unitCharge (law.conditionedLaw extinctionVector_law_pos)
          (fibreCharge c d) 0 1 =
        ENNReal.ofReal (1 / 16 * (1 + 2 * (2 + 35 / 9 * c + 1 / 9 * d)) / (2 + c + d)) := by
    intro c d hc hd
    have hY0 : fibreChargeR c d 0 = 2 + c + d := by
      simp [fibreChargeR, harmonicR_zero]
    have hY1 : fibreChargeR c d 1 = 2 + 35 / 9 * c + 1 / 9 * d := by
      simp only [fibreChargeR, harmonicR_one]
      ring
    have hpos : 0 < 2 + c + d := by linarith
    have hrow : ∀ p : Fin 4, ((law.conditionedLaw extinctionVector_law_pos).productionLaw 0) p =
        (familyRow (1 / 2) (outwardPw 0) p : ℝ≥0∞) := fun p => by
      change binaryWalk.extinctionDualRows law.rows 0 p = _
      rw [conditionedLaw_rows]; rfl
    have r0 : (familyRow (1 / 2) (outwardPw 0) 0 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [show outwardPw 0 = 1 / 2 by simp [outwardPw]]
      simp only [familyRow, Matrix.cons_val_zero]
      rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num
    have r1 : (familyRow (1 / 2) (outwardPw 0) 1 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [familyRow, outwardPw]
      norm_num
    refine ⟨?_, ?_⟩
    · rw [lawFamily_apply, hrow, walk_prodCharge]
      simp only [unitCharge, fibreCharge, hY0]
      rw [show ∑' j, ((shift 0 j : ℕ) : ℝ≥0∞) * ENNReal.ofReal (fibreChargeR c d (0 + j)) = 0
        from tsum_shift_zero _, add_zero, ENNReal.coe_one, mul_one, r0,
        ← ENNReal.ofReal_div_of_pos hpos]
    · rw [lawFamily_apply, hrow, walk_prodCharge]
      simp only [unitCharge, fibreCharge, hY0]
      rw [tsum_shift_one (fun j => ENNReal.ofReal (fibreChargeR c d (0 + j))), zero_add, hY1,
        ENNReal.coe_one, r1]
      have hy1 : 0 ≤ 2 + 35 / 9 * c + 1 / 9 * d := by positivity
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  obtain ⟨a0, a1⟩ := hval cp cm hcp hcm
  obtain ⟨b0, b1⟩ := hval cp' cm' hcp' hcm'
  have e0 := congrFun (congrFun h 0) 0
  have e1 := congrFun (congrFun h 0) 1
  rw [a0, b0] at e0
  rw [a1, b1] at e1
  have hp : 0 < 2 + cp + cm := by linarith
  have hp' : 0 < 2 + cp' + cm' := by linarith
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at e0
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at e1
  have hs : 2 + cp + cm = 2 + cp' + cm' := by
    field_simp at e0
    linarith
  rw [hs] at e1
  have ht : 35 / 9 * cp + 1 / 9 * cm = 35 / 9 * cp' + 1 / 9 * cm' := by
    field_simp at e1
    linarith
  constructor <;> linarith

end ThirdFixedPointWitness

end CountableSkeleton

end PricedGrammars
