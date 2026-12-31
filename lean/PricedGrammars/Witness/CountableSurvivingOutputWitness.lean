/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.WalkSkeleton
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Order.FixedPointCertificates
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.WalkGeometricCharge

/-!
# The binary walk family, and an exact pricing output without a floor that survives

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩`
(`n ∈ ℤ`) carries the walk family of laws: for `0 < mw < 2` and `0 < pw < 1` the row
`(1 − mw/2, (mw/2)pw², mw·pw(1 − pw), (mw/2)(1 − pw)²)` at every level. Every node has `0` or `2`
children, `mw` on average, at every level, so the family is lumpable with one class: the mean
matrix has `ℓ∞` spectral radius `mw` and the finishing probability at every rule is the constant
`min(1, (2 − mw)/mw)`.

At `(mw, pw) = (3/2, 9/10)` the law `(1/4, 243/400, 27/200, 3/400)` is a pricing output: the
profile `(1/40, 1863/4000, 927/2000, 183/4000)` at every level and the charge `3^{−n}/10` on every
production of `R_n` have least fixed point `Γ̄(R_n) = 3^{−n}`, the profile is exact, and the
chart is that law, which finishes with probability `1/3` only. The charge is positive but has no
floor: pricing at a finite positive fixed point does not give finishing.

## Main definitions

* `CountableSkeleton.SurvivingOutputWitness.binaryWalk` — the binary walk skeleton on `ℤ`.
* `CountableSkeleton.SurvivingOutputWitness.familyLaw` — the walk family at `(mw, pw)`.
* `CountableSkeleton.SurvivingOutputWitness.survivingLaw` — the family at `(3/2, 9/10)`.
* `CountableSkeleton.SurvivingOutputWitness.charge`,
  `CountableSkeleton.SurvivingOutputWitness.profile`,
  `CountableSkeleton.SurvivingOutputWitness.solvedCharge` — `3^{−n}/10`, the profile, `3^{−n}`.

## Main results

* `CountableSkeleton.SurvivingOutputWitness.refsBoundedBy_two_binaryWalk` — at most two references
  per production.
* `CountableSkeleton.SurvivingOutputWitness.isPositiveLaw_familyLaw` — the family is strictly
  positive for `0 < mw < 2`, `0 < pw < 1`.
* `CountableSkeleton.SurvivingOutputWitness.linftySpectralRadius_familyLaw` — `ρ_∞(M_Q) = mw`.
* `CountableSkeleton.SurvivingOutputWitness.extinctionVector_familyLaw` — the finishing probability
  is `min(1, (2 − mw)/mw)` at every rule, for `0 < mw ≤ 2`.
* `CountableSkeleton.SurvivingOutputWitness.chargedLfp_eq` — `Γ̄(R_n) = 3^{−n}`.
* `CountableSkeleton.SurvivingOutputWitness.isExactProfile_profile` — the profile is exact.
* `CountableSkeleton.SurvivingOutputWitness.chart_profile` — the chart is the surviving law.
* `CountableSkeleton.SurvivingOutputWitness.extinctionVector_survivingLaw`,
  `CountableSkeleton.SurvivingOutputWitness.one_sub_extinctionVector_survivingLaw`,
  `CountableSkeleton.SurvivingOutputWitness.not_isFinishing_survivingLaw` — the surviving law
  finishes with probability `1/3` and survives with probability `2/3` from every rule.
* `CountableSkeleton.SurvivingOutputWitness.not_hasChargeFloor_charge` — the charge has no floor.
* `CountableSkeleton.SurvivingOutputWitness.exact_output_survives` — all of the above at once.

## Modeling decisions

* **The walk builder.** The skeleton is `CountableSkeleton.walk` with `Fin 4` productions at every
  level and level-independent shifts; the one-class facts come from
  `CountableSkeleton.linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq` and
  `CountableSkeleton.extinctionVector_eq_const_lfp`.
* **The least fixed point without a floor.** No uniqueness theorem applies (no floor, no path
  divergence, growing generations). The charge is geometric along the levels, so the least fixed
  point is geometric (`CountableSkeleton.walk_chargedLfp_eq_mul_succ`), hence a multiple
  `c·3^{−n}` with `0 < c ≤ 1`, and `c = 1` because no proper multiple of a solved charge is fixed
  (`CountableSkeleton.IsSolvedCharge.eq_one_of_chargedPhiAtShares_smul_eq`).
* **Exactness** comes from the spine's killing, `1/10` at every rule, the charge being the
  same on every production of a rule.
* **`ρ_∞` in place of the global rate**: no global rate is defined; the `ℓ∞` spectral radius of
  the one-class mean matrix is the mean `mw`.

## Scope

This module is a witness: one hand-built family with infinitely many rules. The local rate
`2·mw·√(pw(1 − pw))`, its non-attainment and R-nullity of the mean matrix need the return
generating function of a simple random walk and are not proved here.

## Tags

witness, countable skeleton, walk grammar, branching random walk, no charge floor, survival,
exact profile
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SurvivingOutputWitness

/-! ### The skeleton -/

/-- **The shifts of the binary walk**: production `0` is the terminal `ε`, `1` references the
level above twice, `2` the levels above and below once each, `3` the level below twice. -/
def shift : Fin 4 → ℤ →₀ ℕ :=
  ![0, Finsupp.single 1 2, Finsupp.single 1 1 + Finsupp.single (-1) 1, Finsupp.single (-1) 2]

/-- **The binary walk skeleton** `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ |
⟨R_{n−1}⟩⟨R_{n−1}⟩` (`n ∈ ℤ`). -/
abbrev binaryWalk : CountableSkeleton ℤ := walk (fun _ => Fin 4) fun _ => shift

/-- The series `Σ_j f(j)·y(j)` of a finitely supported `f : ℤ → ℕ` as a finite sum over its support.
-/
theorem tsum_shift_mul (f : ℤ →₀ ℕ) (y : ℤ → ℝ≥0∞) :
    ∑' j, (f j : ℝ≥0∞) * y j = f.sum fun j k => (k : ℝ≥0∞) * y j :=
  tsum_eq_sum (s := f.support) fun j hj => by
    rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, zero_mul]

theorem tsum_shift_zero (y : ℤ → ℝ≥0∞) : ∑' j, (shift 0 j : ℝ≥0∞) * y j = 0 := by
  simp [shift]

theorem tsum_shift_one (y : ℤ → ℝ≥0∞) : ∑' j, (shift 1 j : ℝ≥0∞) * y j = 2 * y 1 := by
  rw [tsum_shift_mul]
  simp [shift, Finsupp.sum_single_index]

theorem tsum_shift_two (y : ℤ → ℝ≥0∞) :
    ∑' j, (shift 2 j : ℝ≥0∞) * y j = y 1 + y (-1) := by
  rw [tsum_shift_mul]
  simp only [shift, Matrix.cons_val]
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  simp [Finsupp.sum_single_index]

theorem tsum_shift_three (y : ℤ → ℝ≥0∞) :
    ∑' j, (shift 3 j : ℝ≥0∞) * y j = 2 * y (-1) := by
  rw [tsum_shift_mul]
  simp [shift, Finsupp.sum_single_index]

/-- The numbers of references on the binary walk: `0` for `ε`, `2` for the three binary productions.
-/
theorem refCount_shift {n : ℤ} (p : Fin 4) :
    binaryWalk.refCount (R := n) p = if p = 0 then 0 else 2 := by
  change (Finsupp.equivMapDomain (Equiv.addLeft n) (shift p)).degree = _
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  fin_cases p <;> simp [shift, Finsupp.mapDomain_single, Finsupp.mapDomain_add]

/-- **At most two references per production** on the binary walk. -/
theorem refsBoundedBy_two_binaryWalk : binaryWalk.RefsBoundedBy 2 := fun n p => by
  rw [refCount_shift]
  split_ifs <;> norm_num

/-! ### The walk family of laws -/

/-- **The row of the walk family** at `(mw, pw)`:
`(1 − mw/2, (mw/2)·pw², mw·pw·(1 − pw), (mw/2)·(1 − pw)²)` on `ε` and the three binary productions.
The differences are read in `ℝ≥0`, so a negative one is zero. -/
def familyRow (mw pw : ℝ≥0) : Fin 4 → ℝ≥0 :=
  ![1 - mw / 2, mw / 2 * pw ^ 2, mw * pw * (1 - pw), mw / 2 * (1 - pw) ^ 2]

/-- The binary productions of the row carry `mw/2` in all, for `pw ≤ 1`. -/
theorem familyRow_one_add_two_add_three (mw pw : ℝ≥0) (hpw : pw ≤ 1) :
    familyRow mw pw 1 + familyRow mw pw 2 + familyRow mw pw 3 = mw / 2 := by
  apply NNReal.eq
  simp only [familyRow, Matrix.cons_val, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_pow, NNReal.coe_sub hpw, NNReal.coe_one, NNReal.coe_ofNat]
  ring

/-- The row of the walk family of laws on the binary walk sums to one, for `mw ≤ 2` and `pw ≤ 1`. -/
theorem sum_familyRow (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) :
    ∑ i, familyRow mw pw i = 1 := by
  rw [Fin.sum_univ_four, add_assoc, add_assoc, ← add_assoc (familyRow mw pw 1),
    familyRow_one_add_two_add_three mw pw hpw]
  simp only [familyRow, Matrix.cons_val_zero]
  exact tsub_add_cancel_of_le (by
    rw [div_le_one₀ two_pos]
    exact hmw)

/-- **The walk family of laws** `Q_{mw,pw}`: the row `familyRow mw pw` at every level of the
binary walk, for `mw ≤ 2` and `pw ≤ 1`. -/
def familyLaw (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) : binaryWalk.ProperLaw where
  productionLaw _ := ⟨fun i => (familyRow mw pw i : ℝ≥0∞), ENNReal.summable.hasSum_iff.mpr (by
    rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum, sum_familyRow mw pw hmw hpw, ENNReal.coe_one])⟩

theorem familyLaw_rows (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) (n : ℤ) (p : Fin 4) :
    (familyLaw mw pw hmw hpw).rows n p = familyRow mw pw p := rfl

/-- **The walk family of laws on the binary walk is strictly positive** for `0 < mw < 2` and `0 < pw
< 1`. -/
theorem isPositiveLaw_familyLaw {mw pw : ℝ≥0} (hmw0 : 0 < mw) (hmw : mw < 2) (hpw0 : 0 < pw)
    (hpw : pw < 1) : IsPositiveLaw (familyLaw mw pw hmw.le hpw.le) := fun n p => by
  change 0 < (familyRow mw pw p : ℝ≥0∞)
  rw [ENNReal.coe_pos]
  have h1 : 0 < 1 - pw := tsub_pos_of_lt hpw
  have h2 : 0 < 1 - mw / 2 := tsub_pos_of_lt (by rw [div_lt_one₀ two_pos]; exact hmw)
  have h3 : mw / 2 < 1 := by rw [div_lt_one₀ two_pos]; exact hmw
  fin_cases p <;> simp [familyRow, h3, hmw0, hpw0, hpw]

/-- **One mean number of references**: the walk family at `(mw, pw)` has mean `mw` references at
every rule of the binary walk, for `mw ≤ 2` and `pw ≤ 1`. -/
theorem tsum_familyLaw_mul_refCount (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) (n : ℤ) :
    ∑' p, (familyLaw mw pw hmw hpw).rows n p * binaryWalk.refCount (R := n) p = mw := by
  rw [tsum_fintype, Fin.sum_univ_four]
  simp only [familyLaw_rows, refCount_shift]
  simp only [Fin.isValue, if_true, Fin.reduceEq, if_false, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_ofNat]
  rw [← add_mul, ← add_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
    familyRow_one_add_two_add_three mw pw hpw, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul,
    div_mul_cancel₀ _ two_ne_zero]

/-- **The `ℓ∞` spectral radius of the walk family's mean matrix is `mw`** on the binary walk, for
`mw ≤ 2` and `pw ≤ 1`. -/
theorem linftySpectralRadius_familyLaw (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) :
    NonnegKernel.linftySpectralRadius (binaryWalk.meanMatrix (familyLaw mw pw hmw hpw).rows) =
      mw :=
  linftySpectralRadius_meanMatrix_of_tsum_mul_refCount_eq
    (tsum_familyLaw_mul_refCount mw pw hmw hpw)

/-- The generating function of the walk family's offspring count: `s ↦ (1 − mw/2) + (mw/2)·s²`. The
term `1 − mw/2` is zero for `mw > 2`. -/
def familyGen (mw : ℝ≥0) : ℝ≥0∞ →o ℝ≥0∞ where
  toFun s := ((1 - mw / 2 : ℝ≥0) : ℝ≥0∞) + ((mw / 2 : ℝ≥0) : ℝ≥0∞) * s ^ 2
  monotone' a b h := by
    dsimp only
    gcongr

/-- **One generating function at every rule**: the tree system of the walk family on the binary walk
at a constant `s` is `(1 − mw/2) + (mw/2)·s²`, for `mw ≤ 2` and `pw ≤ 1`. -/
theorem generatingMap_familyLaw_const (mw pw : ℝ≥0) (hmw : mw ≤ 2) (hpw : pw ≤ 1) (n : ℤ)
    (s : ℝ≥0∞) :
    binaryWalk.generatingMap (familyLaw mw pw hmw hpw).rows (fun _ => s) n = familyGen mw s := by
  rw [generatingMap_const_apply, tsum_fintype, Fin.sum_univ_four]
  simp only [familyLaw_rows, refCount_shift]
  simp only [Fin.isValue, if_true, Fin.reduceEq, if_false, pow_zero, mul_one]
  rw [add_assoc, add_assoc, ← add_assoc (_ * _), ← add_mul, ← add_mul, ← ENNReal.coe_add,
    ← ENNReal.coe_add, familyRow_one_add_two_add_three mw pw hpw]
  rfl

/-- **The finishing probability of the walk family** on the binary walk is the constant
`min(1, (2 − mw)/mw)`, for `0 < mw ≤ 2` and `pw ≤ 1`. -/
theorem extinctionVector_familyLaw {mw pw : ℝ≥0} (hmw0 : 0 < mw) (hmw : mw ≤ 2) (hpw : pw ≤ 1) :
    binaryWalk.extinctionVector (familyLaw mw pw hmw hpw).rows =
      fun _ => ((min 1 ((2 - mw) / mw) : ℝ≥0) : ℝ≥0∞) := by
  rw [extinctionVector_eq_const_lfp (familyGen mw) (generatingMap_familyLaw_const mw pw hmw hpw)]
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

/-! ### The surviving output at `(mw, pw) = (3/2, 9/10)` -/

/-- **The surviving law**, the walk family at `(mw, pw) = (3/2, 9/10)`:
`(1/4, 243/400, 27/200, 3/400)` at every level. -/
def survivingLaw : binaryWalk.ProperLaw :=
  familyLaw (3 / 2) (9 / 10) (by rw [← NNReal.coe_le_coe]; norm_num)
    (by rw [← NNReal.coe_le_coe]; norm_num)

/-- The row of the surviving law. -/
theorem familyRow_survivingLaw :
    familyRow (3 / 2) (9 / 10) = ![1 / 4, 243 / 400, 27 / 200, 3 / 400] := by
  have h1 : (9 / 10 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  have h2 : (3 / 2 / 2 : ℝ≥0) ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num
  funext p
  apply NNReal.eq
  fin_cases p <;>
    simp only [familyRow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val, NNReal.coe_sub h1, NNReal.coe_sub h2, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_one, NNReal.coe_ofNat] <;> norm_num

/-- The scale `3^{−n}` of level `n`. -/
def level (n : ℤ) : ℝ≥0 := 3 ^ (-n)

theorem level_pos (n : ℤ) : 0 < level n := zpow_pos (by norm_num) _

theorem level_zero : level 0 = 1 := by simp [level]

/-- Each level is three times the next: `3^{−n} = 3·3^{−(n+1)}`. -/
theorem level_eq (n : ℤ) : level n = 3 * level (n + 1) := by
  rw [level, level, neg_add, zpow_add₀ (by norm_num), zpow_neg_one, mul_comm, mul_assoc,
    inv_mul_cancel₀ (by norm_num), mul_one]

/-- **The charge** `3^{−n}/10` on every production of `R_n`. -/
def charge : ∀ _ : ℤ, Fin 4 → ℝ≥0 := fun n _ => level n / 10

/-- **The profile** `(1/40, 1863/4000, 927/2000, 183/4000)` at every level. -/
def profileRow : Fin 4 → ℝ≥0 := ![1 / 40, 1863 / 4000, 927 / 2000, 183 / 4000]

/-- The profile as shares of the binary walk: `(1/40, 1863/4000, 927/2000, 183/4000)` at every
level. -/
def profile : ∀ _ : ℤ, Fin 4 → ℝ≥0∞ := fun _ p => profileRow p

/-- **The solved charge** `Γ̄(R_n) = 3^{−n}`. -/
def solvedCharge : ℤ → ℝ≥0∞ := fun n => level n

/-- **The profile is a share profile** of the binary walk. -/
theorem isShareProfile_profile : binaryWalk.IsShareProfile profile := by
  refine ⟨fun n p => ⟨?_, ENNReal.coe_ne_top⟩, fun n => ?_⟩
  · change 0 < (profileRow p : ℝ≥0∞)
    rw [ENNReal.coe_pos]
    fin_cases p <;> simp [profileRow]
  · change ∑' p : Fin 4, (profileRow p : ℝ≥0∞) = 1
    rw [tsum_fintype, ← ENNReal.ofNNReal_finsetSum, Fin.sum_univ_four, ← ENNReal.coe_one]
    congr 1
    simp only [profileRow, Matrix.cons_val]
    norm_num

/-- **The charge is positive on every production** of the binary walk: it is `3^{−n}/10` on the
productions of `R_n`. -/
theorem isPositiveCharge_charge : binaryWalk.IsPositiveCharge charge := fun n _ =>
  div_pos (level_pos n) (by norm_num)

/-- **The charge `charge` on the binary walk has no floor**: `3^{−n}/10 → 0` as `n → ∞`. -/
theorem not_hasChargeFloor_charge : ¬ binaryWalk.HasChargeFloor charge := by
  rintro ⟨c, hc, hle⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (c⁻¹ : ℝ≥0)
  have h := hle (k : ℤ) 0
  simp only [charge, level, zpow_neg, zpow_natCast] at h
  have h3 : (k : ℝ≥0) < 3 ^ k := by exact_mod_cast Nat.lt_pow_self (by norm_num)
  have : c * (10 * 3 ^ k) ≤ 1 := by
    calc c * (10 * 3 ^ k) ≤ ((3 : ℝ≥0) ^ k)⁻¹ / 10 * (10 * 3 ^ k) := by gcongr
      _ = 1 := by field_simp
  have : c⁻¹ < 10 * 3 ^ k := hk.trans (h3.trans_le (le_mul_of_one_le_left zero_le (by norm_num)))
  rw [inv_lt_iff_one_lt_mul₀' hc] at this
  exact absurd this (not_lt.mpr ‹c * (10 * 3 ^ k) ≤ 1›)

/-- The solved charges through the productions of `R_n` on the binary walk, at the charge
`3^{−n}/10` and the solved charge `3^{−n}`, with `u = 3^{−(n+1)}`:
`(3/10, 23/10, 103/10, 183/10)·u`. -/
theorem prodCharge_solvedCharge (n : ℤ) (p : Fin 4) :
    binaryWalk.prodCharge charge solvedCharge (R := n) p =
      ((level (n + 1) * ![3 / 10, 23 / 10, 103 / 10, 183 / 10] p : ℝ≥0) : ℝ≥0∞) := by
  have hn : level n = 3 * level (n + 1) := level_eq n
  have hm : level (n + -1) = 9 * level (n + 1) := by
    rw [level_eq (n + -1), show n + -1 + 1 = n by ring, hn]
    ring
  rw [walk_prodCharge]
  fin_cases p
  · have h := tsum_shift_zero fun j => solvedCharge (n + j)
    simp only [Fin.zero_eta, Fin.isValue, h, add_zero, charge, hn]
    norm_cast
    simp only [Matrix.cons_val_zero]
    ring
  · have h := tsum_shift_one fun j => solvedCharge (n + j)
    simp only [Fin.mk_one, Fin.isValue]
    rw [h]
    simp only [charge, hn, solvedCharge]
    norm_cast
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · have h := tsum_shift_two fun j => solvedCharge (n + j)
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [h]
    simp only [charge, hn, solvedCharge, hm]
    norm_cast
    simp only [Matrix.cons_val]
    ring
  · have h := tsum_shift_three fun j => solvedCharge (n + j)
    simp only [Fin.reduceFinMk, Fin.isValue]
    rw [h]
    simp only [charge, hn, solvedCharge, hm]
    norm_cast
    simp only [Matrix.cons_val]
    ring

/-- **The pricing output of the profile at the charge `3^{−n}/10` and the solved charge `3^{−n}` is
the surviving law** at every level `n` of the binary walk. -/
theorem pricingOutput_solvedCharge :
    binaryWalk.pricingOutput charge profile solvedCharge = survivingLaw.rows := by
  funext n p
  have hu := level_pos (n + 1)
  rw [pricingOutput_apply, prodCharge_solvedCharge n p, survivingLaw, familyLaw_rows,
    familyRow_survivingLaw]
  simp only [profile, solvedCharge]
  rw [← ENNReal.coe_mul, ← ENNReal.coe_div (by fin_cases p <;> simp [hu.ne'])]
  congr 1
  rw [level_eq n]
  fin_cases p <;> simp [profileRow] <;> field_simp <;> norm_num

/-- **The vector `3^{−n}` at `R_n` is a solved charge** of the profile at the charge `3^{−n}/10` on
the binary walk. -/
theorem isSolvedCharge_solvedCharge :
    binaryWalk.IsSolvedCharge charge profile solvedCharge where
  pos n := ENNReal.coe_pos.mpr (level_pos n)
  ne_top _ := ENNReal.coe_ne_top
  fixed := funext fun n => chargedPhiAtShares_apply_eq_of_tsum_pricingOutput_eq_one (by
    rw [pricingOutput_solvedCharge]
    exact survivingLaw.tsum_rows n)

/-- The charge is geometric along the levels: `γ_n = 3·γ_{n+1}`. -/
theorem charge_eq (n : ℤ) (p : Fin 4) : charge n p = 3 * charge (n + 1) p := by
  simp only [charge]
  rw [level_eq n, mul_div_assoc]

/-- **The least fixed point of the profile at the charge `3^{−n}/10` is `Γ̄(R_n) = 3^{−n}`** on the
binary walk: the least fixed point is geometric along the levels, so it is a multiple `c·x` of the
solved charge `x`, with `0 < c ≤ 1`; no proper multiple of a solved charge is fixed. -/
theorem chargedLfp_eq :
    binaryWalk.chargedLfp charge profile = solvedCharge := by
  set Γ := binaryWalk.chargedLfp charge profile with hΓ
  have hgeo : ∀ n, Γ n = 3 * Γ (n + 1) := fun n => by
    have h := walk_chargedLfp_eq_mul_succ (c := shift) charge
      (fun p => (profileRow p : ℝ≥0∞)) (a := 3) (by norm_num) charge_eq n
    exact_mod_cast h
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hscale : ∀ n, Γ n = solvedCharge n * Γ 0 := fun n => by
    induction n using Int.induction_on with
    | zero => simp [solvedCharge, level_zero]
    | succ k ih =>
      have h := hgeo k
      rw [ih, solvedCharge, level_eq k, ENNReal.coe_mul, mul_assoc] at h
      rw [solvedCharge]
      exact ((ENNReal.mul_right_inj h3 h3t).mp (by exact_mod_cast h)).symm
    | pred k ih =>
      have h := hgeo (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
      rw [h, solvedCharge, solvedCharge, level_eq (-(k : ℤ) - 1),
        show -(k : ℤ) - 1 + 1 = -k by ring, ENNReal.coe_mul, mul_assoc]
      norm_cast
  have hx := isSolvedCharge_solvedCharge
  have hle : Γ ≤ solvedCharge := OrderHom.lfp_le_fixed _ hx.fixed
  have hc1 : Γ 0 ≤ 1 := by simpa [solvedCharge, level_zero] using hle 0
  have hRF : binaryWalk.HasPositiveRuleFloor charge profile :=
    hasPositiveRuleFloor_of_hasFiniteProductions
      (show binaryWalk.HasFiniteProductions from fun _ => (inferInstance : Finite (Fin 4)))
      isPositiveCharge_charge
      fun _ _ => ENNReal.coe_ne_top
  have hc0 : Γ 0 ≠ 0 := (chargedLfp_pos hRF 0).ne'
  have hΓeq : Γ = Γ 0 • solvedCharge := funext fun n => by
    rw [hscale n, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hfix : binaryWalk.chargedPhiAtShares charge profile (Γ 0 • solvedCharge) =
      Γ 0 • solvedCharge := by
    rw [← hΓeq]
    exact chargedPhiAtShares_chargedLfp _ _
  have hc : Γ 0 = 1 := hx.eq_one_of_chargedPhiAtShares_smul_eq isPositiveCharge_charge
    isShareProfile_profile.1 hc0 hc1 hfix
  rw [hΓeq, hc, one_smul]

/-- **The profile prices the surviving law**: the chart of the binary walk at the profile and the
charge `3^{−n}/10` on the productions of `R_n` is the law at `(mw, pw) = (3/2, 9/10)`. -/
theorem chart_profile : binaryWalk.chart charge profile = survivingLaw.rows := by
  rw [chart, chargedLfp_eq, pricingOutput_solvedCharge]

/-- **The profile is exact at the charge `3^{−n}/10`** on the binary walk: the spine at `3^{−n}`
stops with probability `1/10` at every rule `R_n`, so the harmonic part vanishes. -/
theorem isExactProfile_profile : binaryWalk.IsExactProfile charge profile := by
  have hx := isSolvedCharge_solvedCharge
  have hk : ∀ n, binaryWalk.spineKilling charge profile solvedCharge n = 10⁻¹ := fun n => by
    rw [spineKilling_apply, chargePerNode_apply]
    simp only [charge]
    rw [ENNReal.tsum_mul_right, tsum_pricingOutput (hx.pos n) (hx.ne_top n)
      (congrFun hx.fixed n), one_mul, solvedCharge, ← ENNReal.coe_div (level_pos n).ne']
    rw [div_div_cancel_left' (level_pos n).ne', ENNReal.coe_inv (by norm_num)]
    norm_num
  have hpos : 0 < binaryWalk.leastSpineKilling charge profile solvedCharge := by
    rw [leastSpineKilling]
    simp only [hk, ciInf_const]
    norm_num
  rw [IsExactProfile, chargedLfp_eq]
  exact hx.isExactAt_of_leastSpineKilling_pos isShareProfile_profile.2 hpos

/-- **The surviving law finishes with probability `1/3`** from every rule of the binary walk: its
finishing probabilities are the constant `min(1, (2 − 3/2)/(3/2)) = 1/3`. -/
theorem extinctionVector_survivingLaw :
    binaryWalk.extinctionVector survivingLaw.rows = fun _ => 3⁻¹ := by
  rw [survivingLaw, extinctionVector_familyLaw (by norm_num)]
  funext _
  have h : (min 1 ((2 - 3 / 2) / (3 / 2)) : ℝ≥0) = 3⁻¹ := by
    have h1 : ((2 - 3 / 2) / (3 / 2) : ℝ≥0) = 3⁻¹ := by
      apply NNReal.eq
      have h2 : (3 / 2 : ℝ≥0) ≤ 2 := by rw [← NNReal.coe_le_coe]; norm_num
      rw [NNReal.coe_div, NNReal.coe_sub h2]
      norm_num
    rw [h1]
    exact min_eq_right (by rw [← NNReal.coe_le_coe]; norm_num)
  rw [h, ENNReal.coe_inv (by norm_num)]
  rfl

/-- **The surviving law survives with probability `2/3`** from every rule of the binary walk. -/
theorem one_sub_extinctionVector_survivingLaw (n : ℤ) :
    1 - binaryWalk.extinctionVector survivingLaw.rows n = 2 / 3 := by
  rw [extinctionVector_survivingLaw]
  refine ENNReal.sub_eq_of_eq_add_rev (by norm_num) ?_
  rw [← one_div, ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- **The surviving law does not finish** on the binary walk. -/
theorem not_isFinishing_survivingLaw : ¬ binaryWalk.IsFinishing survivingLaw.rows := by
  intro h
  have h0 := congrFun (extinctionVector_survivingLaw.symm.trans h) 0
  simp only [Pi.one_apply] at h0
  exact absurd h0 (by norm_num)

/-- **The `ℓ∞` spectral radius of the surviving law's mean matrix is `3/2`** on the binary walk. -/
theorem linftySpectralRadius_survivingLaw :
    NonnegKernel.linftySpectralRadius (binaryWalk.meanMatrix survivingLaw.rows) = 3 / 2 := by
  rw [survivingLaw, linftySpectralRadius_familyLaw]
  norm_num

/-- **Pricing without a floor need not give finishing**: on the binary walk, the profile is a share
profile and the charge `3^{−n}/10` is positive with no floor; the least fixed point is the solved
charge `Γ̄(R_n) = 3^{−n}`, the profile is exact, its chart is the surviving law, the walk family at
`(mw, pw) = (3/2, 9/10)`, and that law survives with probability `2/3` from every rule. -/
theorem exact_output_survives :
    binaryWalk.IsShareProfile profile ∧ binaryWalk.IsPositiveCharge charge ∧
      ¬ binaryWalk.HasChargeFloor charge ∧
      binaryWalk.IsSolvedCharge charge profile (binaryWalk.chargedLfp charge profile) ∧
      binaryWalk.chargedLfp charge profile = solvedCharge ∧
      binaryWalk.IsExactProfile charge profile ∧
      binaryWalk.chart charge profile = survivingLaw.rows ∧
      (∀ n, 1 - binaryWalk.extinctionVector survivingLaw.rows n = 2 / 3) := by
  refine ⟨isShareProfile_profile, isPositiveCharge_charge, not_hasChargeFloor_charge, ?_,
    chargedLfp_eq, isExactProfile_profile, chart_profile,
    one_sub_extinctionVector_survivingLaw⟩
  rw [chargedLfp_eq]
  exact isSolvedCharge_solvedCharge

end SurvivingOutputWitness

end CountableSkeleton

end PricedGrammars
