/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SkeletonRuleIso
public import PricedGrammars.Witness.CountableWalkFamilyRatesWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.LocalRateLevels
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.LocalSurvivalSpreads
import PricedGrammars.Countable.SkeletonRuleIsoPricing

/-!
# Strong local survival of the binary walk family

The binary walk `R_n → ε | ⟨R_{n+1}⟩⟨R_{n+1}⟩ | ⟨R_{n+1}⟩⟨R_{n−1}⟩ | ⟨R_{n−1}⟩⟨R_{n−1}⟩` (`n ∈ ℤ`)
under the walk family `Q_{mw,pw}` (`CountableSkeleton.SurvivingOutputWitness.familyLaw`, `mw ≤ 2`,
`pw ≤ 1`). Wherever the local rate value `2·mw·√(pw(1 − pw))` exceeds one, the law has strong local
survival: `q(R, A) = q(R)` at every rule `R` and every finite nonempty set `A` of rules. So the
family is in cell 7s there, at `mw = 2` included, and in particular at `(mw, pw) = (3/2, 1/2)`.

## Main results

* `CountableSkeleton.WalkFamilyRatesWitness.hasStrongLocalSurvival_familyLaw` — strong local
  survival where the local rate value exceeds one.
* `CountableSkeleton.WalkFamilyRatesWitness.isCell7s_familyLaw` — cell 7s there;
  `CountableSkeleton.WalkFamilyRatesWitness.isCell7s_familyLaw_iff` — the law is in cell 7s exactly
  there.
* `CountableSkeleton.WalkFamilyRatesWitness.isCell7s_familyLaw_three_halves` — cell 7s at
  `(3/2, 1/2)`.

## Modeling decisions

* **One number at every rule.** The shift by one level is an isomorphism of the binary walk with
  itself (`WalkFamilyRatesWitness.levelTranslation`), so `q(n, {0}) = q(n + 1, {1})`, and at an
  irreducible mean matrix `q(n + 1, {1}) = q(n + 1, {0})`. The constant `c = q(n, {0})` is a fixed
  point of `s ↦ (1 − mw/2) + (mw/2)·s²`.
* **Below one.** For `mw < 2` every rule finishes with positive probability, so the local rate
  decides `c < 1`. At `mw = 2` the finishing probability is zero; there `c` is at most the constant
  at a smaller `mw` whose local rate value still exceeds one, because a smaller `mw` has a larger
  tree system on `[0, 1]` (`WalkFamilyRatesWitness.generatingMap_familyLaw_le`). A fixed point
  below one is the finishing probability.
* **Every finite nonempty set.** `q(R, A)` lies between the finishing probability and `q(R, {0})`,
  since the mean matrix leads from `0` into `A`.

## Scope

* A witness: one family of laws on one skeleton. Where the local rate value is at most one the law
  is not in cell 7s (`WalkFamilyRatesWitness.isCell7s_familyLaw_iff`); strong local survival is
  neither proved nor refuted there.

## Tags

witness, countable skeleton, branching random walk, strong local survival, local rate, cells
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace WalkFamilyRatesWitness

open SurvivingOutputWitness NonnegKernel

variable {mw pw : ℝ≥0} (hmw : mw ≤ 2) (hpw : pw ≤ 1)

/-- **The shift by one level** is an isomorphism of the binary walk with itself. -/
def levelTranslation : binaryWalk.SkeletonRuleIso binaryWalk where
  ruleEquiv := Equiv.addRight 1
  productionEquiv _ := Equiv.refl _
  refEquiv n p S := finCongr (by
    change Finsupp.equivMapDomain (Equiv.addLeft n) (shift p) S =
      Finsupp.equivMapDomain (Equiv.addLeft (n + 1)) (shift p) (S + 1)
    simp only [Finsupp.equivMapDomain_apply, Equiv.addLeft_symm, Equiv.coe_addLeft]
    congr 1
    ring)

/-- A local rate value of the walk family above one puts `(mw, pw)` inside the open range: `0 < mw`,
`0 < pw < 1`. -/
theorem pos_of_one_lt_localRateValue (hloc : 1 < localRateValue mw pw) :
    0 < mw ∧ 0 < pw ∧ pw < 1 := by
  have h0 : localRateValue mw pw ≠ 0 := (zero_lt_one.trans hloc).ne'
  refine ⟨pos_iff_ne_zero.2 fun h => h0 ?_, pos_iff_ne_zero.2 fun h => h0 ?_,
    lt_of_not_ge fun h => h0 ?_⟩
  · simp [localRateValue, h]
  · simp [localRateValue, h]
  · simp [localRateValue, tsub_eq_zero_of_le h]

/-- **A smaller mean has a larger tree system** on `[0, 1]`, in the walk family at a fixed `pw`.
Here the walk family is `Q_{mw,pw}` on the binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem generatingMap_familyLaw_le {mw' : ℝ≥0} (h : mw' ≤ mw) (s : ℤ → ℝ≥0∞) (hs : s ≤ 1) :
    binaryWalk.generatingMap (familyLaw mw pw hmw hpw).rows s ≤
      binaryWalk.generatingMap (familyLaw mw' pw (h.trans hmw) hpw).rows s := by
  intro n
  set t : Fin 4 → ℝ≥0∞ := fun p => (binaryWalk.mult n p).prod fun S k => s S ^ k
  have ht : ∀ p, t p ≤ 1 := fun p => Finset.prod_le_one' fun S _ => pow_le_one' (hs S) _
  have ht0 : t 0 = 1 := by
    have h0 : binaryWalk.mult n (0 : Fin 4) = 0 :=
      (Finsupp.degree_eq_zero_iff _).1 (by
        have := refCount_shift (n := n) 0
        rwa [if_pos rfl] at this)
    change (binaryWalk.mult n (0 : Fin 4)).prod _ = 1
    rw [h0, Finsupp.prod_zero_index]
  set B : ℝ≥0∞ := ((pw ^ 2 : ℝ≥0) : ℝ≥0∞) * t 1 + ((2 * pw * (1 - pw) : ℝ≥0) : ℝ≥0∞) * t 2 +
    (((1 - pw) ^ 2 : ℝ≥0) : ℝ≥0∞) * t 3 with hB
  have hsum : pw ^ 2 + 2 * pw * (1 - pw) + (1 - pw) ^ 2 = 1 := by
    rw [← add_sq, add_tsub_cancel_of_le hpw, one_pow]
  have hB1 : B ≤ 1 := by
    refine (add_le_add (add_le_add (mul_le_of_le_one_right' (ht 1))
      (mul_le_of_le_one_right' (ht 2))) (mul_le_of_le_one_right' (ht 3))).trans_eq ?_
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, hsum, ENNReal.coe_one]
  have hG : ∀ (m : ℝ≥0) (hm : m ≤ 2),
      binaryWalk.generatingMap (familyLaw m pw hm hpw).rows s n =
        ((1 - m / 2 : ℝ≥0) : ℝ≥0∞) + ((m / 2 : ℝ≥0) : ℝ≥0∞) * B := fun m hm => by
    have h2 : m * pw * (1 - pw) = m / 2 * (2 * pw * (1 - pw)) := by
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ m two_ne_zero]
    rw [generatingMap_apply, tsum_fintype, Fin.sum_univ_four]
    change (familyRow m pw 0 : ℝ≥0∞) * t 0 + (familyRow m pw 1 : ℝ≥0∞) * t 1 +
      (familyRow m pw 2 : ℝ≥0∞) * t 2 + (familyRow m pw 3 : ℝ≥0∞) * t 3 = _
    simp only [familyRow, Matrix.cons_val, h2, ht0, mul_one, ENNReal.coe_mul, hB]
    ring
  rw [hG mw hmw, hG mw' (h.trans hmw)]
  have ha : mw / 2 ≤ 1 := by rw [div_le_one₀ two_pos]; exact hmw
  have hba : mw' / 2 ≤ mw / 2 := by gcongr
  obtain ⟨d, hd⟩ := exists_add_of_le hba
  have he : 1 - mw' / 2 = (1 - mw / 2) + d := by
    refine tsub_eq_of_eq_add ?_
    rw [add_assoc, add_comm d, ← hd, tsub_add_cancel_of_le ha]
  rw [he, hd, ENNReal.coe_add, ENNReal.coe_add, add_mul, add_assoc,
    add_comm (d : ℝ≥0∞) (_ * B)]
  gcongr
  exact mul_le_of_le_one_right' hB1

/-- **One local extinction probability at every rule**: `q(n, {0})` does not depend on `n` in the
walk family with `0 < mw` and `0 < pw < 1`. Here the walk family is `Q_{mw,pw}` on the binary walk,
with `mw ≤ 2`. -/
theorem localExtinctionProb_familyLaw_eq (hmw0 : 0 < mw) (hpw0 : 0 < pw) (hpw1 : pw < 1) (n : ℤ) :
    binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} n =
      binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} 0 := by
  have hirr := isIrreducible_meanMatrix_familyLaw hmw hpw hmw0 hpw0 hpw1
  have hstep : ∀ n : ℤ, binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} (n + 1) =
      binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} n := fun n => by
    have h := levelTranslation.localExtinctionProb_ruleEquiv
      (Q := (familyLaw mw pw hmw hpw).rows) (Q' := (familyLaw mw pw hmw hpw).rows)
      (fun _ _ => rfl) {0} n
    rw [Set.image_singleton] at h
    rw [← h]
    exact localExtinctionProb_singleton_eq_of_isIrreducible _ hirr _ _ _
  induction n using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [hstep, ih]
  | pred i ih => rw [← ih, ← hstep, sub_add_cancel]

/-- **Below a mean of two**, above local rate value one, the local extinction probability
`q(0, {0})` is less than one in the walk family. Here the walk family is `Q_{mw,pw}` on the binary
walk, with `mw < 2` and `pw ≤ 1`. -/
theorem localExtinctionProb_familyLaw_zero_lt_one_of_lt_two (hmw2 : mw < 2)
    (hloc : 1 < localRateValue mw pw) :
    binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} 0 < 1 := by
  obtain ⟨hmw0, hpw0, hpw1⟩ := pos_of_one_lt_localRateValue hloc
  have hqpos : ∀ R, 0 < binaryWalk.extinctionVector (familyLaw mw pw hmw hpw).rows R := fun R => by
    rw [extinctionVector_familyLaw hmw0 hmw hpw]
    exact ENNReal.coe_pos.2 (lt_min one_pos (div_pos (tsub_pos_of_lt hmw2) hmw0))
  refine lt_of_le_of_ne (localExtinctionProb_le_one _ _ _) fun h => ?_
  have h1 := (localExtinctionProb_singleton_self_eq_one_iff_of_forall_extinctionVector_pos
    hqpos 0).1 h
  rw [localRate_familyLaw hmw hpw hmw0 hpw0 hpw1] at h1
  exact absurd h1 (not_le.2 (ENNReal.one_lt_coe_iff.2 hloc))

/-- **Above local rate value one, the local extinction probability `q(0, {0})` is less than one**,
at every mean up to two, in the walk family. Here the walk family is `Q_{mw,pw}` on the binary walk,
with `mw ≤ 2` and `pw ≤ 1`. -/
theorem localExtinctionProb_familyLaw_zero_lt_one (hloc : 1 < localRateValue mw pw) :
    binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} 0 < 1 := by
  have hs : 0 < 2 * NNReal.sqrt (pw * (1 - pw)) := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [localRateValue, mul_right_comm, h, zero_mul] at hloc
    exact not_lt_zero hloc
  have hval : ∀ m, localRateValue m pw = m * (2 * NNReal.sqrt (pw * (1 - pw))) := fun m => by
    rw [localRateValue, mul_comm 2 m, mul_assoc]
  rw [hval, ← inv_lt_iff_one_lt_mul₀ hs] at hloc
  obtain ⟨mw', h1, h2⟩ := exists_between hloc
  have hmw' : mw' < 2 := h2.trans_le hmw
  refine (localExtinctionProb_le_of_forall_generatingMap_le
    (Q' := familyLaw mw' pw hmw'.le hpw) (generatingMap_familyLaw_le hmw hpw h2.le) {0}
      0).trans_lt (localExtinctionProb_familyLaw_zero_lt_one_of_lt_two hmw'.le hpw hmw' ?_)
  rwa [hval, ← inv_lt_iff_one_lt_mul₀ hs]

/-- **Above local rate value one, the local extinction probability `q(n, {0})` is the finishing
probability** `q(n)`, at every rule `n` in the walk family. Here the walk family is `Q_{mw,pw}` on
the binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem localExtinctionProb_familyLaw_zero_eq_extinctionVector (hloc : 1 < localRateValue mw pw)
    (n : ℤ) :
    binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} n =
      binaryWalk.extinctionVector (familyLaw mw pw hmw hpw).rows n := by
  obtain ⟨hmw0, hpw0, hpw1⟩ := pos_of_one_lt_localRateValue hloc
  have hq := extinctionVector_familyLaw hmw0 hmw hpw
  have hlt := localExtinctionProb_familyLaw_zero_lt_one hmw hpw hloc
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ≥0∞) =
      binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} 0 :=
    ⟨_, ENNReal.coe_toNNReal hlt.ne_top⟩
  have hconst : binaryWalk.localExtinctionProb (familyLaw mw pw hmw hpw).rows {0} =
      fun _ => (c : ℝ≥0∞) :=
    funext fun m => (localExtinctionProb_familyLaw_eq hmw hpw hmw0 hpw0 hpw1 m).trans hc.symm
  have hfix : (1 - mw / 2) + mw / 2 * c ^ 2 = c := by
    have h := congrFun (generatingMap_localExtinctionProb (familyLaw mw pw hmw hpw) {0}) 0
    rw [hconst, generatingMap_familyLaw_const] at h
    change ((1 - mw / 2 : ℝ≥0) : ℝ≥0∞) + ((mw / 2 : ℝ≥0) : ℝ≥0∞) * (c : ℝ≥0∞) ^ 2 = c at h
    exact_mod_cast h
  have hlt' : c < 1 := by rw [← hc] at hlt; exact_mod_cast hlt
  have hge : min 1 ((2 - mw) / mw) ≤ c := by
    have h : ((min 1 ((2 - mw) / mw) : ℝ≥0) : ℝ≥0∞) ≤ c :=
      ((congrFun hq 0).symm.trans_le
        (extinctionVector_le_localExtinctionProb _ {0} 0)).trans_eq hc.symm
    exact ENNReal.coe_le_coe.1 h
  have h1le : mw / 2 ≤ 1 := by rw [div_le_one₀ two_pos]; exact hmw
  have hr := congrArg NNReal.toReal hfix
  push_cast [NNReal.coe_sub h1le] at hr
  have hm0 : (0 : ℝ) < mw := by exact_mod_cast hmw0
  have hc1 : (c : ℝ) < 1 := by exact_mod_cast hlt'
  have hfac : ((c : ℝ) - 1) * (mw * c - (2 - mw)) = 0 := by linarith
  have h2 : (mw : ℝ) * c = 2 - mw := by
    rcases mul_eq_zero.1 hfac with h | h <;> linarith
  have h3 : c = (2 - mw) / mw := by
    apply NNReal.eq
    rw [NNReal.coe_div, NNReal.coe_sub hmw, eq_div_iff hm0.ne']
    push_cast
    linarith
  rw [hconst, hq, ← h3, min_eq_right hlt'.le]

/-- **Strong local survival of the walk family wherever the local rate value exceeds one.** Here the
walk family is `Q_{mw,pw}` on the binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem hasStrongLocalSurvival_familyLaw (hloc : 1 < localRateValue mw pw) :
    binaryWalk.HasStrongLocalSurvival (familyLaw mw pw hmw hpw).rows := by
  obtain ⟨hmw0, hpw0, hpw1⟩ := pos_of_one_lt_localRateValue hloc
  have hirr := isIrreducible_meanMatrix_familyLaw hmw hpw hmw0 hpw0 hpw1
  intro A _ hA R
  obtain ⟨S, hS⟩ := hA
  obtain ⟨k, hk⟩ := hirr.exists_pow_apply_ne_zero 0 S
  refine le_antisymm ?_ (extinctionVector_le_localExtinctionProb _ _ _)
  exact (localExtinctionProb_le_singleton_of_pow_ne_zero _ hS hk R).trans_eq
    (localExtinctionProb_familyLaw_zero_eq_extinctionVector hmw hpw hloc R)

/-- **Cell 7s for the walk family wherever the local rate value exceeds one.** Here the walk family
is `Q_{mw,pw}` on the binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem isCell7s_familyLaw (hloc : 1 < localRateValue mw pw) :
    binaryWalk.IsCell7s (familyLaw mw pw hmw hpw).rows := by
  obtain ⟨hmw0, hpw0, hpw1⟩ := pos_of_one_lt_localRateValue hloc
  refine ⟨fun R => ?_, hasStrongLocalSurvival_familyLaw hmw hpw hloc⟩
  rw [localRate_familyLaw hmw hpw hmw0 hpw0 hpw1]
  exact ENNReal.one_lt_coe_iff.2 hloc

/-- A local rate above one at a rule in the walk family puts `(mw, pw)` inside the open range,
`0 < mw` and `0 < pw < 1`: at `mw = 0`, `pw = 0` or `pw = 1` a geometric vector bounds it by one.
Here the walk family is `Q_{mw,pw}` on the binary walk, with `mw ≤ 2` and `pw ≤ 1`. -/
theorem pos_of_one_lt_localRate_familyLaw {R : ℤ}
    (h : 1 < binaryWalk.localRate (familyLaw mw pw hmw hpw).rows R) :
    0 < mw ∧ 0 < pw ∧ pw < 1 := by
  have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have key : ∀ t : ℝ≥0, t ≠ 0 → mw * pw * t + mw * (1 - pw) * t⁻¹ ≤ 1 → False := fun t ht hle => by
    refine absurd h (not_lt.2 ?_)
    rw [localRate_eq]
    refine convergenceNorm_le_of_smul_le (x := fun n => ((t ^ n : ℝ≥0) : ℝ≥0∞)) (fun n => ?_)
      (ENNReal.coe_ne_zero.2 (zpow_ne_zero _ ht)) ENNReal.coe_ne_top
    rw [meanMatrix_familyLaw_smul_apply]
    simp only [Pi.smul_apply, smul_eq_mul, one_mul]
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      zpow_add₀ ht, zpow_sub₀ ht, zpow_one, div_eq_mul_inv]
    calc _ = (mw * pw * t + mw * (1 - pw) * t⁻¹) * t ^ n := by ring
      _ ≤ 1 * t ^ n := by gcongr
      _ = t ^ n := one_mul _
  have hmw' : mw * 2⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one₀ two_pos]
    exact hmw
  refine ⟨pos_iff_ne_zero.2 fun h0 => key 1 one_ne_zero (by simp [h0]),
    pos_iff_ne_zero.2 fun h0 => key 2 h2 (by simpa [h0] using hmw'),
    lt_of_not_ge fun h1 => key 2⁻¹ (inv_ne_zero h2) ?_⟩
  rw [tsub_eq_zero_of_le h1, le_antisymm hpw h1]
  simpa using hmw'

/-- **Cell 7s for the walk family is local rate value above one**, at every `mw ≤ 2` and `pw ≤ 1`.
Here the walk family is `Q_{mw,pw}` on the binary walk.
-/
theorem isCell7s_familyLaw_iff :
    binaryWalk.IsCell7s (familyLaw mw pw hmw hpw).rows ↔ 1 < localRateValue mw pw := by
  refine ⟨fun h => ?_, isCell7s_familyLaw hmw hpw⟩
  have h0 := h.1 0
  obtain ⟨hmw0, hpw0, hpw1⟩ := pos_of_one_lt_localRate_familyLaw hmw hpw h0
  rwa [localRate_familyLaw hmw hpw hmw0 hpw0 hpw1, ENNReal.one_lt_coe_iff] at h0

/-- **At `(mw, pw) = (3/2, 1/2)` the walk family is in cell 7s.** Here the walk family is
`Q_{mw,pw}` on the binary walk. -/
theorem isCell7s_familyLaw_three_halves (hmw : (3 / 2 : ℝ≥0) ≤ 2) (hpw : (1 / 2 : ℝ≥0) ≤ 1) :
    binaryWalk.IsCell7s (familyLaw (3 / 2) (1 / 2) hmw hpw).rows := by
  refine isCell7s_familyLaw hmw hpw ?_
  have h1 : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [tsub_eq_iff_eq_add_of_le hpw]
    norm_num
  rw [localRateValue, h1, NNReal.sqrt_mul_self,
    show (2 : ℝ≥0) * (3 / 2) * (1 / 2) = 3 / 2 by norm_num, one_lt_div two_pos]
  norm_num

end WalkFamilyRatesWitness

end CountableSkeleton

end PricedGrammars

end

end
