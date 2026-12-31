/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PassStopChainUniqueness
public import PricedGrammars.Witness.CountableHiddenChargeWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.PassStopChainTwoSolvedCharges

/-!
# Chains whose charges hide a search: when the solved charge is unique

On one chain a solved charge can exceed the least one only if the extra value survives the passes.
Every dear pass eats a fixed part of it, and the cheap passes together eat only a bounded part. So
the solved charge of a chain is unique exactly when infinitely many of its passes are dear, that is,
when infinitely many of its searches never succeed.

## Main results

* `HiddenChargeWitness.existsUnique_isSolvedCharge_iff` — there is exactly one solved charge on the
  gated chains exactly when on every chain infinitely many searches never succeed, where the weights
  of the terminal productions are positive and sum to one and each search succeeds at most once.
* `HiddenChargeWitness.hasPositiveRuleFloor_gatedCharge` — the solved charge has a floor at each
  rule, at such weights and searches.

## Modeling decisions

* One chain is read as the pass-stop chain with the pass costs `HiddenChargeWitness.passCost`, for
  which the library decides uniqueness; `HiddenChargeWitness.chargedPhi_chain_eq_ps` is the bridge.
* `HiddenChargeWitness.silent` is the set of depths at which the search of a chain never succeeds.

## Scope

* The grammar is defined in `PricedGrammars.Witness.CountableHiddenChargeWitness`.

## Tags

witness, countable skeleton, solved charge, uniqueness
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HiddenChargeWitness

variable {ι : Type} [Countable ι] {w : ι → ℝ≥0} {ev : ℕ × ℕ → ι → Bool}

/-! ### The pass/stop chain behind a chain of gates -/

/-- The charges of a pass/stop chain with pass charges `p` and stop charge one. -/
def psCharge (p : ℕ → ℝ≥0) : ℕ → Bool → ℝ≥0 := fun n b ↦ bif b then p n else 1

/-- The shares of a pass/stop chain with stop shares `s` and pass shares `1 − s`, zero where `s`
exceeds one. -/
def psShares (s : ℕ → ℝ≥0) : ℕ → Bool → ℝ≥0∞ := fun n b ↦
  bif b then ((1 - s n : ℝ≥0) : ℝ≥0∞) else s n

theorem psStep (p s : ℕ → ℝ≥0) (n : ℕ) (u : ℝ≥0∞) :
    chainPricingStep (fun _ b ↦ b.toNat) (psCharge p) (psShares s) n u =
      (((1 - s n : ℝ≥0) : ℝ≥0∞) / (p n + u) + s n)⁻¹ := by
  rw [chainPricingStep, tsum_bool, add_comm]
  simp [psCharge, psShares]

theorem psCharge_pos {p : ℕ → ℝ≥0} (hp : ∀ n, 0 < p n) (n : ℕ) (b : Bool) : 0 < psCharge p n b := by
  cases b
  · exact one_pos
  · exact hp n

theorem psShares_pos {s : ℕ → ℝ≥0} (h0 : ∀ n, 0 < s n) (h1 : ∀ n, s n ≤ 2⁻¹) (n : ℕ) (b : Bool) :
    0 < psShares s n b ∧ psShares s n b ≠ ⊤ := by
  cases b
  · exact ⟨ENNReal.coe_pos.2 (h0 n), ENNReal.coe_ne_top⟩
  · exact ⟨ENNReal.coe_pos.2 (tsub_pos_of_lt ((h1 n).trans_lt (by
      rw [← NNReal.coe_lt_coe]; norm_num))), ENNReal.coe_ne_top⟩

theorem psShareProduct_le_one {s : ℕ → ℝ≥0} (n : ℕ) :
    passStopShareProduct (fun _ b ↦ b.toNat) (psShares s) n ≤ 1 := by
  refine Finset.prod_le_one (fun i _ ↦ by positivity) fun i _ ↦ ?_
  simp only [psShares, cond_true, ENNReal.coe_toReal, Bool.toNat_true, Nat.cast_one, div_one]
  exact NNReal.coe_le_one.2 tsub_le_self

/-- The pass resistance is at least the pass charge. Here the stop shares are positive and at most
`1/2`. -/
theorem le_psResistance {p s : ℕ → ℝ≥0} (h0 : ∀ n, 0 < s n) (h1 : ∀ n, s n ≤ 2⁻¹) (n : ℕ) :
    (p n : ℝ) ≤ passStopPassResistance (fun _ b ↦ b.toNat) (psCharge p) (psShares s) n := by
  have hβ := passStopShareProduct_pos (k := fun _ b ↦ b.toNat) (fun _ ↦ one_ne_zero)
    (psShares_pos h0 h1) n
  have h2 : (0 : ℝ) < (psShares s n true).toReal :=
    ENNReal.toReal_pos (psShares_pos h0 h1 n true).1.ne' (psShares_pos h0 h1 n true).2
  have h3 : (psShares s n true).toReal ≤ 1 := by
    simp only [psShares, cond_true, ENNReal.coe_toReal]
    exact NNReal.coe_le_one.2 tsub_le_self
  rw [passStopPassResistance, le_div_iff₀ (mul_pos h2 hβ)]
  exact mul_le_of_le_one_right (p n).2 (mul_le_one₀ h3 hβ.le (psShareProduct_le_one n))

/-- **Pass charges at least one infinitely often leave at most one solved charge.** Here every pass
charge is positive and every stop share is positive and at most `1/2`. -/
theorem eq_of_isSolvedCharge_ps {p s : ℕ → ℝ≥0} (hp : ∀ n, 0 < p n) (h0 : ∀ n, 0 < s n)
    (h1 : ∀ n, s n ≤ 2⁻¹) (hinf : {n | 1 ≤ p n}.Infinite) {x y : ℕ → ℝ≥0∞}
    (hx : passStop.IsSolvedCharge (psCharge p) (psShares s) x)
    (hy : passStop.IsSolvedCharge (psCharge p) (psShares s) y) : x = y := by
  refine hx.eq_of_not_summable_passStopPassResistance (fun _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (psCharge_pos hp) (psShares_pos h0 h1) (fun hs ↦ ?_) hy
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨n, hn, hKn⟩ := hinf.exists_gt K
  exact absurd ((NNReal.one_le_coe.2 hn).trans (le_psResistance h0 h1 n)) (not_le.2 (hK n hKn.le))

/-! ### The chains of the skeleton -/

/-- The pass charge of `R_{m,n}` in all: its own and the value of its gate. -/
def passCost (w : ι → ℝ≥0) (ev : ℕ × ℕ → ι → Bool) (m n : ℕ) : ℝ≥0 :=
  2⁻¹ ^ n + (gateValue w ev (m, n)).toNNReal

omit [Countable ι] in
theorem passCost_pos (m n : ℕ) : 0 < passCost w ev m n := by
  unfold passCost; positivity

omit [Countable ι] in
theorem coe_passCost (hw : ∑' i, (w i : ℝ≥0∞) = 1) (m n : ℕ) :
    (passCost w ev m n : ℝ≥0∞) = 2⁻¹ ^ n + gateValue w ev (m, n) := by
  rw [passCost, ENNReal.coe_add, ENNReal.coe_toNNReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (gateValue_le_one hw _))]
  simp [ENNReal.inv_pow]

theorem stopShare_le_half (n : ℕ) : stopShare n ≤ 2⁻¹ :=
  (stopShare_le n).trans (by rw [← NNReal.coe_le_coe]; norm_num)

variable (w ev) in
/-- The levels of the `m`-th chain at which the gate's search never succeeds. -/
def silent (m : ℕ) : Set ℕ := {n | ∀ i, ev (m, n) i = false}

omit [Countable ι] in
theorem one_le_passCost (hw : ∑' i, (w i : ℝ≥0∞) = 1) {m n : ℕ} (h : n ∈ silent ev m) :
    1 ≤ passCost w ev m n := by
  rw [← ENNReal.coe_le_coe, coe_passCost hw, gateValue_eq_one hw h, ENNReal.coe_one]
  exact le_add_self

omit [Countable ι] in
theorem gateValue_le_of_notMem (hw0 : ∀ i, 0 < w i) {m n : ℕ} (h : n ∉ silent ev m) :
    gateValue w ev (m, n) ≤ 2⁻¹ ^ n := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact gateValue_le hw0 (by simpa using hi)

/-- Where a vector `x` has the value of the gate at `D_{m,n}`, the charged operator of the gated
chains at `R_{m,n}`, at the charges `gatedCharge w ev` and the shares `gatedShares w`, is that of
the pass/stop chain at `R_n`, with the pass charges `passCost w ev m`, the stop shares `stopShare`
and the values of `x` along the chain. Here the weights `w` sum to one. -/
theorem chargedPhi_chain_eq_ps (hw : ∑' i, (w i : ℝ≥0∞) = 1) {x : GatedRule → ℝ≥0∞} {m n : ℕ}
    (hx : x (Sum.inr (Sum.inr (m, n))) = gateValue w ev (m, n)) :
    (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) x
        (Sum.inr (Sum.inl (m, n))) =
      passStop.chargedPhiAtShares (psCharge (passCost w ev m)) (psShares stopShare)
        (fun n ↦ x (Sum.inr (Sum.inl (m, n)))) n := by
  rw [chargedPhi_chain hw, chain_chargedPhiAtShares_apply, psStep, hx, coe_passCost hw, chainValue]

section Solved

variable {x : GatedRule → ℝ≥0∞}
  (hx : (gatedChains ι).IsSolvedCharge (gatedCharge w ev) (gatedShares w) x)

include hx

theorem solved_gate (q : ℕ × ℕ) : x (Sum.inr (Sum.inr q)) = gateValue w ev q := by
  rw [← congrFun hx.fixed, chargedPhi_gate]

theorem solved_chain (hw : ∑' i, (w i : ℝ≥0∞) = 1) (m : ℕ) :
    passStop.IsSolvedCharge (psCharge (passCost w ev m)) (psShares stopShare)
      fun n ↦ x (Sum.inr (Sum.inl (m, n))) :=
  ⟨fun _ ↦ hx.pos _, fun _ ↦ hx.ne_top _, funext fun n ↦ by
    rw [← chargedPhi_chain_eq_ps hw (solved_gate hx _), hx.fixed]⟩

theorem solved_spine (hw : ∑' i, (w i : ℝ≥0∞) = 1) :
    passStop.IsSolvedCharge (psCharge fun m ↦ 1 + (x (Sum.inr (Sum.inl (m, 0)))).toNNReal)
      (psShares fun _ ↦ 2⁻¹) fun m ↦ x (Sum.inl m) :=
  ⟨fun _ ↦ hx.pos _, fun _ ↦ hx.ne_top _, funext fun m ↦ by
    rw [chain_chargedPhiAtShares_apply, psStep]
    conv_rhs => rw [← hx.fixed, chargedPhi_spine hw]
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hx.ne_top _), coe_one_sub_half,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.coe_one, add_assoc,
      add_comm (x (Sum.inl (m + 1)))]⟩

end Solved

/-- The floor of the solved charge at each rule. Here, on the gated chains at the charges
`gatedCharge w ev` and the shares `gatedShares w`, the weights `w` are positive and sum to one, and
the search `ev q` at each gate `D_q` succeeds at most once. -/
theorem hasPositiveRuleFloor_gatedCharge (hw0 : ∀ i, 0 < w i) (hw : ∑' i, (w i : ℝ≥0∞) = 1)
    (h1 : ∀ q i j, ev q i = true → ev q j = true → i = j) :
    (gatedChains ι).HasPositiveRuleFloor (gatedCharge w ev) (gatedShares w) := by
  intro R
  have h := chargedPhiAtShares_apply (G := gatedChains ι) (gatedCharge w ev) (gatedShares w) 0 R
  simp only [prodCharge_zero] at h
  rw [← ENNReal.inv_ne_zero, ← h]
  rcases R with m | ⟨m, n⟩ | q
  · rw [chargedPhi_spine hw]
    simp
  · rw [chargedPhi_chain hw, chainValue]
    refine ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top ENNReal.coe_ne_top ?_,
      ENNReal.coe_ne_top⟩)
    simp
  · rw [chargedPhi_gate]
    exact gateValue_ne_zero hw0 hw h1 q

/-- The share product of the chains is at least one half. Here the stop shares are `stopShare`. -/
theorem half_le_psShareProduct (n : ℕ) :
    (1 : ℝ) / 2 ≤ passStopShareProduct (fun _ b ↦ b.toNat) (psShares stopShare) n := by
  have hs : ∀ n, (stopShare n : ℝ) = 1 / 4 * (1 / 2) ^ n := fun n ↦ by
    simp [stopShare]
  have key : (1 : ℝ) / 2 + 1 / 2 * (1 / 2) ^ n ≤
      passStopShareProduct (fun _ b ↦ b.toNat) (psShares stopShare) n := by
    induction n with
    | zero => simp [passStopShareProduct]; norm_num
    | succ n ih =>
      rw [passStopShareProduct, Finset.prod_range_succ, ← passStopShareProduct]
      have h1 : (psShares stopShare n true).toReal / ((true.toNat : ℕ) : ℝ) =
          1 - 1 / 4 * (1 / 2) ^ n := by
        simp only [psShares, cond_true, ENNReal.coe_toReal, Bool.toNat_true, Nat.cast_one, div_one]
        rw [NNReal.coe_sub ((stopShare_le_half n).trans (by rw [← NNReal.coe_le_coe]; norm_num)),
          hs, NNReal.coe_one]
      rw [h1]
      have ht0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have ht1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by nlinarith))
      rw [pow_succ]
      nlinarith
  exact le_trans (by have : (0 : ℝ) < (1 / 2) ^ n := by positivity
                     linarith) key

omit [Countable ι] in
/-- **A chain with finitely many silent levels has its least fixed point strictly below its greatest
at its first rule.** Here the weights `w` are positive and sum to one. -/
theorem ps_lfp_lt_gfp (hw0 : ∀ i, 0 < w i) (hw : ∑' i, (w i : ℝ≥0∞) = 1) {m : ℕ}
    (hfin : (silent ev m).Finite) :
    passStop.chargedLfp (psCharge (passCost w ev m)) (psShares stopShare) 0 <
      (passStop.chargedPhiAtShares (psCharge (passCost w ev m))
        (psShares stopShare)).gfp 0 := by
  have hpow : Summable fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hm := psShares_pos stopShare_pos stopShare_le_half
  refine passStop_chargedLfp_lt_gfp (fun _ ↦ rfl) (fun _ ↦ one_ne_zero)
    (psCharge_pos (passCost_pos m)) hm ?_ ?_
  · obtain ⟨N, hN⟩ := hfin.bddAbove
    refine Summable.of_norm_bounded_eventually_nat (hpow.mul_left 8) ?_
    filter_upwards [Filter.eventually_gt_atTop N] with n hn
    have hns : n ∉ silent ev m := fun h ↦ absurd (hN h) (not_le.2 hn)
    have hp : (passCost w ev m n : ℝ) ≤ 2 * (1 / 2) ^ n := by
      have h : (passCost w ev m n : ℝ≥0∞) ≤ ((2 * 2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) := by
        rw [coe_passCost hw]
        refine (add_le_add_right (gateValue_le_of_notMem hw0 hns) _).trans_eq ?_
        simp [ENNReal.inv_pow, two_mul]
      have := NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h)
      simpa using this
    have h34 : (1 : ℝ) / 2 ≤ (psShares stopShare n true).toReal := by
      simp only [psShares, cond_true, ENNReal.coe_toReal]
      rw [NNReal.coe_sub ((stopShare_le_half n).trans (by rw [← NNReal.coe_le_coe]; norm_num))]
      have : (stopShare n : ℝ) ≤ ((2⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 (stopShare_le_half n)
      norm_num at this ⊢
      linarith
    have hq : (1 : ℝ) / 4 ≤ (psShares stopShare n true).toReal *
        passStopShareProduct (fun _ b ↦ b.toNat) (psShares stopShare) n := by
      have := half_le_psShareProduct n
      nlinarith
    rw [Real.norm_of_nonneg (passStopPassResistance_nonneg n), passStopPassResistance,
      div_le_iff₀ (by linarith)]
    have ht0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    change (passCost w ev m n : ℝ) ≤ _
    nlinarith
  · refine Summable.of_nonneg_of_le (fun n ↦ passStopStopConductance_nonneg n) (fun n ↦ ?_)
      (hpow.mul_left (1 / 4))
    have h : passStopStopConductance (fun _ b ↦ b.toNat) (psCharge (passCost w ev m))
        (psShares stopShare) n =
          passStopShareProduct (fun _ b ↦ b.toNat) (psShares stopShare) n * stopShare n := by
      simp [passStopStopConductance, psCharge, psShares]
    rw [h]
    refine (mul_le_of_le_one_left (stopShare n).2 (psShareProduct_le_one n)).trans_eq ?_
    simp [stopShare]

/-- **The solved charge is unique exactly when every chain has infinitely many silent levels.**
Here, on the gated chains at the charges `gatedCharge w ev` and the shares `gatedShares w`, the
weights `w` are positive and sum to one, and the search `ev q` at each gate `D_q` succeeds at most
once. -/
theorem existsUnique_isSolvedCharge_iff [Nonempty ι] (hw0 : ∀ i, 0 < w i)
    (hw : ∑' i, (w i : ℝ≥0∞) = 1) (h1 : ∀ q i j, ev q i = true → ev q j = true → i = j) :
    (∃! x, (gatedChains ι).IsSolvedCharge (gatedCharge w ev) (gatedShares w) x) ↔
      ∀ m, (silent ev m).Infinite := by
  have hs := (isShareProfile_gatedShares hw0 hw).isUnnormalizedShares
  have hf := hasPositiveRuleFloor_gatedCharge hw0 hw h1
  constructor
  · intro h m hfin
    have hlt := ps_lfp_lt_gfp hw0 hw hfin
    have heq := (existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp productive_gatedChains hs hf).1 h
    let z : GatedRule → ℝ≥0∞ := Sum.elim (fun _ ↦ 0) (Sum.elim
      (fun q ↦ (passStop.chargedPhiAtShares (psCharge (passCost w ev q.1))
        (psShares stopShare)).gfp q.2) (gateValue w ev))
    let y : GatedRule → ℝ≥0∞ := Sum.elim (fun _ ↦ ⊤) (Sum.elim (fun q ↦ passStop.chargedLfp
      (psCharge (passCost w ev q.1)) (psShares stopShare) q.2) (gateValue w ev))
    have hz : z ≤ (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) z := by
      rintro (m | ⟨m, n⟩ | q)
      · exact bot_le
      · rw [chargedPhi_chain_eq_ps hw rfl]
        exact (congrFun (OrderHom.map_gfp (passStop.chargedPhiAtShares
          (psCharge (passCost w ev m)) (psShares stopShare))) n).ge
      · rw [chargedPhi_gate]; exact le_rfl
    have hy : (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) y ≤ y := by
      rintro (m | ⟨m, n⟩ | q)
      · exact le_top
      · rw [chargedPhi_chain_eq_ps hw rfl]
        exact (congrFun (chargedPhiAtShares_chargedLfp (G := passStop)
          (psCharge (passCost w ev m)) (psShares stopShare)) n).le
      · rw [chargedPhi_gate]; exact le_rfl
    exact absurd ((OrderHom.le_gfp _ hz).trans (heq.le.trans (OrderHom.lfp_le _ hy))
      (Sum.inr (Sum.inl (m, 0)))) (not_le.2 hlt)
  · intro h
    refine ⟨_, isSolvedCharge_chargedLfp productive_gatedChains hs hf, fun y hy ↦ ?_⟩
    have hx := isSolvedCharge_chargedLfp productive_gatedChains hs hf
    set x := (gatedChains ι).chargedLfp (gatedCharge w ev) (gatedShares w)
    have hch : ∀ m, (fun n ↦ y (Sum.inr (Sum.inl (m, n)))) = fun n ↦ x (Sum.inr (Sum.inl (m, n))) :=
      fun m ↦ eq_of_isSolvedCharge_ps (passCost_pos m) stopShare_pos stopShare_le_half
        ((h m).mono fun n hn ↦ one_le_passCost hw hn) (solved_chain hy hw m) (solved_chain hx hw m)
    have hsp := solved_spine hy hw
    simp only [fun m ↦ congrFun (hch m) 0] at hsp
    have hsp' := eq_of_isSolvedCharge_ps (fun _ ↦ by positivity) (fun _ ↦ by positivity)
      (fun _ ↦ le_rfl) (Set.infinite_univ.mono fun n _ ↦ (le_self_add : (1 : ℝ≥0) ≤ 1 + _)) hsp
        (solved_spine hx hw)
    funext R
    rcases R with m | ⟨m, n⟩ | q
    · exact congrFun hsp' m
    · exact congrFun (hch m) n
    · rw [solved_gate hy, solved_gate hx]

end HiddenChargeWitness

end CountableSkeleton

end PricedGrammars
