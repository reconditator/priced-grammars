/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.PricingSystem
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Chains whose charges hide a search

A grammar for the levels of exactness and uniqueness without a charge floor. Below every rule `S_m`
of a spine hangs a chain `R_{m,0}, R_{m,1}, …`, and each pass of a chain also goes through a gate
`D_{m,n}`. The gate has a cheap production at the index where a search succeeds, if it does. So the
value of the gate is one where the search never succeeds, and at most `2⁻ⁿ` where it does: a pass is
dear exactly where a search is silent. This module defines the grammar, its shares and charges, and
computes the value of a gate and the pricing equation at each of the three kinds of rules.

## Main results

* `HiddenChargeWitness.gatedChains`, `HiddenChargeWitness.gatedShares`,
  `HiddenChargeWitness.gatedCharge` — the skeleton, the share profile and the charges.
* `HiddenChargeWitness.isShareProfile_gatedShares`,
  `HiddenChargeWitness.isPositiveCharge_gatedCharge`, `HiddenChargeWitness.productive_gatedChains`,
  `HiddenChargeWitness.reach_gatedChains` — a share profile where the weights are positive and sum
  to one, a positive charge where they are positive, every rule is productive, and the start reaches
  every rule.
* `HiddenChargeWitness.gateValue_eq_one`, `HiddenChargeWitness.gateValue_le` — the value of a gate
  is one where its search never succeeds, and at most `2⁻ⁿ` where it does; the first where the
  weights sum to one, the second where they are positive.
* `HiddenChargeWitness.chargedPhi_gate`, `HiddenChargeWitness.chargedPhi_chain`,
  `HiddenChargeWitness.chargedPhi_spine` — the pricing equation, at the chain and spine rules where
  the weights sum to one.

## Modeling decisions

* **The index type `ι` of the terminal productions is a parameter.** With one index every rule has
  two productions and a success is decided; with the natural numbers a success is a search.
* A rule is a sum: `Sum.inl m` for `S_m`, `Sum.inr (Sum.inl (m, n))` for `R_{m,n}`,
  `Sum.inr (Sum.inr (m, n))` for `D_{m,n}`.

## Scope

* The readings: uniqueness in `PricedGrammars.Witness.CountableHiddenChargeUniquenessWitness`,
  exactness in `PricedGrammars.Witness.CountableHiddenChargeExactnessWitness`, and the levels in
  `PricedGrammars.Witness.CountableHiddenChargeLevelWitness`.

## Tags

witness, countable skeleton, solved charge, charge floor
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace HiddenChargeWitness

/-- The rules: the spine `S_m`, the chain rules `R_{m,n}` and the gates `D_{m,n}`. -/
abbrev GatedRule : Type := ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))

/-- The references of the first production of a rule. -/
def gatedMult : GatedRule → (GatedRule →₀ ℕ)
  | Sum.inl m => Finsupp.single (Sum.inl (m + 1)) 1 + Finsupp.single (Sum.inr (Sum.inl (m, 0))) 1
  | Sum.inr (Sum.inl q) => Finsupp.single (Sum.inr (Sum.inr q)) 1 +
      Finsupp.single (Sum.inr (Sum.inl (q.1, q.2 + 1))) 1
  | Sum.inr (Sum.inr _) => 0

variable (ι : Type) [Countable ι]

/-- **The gated chains**: `S_m → a_i | ⟨S_{m+1}⟩⟨R_{m,0}⟩`, `R_{m,n} → a_i | ⟨D_{m,n}⟩⟨R_{m,n+1}⟩`
and `D_{m,n} → b | a_i`, with one terminal production `a_i` for every index `i`. -/
def gatedChains : CountableSkeleton GatedRule where
  Production _ := Option ι
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := p.elim (gatedMult R) fun _ ↦ 0

variable {ι}

/-- The stop share `2^{-(n+2)}` of a chain rule at depth `n`. -/
def stopShare (n : ℕ) : ℝ≥0 := 4⁻¹ * 2⁻¹ ^ n

/-- The part of the share that goes to the terminal productions `a_i` of a rule. -/
def tailShare : GatedRule → ℝ≥0
  | Sum.inr (Sum.inl q) => stopShare q.2
  | _ => 2⁻¹

/-- The shares: `1 - t` on the first production, `t·w_i` on `a_i`, where `t = tailShare R`. -/
def gatedShares (w : ι → ℝ≥0) : ∀ R, (gatedChains ι).Production R → ℝ≥0∞ := fun R p ↦
  p.elim ((1 - tailShare R : ℝ≥0) : ℝ≥0∞) fun i ↦ ((tailShare R * w i : ℝ≥0) : ℝ≥0∞)

/-- The charges: `2^{-n}` on the pass of `R_{m,n}`, `w_i·2^{-(n+1)}` on the production `a_i` of the
gate `D_{m,n}` where the search succeeds at `i`, and `1` elsewhere. -/
def gatedCharge (w : ι → ℝ≥0) (ev : ℕ × ℕ → ι → Bool) :
    ∀ R, (gatedChains ι).Production R → ℝ≥0
  | Sum.inl _, _ => 1
  | Sum.inr (Sum.inl q), p => p.elim (2⁻¹ ^ q.2) fun _ ↦ 1
  | Sum.inr (Sum.inr q), p => p.elim 1 fun i ↦ bif ev q i then w i * 2⁻¹ ^ (q.2 + 1) else 1

theorem stopShare_pos (n : ℕ) : 0 < stopShare n := by unfold stopShare; positivity

theorem stopShare_le (n : ℕ) : stopShare n ≤ 4⁻¹ :=
  mul_le_of_le_one_right' (pow_le_one' (by rw [← NNReal.coe_le_coe]; norm_num) n)

theorem tailShare_pos (R : GatedRule) : 0 < tailShare R := by
  rcases R with m | q | q
  · simp [tailShare]
  · exact stopShare_pos _
  · simp [tailShare]

theorem tailShare_le (R : GatedRule) : tailShare R ≤ 2⁻¹ := by
  rcases R with m | q | q
  · exact le_rfl
  · exact (stopShare_le _).trans (by rw [← NNReal.coe_le_coe]; norm_num)
  · exact le_rfl

theorem tailShare_lt_one (R : GatedRule) : tailShare R < 1 :=
  (tailShare_le R).trans_lt (by rw [← NNReal.coe_lt_coe]; norm_num)

variable {w : ι → ℝ≥0} {ev : ℕ × ℕ → ι → Bool}

/-- The sum over the productions of a rule of the gated chains, split off the first. -/
theorem tsum_production {R : GatedRule} (f : (gatedChains ι).Production R → ℝ≥0∞) :
    ∑' p, f p = f none + ∑' i, f (some i) :=
  ENNReal.tsum_option (α := ι) f

/-- The shares `gatedShares w` are a share profile of the gated chains. Here the weights `w` are
positive and sum to one. -/
theorem isShareProfile_gatedShares (hw0 : ∀ i, 0 < w i) (hw : ∑' i, (w i : ℝ≥0∞) = 1) :
    (gatedChains ι).IsShareProfile (gatedShares w) := by
  refine ⟨fun R p ↦ ?_, fun R ↦ ?_⟩
  · rcases p with _ | i
    · exact ⟨ENNReal.coe_pos.2 (tsub_pos_of_lt (tailShare_lt_one R)), ENNReal.coe_ne_top⟩
    · exact ⟨ENNReal.coe_pos.2 (mul_pos (tailShare_pos R) (hw0 i)), ENNReal.coe_ne_top⟩
  · rw [shareScale, tsum_production]
    simp only [gatedShares, Option.elim_none, Option.elim_some, ENNReal.coe_mul]
    rw [ENNReal.tsum_mul_left, hw, mul_one, ← ENNReal.coe_add, tsub_add_cancel_of_le
      (tailShare_lt_one R).le, ENNReal.coe_one]

/-- The charge `gatedCharge w ev` of the gated chains is positive, whatever the searches `ev`. Here
the weights `w` are positive. -/
theorem isPositiveCharge_gatedCharge (hw0 : ∀ i, 0 < w i) :
    (gatedChains ι).IsPositiveCharge (gatedCharge w ev) := by
  rintro (m | q | q) (_ | i)
  · exact one_pos
  · exact one_pos
  · exact pow_pos (by norm_num) _
  · exact one_pos
  · exact one_pos
  · change 0 < bif ev q i then w i * 2⁻¹ ^ (q.2 + 1) else 1
    cases ev q i
    · exact one_pos
    · exact mul_pos (hw0 i) (pow_pos (by norm_num) _)

/-- Every rule of the gated chains is productive. -/
theorem productive_gatedChains [Nonempty ι] : (gatedChains ι).Productive := fun _ ↦
  .step (some (Classical.arbitrary ι)) fun _ h ↦ absurd rfl h

/-- The first spine rule reaches every rule of the gated chains. -/
theorem reach_gatedChains : ∀ R, (gatedChains ι).Reach (Sum.inl 0) R := by
  have h1 : ∀ m, (gatedChains ι).Reach (Sum.inl 0) (Sum.inl m) := fun m ↦ by
    induction m with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih => exact ih.tail ⟨none, by simp [gatedChains, gatedMult]⟩
  have h2 : ∀ m n, (gatedChains ι).Reach (Sum.inl 0) (Sum.inr (Sum.inl (m, n))) := fun m n ↦ by
    induction n with
    | zero => exact (h1 m).tail ⟨none, by simp [gatedChains, gatedMult]⟩
    | succ n ih => exact ih.tail ⟨none, by simp [gatedChains, gatedMult]⟩
  rintro (m | ⟨m, n⟩ | ⟨m, n⟩)
  · exact h1 m
  · exact h2 m n
  · exact (h2 m n).tail ⟨none, by simp [gatedChains, gatedMult]⟩

/-! ### The value of a gate -/

/-- The value of the gate `D_{m,n}`: the harmonic mean of its charges. -/
def gateValue (w : ι → ℝ≥0) (ev : ℕ × ℕ → ι → Bool) (q : ℕ × ℕ) : ℝ≥0∞ :=
  (2⁻¹ + ∑' i, ((2⁻¹ * w i : ℝ≥0) : ℝ≥0∞) /
    ((bif ev q i then w i * 2⁻¹ ^ (q.2 + 1) else 1 : ℝ≥0) : ℝ≥0∞))⁻¹

omit [Countable ι] in
/-- **A gate whose search never succeeds has value one**: where the weights `w` sum to one and
`ev q i` is false at every index `i`, `gateValue w ev q = 1`. -/
theorem gateValue_eq_one (hw : ∑' i, (w i : ℝ≥0∞) = 1) {q : ℕ × ℕ} (h : ∀ i, ev q i = false) :
    gateValue w ev q = 1 := by
  simp only [gateValue, h, cond_false, ENNReal.coe_one, div_one, ENNReal.coe_mul]
  rw [ENNReal.tsum_mul_left, hw, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    ENNReal.inv_two_add_inv_two, inv_one]

omit [Countable ι] in
theorem gateValue_le_one (hw : ∑' i, (w i : ℝ≥0∞) = 1) (q : ℕ × ℕ) : gateValue w ev q ≤ 1 := by
  rw [← gateValue_eq_one (w := w) (ev := fun _ _ ↦ false) (q := q) hw fun _ ↦ rfl]
  refine ENNReal.inv_le_inv.2 (add_le_add_right (ENNReal.tsum_le_tsum fun i ↦
    ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 ?_) _) _)
  cases ev q i
  · exact le_rfl
  · have : w i ≤ 1 := ENNReal.coe_le_coe.1 ((ENNReal.le_tsum i).trans_eq hw)
    exact mul_le_one' this (pow_le_one' (by rw [← NNReal.coe_le_coe]; norm_num) _)

omit [Countable ι] in
/-- One term of the gate's sum at a success of the search is `2^n`, `n = q.2` the depth of the gate.
Here the weights `w` are positive. -/
theorem gate_term {q : ℕ × ℕ} (hw0 : ∀ i, 0 < w i) (i : ι) :
    ((2⁻¹ * w i : ℝ≥0) : ℝ≥0∞) / ((w i * 2⁻¹ ^ (q.2 + 1) : ℝ≥0) : ℝ≥0∞) = 2 ^ q.2 := by
  have h : (w i * 2⁻¹ ^ (q.2 + 1) : ℝ≥0) ≠ 0 := (mul_pos (hw0 i) (by positivity)).ne'
  rw [← ENNReal.coe_div h, ← ENNReal.coe_ofNat, ← ENNReal.coe_pow, ENNReal.coe_inj]
  rw [div_eq_iff h, pow_succ, show (2 : ℝ≥0) ^ q.2 * (w i * (2⁻¹ ^ q.2 * 2⁻¹)) =
    (2 * 2⁻¹) ^ q.2 * (2⁻¹ * w i) by rw [mul_pow]; ring, mul_inv_cancel₀ two_ne_zero, one_pow,
    one_mul]

omit [Countable ι] in
/-- **A gate whose search succeeds has value at most `2⁻ⁿ`**: where the weights `w` are positive and
`ev q i` is true at some index `i`, `gateValue w ev q` is at most `2⁻ⁿ`, `n = q.2` the depth of the
gate. -/
theorem gateValue_le (hw0 : ∀ i, 0 < w i) {q : ℕ × ℕ} {i : ι} (h : ev q i = true) :
    gateValue w ev q ≤ 2⁻¹ ^ q.2 := by
  rw [gateValue, ENNReal.inv_le_iff_inv_le, ← ENNReal.inv_pow, inv_inv]
  refine le_trans ?_ le_add_self
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
  rw [h, cond_true, gate_term hw0]

omit [Countable ι] in
theorem gateValue_ne_zero (hw0 : ∀ i, 0 < w i) (hw : ∑' i, (w i : ℝ≥0∞) = 1)
    (h1 : ∀ q i j, ev q i = true → ev q j = true → i = j) (q : ℕ × ℕ) :
    gateValue w ev q ≠ 0 := by
  classical
  rw [gateValue, ENNReal.inv_ne_zero]
  refine ENNReal.add_ne_top.2 ⟨by simp, ?_⟩
  have hle : ∀ i, ((2⁻¹ * w i : ℝ≥0) : ℝ≥0∞) /
      ((bif ev q i then w i * 2⁻¹ ^ (q.2 + 1) else 1 : ℝ≥0) : ℝ≥0∞) ≤
        w i + if ev q i = true then 2 ^ q.2 else 0 := fun i ↦ by
    cases h : ev q i
    · simp only [cond_false, ENNReal.coe_one, div_one]
      refine le_add_right (ENNReal.coe_le_coe.2 (mul_le_of_le_one_left' ?_))
      rw [← NNReal.coe_le_coe]; norm_num
    · rw [cond_true, gate_term hw0, if_pos rfl]
      exact le_add_self
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_add, hw]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
  by_cases h : ∃ i, ev q i = true
  · obtain ⟨i, hi⟩ := h
    rw [tsum_eq_single i fun j hj ↦ if_neg fun h ↦ hj (h1 q j i h hi), if_pos hi]
    exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  · push Not at h
    simp [h]

theorem coe_one_sub_half : ((1 - 2⁻¹ : ℝ≥0) : ℝ≥0∞) = 2⁻¹ := by
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat,
    ENNReal.one_sub_inv_two]

/-! ### The pricing equations -/

/-- **The pricing equation at a gate**: the charged operator of the gated chains at `D_q`, at the
charges `gatedCharge w ev`, the shares `gatedShares w` and any vector, is the value
`gateValue w ev q`. -/
theorem chargedPhi_gate (x : GatedRule → ℝ≥0∞) (q : ℕ × ℕ) :
    (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) x (Sum.inr (Sum.inr q)) =
      gateValue w ev q := by
  rw [chargedPhiAtShares_apply, tsum_production, gateValue]
  simp [prodCharge, gatedChains, gatedMult, gatedShares, gatedCharge, tailShare]

/-- The value of a chain rule at depth `n` whose pass costs `p` in all and leads to the value `u`.
-/
def chainValue (n : ℕ) (p u : ℝ≥0∞) : ℝ≥0∞ :=
  (((1 - stopShare n : ℝ≥0) : ℝ≥0∞) / (p + u) + stopShare n)⁻¹

/-- The production charge of the first production of the chain rule `R_{m,n}` of the gated chains,
at the charges `gatedCharge w ev`. -/
theorem prodCharge_chain (x : GatedRule → ℝ≥0∞) (m n : ℕ) :
    (gatedChains ι).prodCharge (gatedCharge w ev) x (R := Sum.inr (Sum.inl (m, n))) none =
      2⁻¹ ^ n + (x (Sum.inr (Sum.inr (m, n))) + x (Sum.inr (Sum.inl (m, n + 1)))) := by
  change ((2⁻¹ ^ n : ℝ≥0) : ℝ≥0∞) + (Finsupp.single (Sum.inr (Sum.inr (m, n)) : GatedRule) 1 +
    Finsupp.single (Sum.inr (Sum.inl (m, n + 1))) 1).sum (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S) = _
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Finsupp.sum_single_index
    (by simp), Finsupp.sum_single_index (by simp)]
  simp [ENNReal.inv_pow]

theorem prodCharge_spine (x : GatedRule → ℝ≥0∞) (m : ℕ) :
    (gatedChains ι).prodCharge (gatedCharge w ev) x (R := Sum.inl m) none =
      1 + (x (Sum.inl (m + 1)) + x (Sum.inr (Sum.inl (m, 0)))) := by
  change ((1 : ℝ≥0) : ℝ≥0∞) + (Finsupp.single (Sum.inl (m + 1) : GatedRule) 1 +
    Finsupp.single (Sum.inr (Sum.inl (m, 0))) 1).sum (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S) = _
  rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Finsupp.sum_single_index
    (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- **The pricing equation at a chain rule**: where the weights `w` sum to one, the charged operator
of the gated chains at `R_{m,n}`, at the charges `gatedCharge w ev`, the shares `gatedShares w` and
a vector `x`, is `chainValue n (2⁻ⁿ + x(D_{m,n})) (x(R_{m,n+1}))`. -/
theorem chargedPhi_chain (hw : ∑' i, (w i : ℝ≥0∞) = 1) (x : GatedRule → ℝ≥0∞) (m n : ℕ) :
    (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) x
        (Sum.inr (Sum.inl (m, n))) =
      chainValue n (2⁻¹ ^ n + x (Sum.inr (Sum.inr (m, n)))) (x (Sum.inr (Sum.inl (m, n + 1)))) := by
  rw [chargedPhiAtShares_apply, tsum_production, chainValue, prodCharge_chain, add_assoc]
  congr 2
  have h : ∀ i, gatedShares w (Sum.inr (Sum.inl (m, n))) (some i) /
      (gatedChains ι).prodCharge (gatedCharge w ev) x (R := Sum.inr (Sum.inl (m, n))) (some i) =
        stopShare n * w i := fun i ↦ by
    simp [prodCharge, gatedChains, gatedShares, gatedCharge, tailShare]
  simp only [h]
  rw [ENNReal.tsum_mul_left, hw, mul_one]

/-- **The pricing equation at a spine rule**: where the weights `w` sum to one, the charged operator
of the gated chains at `S_m`, at the charges `gatedCharge w ev`, the shares `gatedShares w` and a
vector `x`, is `(2⁻¹/(1 + (x(S_{m+1}) + x(R_{m,0}))) + 2⁻¹)⁻¹`. -/
theorem chargedPhi_spine (hw : ∑' i, (w i : ℝ≥0∞) = 1) (x : GatedRule → ℝ≥0∞) (m : ℕ) :
    (gatedChains ι).chargedPhiAtShares (gatedCharge w ev) (gatedShares w) x (Sum.inl m) =
      (2⁻¹ / (1 + (x (Sum.inl (m + 1)) + x (Sum.inr (Sum.inl (m, 0))))) + 2⁻¹)⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_production, prodCharge_spine]
  have h : ∀ i, gatedShares w (Sum.inl m) (some i) /
      (gatedChains ι).prodCharge (gatedCharge w ev) x (R := Sum.inl m) (some i) = 2⁻¹ * w i :=
    fun i ↦ by simp [prodCharge, gatedChains, gatedShares, gatedCharge, tailShare]
  simp only [h]
  rw [ENNReal.tsum_mul_left, hw, mul_one]
  congr 3
  exact coe_one_sub_half

end HiddenChargeWitness

end CountableSkeleton

end PricedGrammars
