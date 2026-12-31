/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.SigmaStart
public import PricedGrammars.Countable.SolverObjects
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.HeldValueLimit

/-!
# Held values that do not reach infinity, at share scale two

A start chooses `R_k` with share `2^{−(k+1)}`, and `R_k` descends to `R_0` one level at a time at
the share `2`. The start charges `2^{−k}` and the descent from `R_n` charges `4^{−n}`. With the
value `n` held at `R_0` the least fixed point is zero at the start, for every `n`; with the value
`∞` held there it is `∞`. So, with a share scale above one and no floor of the charge, the limit
over the held values need not be the least fixed point at the value `∞`.

## Main results

* `CountableSkeleton.HeldValueShareScaleWitness.heldValues_not_tendsto_ruleTruncation` — the two
  values at the start, `0` and `∞`.
* `CountableSkeleton.layerPhiAtShares_apply_of_notMem`,
  `CountableSkeleton.layerPhiAtShares_apply_of_mem` — the operator with held values off and on the
  frozen rules.

## Modeling decisions

* The skeleton is a descent on the natural numbers with a fresh start; the frozen set is the bottom
  rule.

## Scope

* One skeleton, one charge and one share vector. At share scale at most one the limit holds:
  `CountableSkeleton.tendsto_lfp_layerPhiAtShares_natCast_of_shareScale_le_one`.

## Tags

witness, layer operator, held value, share scale, truncation
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section Layer

variable {V : Type*} {G : CountableSkeleton V}

/-- **The layer operator off the frozen rules**, read at any vector `w` that is the held value on
the frozen rules and `x` off them. -/
theorem layerPhiAtShares_apply_of_notMem (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {F : Set V} {u x w : V → ℝ≥0∞}
    (hw : ∀ S ∈ F, w S = u S) (hw' : ∀ S, S ∉ F → w S = x S) {R : V} (hR : R ∉ F) :
    G.layerPhiAtShares γ m F u x R = G.chargedPhiAtShares γ m w R := by
  classical
  have h : F.piecewise u x = w := funext fun S => by
    by_cases hS : S ∈ F
    · rw [Set.piecewise_eq_of_mem _ _ _ hS, hw S hS]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hS, hw' S hS]
  change F.piecewise u (G.chargedPhiAtShares γ m (F.piecewise u x)) R = _
  rw [Set.piecewise_eq_of_notMem _ _ _ hR, h]

/-- **The layer operator at a frozen rule** is the held value. -/
theorem layerPhiAtShares_apply_of_mem (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {F : Set V} (u x : V → ℝ≥0∞) {R : V} (hR : R ∈ F) :
    G.layerPhiAtShares γ m F u x R = u R := by
  classical
  change F.piecewise u (G.chargedPhiAtShares γ m (F.piecewise u x)) R = _
  rw [Set.piecewise_eq_of_mem _ _ _ hR]

end Layer

namespace HeldValueShareScaleWitness

/-- **The descent**: `R_0` is terminal, `R_{n+1} → ⟨R_n⟩`. -/
abbrev descent : CountableSkeleton ℕ where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n _ := if n = 0 then 0 else Finsupp.single (n - 1) 1

/-- **The descent with a fresh start** that references every `R_k`. -/
abbrev fan : CountableSkeleton (Option ℕ) := descent.addStart (fun k : ℕ => k)

/-- **The charge**: `2^{−k}` on the choice of `R_k`, `4^{−n}` on the production of `R_n`. -/
def fadingCharge : ∀ o, fan.Production o → ℝ≥0 :=
  descent.addStartRows (fun k : ℕ => k) (fun n _ => 4⁻¹ ^ n) fun k => 2⁻¹ ^ k

/-- **The shares**: `2^{−(k+1)}` on the choice of `R_k`, `2` on the production of every `R_n`. -/
def doubledShares : ∀ o, fan.Production o → ℝ≥0∞ :=
  descent.addStartRows (fun k : ℕ => k) (fun _ _ => 2) fun k => 2⁻¹ ^ (k + 1)

/-- The charged operator at the start. Here the charge is `fadingCharge` and the shares are
`doubledShares`. -/
theorem phi_none (x : Option ℕ → ℝ≥0∞) :
    fan.chargedPhiAtShares fadingCharge doubledShares x none =
      (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (2⁻¹ ^ k + x (some k)))⁻¹ := by
  rw [addStart_chargedPhiAtShares_none]
  refine congrArg _ (tsum_congr fun k => ?_)
  change (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (((2⁻¹ ^ k : ℝ≥0) : ℝ≥0∞) + _) = _
  rw [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

/-- The charged operator at `R_{n+1}`. Here the charge is `fadingCharge` and the shares are
`doubledShares`. -/
theorem phi_succ (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    fan.chargedPhiAtShares fadingCharge doubledShares x (some (n + 1)) =
      (2 / (4⁻¹ ^ (n + 1) + x (some n)))⁻¹ := by
  rw [addStart_chargedPhiAtShares_some, chargedPhiAtShares_apply, tsum_fintype,
    Fintype.sum_unique, prodCharge_eq_tsum, tsum_eq_single n fun S hS => by
      simp [Ne.symm hS]]
  change ((2 : ℝ≥0∞) / (((4⁻¹ ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + _))⁻¹ = _
  rw [ENNReal.coe_pow, ENNReal.coe_inv four_ne_zero, ENNReal.coe_ofNat]
  simp

/-- **An upper bound of the least fixed point** with the value `n` held at `R_0`: zero at the start
and `(n + 2 − 2^{−k})·2^{−k}` at `R_k`. Here the charge and the shares are `fadingCharge` and
`doubledShares`. -/
def heldBound (n : ℕ) : Option ℕ → ℝ≥0∞
  | none => 0
  | some k => ENNReal.ofReal (((n : ℝ) + 2 - 2⁻¹ ^ k) * 2⁻¹ ^ k)

/-- A vector with its entry at `R_0` replaced by `u`. -/
def heldAt (u : ℝ≥0∞) (x : Option ℕ → ℝ≥0∞) : Option ℕ → ℝ≥0∞
  | some 0 => u
  | o => x o

/-- On the frozen rule the replaced vector is the held value. -/
theorem heldAt_mem (u : ℝ≥0∞) (x : Option ℕ → ℝ≥0∞) :
    ∀ S ∈ ({some 0} : Set (Option ℕ)), heldAt u x S = (fun _ => u) S := by
  rintro _ rfl; rfl

/-- Off the frozen rule the replaced vector is the vector. -/
theorem heldAt_notMem (u : ℝ≥0∞) (x : Option ℕ → ℝ≥0∞) :
    ∀ S, S ∉ ({some 0} : Set (Option ℕ)) → heldAt u x S = x S := by
  intro S hS
  match S with
  | none => rfl
  | some 0 => exact absurd rfl hS
  | some (k + 1) => rfl

/-- The bound at `R_0` is at least the held value. -/
theorem heldBound_zero (n : ℕ) : (n : ℝ≥0∞) ≤ heldBound n (some 0) := by
  have h : heldBound n (some 0) = ENNReal.ofReal ((n : ℝ) + 1) := by
    change ENNReal.ofReal _ = _
    congr 1; norm_num; ring
  rw [h, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The least fixed point with the value `n` held at `R_0` lies below the bound**; at the start
the sum over the choices diverges, so the value is zero. Here the charge is `fadingCharge` and the
shares are `doubledShares`. -/
theorem lfp_held_le (n : ℕ) :
    OrderHom.lfp (fan.layerPhiAtShares fadingCharge doubledShares {some 0}
      fun _ => (n : ℝ≥0∞)) ≤ heldBound n := by
  refine OrderHom.lfp_le _ fun o => ?_
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : ∀ k : ℕ, (0 : ℝ) < 2⁻¹ ^ k ∧ (2⁻¹ : ℝ) ^ k ≤ 1 := fun k =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hw0 : ∀ k, heldAt n (heldBound n) (some k) ≤ heldBound n (some k) := fun k => by
    cases k with
    | zero => exact heldBound_zero n
    | succ k => exact le_rfl
  match o with
  | none =>
    rw [layerPhiAtShares_apply_of_notMem _ _ (heldAt_mem _ _) (heldAt_notMem _ _) (by simp),
      phi_none]
    refine (ENNReal.inv_eq_zero.2 (top_unique ?_)).le
    have hc : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 3)) := by positivity
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, ENNReal.ofReal (1 / (2 * ((n : ℝ) + 3))) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hc).ne').symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun k => ?_
    have hk := hpow k
    have h2 : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k = ENNReal.ofReal (2⁻¹ ^ k) := fun k => by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have hden : (2⁻¹ : ℝ≥0∞) ^ k + heldAt n (heldBound n) (some k) ≤
        ENNReal.ofReal (((n : ℝ) + 3) * 2⁻¹ ^ k) := by
      refine (add_le_add_right (hw0 k) _).trans ?_
      rw [h2]
      change _ + ENNReal.ofReal _ ≤ _
      rw [← ENNReal.ofReal_add hk.1.le (mul_nonneg (by linarith) hk.1.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith
    refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_left hden _)
    rw [h2, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [pow_succ]
    field_simp
  | some 0 =>
    rw [layerPhiAtShares_apply_of_mem _ _ _ _ (Set.mem_singleton _)]
    exact heldBound_zero n
  | some (k + 1) =>
    have hk := hpow k
    have hk1 := hpow (k + 1)
    rw [layerPhiAtShares_apply_of_notMem _ _ (heldAt_mem _ _) (heldAt_notMem _ _) (by simp),
      phi_succ, ENNReal.inv_div (Or.inr ENNReal.ofNat_ne_top) (Or.inr two_ne_zero)]
    refine ENNReal.div_le_of_le_mul ((add_le_add_right (hw0 k) _).trans ?_)
    have h4 : (4⁻¹ : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal (4⁻¹ ^ (k + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos four_pos,
        ENNReal.ofReal_ofNat]
    change _ + ENNReal.ofReal _ ≤ ENNReal.ofReal _ * 2
    rw [h4, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) hk.1.le),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hk1.1.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (4⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ ^ (k + 1) * 2⁻¹ ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    rw [h5, pow_succ]
    nlinarith [hk.1]

/-- **The least fixed point with the value `∞` held at `R_0` is `∞`** at every rule. Here the charge
is `fadingCharge` and the shares are `doubledShares`. -/
theorem lfp_top_eq_top :
    OrderHom.lfp (fan.layerPhiAtShares fadingCharge doubledShares {some 0}
      fun _ => (⊤ : ℝ≥0∞)) = ⊤ := by
  set T := OrderHom.lfp (fan.layerPhiAtShares fadingCharge doubledShares {some 0}
      fun _ => (⊤ : ℝ≥0∞)) with hT
  have h0 : T (some 0) = ⊤ := lfp_layerPhiAtShares_const_apply_of_mem _ _ (F := {some 0}) _ rfl
  have hfix : ∀ o, o ≠ some 0 → T o = fan.chargedPhiAtShares fadingCharge doubledShares T o :=
    fun o ho => (congrFun (OrderHom.map_lfp (fan.layerPhiAtShares fadingCharge doubledShares
      {some 0} fun _ => (⊤ : ℝ≥0∞))) o).symm.trans
        (layerPhiAtShares_apply_of_notMem _ _ (by rintro _ rfl; exact h0) (fun _ _ => rfl) ho)
  have hs : ∀ k, T (some k) = ⊤ := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [hfix _ (by simp), phi_succ, ih, add_top, ENNReal.div_top, ENNReal.inv_zero]
  funext o
  match o with
  | none =>
    rw [hfix _ (by simp), phi_none]
    simp [hs]
  | some k => exact hs k

/-- **Held values need not reach the value `∞`**: at a positive charge and positive finite shares,
of share scale one at the start and two below it, the least fixed point at the start is zero at
every held value `n` and `∞` at the held value `∞`. -/
theorem heldValues_not_tendsto_ruleTruncation :
    fan.IsPositiveCharge fadingCharge ∧ fan.IsUnnormalizedShares doubledShares ∧
      fan.shareScale doubledShares none = 1 ∧
      (∀ n, fan.shareScale doubledShares (some n) = 2) ∧
      (∀ n : ℕ, OrderHom.lfp (fan.layerPhiAtShares fadingCharge doubledShares {some 0}
        fun _ => (n : ℝ≥0∞)) none = 0) ∧
      OrderHom.lfp (fan.layerPhiAtShares fadingCharge doubledShares {some 0}
        fun _ => ⊤) none = ⊤ := by
  refine ⟨fun o p => ?_, fun o p => ?_, ?_, fun n => ?_, fun n => ?_, congrFun lfp_top_eq_top _⟩
  · cases o
    · exact pow_pos (by norm_num : (0 : ℝ≥0) < 2⁻¹) _
    · exact pow_pos (by norm_num : (0 : ℝ≥0) < 4⁻¹) _
  · cases o
    · exact ⟨ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) _,
        ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)⟩
    · exact ⟨two_pos, ENNReal.ofNat_ne_top (n := 2)⟩
  · refine (ENNReal.tsum_geometric_add_one 2⁻¹).trans ?_
    rw [ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rw [shareScale_apply]
    exact (tsum_fintype (β := Unit) _).trans (by simp [doubledShares, addStartRows])
  · exact nonpos_iff_eq_zero.1 (lfp_held_le n none)

end HeldValueShareScaleWitness

end CountableSkeleton

end PricedGrammars
