/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ChainSkeleton
public import PricedGrammars.Countable.GreatestFixedPointAgreement

/-!
# The solved charges of a chain with finitely many productions per rule, read at the start

On the chain skeleton `chain P k`, whose rule `R_n` has the finitely many productions `P n`, the
production `p` referring `k_n(p)` times to `R_{n+1}` and to no other rule, at positive finite
shares `m` (not normalised) and a positive charge `γ`, suppose every rule has a production that
refers to the next rule (`k_n(p) ≠ 0` for some `p`). Then the pricing step at each level is a
continuous, strictly increasing map of the next value, and a solved charge is
read off at `R_0`: two solved charges are ordered as their values at `R_0`, and every value
between the values at `R_0` of two solved charges is the value of a solved charge between them.
When the least and the greatest fixed point of the charged operator are solved charges (as they
are when every rule also has a terminal production), the reading at `R_0` is an order isomorphism
from the solved charges onto the closed interval between their values at `R_0`.

## Main definitions

* `CountableSkeleton.chainSolvedChargeOrderIso` — the reading at `R_0`, as an order isomorphism from
  the solved charges onto `[Γ̄(R_0), x^⊤(R_0)]`, `x^⊤` the greatest fixed point, when both ends are
  solved charges.

## Main results

* `CountableSkeleton.continuous_chainPricingStep` — the pricing step of a level with finitely
  many productions is continuous on `[0, ∞]`.
* `CountableSkeleton.strictMono_chainPricingStep` — at a level with a production that refers to
  the next rule, the pricing step is strictly increasing on `[0, ∞]`.
* `CountableSkeleton.IsSolvedCharge.le_of_apply_zero_le_chain` — `x(R_0) ≤ y(R_0)` gives `x ≤ y`
  at every rule.
* `CountableSkeleton.exists_isSolvedCharge_between_chain` — between two solved charges `x`, `y`,
  every `v` with `x(R_0) ≤ v ≤ y(R_0)` is `z(R_0)` for a solved charge `x ≤ z ≤ y`.
* `CountableSkeleton.isSolvedCharge_of_chargedPhiAtShares_eq_chain`,
  `CountableSkeleton.isSolvedCharge_chargedLfp_chain`, `CountableSkeleton.isSolvedCharge_gfp_chain`
  — with a terminal production (`k_n(p) = 0`) at every rule, every fixed point of the charged
  operator, the least and the greatest included, is a solved charge.
* `CountableSkeleton.chainSolvedChargeOrderIso_apply` — the isomorphism is the value at `R_0`.

All under finitely many productions at every rule (`Finite (P n)`). Continuity needs only finite
shares besides; every other result assumes positive finite shares and a positive charge. Strict
increase assumes a production with `k_n(p) ≠ 0` at the level; the order, the intermediate values and
the isomorphism assume one at every rule, and the isomorphism also takes the least and the greatest
fixed point to be solved charges.

## Modeling decisions

* **The chain** is `chain P k`: production `p` of `R_n` refers `k_n(p)` times to `R_{n+1}` and to
  nothing else, so `k_n(p) = 0` is a terminal production. A solved charge solves
  `x(R_n) = chainPricingStep k γ m n (x(R_{n+1}))` (`chain_isSolvedCharge_iff`).
* **Everything is in `[0, ∞]`**: continuity is that of `ℝ≥0∞`'s order topology, and the values
  between two solved charges are reached by the intermediate value theorem on `[0, ∞]`, level by
  level from `R_0`.
* **The ends of the interval** are `chargedLfp` and `OrderHom.gfp` of `chargedPhiAtShares`; every
  fixed point lies between them (`chargedLfp_le_and_le_gfp`). The isomorphism takes their being
  solved charges as hypotheses, so that it also covers chains with a rule without a terminal
  production whenever the two ends are finite there.

## Scope

* A production referring to the next rule is assumed at every rule; without it the reading at
  `R_0` is not claimed injective here.
* The isomorphism takes the least and the greatest fixed point to be solved charges; this is
  proved here only when every rule has a terminal production
  (`isSolvedCharge_chargedLfp_chain`, `isSolvedCharge_gfp_chain`).
* Productions referring to rules other than the next one, and infinitely many productions at a
  rule, are not treated here.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {P : ℕ → Type*} [∀ n, Finite (P n)] [∀ n, Nonempty (P n)] {k : ∀ n, P n → ℕ}
  {γ : ∀ n, P n → ℝ≥0} {m : ∀ n, P n → ℝ≥0∞}

omit [∀ n, Nonempty (P n)] in
/-- **The pricing step of a level with finitely many productions is continuous** on `[0, ∞]`, at
finite shares. -/
theorem continuous_chainPricingStep (hm : ∀ n p, m n p ≠ ⊤) (n : ℕ) :
    Continuous (chainPricingStep k γ m n) := by
  have := Fintype.ofFinite (P n)
  unfold chainPricingStep
  simp_rw [tsum_fintype, div_eq_mul_inv]
  refine continuous_inv.comp (continuous_finsetSum _ fun p _ => ?_)
  exact (ENNReal.continuous_const_mul (hm n p)).comp (continuous_inv.comp
    (continuous_const.add (ENNReal.continuous_const_mul (ENNReal.natCast_ne_top _))))

omit [∀ n, Nonempty (P n)] in
/-- **The pricing step is strictly increasing** on `[0, ∞]` at a level with a production that
refers to the next rule, at positive finite shares and a positive charge. -/
theorem strictMono_chainPricingStep (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) {n : ℕ} (hpass : ∃ p, k n p ≠ 0) :
    StrictMono (chainPricingStep k γ m n) := by
  classical
  intro u v huv
  have := Fintype.ofFinite (P n)
  have hden0 : ∀ p (w : ℝ≥0∞), (γ n p : ℝ≥0∞) + k n p * w ≠ 0 := fun p w =>
    (lt_of_lt_of_le (ENNReal.coe_pos.2 (hγ n p)) le_self_add).ne'
  unfold chainPricingStep
  apply ENNReal.inv_lt_inv.2
  simp_rw [tsum_fintype]
  obtain ⟨q, hq⟩ := hpass
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  refine ENNReal.add_lt_add_of_lt_of_le ?_ ?_ (Finset.sum_le_sum fun p _ => ?_)
  · exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.div_ne_top (hm n p).2 (hden0 p v)
  · have hkq : (k n q : ℝ≥0∞) * u < k n q * v :=
      ENNReal.mul_lt_mul_right (Nat.cast_ne_zero.2 hq) (ENNReal.natCast_ne_top _) huv
    exact ENNReal.div_lt_div_left (hm n q).1.ne' (hm n q).2
      (ENNReal.add_lt_add_left ENNReal.coe_ne_top hkq)
  · have hkp : (k n p : ℝ≥0∞) * u ≤ k n p * v := mul_le_mul' le_rfl huv.le
    exact ENNReal.div_le_div_left (add_le_add le_rfl hkp) _

/-- **The value at the start orders the solved charges**: on a chain with finitely many productions
per rule and a production referring to the next rule at every rule, at positive finite shares and a
positive charge, if two solved charges satisfy `x(R_0) ≤ y(R_0)`, then `x ≤ y` at every rule. -/
theorem IsSolvedCharge.le_of_apply_zero_le_chain (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hpass : ∀ n, ∃ p, k n p ≠ 0) {x y : ℕ → ℝ≥0∞}
    (hx : (chain P k).IsSolvedCharge γ m x) (hy : (chain P k).IsSolvedCharge γ m y)
    (h0 : x 0 ≤ y 0) : x ≤ y := by
  have hx' := ((chain_isSolvedCharge_iff γ m x).1 hx).2.2
  have hy' := ((chain_isSolvedCharge_iff γ m y).1 hy).2.2
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    by_contra h
    have := strictMono_chainPricingStep hγ hm (hpass n) (not_le.1 h)
    rw [hx' n, hy' n] at this
    exact (not_le.2 this) ih

/-- **The solved charges fill an interval at the start**: on a chain with finitely many productions
per rule and a production referring to the next rule at every rule, at positive finite shares and a
positive charge, between two solved charges `x`, `y`, every `v` with `x(R_0) ≤ v ≤ y(R_0)` is the
value at `R_0` of a solved charge `z` with `x ≤ z ≤ y`. -/
theorem exists_isSolvedCharge_between_chain (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hpass : ∀ n, ∃ p, k n p ≠ 0) {x y : ℕ → ℝ≥0∞}
    (hx : (chain P k).IsSolvedCharge γ m x) (hy : (chain P k).IsSolvedCharge γ m y)
    {v : ℝ≥0∞} (hxv : x 0 ≤ v) (hvy : v ≤ y 0) :
    ∃ z, (chain P k).IsSolvedCharge γ m z ∧ z 0 = v ∧ x ≤ z ∧ z ≤ y := by
  have hx' := ((chain_isSolvedCharge_iff γ m x).1 hx).2.2
  have hy' := ((chain_isSolvedCharge_iff γ m y).1 hy).2.2
  have hxy := hx.le_of_apply_zero_le_chain hγ (fun n p => hm n p) hpass hy (hxv.trans hvy)
  have step : ∀ n (w : Set.Icc (x n) (y n)), ∃ t : Set.Icc (x (n + 1)) (y (n + 1)),
      chainPricingStep k γ m n t = w := by
    rintro n ⟨w, hw⟩
    rw [← hx' n, ← hy' n] at hw
    obtain ⟨t, ht, htw⟩ := intermediate_value_Icc (hxy (n + 1))
      (continuous_chainPricingStep (fun n p => (hm n p).2) n).continuousOn hw
    exact ⟨⟨t, ht⟩, htw⟩
  choose g hg using step
  let o : ∀ n, Set.Icc (x n) (y n) := fun n =>
    Nat.rec (motive := fun n => Set.Icc (x n) (y n)) ⟨v, hxv, hvy⟩ (fun n w => g n w) n
  refine ⟨fun n => (o n : ℝ≥0∞), (chain_isSolvedCharge_iff γ m _).2 ⟨fun n => ?_, fun n => ?_,
    fun n => hg n (o n)⟩, rfl, fun n => (o n).2.1, fun n => (o n).2.2⟩
  · exact (hx.pos n).trans_le (o n).2.1
  · exact ne_top_of_le_ne_top (hy.ne_top n) (o n).2.2

/-- **With a terminal production at every rule, every fixed point is a solved charge**: on a
chain with finitely many productions per rule, at positive finite shares and a positive charge,
if every rule has a production with `k_n(p) = 0`, a fixed point of the charged operator is finite
and positive at every rule. -/
theorem isSolvedCharge_of_chargedPhiAtShares_eq_chain (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hstop : ∀ n, ∃ p, k n p = 0)
    {x : ℕ → ℝ≥0∞} (hx : (chain P k).chargedPhiAtShares γ m x = x) :
    (chain P k).IsSolvedCharge γ m x := by
  have heq := (chain_chargedPhiAtShares_eq_iff γ m x).1 hx
  have hden0 : ∀ n p (w : ℝ≥0∞), (γ n p : ℝ≥0∞) + k n p * w ≠ 0 := fun n p w =>
    (lt_of_lt_of_le (ENNReal.coe_pos.2 (hγ n p)) le_self_add).ne'
  refine (chain_isSolvedCharge_iff γ m x).2 ⟨fun n => ?_, fun n => ?_, heq⟩
  · have := Fintype.ofFinite (P n)
    rw [← heq n, chainPricingStep, ENNReal.inv_pos, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun p _ => ENNReal.div_ne_top (hm n p).2 (hden0 n p _)
  · obtain ⟨p, hp⟩ := hstop n
    rw [← heq n, chainPricingStep, ENNReal.inv_ne_top, Ne, ENNReal.tsum_eq_zero, not_forall]
    refine ⟨p, ?_⟩
    rw [hp, Nat.cast_zero, zero_mul, add_zero]
    exact (ENNReal.div_pos (hm n p).1.ne' ENNReal.coe_ne_top).ne'

/-- **The least fixed point is a solved charge** on a chain with finitely many productions per
rule and a terminal production at every rule, at positive finite shares and a positive charge. -/
theorem isSolvedCharge_chargedLfp_chain (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hstop : ∀ n, ∃ p, k n p = 0) :
    (chain P k).IsSolvedCharge γ m ((chain P k).chargedLfp γ m) :=
  isSolvedCharge_of_chargedPhiAtShares_eq_chain hγ hm hstop
    (chargedPhiAtShares_chargedLfp (G := chain P k) γ m)

/-- **The greatest fixed point is a solved charge** on a chain with finitely many productions per
rule and a terminal production at every rule, at positive finite shares and a positive charge. -/
theorem isSolvedCharge_gfp_chain (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hstop : ∀ n, ∃ p, k n p = 0) :
    (chain P k).IsSolvedCharge γ m ((chain P k).chargedPhiAtShares γ m).gfp :=
  isSolvedCharge_of_chargedPhiAtShares_eq_chain hγ hm hstop (OrderHom.map_gfp _)

/-- **The solved charges of a chain as an interval**: on a chain with finitely many productions per
rule and a production referring to the next rule at every rule, at positive finite shares and a
positive charge, when the least and the greatest fixed point are solved charges, reading a solved
charge at `R_0` is an order isomorphism from the solved charges onto `[Γ̄(R_0), x^⊤(R_0)]`, `x^⊤`
the greatest fixed point. -/
def chainSolvedChargeOrderIso (hγ : ∀ n p, 0 < γ n p) (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤)
    (hpass : ∀ n, ∃ p, k n p ≠ 0)
    (hlfp : (chain P k).IsSolvedCharge γ m ((chain P k).chargedLfp γ m))
    (hgfp : (chain P k).IsSolvedCharge γ m ((chain P k).chargedPhiAtShares γ m).gfp) :
    {x // (chain P k).IsSolvedCharge γ m x} ≃o
      Set.Icc ((chain P k).chargedLfp γ m 0) (((chain P k).chargedPhiAtShares γ m).gfp 0) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun x => ⟨x.1 0, (chargedLfp_le_and_le_gfp x.2.fixed).1 0,
        (chargedLfp_le_and_le_gfp x.2.fixed).2 0⟩)
      (fun x y => ⟨fun h => x.2.le_of_apply_zero_le_chain hγ hm hpass y.2 h, fun h => h 0⟩))
    (by
      rintro ⟨v, hv1, hv2⟩
      obtain ⟨z, hz, hz0, -, -⟩ :=
        exists_isSolvedCharge_between_chain hγ hm hpass hlfp hgfp hv1 hv2
      exact ⟨⟨z, hz⟩, Subtype.ext hz0⟩)

/-- The isomorphism `chainSolvedChargeOrderIso` is the value at `R_0`. Here the shares are positive
and finite, the charge is positive, every rule has a finite set of productions, one of which refers
to the next rule, and the least and the greatest fixed point are solved charges. -/
theorem chainSolvedChargeOrderIso_apply (hγ : ∀ n p, 0 < γ n p)
    (hm : ∀ n p, 0 < m n p ∧ m n p ≠ ⊤) (hpass : ∀ n, ∃ p, k n p ≠ 0)
    (hlfp : (chain P k).IsSolvedCharge γ m ((chain P k).chargedLfp γ m))
    (hgfp : (chain P k).IsSolvedCharge γ m ((chain P k).chargedPhiAtShares γ m).gfp)
    (x : {x // (chain P k).IsSolvedCharge γ m x}) :
    (chainSolvedChargeOrderIso hγ hm hpass hlfp hgfp x : ℝ≥0∞) = x.1 0 := rfl

end CountableSkeleton

end PricedGrammars
