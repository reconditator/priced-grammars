/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.ComputablePresentation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.LeastFixedPoint

/-!
# A line of passes: whether the least solution of the pricing is infinite

The skeleton is `R_n → ⟨R_{n+1}⟩`: one production per rule, so no rule has a finite derivation, and
the start `R_0` reaches every rule. At share one the least solution of the pricing at `R_n` is the
sum of the charges from `R_n` on. An event sequence sets the charge: `1` at an event stage and `2⁻ⁿ`
at every other. The least solution is infinite exactly when there are infinitely many events, so "it
is infinite" is `Π⁰₂`-complete. Under a charge floor it is infinite at every rule with no finite
derivation at share scale at most one, and the question is only `Π⁰₁`
(`CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive`,
`CountableSkeleton.ComputablePresentation.rePred_isProductive`). Moving the charge into the shares,
`c_n/c_{n+1}` at `R_n` for the charges `c_n`, gives the same at the unit charge, with a share scale
that can exceed one.

## Main definitions

* `CountableSkeleton.LineChainWitness.lineChain` — the skeleton.
* `CountableSkeleton.LineChainWitness.eventPassCharge` — the charge of an event sequence.
* `CountableSkeleton.LineChainWitness.eventPassShares` — the shares of an event sequence.
* `CountableSkeleton.LineChainWitness.linePresentation` — its computable presentation.

## Main results

* `LineChainWitness.chargedLfp_lineChain` — at share one the least solution is the sum of the
  charges from the rule on.
* `LineChainWitness.chargedLfp_eventPassCharge_eq_top_iff` — it is infinite exactly when there are
  infinitely many events.
* `LineChainWitness.exists_isPiComplete_chargedLfp_eq_top` — "it is infinite at the start" is
  `Π⁰₂`-complete over the codes of programs.
* `LineChainWitness.exists_isPiComplete_chargedLfp_unitCharge_eq_top` — the same at the unit charge
  and positive finite shares.

## Modeling decisions

* The productions at a rule are `Unit`; the one share is `1`, or `eventPassShares` at the unit
  charge.

## Scope

* No rule of the skeleton is productive. At positive finite shares the least solution is finite at
  every productive rule (`CountableSkeleton.chargedLfp_ne_top_of_isProductive`), so on a productive
  skeleton the question does not arise.

## Tags

witness, countable skeleton, solved charge, charge floor, arithmetical hierarchy
-/

@[expose] public section

open Nat.Partrec ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace LineChainWitness

variable {α : Type*} [Primcodable α]

/-- **The line of passes** `R_n → ⟨R_{n+1}⟩`. -/
noncomputable abbrev lineChain : CountableSkeleton ℕ where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult n _ := Finsupp.single (n + 1) 1

/-- The start `R_0` of the line of passes reaches every rule. -/
theorem reach_lineChain (n : ℕ) : lineChain.Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨(), by simp⟩

/-- The pricing equation of the line of passes at share one, at any charge. -/
theorem chargedPhiAtShares_lineChain (γ : ∀ n, lineChain.Production n → ℝ≥0) (x : ℕ → ℝ≥0∞)
    (n : ℕ) : lineChain.chargedPhiAtShares γ (fun _ _ ↦ 1) x n = γ n () + x (n + 1) := by
  rw [chargedPhiAtShares_apply]
  simp [prodCharge]

/-- **On the line of passes, at share one, the least solution is the sum of the charges from the
rule on.** -/
theorem chargedLfp_lineChain (γ : ∀ n, lineChain.Production n → ℝ≥0) (n : ℕ) :
    lineChain.chargedLfp γ (fun _ _ ↦ 1) n = ∑' k, (γ (n + k) () : ℝ≥0∞) := by
  have hstep : ∀ n, lineChain.chargedLfp γ (fun _ _ ↦ 1) n =
      γ n () + lineChain.chargedLfp γ (fun _ _ ↦ 1) (n + 1) := fun n ↦
    (congrFun (chargedPhiAtShares_chargedLfp γ _) n).symm.trans (chargedPhiAtShares_lineChain ..)
  refine le_antisymm (chargedLfp_le_of_isSupersolution
    (y := fun n ↦ ∑' k, (γ (n + k) () : ℝ≥0∞)) (fun n ↦ ?_) n) ?_
  · rw [chargedPhiAtShares_lineChain]
    refine le_of_eq ((tsum_eq_zero_add' ENNReal.summable).trans ?_).symm
    exact congrArg (_ + ·) (tsum_congr fun k ↦
      congrArg (fun j ↦ (γ j () : ℝ≥0∞)) (by omega))
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    have h : ∀ N, lineChain.chargedLfp γ (fun _ _ ↦ 1) n = ∑ k ∈ Finset.range N,
        (γ (n + k) () : ℝ≥0∞) + lineChain.chargedLfp γ (fun _ _ ↦ 1) (n + N) := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, add_assoc, ← Nat.add_assoc, ← hstep (n + N), ← ih]
    exact (h N).symm ▸ le_self_add

/-- The charge of an event sequence: `1` at an event stage, `2⁻ⁿ` at every other. -/
noncomputable def eventPassCharge (ev : ℕ → Bool) (n : ℕ) (_ : lineChain.Production n) : ℝ≥0 :=
  bif ev n then 1 else (2⁻¹ : ℝ≥0) ^ n

/-- The charge of an event sequence on the line of passes is positive. -/
theorem isPositiveCharge_eventPassCharge (ev : ℕ → Bool) :
    lineChain.IsPositiveCharge (eventPassCharge ev) := fun n _ ↦ by
  unfold eventPassCharge
  cases ev n
  · exact pow_pos (by norm_num) n
  · exact one_pos

/-- **The least solution at the start is infinite exactly when there are infinitely many events.**
Here, on the line of passes, the share is one and the charge is that of the event sequence. -/
theorem chargedLfp_eventPassCharge_eq_top_iff (ev : ℕ → Bool) :
    lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) 0 = ⊤ ↔
      {t | ev t = true}.Infinite := by
  have h0 : lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) 0 =
      ∑' n, (eventPassCharge ev n () : ℝ≥0∞) :=
    (chargedLfp_lineChain _ 0).trans (tsum_congr fun k ↦ by rw [Nat.zero_add])
  rw [h0]
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    refine absurd h (ne_top_of_le_ne_top (b := ∑' n, (({t | ev t = true} : Set ℕ).indicator 1 n +
      (2⁻¹ : ℝ≥0∞) ^ n)) ?_ (ENNReal.tsum_le_tsum fun n ↦ ?_))
    · rw [ENNReal.tsum_add]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · rw [← tsum_subtype]
        have := hfin.fintype
        rw [tsum_fintype]
        exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.one_ne_top
      · rw [ENNReal.tsum_geometric]
        simp
    · unfold eventPassCharge
      cases h : ev n
      · simp [h, ENNReal.coe_inv, ENNReal.inv_pow]
      · simp [h]
  · intro h
    have := h.to_subtype
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : {t | ev t = true}, (1 : ℝ≥0∞) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      _ = ∑' n, ({t | ev t = true} : Set ℕ).indicator 1 n :=
          tsum_subtype {t | ev t = true} 1
      _ ≤ _ := ENNReal.tsum_le_tsum fun n ↦ by
          unfold eventPassCharge
          cases h : ev n <;> simp [h]

/-- The line is computably presented. -/
def linePresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ lineChain where
  refLists _ n := [[n + 1]]
  computable_rows := (Computable.list_cons.comp (Computable.list_cons.comp
    (Computable.succ.comp Computable.snd) (Computable.const [])) (Computable.const [])).to₂
  prodEquiv _ _ := Equiv.ofUnique Unit (Fin 1)
  mult_eq _ n _ := by simp

/-- The charges of a computable family of event sequences are a computable row. -/
theorem isComputableRow_eventPassCharge {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (linePresentation α).IsComputableRow fun a n p ↦ (eventPassCharge (ev a) n p : ℝ≥0∞) := by
  have hpow : Computable fun n : ℕ ↦ (some (1, 2 ^ n - 1) : FracCode) :=
    Computable.option_some.comp ((Computable.const 1).pair (Primrec.nat_sub.to_comp.comp
      Primrec.nat_two_pow.to_comp (Computable.const 1)))
  refine ⟨fun a y ↦ bif ev a y.1 then FracCode.ofNat 1 else some (1, 2 ^ y.1 - 1),
    (Computable.cond (hev.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.const _) (hpow.comp (Computable.fst.comp Computable.snd))).to₂,
    fun a n p ↦ ?_⟩
  change (eventPassCharge (ev a) n p : ℝ≥0∞) =
    ENNReal.ofFracCode (bif ev a n then FracCode.ofNat 1 else some (1, 2 ^ n - 1))
  unfold eventPassCharge
  cases ev a n
  · have h1 : (((2 ^ n - 1 : ℕ) : ℝ≥0∞) + 1) = 2 ^ n := by
      have := Nat.one_le_two_pow (n := n)
      exact_mod_cast (by omega : 2 ^ n - 1 + 1 = 2 ^ n)
    simp only [cond_false]
    rw [ENNReal.ofFracCode_some, h1, Nat.cast_one, one_div, ENNReal.coe_pow,
      ENNReal.coe_inv two_ne_zero, ENNReal.inv_pow]
    rfl
  · simp

/-- **"The least solution of the pricing is infinite at the start" is `Π⁰₂`-complete** without a
charge floor: on the line of passes, computably presented, whose start reaches every rule, at share
one and at positive charges, over the codes of programs, that are a computable row. -/
theorem exists_isPiComplete_chargedLfp_eq_top :
    ∃ γ : Code → ∀ n, lineChain.Production n → ℝ≥0,
      (∀ n, lineChain.Reach 0 n) ∧ (∀ c, lineChain.IsPositiveCharge (γ c)) ∧
      ((linePresentation Code).IsComputableRow (fun c n p ↦ (γ c n p : ℝ≥0∞)) ∧
        (linePresentation Code).IsComputableRow (fun _ _ _ ↦ 1)) ∧
      IsPiComplete 2 fun c ↦ lineChain.chargedLfp (γ c) (fun _ _ ↦ 1) 0 = ⊤ := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ eventPassCharge (ev c), reach_lineChain,
    fun c ↦ isPositiveCharge_eventPassCharge _,
    ⟨isComputableRow_eventPassCharge hev,
      ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp⟩⟩,
    isPiComplete_of_iff_infinite he fun c ↦ chargedLfp_eventPassCharge_eq_top_iff _⟩

/-! ### The same line at the unit charge -/

/-- The shares that move the charge of an event sequence into the shares: the charge at `R_n` over
the charge at `R_{n+1}`. -/
noncomputable def eventPassShares (ev : ℕ → Bool) (n : ℕ) (_ : lineChain.Production n) : ℝ≥0∞ :=
  (eventPassCharge ev n () : ℝ≥0∞) / eventPassCharge ev (n + 1) ()

/-- The shares `c_n/c_{n+1}` of the charges `c_n` of an event sequence on the line of passes are
positive and finite. -/
theorem isUnnormalizedShares_eventPassShares (ev : ℕ → Bool) :
    lineChain.IsUnnormalizedShares (eventPassShares ev) := fun n _ ↦
  ⟨ENNReal.div_pos (ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev n ()).ne')
      ENNReal.coe_ne_top,
    ENNReal.div_ne_top ENNReal.coe_ne_top
      (ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev (n + 1) ()).ne')⟩

/-- The pricing equation of the line of passes at the unit charge and the shares `c_n/c_{n+1}` of
the charges `c_n` of an event sequence, multiplied out. -/
theorem mul_chargedPhiAtShares_eventPassShares (ev : ℕ → Bool) (x : ℕ → ℝ≥0∞) (n : ℕ) :
    (eventPassCharge ev n () : ℝ≥0∞) *
        lineChain.chargedPhiAtShares lineChain.unitCharge (eventPassShares ev) x n =
      eventPassCharge ev (n + 1) () + eventPassCharge ev (n + 1) () * x (n + 1) := by
  have h0 : (eventPassCharge ev n () : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev n ()).ne'
  have h1 : (eventPassCharge ev (n + 1) () : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev (n + 1) ()).ne'
  have hc : lineChain.prodCharge lineChain.unitCharge x (R := n) () = 1 + x (n + 1) := by
    simp [prodCharge, unitCharge]
  have hs := isUnnormalizedShares_eventPassShares ev n ()
  rw [chargedPhiAtShares_apply, tsum_fintype, Fintype.sum_unique]
  change _ * (eventPassShares ev n () /
    lineChain.prodCharge lineChain.unitCharge x (R := n) ())⁻¹ = _
  rw [hc, ENNReal.inv_div (Or.inr hs.2) (Or.inr hs.1.ne'), eventPassShares, div_eq_mul_inv,
    ENNReal.inv_div (Or.inl ENNReal.coe_ne_top) (Or.inl h1), mul_left_comm,
    ENNReal.mul_div_cancel h0 ENNReal.coe_ne_top, add_mul, one_mul, mul_comm (x (n + 1))]

/-- **The least solution at the unit charge and the shares `c_n/c_{n+1}` of the charges `c_n` of an
event sequence, from the one at share one.** On the line of passes, `c_n` times the first at `R_n`
is the second, at the charges `c_n`, at `R_{n+1}`. -/
theorem mul_chargedLfp_eventPassShares (ev : ℕ → Bool) (n : ℕ) :
    (eventPassCharge ev n () : ℝ≥0∞) *
        lineChain.chargedLfp lineChain.unitCharge (eventPassShares ev) n =
      lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) (n + 1) := by
  set X := lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) with hX
  set z := lineChain.chargedLfp lineChain.unitCharge (eventPassShares ev) with hz
  have h0 : ∀ n, (eventPassCharge ev n () : ℝ≥0∞) ≠ 0 := fun n ↦
    ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev n ()).ne'
  have hXs : ∀ n, X n = eventPassCharge ev n () + X (n + 1) := fun n ↦
    (congrFun (chargedPhiAtShares_chargedLfp (eventPassCharge ev) _) n).symm.trans
      (chargedPhiAtShares_lineChain ..)
  have hzs : ∀ n, (eventPassCharge ev n () : ℝ≥0∞) * z n =
      eventPassCharge ev (n + 1) () + eventPassCharge ev (n + 1) () * z (n + 1) := fun n ↦ by
    rw [← mul_chargedPhiAtShares_eventPassShares, hz, chargedPhiAtShares_chargedLfp]
  refine le_antisymm ?_ ?_
  · have h : z ≤ fun n ↦ X (n + 1) / eventPassCharge ev n () :=
      chargedLfp_le_of_isSupersolution fun n ↦ by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (h0 n)) (Or.inl ENNReal.coe_ne_top), mul_comm,
          mul_chargedPhiAtShares_eventPassShares,
          ENNReal.mul_div_cancel (h0 (n + 1)) ENNReal.coe_ne_top, ← hXs]
    calc _ ≤ (eventPassCharge ev n () : ℝ≥0∞) * (X (n + 1) / eventPassCharge ev n ()) :=
          mul_le_mul_right (h n) _
      _ = _ := ENNReal.mul_div_cancel (h0 n) ENNReal.coe_ne_top
  · let w : ℕ → ℝ≥0∞ := fun k ↦ Nat.casesOn k
      (eventPassCharge ev 0 () + eventPassCharge ev 0 () * z 0)
      fun j ↦ (eventPassCharge ev j () : ℝ≥0∞) * z j
    have h : X ≤ w := chargedLfp_le_of_isSupersolution fun k ↦ by
      rw [chargedPhiAtShares_lineChain]
      cases k with
      | zero => exact le_rfl
      | succ j => exact (hzs j).ge
    exact h (n + 1)

/-- On the line of passes, at the unit charge and the shares `c_n/c_{n+1}` of the charges `c_n` of
an event sequence the least solution at the start is infinite exactly when there are infinitely many
events. -/
theorem chargedLfp_eventPassShares_eq_top_iff (ev : ℕ → Bool) :
    lineChain.chargedLfp lineChain.unitCharge (eventPassShares ev) 0 = ⊤ ↔
      {t | ev t = true}.Infinite := by
  have h0 : (eventPassCharge ev 0 () : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (isPositiveCharge_eventPassCharge ev 0 ()).ne'
  have hs : lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) 0 =
      eventPassCharge ev 0 () + lineChain.chargedLfp (eventPassCharge ev) (fun _ _ ↦ 1) 1 :=
    (congrFun (chargedPhiAtShares_chargedLfp (eventPassCharge ev) _) 0).symm.trans
      (chargedPhiAtShares_lineChain ..)
  rw [← chargedLfp_eventPassCharge_eq_top_iff, hs, ← mul_chargedLfp_eventPassShares ev 0]
  simp [ENNReal.mul_eq_top, h0]

/-- The shares of a computable family of event sequences are a computable row. -/
theorem isComputableRow_eventPassShares {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (linePresentation α).IsComputableRow fun a ↦ eventPassShares (ev a) := by
  obtain ⟨u, hu, he⟩ := isComputableRow_eventPassCharge hev
  have h1 : Computable fun y : α × (ℕ × ℕ) ↦ u y.1 (y.2.1 + 1, y.2.2) :=
    hu.comp Computable.fst ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))
  exact ⟨fun a y ↦ FracCode.div (u a y) (u a (y.1 + 1, y.2)),
    (FracCode.primrec₂_div.to_comp.comp hu h1).to₂, fun a n p ↦ by
      rw [ENNReal.ofFracCode_div]
      exact congrArg₂ (· / ·) (he a n p) (he a (n + 1) p)⟩

/-- **"The least solution of the pricing is infinite at the start" is `Π⁰₂`-complete at the unit
charge** once the share scale may exceed one: on the line of passes, whose start reaches every rule,
at positive finite shares, over the codes of programs, that are a computable row. -/
theorem exists_isPiComplete_chargedLfp_unitCharge_eq_top :
    ∃ m : Code → ∀ n, lineChain.Production n → ℝ≥0∞,
      (∀ n, lineChain.Reach 0 n) ∧ (∀ c, lineChain.IsUnnormalizedShares (m c)) ∧
      (linePresentation Code).IsComputableRow m ∧
      IsPiComplete 2 fun c ↦ lineChain.chargedLfp lineChain.unitCharge (m c) 0 = ⊤ := by
  obtain ⟨ev, hev, he⟩ := exists_events_infinite_iff_forall_eval_dom
  exact ⟨fun c ↦ eventPassShares (ev c), reach_lineChain,
    fun c ↦ isUnnormalizedShares_eventPassShares _, isComputableRow_eventPassShares hev,
    isPiComplete_of_iff_infinite he fun c ↦ chargedLfp_eventPassShares_eq_top_iff _⟩

end LineChainWitness

end CountableSkeleton

end PricedGrammars
