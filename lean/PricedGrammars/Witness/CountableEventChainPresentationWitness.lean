/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableComputablePresentationWitness
public import PricedGrammars.Witness.CountableEventChainWitness
public import PricedGrammars.Witness.CountableEventLocalRateWitness
public import PricedGrammars.Witness.CountableEventReturnChainWitness
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Computability.PrimrecElementary

/-!
# Computable presentations of the chains indexed by an event sequence

The library's chains indexed by an event sequence are families of laws on fixed skeletons: the
finishing family on the pass/stop chain, the return law on `R_t → ⟨R_{t+1}⟩ | a | ⟨R_0⟩`, and the
law with doublings on `R_t → ⟨R_{t+1}⟩ | a | ⟨R_t⟩⟨R_t⟩ | ⟨R_0⟩`. Their probabilities are rational,
so for a computable family of event sequences the rows are computable, and a question about these
laws becomes a question about the program that computes the events. On each chain the start reaches
every rule (`EventChainWitness.reach_passStop` on the first; on the other two the mean matrix is
irreducible, `EventChainWitness.isIrreducible_meanMatrix_returnLaw` and
`EventChainWitness.isIrreducible_meanMatrix_localLaw`).

## Main definitions

* `CountableSkeleton.EventChainWitness.returnPresentation`,
  `CountableSkeleton.EventChainWitness.localPresentation` — the computable presentations.

## Main results

* `EventChainWitness.isComputableRow_finishLaw`, `EventChainWitness.isComputableRow_returnLaw`,
  `EventChainWitness.isComputableRow_localLaw` — the rows are computable.
* `EventChainWitness.reach_passStop` — on the pass/stop chain the start reaches every rule.

## Modeling decisions

* **The parameter is any coded type**; the event sequences are a function of the parameter and the
  stage, computable in both.
* The entries are named by fraction codes and are exact, not approximations.

## Scope

* Presentations and reachability only; what the laws do is proved in the modules that define them.

## Tags

witness, countable skeleton, event sequence, computable presentation
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness

open ComputablePresentationWitness

variable {α : Type*} [Primcodable α]

/-- The rows of the finishing family are computable on the pass/stop chain, for a computable family
of event sequences. -/
theorem isComputableRow_finishLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (passStopComputablePresentation α).IsComputableRow fun a ↦ (finishLaw (ev a)).rows := by
  refine ⟨fun a q ↦ bif ev a q.1 then some (1, 1) else
    some (bif decide (q.2 = 0) then 1 else 2 ^ (q.1 + 2) - 1, 2 ^ (q.1 + 2) - 1), ?_,
    fun a n b ↦ ?_⟩
  · have hp : Computable fun x : α × (ℕ × ℕ) ↦ 2 ^ (x.2.1 + 2) - 1 :=
      Primrec.nat_sub.to_comp.comp (Primrec.nat_two_pow.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.const 2)))
        (Computable.const 1)
    exact (Computable.cond (hev.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.const _) (Computable.option_some.comp ((Computable.cond
        (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
        (Computable.const 1) hp).pair hp))).to₂
  · have h2 : (1 : ℕ) ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have hD : (0 : ℕ) < 2 ^ (n + 2) := by positivity
    have hrow : (finishLaw (ev a)).rows n b = if b then ENNReal.ofReal (1 - finishExit (ev a) n)
        else ENNReal.ofReal (1 - (1 - finishExit (ev a) n)) := rfl
    refine hrow.trans ?_
    cases b
    · change (if false = true then _ else _) = ENNReal.ofFracCode (bif ev a n then some (1, 1) else
        some (1, 2 ^ (n + 2) - 1))
      cases h : ev a n
      · have := ENNReal.ofReal_natCast_div_natCast 1 hD
        simp only [finishExit, h, cond_false]
        rw [← this]; simp
      · have := ENNReal.ofReal_natCast_div_natCast 1 (show 0 < 2 by norm_num)
        simp only [finishExit, h, cond_true]
        rw [show ((1, 1) : ℕ × ℕ) = (1, 2 - 1) from rfl, ← this]; norm_num
    · change (if true = true then _ else _) = ENNReal.ofFracCode (bif ev a n then some (1, 1) else
        some (2 ^ (n + 2) - 1, 2 ^ (n + 2) - 1))
      cases h : ev a n
      · have := ENNReal.ofReal_natCast_div_natCast (2 ^ (n + 2) - 1) hD
        simp only [finishExit, h, cond_false]
        rw [← this]
        simp only [if_true, Bool.false_eq_true, if_false]
        congr 1
        push_cast [Nat.cast_sub h2]
        field_simp
      · have := ENNReal.ofReal_natCast_div_natCast 1 (show 0 < 2 by norm_num)
        simp only [finishExit, h, cond_true]
        rw [show ((1, 1) : ℕ × ℕ) = (1, 2 - 1) from rfl, ← this]; norm_num

/-- `(2^n)⁻¹` in `[0, ∞]`. -/
theorem ofReal_inv_two_pow (n : ℕ) : ENNReal.ofReal (((2 : ℝ) ^ n)⁻¹) = 2⁻¹ ^ n := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.inv_pow]

/-- The computable presentation of the return chain, over any parameter type. -/
noncomputable def returnPresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ returnChain where
  refLists _ t := [[t + 1], [], [0]]
  computable_rows := (Computable.list_cons.comp (Computable.list_cons.comp
    (Computable.succ.comp Computable.snd) (Computable.const [])) (Computable.const [[], [0]])).to₂
  prodEquiv _ _ := Equiv.refl _
  mult_eq _ t p := by
    change returnMult t p = _
    fin_cases p <;> simp [returnMult]

/-- The computable presentation of the chain with doublings, over any parameter type. -/
noncomputable def localPresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ localChain where
  refLists _ t := [[t + 1], [], [t, t], [0]]
  computable_rows := (Computable.list_cons.comp (Computable.list_cons.comp
    (Computable.succ.comp Computable.snd) (Computable.const [])) (Computable.list_cons.comp
      (Computable.const []) (Computable.list_cons.comp (Computable.list_cons.comp Computable.snd
        (Computable.list_cons.comp Computable.snd (Computable.const [])))
          (Computable.const [[0]])))).to₂
  prodEquiv _ _ := Equiv.refl _
  mult_eq _ t p := by
    change localMult t p = _
    fin_cases p <;> simp [localMult, ← Finsupp.single_add]

/-- The fraction codes of the powers of one half with a computable exponent are computable. -/
theorem computable_half_pow {f : α → ℕ} (hf : Computable f) :
    Computable fun x ↦ FracCode.pow (some (1, 1)) (f x) :=
  FracCode.primrec₂_pow.to_comp.comp (Computable.const _) hf

/-- The rows of the return law are computable, for a computable family of event sequences. -/
theorem isComputableRow_returnLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (returnPresentation α).IsComputableRow fun a ↦ (returnLaw (ev a)).rows := by
  let e : α → ℕ → FracCode := fun a t ↦
    bif ev a t then some (1, 1) else FracCode.pow (some (1, 1)) (t + 2)
  let r : ℕ → FracCode := fun t ↦ FracCode.pow (some (1, 1)) (t + 3)
  have he : Computable₂ e := (Computable.cond hev (Computable.const _) (computable_half_pow
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)))).to₂
  have hr : Computable r := computable_half_pow
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3))
  have hev' : ∀ a t, ENNReal.ofFracCode (e a t) = ENNReal.ofReal (finishExit (ev a) t) :=
      fun a t ↦ by
    simp only [e, finishExit]
    cases ev a t
    · simp only [cond_false, Bool.false_eq_true, if_false, ENNReal.ofFracCode_pow_half,
        ofReal_inv_two_pow]
    · simp only [cond_true, if_true]
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
      simp [one_add_one_eq_two]
  have hrv : ∀ t, ENNReal.ofFracCode (r t) = ENNReal.ofReal (returnProb t) := fun t ↦ by
    simp only [r, returnProb, ENNReal.ofFracCode_pow_half, ofReal_inv_two_pow]
  have hy : Computable fun x : α × (ℕ × ℕ) ↦ e x.1 x.2.1 :=
    he.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hry : Computable fun x : α × (ℕ × ℕ) ↦ r x.2.1 :=
    hr.comp (Computable.fst.comp Computable.snd)
  have hd : ∀ k : ℕ, Computable fun x : α × (ℕ × ℕ) ↦ decide (x.2.2 = k) := fun k ↦
    Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const k)
  refine ⟨fun a y ↦ bif decide (y.2 = 0) then
      FracCode.sub (FracCode.sub (FracCode.ofNat 1) (e a y.1)) (r y.1)
    else bif decide (y.2 = 1) then e a y.1 else r y.1,
    (Computable.cond (hd 0) (FracCode.primrec₂_sub.to_comp.comp (FracCode.primrec₂_sub.to_comp.comp
      (Computable.const _) hy) hry) (Computable.cond (hd 1) hy hry)).to₂, fun a t p ↦ ?_⟩
  change ENNReal.ofReal (returnRow (ev a) t p) = _
  fin_cases p
  · change ENNReal.ofReal (1 - finishExit (ev a) t - returnProb t) = ENNReal.ofFracCode
      (FracCode.sub (FracCode.sub (FracCode.ofNat 1) (e a t)) (r t))
    rw [ENNReal.ofFracCode_sub, ENNReal.ofFracCode_sub, hev', hrv,
      ENNReal.ofReal_sub _ (returnProb_pos t).le, ENNReal.ofReal_sub _ (finishExit_nonneg _ t)]
    simp
  · exact (hev' a t).symm
  · exact (hrv t).symm

/-- The rows of the law with doublings are computable, for a computable family of event
sequences. -/
theorem isComputableRow_localLaw {ev : α → ℕ → Bool} (hev : Computable₂ ev) :
    (localPresentation α).IsComputableRow fun a ↦ (localLaw (ev a)).rows := by
  let e : α → ℕ → FracCode := fun a t ↦
    bif ev a t then some (9, 9) else FracCode.pow (some (1, 1)) (t + 3)
  let r : ℕ → FracCode := fun t ↦ FracCode.pow (some (1, 1)) (t + 5)
  have he : Computable₂ e := (Computable.cond hev (Computable.const _) (computable_half_pow
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3)))).to₂
  have hr : Computable r := computable_half_pow
    (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 5))
  have hev' : ∀ a t, ENNReal.ofFracCode (e a t) = ENNReal.ofReal (localDouble (ev a) t) :=
    fun a t ↦ by
    simp only [e, localDouble]
    cases ev a t
    · simp only [cond_false, Bool.false_eq_true, if_false, ENNReal.ofFracCode_pow_half,
        ofReal_inv_two_pow]
    · simp only [cond_true, if_true]
      have := ENNReal.ofReal_natCast_div_natCast 9 (show 0 < 10 by norm_num)
      rw [show ((9, 9) : ℕ × ℕ) = (9, 10 - 1) from rfl, ← this]; norm_num
  have hrv : ∀ t, ENNReal.ofFracCode (r t) = ENNReal.ofReal (localReturn t) := fun t ↦ by
    simp only [r, localReturn, ENNReal.ofFracCode_pow_half, ofReal_inv_two_pow]
  let h : α → ℕ → FracCode := fun a t ↦ FracCode.div (FracCode.sub (FracCode.sub (FracCode.ofNat 1)
    (e a t)) (r t)) (FracCode.ofNat 2)
  have hh : Computable₂ h := (FracCode.primrec₂_div.to_comp.comp (FracCode.primrec₂_sub.to_comp.comp
    (FracCode.primrec₂_sub.to_comp.comp (Computable.const _) he) (hr.comp Computable.snd))
      (Computable.const _)).to₂
  have hhv : ∀ a t, ENNReal.ofFracCode (h a t) =
      ENNReal.ofReal ((1 - localDouble (ev a) t - localReturn t) / 2) := fun a t ↦ by
    simp only [h]
    rw [ENNReal.ofFracCode_div, ENNReal.ofFracCode_sub, ENNReal.ofFracCode_sub, hev', hrv,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_sub _ (localReturn_pos t).le,
      ENNReal.ofReal_sub _ (localDouble_pos _ t).le]
    simp
  have hy : ∀ {g : α → ℕ → FracCode}, Computable₂ g →
      Computable fun x : α × (ℕ × ℕ) ↦ g x.1 x.2.1 := fun hg ↦
    hg.comp Computable.fst (Computable.fst.comp Computable.snd)
  have hd : ∀ k : ℕ, Computable fun x : α × (ℕ × ℕ) ↦ decide (x.2.2 = k) := fun k ↦
    Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const k)
  refine ⟨fun a y ↦ bif decide (y.2 = 2) then e a y.1 else bif decide (y.2 = 3) then r y.1 else
    h a y.1, (Computable.cond (hd 2) (hy he) (Computable.cond (hd 3)
      (hr.comp (Computable.fst.comp Computable.snd)) (hy hh))).to₂, fun a t p ↦ ?_⟩
  change ENNReal.ofReal (localProb (ev a) t p) = _
  fin_cases p
  · exact (hhv a t).symm
  · exact (hhv a t).symm
  · exact (hev' a t).symm
  · exact (hrv t).symm

/-- On the pass/stop chain `R_0` reaches every rule. -/
theorem reach_passStop (n : ℕ) : passStop.Reach 0 n := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨true, by simp⟩

end EventChainWitness

end CountableSkeleton

end PricedGrammars
