/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ChainComputablePresentation
public import PricedGrammars.Witness.CountableEventChainWitness
public import PricedGrammars.Witness.CountableHaltingChainWitness
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Computability.Halting
import PricedGrammars.Classical.Computability.PrimrecElementary
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# Witness: computable presentations of the code chains, the pass/stop chains and one rule

Several witness chains are presented computably, as families over their parameter: the code
chains and the binary code chains over the codes of partial recursive functions, the pass/stop
chain with the event shares over a computable family of event sequences, the pass/stop chains with
any number of references in the pass production, and the one-rule skeleton `R → a`. On these
presentations the module records three facts about computing with a presented skeleton.

Productivity of a rule is recursively enumerable on every computable presentation
(`CountableSkeleton.ComputablePresentation.rePred_isProductive`); on the presented code chains it is
not computable as a predicate of the code, and neither is the finiteness of the solved charge,
although the solved charges are a computable family of points of `[0, ∞]`. On `R → a` at share one
the solved charge is the charge, so it is computable exactly when the charge is. On the pass/stop
chain with `bs ≥ 1` references in the pass production, at the equal shares, the pass at `R_n`
charged `c^{-n}` and `a` charged `1` for a `c > 2bs` named by a fraction code (a charge with no
floor: `CountableSkeleton.SolvedChargeContinuumWitness.not_hasChargeFloor`), the iterates of the
charged operator from infinity are computable fractions whose infimum at `R_0` is strictly above the
solved charge, and so is the infimum of the iterates from the structural bound.

## Main definitions

All in the witness namespace `PricedGrammars.CountableSkeleton.ComputablePresentationWitness`.

* `codeChainComputablePresentation`, `binaryCodeChainComputablePresentation`,
  `passStopComputablePresentation`, `passChainComputablePresentation`,
  `terminalRuleComputablePresentation` — the presentations of the code chains, the binary code
  chains, the pass/stop chain, the pass/stop chains with any number of references in the pass
  production and `R → a`.
* `binaryProdEquiv` — the productions of a rule of the binary code chain as positions.
* `terminalRule` — the one-rule skeleton `R → a`.

## Main results

* `isProductive_codeChain_re_not_computable` — on the code chains at an input `n`, the pairs of a
  code and a productive rule are recursively enumerable, and at every level the predicate
  "`R_k` is productive" of the code is not computable.
* `isComputable_chargedLfp_codeChain`, `chargedLfp_codeChain_eq_top_iff`,
  `not_computablePred_chargedLfp_codeChain_ne_top` — at the unit charge and share one
  the solved charges of the code chains are a computable family of points of `[0, ∞]`, infinite
  exactly when the code does not halt; finiteness of the solved charge at a level is not a
  computable predicate of the code.
* `isComputableRow_binaryLaw` — the rows of the binary law are a computable row of the presented
  binary code chains.
* `computable₂_stretch`, `isComputableRow_eventShares` — for a computable family of event
  sequences the stretch sequences are computable and the event shares are a computable row of
  the presented pass/stop chain.
* `chargedLfp_terminalRule`, `isComputable_chargedLfp_terminalRule_iff` (with
  `isLowerSemicomputable_chargedLfp_terminalRule_iff` and
  `isUpperSemicomputable_chargedLfp_terminalRule_iff`) — on `R → a` at share one the
  solved charge is the charge, for every charge in `ℝ≥0`; over a coded parameter the family of
  solved charges is computable exactly when the family of charges is.
* `isComputableRow_passCharge`, `isComputableRow_halfShares`,
  `exists_computable_iterates_chargedLfp_lt_iInf` — on the pass/stop chain with `bs ≥ 1` references
  in the pass production at the equal shares, the pass of `R_n` charged `c^{-n}` and `a` charged
  `1`, `c > 2bs` named by a fraction code: the iterates at `R_0` from zero and from infinity are
  named by computable fraction codes, the supremum of the first is the solved charge at `R_0`, and
  the infimum of the second is strictly above it.
* `chargedLfp_lt_iInf_iterate_structuralBound` — on the same chain at the same charge and shares
  (`c > 2bs`; no fraction code needed), the infimum at `R_0` of the iterates from the structural
  bound is strictly above the solved charge: the charge floor cannot be dropped from the
  convergence of the iterates from the structural bound.

## Modeling decisions

* **Families.** A presentation is a presentation of a family
  (`CountableSkeleton.ComputablePresentation`); the code chains are presented over the codes at
  a fixed input, the pass/stop chains over the number of references, and a single skeleton as a
  constant family over any coded parameter. Every chain is presented through
  `CountableSkeleton.chainComputablePresentation`.
* **Positions.** In every chain presented here the terminal production `a` is at position `0`
  and the pass at position `1`; the code chain has its one production at position `0`.
* **Rows are read.** The charges, shares and law rows are the ones the witness modules define
  (`CountableSkeleton.SolvedChargeContinuumWitness.passCharge`,
  `CountableSkeleton.EventChainWitness.eventShares`,
  `CountableSkeleton.HaltingChainWitness.binaryLaw`); the module shows that fraction codes name
  their values and forms no row from another.

## Scope

This module is a witness: hand-built chain grammars and a one-rule grammar; nothing here is a
result about every admissible grammar.

* The "not computable" statements about the code chains are those of
  `CountableSkeleton.HaltingChainWitness.codeChain_gate_undecidable`: at each level, as a
  predicate of the code. No completeness at a level of the arithmetical hierarchy is stated.
* On `R → a` the equivalence transports computability between the charge and the solved charge;
  no charge that is not a computable real is constructed there.
* For the chain charged `c^{-n}` the statement is about the two approximating sequences: whether
  its solved charge at `R_0` is a computable real is not decided here.
* The finishing probability of the binary law is not treated here.

## Tags

witness, countable skeleton, chain grammar, computable presentation, computable real, halting
problem, solved charge, charge floor
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

open Nat.Partrec

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentationWitness

open HaltingChainWitness

/-! ### The code chain -/

/-- **The computable presentation of the code chains** at input `n`, as a family over the codes:
the one reference list of `R_k` lists `R_{k+1}` once before the code halts within `k` steps and is
empty after. -/
def codeChainComputablePresentation (n : ℕ) :
    ComputablePresentation fun c : Code ↦ codeChain c n :=
  chainComputablePresentation (Pr := fun _ _ ↦ Unit) (k := fun c k _ ↦ codeRefs c n k)
    (len := fun _ _ ↦ 1) (refs := fun c q ↦ codeRefs c n q.1) (Computable.const 1).to₂
    ((primrec_codeRefs n).to_comp.comp
      (Computable.fst.pair (Computable.fst.comp Computable.snd))).to₂
    (fun _ _ ↦ Equiv.ofUnique Unit (Fin 1)) fun _ _ _ ↦ rfl

/-- **Productivity on the presented code chains is recursively enumerable and not computable**:
at input `n`, the pairs of a code and a productive rule form a recursively enumerable predicate,
and at every level `k` the predicate "`R_k` is productive" of the code is not computable. -/
theorem isProductive_codeChain_re_not_computable (n : ℕ) :
    REPred (fun q : Code × ℕ ↦ (codeChain q.1 n).IsProductive q.2) ∧
      ∀ k, ¬ ComputablePred fun c ↦ (codeChain c n).IsProductive k :=
  ⟨(codeChainComputablePresentation n).rePred_isProductive,
    fun k ↦ (codeChain_gate_undecidable n k).1⟩

/-- On the code chain at the unit charge and share one, the solved charge of a rule is infinite
exactly when the code does not halt. -/
theorem chargedLfp_codeChain_eq_top_iff (c : Code) (n k : ℕ) :
    (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k = ⊤ ↔
      ¬ (c.eval n).Dom := by
  rw [chargedLfp_eq_top_iff_not_isProductive
    (fun _ _ ↦ ⟨one_pos, ENNReal.one_ne_top⟩) hasChargeFloor_unitCharge
    (fun R ↦ by simp [shareScale]), isProductive_codeChain_iff]

/-- **The solved charges of the code chains are a computable family of points of `[0, ∞]`**, at
the unit charge and share one, jointly in the code and the rule. -/
theorem isComputable_chargedLfp_codeChain (n : ℕ) :
    ENNReal.IsComputable fun q : Code × ℕ ↦
      (codeChain q.1 n).chargedLfp (codeChain q.1 n).unitCharge (fun _ _ ↦ 1) q.2 :=
  (codeChainComputablePresentation n).isComputable_chargedLfp
    (γ := fun c ↦ (codeChain c n).unitCharge) (m := fun _ _ _ ↦ 1)
    (codeChainComputablePresentation n).isComputableRow_unitCharge
    ⟨fun _ _ ↦ FracCode.ofNat 1, (Computable.const _).to₂, fun _ _ _ ↦ by simp⟩
    (fun _ _ _ ↦ ⟨one_pos, ENNReal.one_ne_top⟩) (fun _ ↦ hasChargeFloor_unitCharge)
    fun c R ↦ by simp [shareScale]

/-- **Finiteness of a computable solved charge is not computable**: on the code chains at the
unit charge and share one, at every level `k` the predicate "the solved charge of `R_k` is
finite" of the code is not computable. -/
theorem not_computablePred_chargedLfp_codeChain_ne_top (n k : ℕ) :
    ¬ ComputablePred fun c ↦
      (codeChain c n).chargedLfp (codeChain c n).unitCharge (fun _ _ ↦ 1) k ≠ ⊤ := by
  have h : (fun c ↦ (codeChain c n).chargedLfp (codeChain c n).unitCharge
      (fun _ _ ↦ 1) k ≠ ⊤) = fun c ↦ (c.eval n).Dom :=
    funext fun c ↦ propext (by rw [Ne, chargedLfp_codeChain_eq_top_iff, not_not])
  rw [h]
  exact ComputablePred.halting_problem n

/-! ### The binary code chain and its law -/

/-- The productions of `R_k` in the binary code chain are the positions below the number of
references of `R_k` in the code chain plus one: `a` at position `0` and, before halting, the
binary production at position `1`. -/
def binaryProdEquiv (c : Code) (n k : ℕ) : BinaryProd c n k ≃ Fin (codeRefs c n k + 1) where
  toFun p := ⟨p.1.toNat, by
    obtain ⟨b, hb⟩ := p
    cases b
    · exact Nat.succ_pos _
    · have h : halted c n k = false := by
        cases h : halted c n k
        · rfl
        · exact absurd (hb h) (by simp)
      simp [codeRefs, h]⟩
  invFun i := ⟨decide (i.1 = 1), fun h ↦ by
    have := i.2
    simp_all [codeRefs]⟩
  left_inv p := by
    obtain ⟨b, hb⟩ := p
    cases b <;> rfl
  right_inv i := by
    have h2 : codeRefs c n k ≤ 1 := by unfold codeRefs; cases halted c n k <;> simp
    apply Fin.ext
    rcases i with ⟨_ | _ | i, hi⟩
    · rfl
    · rfl
    · omega

/-- **The computable presentation of the binary code chains** at input `n`, as a family over the
codes. -/
def binaryCodeChainComputablePresentation (n : ℕ) :
    ComputablePresentation fun c : Code ↦ binaryCodeChain c n :=
  chainComputablePresentation (Pr := fun c ↦ BinaryProd c n) (k := fun c ↦ binaryRefs c n)
    (len := fun c k ↦ codeRefs c n k + 1) (refs := fun _ q ↦ 2 * q.2)
    (Computable.succ.comp (primrec_codeRefs n).to_comp).to₂
    (Primrec.nat_double.to_comp.comp (Computable.snd.comp Computable.snd)).to₂
    (fun c k ↦ binaryProdEquiv c n k) fun c k p ↦ by
      obtain ⟨b, hb⟩ := p
      cases b <;> rfl

/-- **The rows of the binary law are a computable row** of the presented binary code chains:
the law's probability at every production is named by a fraction code computable in the code,
the rule and the position. -/
theorem isComputableRow_binaryLaw (n : ℕ) :
    (binaryCodeChainComputablePresentation n).IsComputableRow
      fun c k p ↦ (binaryLaw c n).rows k p := by
  refine ⟨fun c q ↦ if codeRefs c n q.1 = 0 then FracCode.ofNat 1
    else if q.2 = 1 then some (3, 3) else some (1, 3), ?_, fun c k p ↦ ?_⟩
  · exact (Primrec.ite (Primrec.eq.comp ((primrec_codeRefs n).comp
      (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))) (Primrec.const 0)) (Primrec.const _)
      (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
        (Primrec.const _) (Primrec.const _))).to_comp.to₂
  · obtain ⟨b, hb⟩ := p
    change (bif halted c n k then 1 else bif b then 3 / 4 else 1 / 4) = ENNReal.ofFracCode
      (if codeRefs c n k = 0 then FracCode.ofNat 1 else if b.toNat = 1 then some (3, 3)
      else some (1, 3))
    unfold codeRefs
    cases halted c n k <;> cases b <;> simp <;> norm_num

/-! ### The pass/stop chain and the event shares -/


open EventChainWitness

/-- **The computable presentation of the pass/stop chain** `R_n → a | ⟨R_{n+1}⟩`, as a constant
family over any coded parameter: `a` at position `0`, the pass at position `1`. -/
def passStopComputablePresentation (α : Type*) [Primcodable α] :
    ComputablePresentation fun _ : α ↦ passStop :=
  chainComputablePresentation (Pr := fun _ _ ↦ Bool) (k := fun _ _ b ↦ b.toNat)
    (len := fun _ _ ↦ 2) (refs := fun _ q ↦ q.2) (Computable.const 2).to₂
    (Computable.snd.comp Computable.snd).to₂ (fun _ _ ↦ finTwoEquiv.symm) fun _ _ b ↦ by
      cases b <;> rfl

/-- **The stretch sequence of a computable family of event sequences is computable**, jointly in
the parameter and the stage. -/
theorem computable₂_stretch {α : Type*} [Primcodable α] {ev : α → ℕ → Bool}
    (hev : Computable₂ ev) : Computable₂ fun a n ↦ stretch (ev a) n := by
  have hlog : Computable fun q : α × ℕ ↦ Nat.log 2 q.2 :=
    Primrec.nat_log_two.to_comp.comp Computable.snd
  have hc : Computable fun q : α × ℕ ↦
      (decide (q.2 = 2 ^ Nat.log 2 q.2) && !ev q.1 (Nat.log 2 q.2 - 1)) :=
    Primrec.and.to_comp.comp
      (Primrec.eq.decide.to_comp.comp Computable.snd (Primrec.nat_two_pow.to_comp.comp hlog))
      (Primrec.not.to_comp.comp (hev.comp Computable.fst
        (Primrec.nat_sub.to_comp.comp hlog (Computable.const 1))))
  have hstep : Computable₂ fun (a : α) (v : ℕ) ↦ stretchStep (ev a) v :=
    (Computable.cond hc (Primrec.nat_double.to_comp.comp Computable.snd)
      (Computable.succ.comp Computable.snd)).of_eq fun q ↦ by
        unfold stretchStep
        by_cases h : q.2 = 2 ^ Nat.log 2 q.2
        · cases he : ev q.1 (Nat.log 2 q.2 - 1) <;> simp [eq_true h, he]
        · simp [h]
  exact (Computable.nat_rec Computable.snd (Computable.const 2)
    (hstep.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun q ↦ by
        obtain ⟨a, n⟩ := q
        induction n with
        | zero => rfl
        | succ n ih => exact congrArg (stretchStep (ev a)) ih

/-- **The event shares of a computable family of event sequences are a computable row** of the
presented pass/stop chain, jointly in the parameter. -/
theorem isComputableRow_eventShares {α : Type*} [Primcodable α] {ev : α → ℕ → Bool}
    (hev : Computable₂ ev) :
    (passStopComputablePresentation α).IsComputableRow fun a n b ↦ eventShares (ev a) n b := by
  have hS := computable₂_stretch hev
  have h0 : Computable fun x : α × ℕ × ℕ ↦ stretch (ev x.1) x.2.1 :=
    hS.comp Computable.fst (Computable.fst.comp Computable.snd)
  have h1 : Computable fun x : α × ℕ × ℕ ↦ stretch (ev x.1) (x.2.1 + 1) :=
    hS.comp Computable.fst (Computable.succ.comp (Computable.fst.comp Computable.snd))
  refine ⟨fun a q ↦ some (bif decide (q.2 = 0) then 1 + stretch (ev a) (q.1 + 1) -
      stretch (ev a) q.1 else (stretch (ev a) q.1 - 1) * (stretch (ev a) (q.1 + 1) + 1),
      stretch (ev a) q.1 * stretch (ev a) (q.1 + 1) - 1), ?_, fun a n b ↦ ?_⟩
  · exact (Computable.option_some.comp ((Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Primrec.nat_sub.to_comp.comp (Primrec.nat_add.to_comp.comp (Computable.const 1) h1) h0)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_sub.to_comp.comp h0 (Computable.const 1))
        (Computable.succ.comp h1))).pair
      (Primrec.nat_sub.to_comp.comp (Primrec.nat_mul.to_comp.comp h0 h1)
        (Computable.const 1)))).to₂
  · have hs := two_le_stretch (ev a) n
    have hs' := two_le_stretch (ev a) (n + 1)
    have hlt := stretch_lt_stretch_succ (ev a) n
    have hD : 0 < stretch (ev a) n * stretch (ev a) (n + 1) := by positivity
    cases b
    · change eventShares (ev a) n false = ENNReal.ofFracCode (some
        (1 + stretch (ev a) (n + 1) - stretch (ev a) n,
          stretch (ev a) n * stretch (ev a) (n + 1) - 1))
      rw [eventShares_false, ← ENNReal.ofReal_natCast_div_natCast _ hD]
      push_cast [Nat.cast_sub (show stretch (ev a) n ≤ 1 + stretch (ev a) (n + 1) by omega)]
      rfl
    · change eventShares (ev a) n true = ENNReal.ofFracCode (some
        ((stretch (ev a) n - 1) * (stretch (ev a) (n + 1) + 1),
          stretch (ev a) n * stretch (ev a) (n + 1) - 1))
      rw [eventShares_true, ← ENNReal.ofReal_natCast_div_natCast _ hD]
      push_cast [Nat.cast_sub (show 1 ≤ stretch (ev a) n by omega)]
      rfl

/-! ### One rule with one terminal production: the solved charge is the charge -/

/-- **The one-rule skeleton `R → a`**: one rule with one production, which references no rule. -/
abbrev terminalRule : CountableSkeleton Unit where
  Production _ := Unit
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

/-- **The computable presentation of `R → a`**, as a constant family over any coded parameter:
one reference list, the empty list. -/
def terminalRuleComputablePresentation (ι : Type*) [Primcodable ι] :
    ComputablePresentation fun _ : ι ↦ terminalRule where
  refLists _ _ := [[]]
  computable_rows := (Computable.const _).to₂
  prodEquiv _ _ := Equiv.ofUnique Unit (Fin 1)
  mult_eq _ _ _ := rfl

/-- **On `R → a` at share one the solved charge is the charge**, whatever the charge. -/
theorem chargedLfp_terminalRule (c : ℝ≥0) :
    terminalRule.chargedLfp (fun _ _ ↦ c) (fun _ _ ↦ 1) () = c := by
  rw [← chargedPhiAtShares_chargedLfp, chargedPhiAtShares_apply]
  simp [prodCharge]

/-- The solved charges of `R → a` at share one, over a family of charges, are the charges. -/
theorem chargedLfp_terminalRule_family {ι : Type*} (c : ι → ℝ≥0) :
    (fun q : ι × Unit ↦ terminalRule.chargedLfp (fun _ _ ↦ c q.1) (fun _ _ ↦ 1) q.2) =
      fun q ↦ (c q.1 : ℝ≥0∞) :=
  funext fun q ↦ chargedLfp_terminalRule (c q.1)

section TerminalRule

variable {ι : Type*} [Primcodable ι] (c : ι → ℝ≥0)

/-- **On `R → a` the solved charge is lower semicomputable exactly when the charge is**, for a
family of charges over a coded parameter, at share one. -/
theorem isLowerSemicomputable_chargedLfp_terminalRule_iff :
    ENNReal.IsLowerSemicomputable (fun q : ι × Unit ↦
      terminalRule.chargedLfp (fun _ _ ↦ c q.1) (fun _ _ ↦ 1) q.2) ↔
      ENNReal.IsLowerSemicomputable fun i ↦ (c i : ℝ≥0∞) := by
  rw [chargedLfp_terminalRule_family]
  exact ⟨fun h ↦ h.comp (Computable.id.pair (Computable.const ())),
    fun h ↦ h.comp Computable.fst⟩

/-- **On `R → a` the solved charge is upper semicomputable exactly when the charge is**, for a
family of charges over a coded parameter, at share one. -/
theorem isUpperSemicomputable_chargedLfp_terminalRule_iff :
    ENNReal.IsUpperSemicomputable (fun q : ι × Unit ↦
      terminalRule.chargedLfp (fun _ _ ↦ c q.1) (fun _ _ ↦ 1) q.2) ↔
      ENNReal.IsUpperSemicomputable fun i ↦ (c i : ℝ≥0∞) := by
  rw [chargedLfp_terminalRule_family]
  exact ⟨fun h ↦ h.comp (Computable.id.pair (Computable.const ())),
    fun h ↦ h.comp Computable.fst⟩

/-- **On `R → a` the solved charge is computable exactly when the charge is**, for a family of
charges over a coded parameter, at share one: a family of charges that is not computable gives
a family of solved charges that is not. The skeleton is presented by
`terminalRuleComputablePresentation`. -/
theorem isComputable_chargedLfp_terminalRule_iff :
    ENNReal.IsComputable (fun q : ι × Unit ↦
      terminalRule.chargedLfp (fun _ _ ↦ c q.1) (fun _ _ ↦ 1) q.2) ↔
      ENNReal.IsComputable fun i ↦ (c i : ℝ≥0∞) :=
  and_congr (isLowerSemicomputable_chargedLfp_terminalRule_iff c)
    (isUpperSemicomputable_chargedLfp_terminalRule_iff c)

end TerminalRule

/-! ### The pass/stop chain with no charge floor -/

open SolvedChargeContinuumWitness

/-- **The computable presentation of the pass/stop chains** `R_n → a | ⟨R_{n+1}⟩^{bs}`, as a
family over the number of references `bs`: `a` at position `0`, the pass at position `1`. -/
def passChainComputablePresentation : ComputablePresentation fun bs : ℕ ↦ passChain bs :=
  chainComputablePresentation (Pr := fun _ _ ↦ Bool) (k := fun bs _ b ↦ bs * b.toNat)
    (len := fun _ _ ↦ 2) (refs := fun bs q ↦ bs * q.2) (Computable.const 2).to₂
    (Primrec.nat_mul.to_comp.comp Computable.fst (Computable.snd.comp Computable.snd)).to₂
    (fun _ _ ↦ finTwoEquiv.symm) fun _ _ b ↦ by cases b <;> rfl

/-- **The charge `c^{-n}` on the pass of `R_n` is a computable row** of the presented pass/stop
chains, when the base `c ≠ 0` is named by a fraction code. The row charges `a` by `1`. -/
theorem isComputableRow_passCharge {c : ℝ≥0} {q : FracCode} (hc : c ≠ 0)
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) :
    passChainComputablePresentation.IsComputableRow
      fun _ n b ↦ (passCharge c n b : ℝ≥0∞) := by
  refine ⟨fun _ p ↦ bif decide (p.2 = 0) then FracCode.ofNat 1 else FracCode.pow (FracCode.inv q)
    p.1, ?_, fun bs n b ↦ ?_⟩
  · exact (Computable.cond
      (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
      (Computable.const _) (FracCode.primrec₂_pow.to_comp.comp (Computable.const _)
        (Computable.fst.comp Computable.snd))).to₂
  · cases b
    · change ((passCharge c n false : ℝ≥0) : ℝ≥0∞) = ENNReal.ofFracCode (FracCode.ofNat 1)
      simp [passCharge]
    · change ((passCharge c n true : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofFracCode (FracCode.pow (FracCode.inv q) n)
      rw [ENNReal.ofFracCode_pow, ENNReal.ofFracCode_inv, ← hq, ← ENNReal.coe_inv hc,
        ← ENNReal.coe_pow]
      simp [passCharge]

/-- **The equal shares are a computable row** of the presented pass/stop chains. -/
theorem isComputableRow_halfShares :
    passChainComputablePresentation.IsComputableRow fun _ ↦ halfShares :=
  ⟨fun _ _ ↦ some (1, 1), (Computable.const _).to₂, fun _ _ _ ↦ by
    simp [halfShares, one_add_one_eq_two]⟩

/-- **Without a charge floor the iterates from infinity stop above the solved charge**: on the
pass/stop chain with `bs ≥ 1` references in the pass production at the equal shares, with the pass
of `R_n` charged `c^{-n}` and `a` charged `1`, for a `c > 2bs` named by a fraction code, the
iterates of the charged operator at `R_0` from zero and from infinity are named by computable
fraction codes; the supremum of the first is the solved charge at `R_0`, and the infimum of the
second is strictly above it. The iterates from infinity tend to the greatest fixed point
(`CountableSkeleton.tendsto_iterate_top_gfp`). -/
theorem exists_computable_iterates_chargedLfp_lt_iInf {c : ℝ≥0} {bs : ℕ} {q : FracCode}
    (hq : (c : ℝ≥0∞) = ENNReal.ofFracCode q) (hc : 2 * bs < c) (hbs : bs ≠ 0) :
    ∃ lo hi : ℕ → FracCode, Computable lo ∧ Computable hi ∧
      (∀ j, ENNReal.ofFracCode (lo j) =
        ((passChain bs).chargedPhiAtShares (passCharge c) halfShares)^[j] 0 0) ∧
      (∀ j, ENNReal.ofFracCode (hi j) =
        ((passChain bs).chargedPhiAtShares (passCharge c) halfShares)^[j] ⊤ 0) ∧
      ⨆ j, ENNReal.ofFracCode (lo j) =
        (passChain bs).chargedLfp (passCharge c) halfShares 0 ∧
      (passChain bs).chargedLfp (passCharge c) halfShares 0 <
        ⨅ j, ENNReal.ofFracCode (hi j) := by
  have hc0 : c ≠ 0 := by rintro rfl; exact absurd hc (by simp)
  obtain ⟨lo, hlo, hloval⟩ := passChainComputablePresentation.exists_computable_iterate_zero
    (isComputableRow_passCharge hc0 hq) isComputableRow_halfShares
  obtain ⟨hi, hhi, hhival⟩ := passChainComputablePresentation.exists_computable_iterate_top
    (isComputableRow_passCharge hc0 hq) isComputableRow_halfShares
  have hpair : Computable fun j : ℕ ↦ (j, 0) := Computable.id.pair (Computable.const 0)
  refine ⟨fun j ↦ lo bs (j, 0), fun j ↦ hi bs (j, 0), hlo.comp (Computable.const bs) hpair,
    hhi.comp (Computable.const bs) hpair, fun j ↦ hloval bs j 0, fun j ↦ hhival bs j 0, ?_, ?_⟩
  · rw [chargedLfp_eq_iSup_iterate (hasPositiveRuleFloor hc0), iSup_apply]
    exact iSup_congr fun j ↦ hloval bs j 0
  · have h := chargedLfp_zero_lt_gfp_zero hc hbs
    rw [gfp_eq_iInf_iterate_top, iInf_apply] at h
    exact h.trans_eq (iInf_congr fun j ↦ (hhival bs j 0).symm)

/-- **Without a charge floor the iterates from the structural bound stop above the solved charge**:
on the pass/stop chain with `bs ≥ 1` references in the pass production at the equal shares, with the
pass of `R_n` charged `c^{-n}` and `a` charged `1`, for a `c > 2bs`, the infimum at `R_0` of the
iterates of the charged operator from the structural bound lies strictly above the solved charge at
`R_0`. The greatest fixed point lies below the structural bound, hence below every iterate from it,
and strictly above the solved charge at `R_0`. -/
theorem chargedLfp_lt_iInf_iterate_structuralBound {c : ℝ≥0} {bs : ℕ} (hc : 2 * bs < c)
    (hbs : bs ≠ 0) :
    (passChain bs).chargedLfp (passCharge c) halfShares 0 <
      ⨅ j, ((passChain bs).chargedPhiAtShares (passCharge c) halfShares)^[j]
        ((passChain bs).structuralBound (passCharge c) halfShares) 0 := by
  have hle := gfp_le_structuralBound (passCharge c) (isShareProfile_halfShares (bs := bs)).1
  refine (chargedLfp_zero_lt_gfp_zero hc hbs).trans_le (le_iInf fun j => ?_)
  exact (congrFun (Function.iterate_fixed
    ((passChain bs).chargedPhiAtShares (passCharge c) halfShares).map_gfp j) 0).symm.trans_le
    (((passChain bs).chargedPhiAtShares (passCharge c) halfShares).monotone.iterate j hle 0)

end ComputablePresentationWitness

end CountableSkeleton

end PricedGrammars
