/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EnumeratedPresentation
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.RefutableUniversal
import PricedGrammars.Countable.EnumeratedOfComputablePresentation

/-!
# A charge floor given as a code, and share scale at most one, are refutable by a machine

A charge floor given as a code is a fraction code `q` naming a positive finite rational that is at
most the charge of every production. On a presented family of countable skeletons whose charge is a
computable row, the pairs of a parameter and a code that is NOT a floor code of the charge at that
parameter form a recursively enumerable predicate: a machine reading the code and the presentation
finds a production whose charge lies below the code, or sees that the code names `0` or `∞`, in
finite time whenever the code is wrong. The same holds for the hypothesis "share scale at most one
at every rule" on a computable presentation, where each rule has finitely many productions. Both are
universal statements over a computable test (`REPred.not_forall_of_computable₂`).

## Main definitions

* `CountableSkeleton.IsChargeFloorCode` — a fraction code naming a positive finite point of `[0, ∞]`
  at most the charge of every production: the charge floor given as a code.

## Main results

* `CountableSkeleton.IsChargeFloorCode.hasChargeFloor` — a skeleton with a floor code has a
  charge floor.
* `CountableSkeleton.EnumeratedPresentation.rePred_not_isChargeFloorCode` — on an enumerated
  presentation with the charge a computable row, "the code is not a floor code of the charge",
  as a predicate of the parameter and the code, is recursively enumerable.
* `CountableSkeleton.ComputablePresentation.rePred_not_isChargeFloorCode` — the same on a
  computable presentation.
* `CountableSkeleton.ComputablePresentation.rePred_not_forall_shareScale_le_one` — on a computable
  presentation with the shares a computable row, "the share scale exceeds one at some rule", as a
  predicate of the parameter, is recursively enumerable.

## Modeling decisions

* **The code is part of the input.** The floor code is a second argument of the predicate, beside
  the parameter of the family, so that the statement is about checking a code supplied with the
  grammar, not about finding one.
* **Codes name the values.** The charge and the shares are read through fraction codes
  (`IsComputableRow`); the comparison of two codes is primitive recursive
  (`FracCode.primrec₂_ble`), which is what makes each test computable.
* **The floor code carries its own positivity and finiteness**, as the hypotheses of
  `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp` do; both are decided on the
  code alone.

## Scope

* One-sided: the violation of each hypothesis is recursively enumerable. That the hypothesis
  itself is not recursively enumerable on some presented family is shown for the floor code by
  `CountableSkeleton.HaltingFloorChainWitness.not_rePred_isChargeFloorCode_dropCharge`; for the
  share scale no such witness is given here.
* The share-scale statement is on computable presentations only (finitely many productions per
  rule); on an enumerated presentation the share scale is an infinite sum and its violation is
  not treated here.
* A tail bound given as a code is not treated here.
* No level of the arithmetical hierarchy is named; the statements are about `REPred` only.

## Tags

charge floor, floor code, fraction code, recursively enumerable, computable presentation,
enumerated presentation, share scale, hypothesis given as a code
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*}

/-- **A charge floor given as a code**: a fraction code naming a point of `[0, ∞]` that is
positive, finite and at most the charge of every production. -/
def IsChargeFloorCode (G : CountableSkeleton V) (γ : ∀ R, G.Production R → ℝ≥0) (q : FracCode) :
    Prop :=
  ENNReal.ofFracCode q ≠ 0 ∧ ENNReal.ofFracCode q ≠ ⊤ ∧ ∀ R p, ENNReal.ofFracCode q ≤ γ R p

/-- A skeleton whose charge has a floor code has a charge floor. -/
theorem IsChargeFloorCode.hasChargeFloor {G : CountableSkeleton V}
    {γ : ∀ R, G.Production R → ℝ≥0} {q : FracCode} (h : G.IsChargeFloorCode γ q) :
    G.HasChargeFloor γ := by
  obtain ⟨h0, ht, hle⟩ := h
  refine ⟨(ENNReal.ofFracCode q).toNNReal, ENNReal.toNNReal_pos h0 ht, fun R p ↦ ?_⟩
  exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal ht).trans_le (hle R p))

namespace EnumeratedPresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

/-- **A wrong floor code is refuted in finite time**: on an enumerated presentation with the
charge a computable row, the pairs of a parameter and a fraction code that is not a floor code of
the charge at that parameter form a recursively enumerable predicate. -/
theorem rePred_not_isChargeFloorCode (E : EnumeratedPresentation G)
    {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    REPred fun x : α × FracCode ↦ ¬ (G x.1).IsChargeFloorCode (γ x.1) x.2 := by
  obtain ⟨c, hc, hval'⟩ := hγ
  have hval : ∀ a R p, (γ a R p : ℝ≥0∞) = ENNReal.ofFracCode (c a (R, E.prodEquiv a R p)) :=
    hval'
  let g : (α × FracCode) × (V × ℕ) → Bool := fun y ↦
    !(E.enum y.1.1 y.2).isSome || FracCode.ble y.1.2 (c y.1.1 y.2)
  have hg : Computable g :=
    Primrec.or.to_comp.comp
      (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp
        (E.computable_enum.comp (Computable.fst.comp Computable.fst) Computable.snd)))
      (FracCode.primrec₂_ble.to_comp.comp (Computable.snd.comp Computable.fst)
        (hc.comp (Computable.fst.comp Computable.fst) Computable.snd))
  let f : α × FracCode → Option (V × ℕ) → Bool := fun x o ↦
    FracCode.blt (FracCode.ofNat 0) x.2 && FracCode.blt x.2 none &&
      @Option.casesOn (V × ℕ) (fun _ ↦ Bool) o true fun b ↦ g (x, b)
  have hf : Computable₂ f := by
    have hcase : Computable fun y : (α × FracCode) × Option (V × ℕ) ↦
        @Option.casesOn (V × ℕ) (fun _ ↦ Bool) y.2 true fun b ↦ g (y.1, b) :=
      Computable.option_casesOn (o := fun y : (α × FracCode) × Option (V × ℕ) ↦ y.2)
        Computable.snd (Computable.const true)
        (hg.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
    exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (FracCode.primrec₂_blt.to_comp.comp (Computable.const _) (Computable.snd.comp Computable.fst))
      (FracCode.primrec₂_blt.to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.const none))) hcase).to₂
  refine (REPred.not_forall_of_computable₂ hf).of_eq fun x ↦ not_congr ?_
  obtain ⟨a, q⟩ := x
  have hpos : FracCode.blt (FracCode.ofNat 0) q = true ↔ ENNReal.ofFracCode q ≠ 0 := by
    rw [FracCode.blt_iff, ENNReal.ofFracCode_ofNat, Nat.cast_zero, pos_iff_ne_zero]
  have htop : FracCode.blt q none = true ↔ ENNReal.ofFracCode q ≠ ⊤ := by
    rw [FracCode.blt_iff, ENNReal.ofFracCode_none, lt_top_iff_ne_top]
  have hrow : (∀ b : V × ℕ, g ((a, q), b) = true) ↔
      ∀ R p, ENNReal.ofFracCode q ≤ γ a R p := by
    constructor
    · intro h R p
      have hb := h (R, E.prodEquiv a R p)
      have hs : (E.enum a (R, (E.prodEquiv a R p : ℕ))).isSome = true := (E.prodEquiv a R p).2
      simp only [g, hs, Bool.not_true, Bool.false_or] at hb
      rw [hval a R p]
      exact FracCode.ble_iff.1 hb
    · rintro h ⟨R, k⟩
      by_cases hs : (E.enum a (R, k)).isSome = true
      · have hk := h R ((E.prodEquiv a R).symm ⟨k, hs⟩)
        rw [hval, Equiv.apply_symm_apply] at hk
        simp only [g, hs, Bool.not_true, Bool.false_or]
        exact FracCode.ble_iff.2 hk
      · have hn : E.enum a (R, k) = none := by simpa using hs
        simp [g, hn]
  constructor
  · intro h
    have h0 := h none
    simp only [f, Bool.and_true, Bool.and_eq_true] at h0
    refine ⟨hpos.1 h0.1, htop.1 h0.2, hrow.1 fun b ↦ ?_⟩
    have hb := h (some b)
    simp only [f, Bool.and_eq_true] at hb
    exact hb.2
  · rintro ⟨h0, ht, hle⟩ o
    cases o with
    | none => simp [f, hpos.2 h0, htop.2 ht]
    | some b => simp [f, hpos.2 h0, htop.2 ht, hrow.2 hle b]

end EnumeratedPresentation

namespace ComputablePresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

/-- **A wrong floor code is refuted in finite time on a computable presentation**: with the
charge a computable row, the pairs of a parameter and a fraction code that is not a floor code of
the charge at that parameter form a recursively enumerable predicate. -/
theorem rePred_not_isChargeFloorCode (P : ComputablePresentation G)
    {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    REPred fun x : α × FracCode ↦ ¬ (G x.1).IsChargeFloorCode (γ x.1) x.2 :=
  P.toEnumeratedPresentation.rePred_not_isChargeFloorCode hγ.toEnumeratedPresentation

/-- **Share scale above one is found in finite time**: on a computable presentation with the
shares a computable row, the parameters at which the share scale exceeds one at some rule form a
recursively enumerable predicate. -/
theorem rePred_not_forall_shareScale_le_one (P : ComputablePresentation G)
    {m : ∀ a R, (G a).Production R → ℝ≥0∞} (hm : P.IsComputableRow m) :
    REPred fun a ↦ ¬ ∀ R, (G a).shareScale (m a) R ≤ 1 := by
  obtain ⟨c, hc, hval⟩ := hm
  let s : α → V → FracCode := fun a R ↦
    FracCode.sum ((List.range (P.refLists a R).length).map fun k ↦ c a (R, k))
  have hs : Computable₂ s := by
    have hlen : Computable fun x : α × V ↦ (P.refLists x.1 x.2).length :=
      Primrec.list_length.to_comp.comp (P.computable_rows.comp Computable.fst Computable.snd)
    exact (FracCode.primrec_sum.to_comp.comp (Computable.list_map
      (Primrec.list_range.to_comp.comp hlen)
      (hc.comp (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂)).to₂
  have hf : Computable₂ fun a R ↦ FracCode.ble (s a R) (FracCode.ofNat 1) :=
    (FracCode.primrec₂_ble.to_comp.comp hs (Computable.const _)).to₂
  refine (REPred.not_forall_of_computable₂ hf).of_eq fun a ↦ not_congr (forall_congr' fun R ↦ ?_)
  have hsum : (G a).shareScale (m a) R = ENNReal.ofFracCode (s a R) := by
    rw [shareScale, P.tsum_eq_sum_range (φ := fun k ↦ ENNReal.ofFracCode (c a (R, k)))
      (fun p ↦ hval a R p), ENNReal.ofFracCode_sum, List.map_map]
    rfl
  rw [FracCode.ble_iff, ENNReal.ofFracCode_ofNat, Nat.cast_one, hsum]

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
