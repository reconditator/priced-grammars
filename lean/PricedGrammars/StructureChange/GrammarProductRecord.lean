/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.ChangeRecord
public import PricedGrammars.StructureChange.GrammarProduct
import PricedGrammars.Skeleton.GrammarIsoCompose
import PricedGrammars.StructureChange.StructureChangeInverses

/-!
# Undoing a product: reinstating a factor

Every rule of the product of two grammars is a pair of rules, so, read as a change from the first
factor `G₁`, the product removes every rule of `G₁`. The record of that change is the whole of
`G₁`: its rules, its productions, their references among themselves and their surcharges, with no
reference between a rule of `G₁` and a rule of the product. Reinstating the recorded rules beside
the product and re-rooting at the start of `G₁` (preconditioning there) keeps exactly the rules of
`G₁` reachable from its start, which are all of them for an admissible `G₁`, and returns `G₁`.

## Main results

* `Synchronization.factorRecord` — the record of the first factor, over the product.
* `Synchronization.factorRecord_theory` — when every rule of `G₁` is reachable from its start, some
  record carries `G₁`'s productions, references and surcharges, no reference into or out of the
  product, and reinstating it and re-rooting at the start of `G₁` returns `G₁` up to isomorphism.
* `Synchronization.inl_not_mem_reachSet_reinstate` — no rule of the product is reachable from the
  reinstated start of `G₁`; for any `G₁`, `G₂` and synchronisation, with no reach hypothesis.

## Modeling decisions

* **Re-rooting is preconditioning.** Re-rooting the reinstated skeleton at `s₁` is
  preconditioning it there: the product's rules, unreachable from the reinstated rules
  (`Synchronization.inl_not_mem_reachSet_reinstate`), are dropped.

## Scope

Skeletons only; the charges and pricing are carried by any isomorphism of skeletons and are not
restated here. The product is formed only when it is not refused (the start pair derives), so every
statement takes that proof. That reinstating returns `G₁` is proved when the start of `G₁` reaches
every rule of `G₁`.

## Tags

product of grammars, record, reinstatement, reversibility, isomorphism
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

namespace Synchronization

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂) (s₁ : V₁)
  (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The record of the first factor over the product**: the rules of `G₁` with their productions,
their references among themselves and their surcharges; no production of `G₁` references a rule of
the product, and no production of the product references a rule of `G₁`. Here the product is not
refused. -/
def factorRecord : ChangeRecord.RuleRecord (sy.product s₁ s₂ hr) V₁ where
  Production := G₁.Production
  productionFin := G₁.eFin
  nonempty := fun _ => inferInstance
  multKept := fun _ _ _ => 0
  multDel := G₁.mult
  cost := G₁.cost
  cost_nonneg := G₁.cost_nonneg
  out := fun _ _ _ => 0

/-- From the reinstated start `s₁` of the first factor `G₁`, the reinstated rule of every rule of
`G₁` reachable from `s₁` is reachable. Here the product is not refused. -/
theorem reach_reinstate_inr {R : V₁} (h : G₁.Reach s₁ R) :
    (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)).Reach
      (Sum.inr s₁) (Sum.inr R) := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | @step T S _ q _ hm ih => exact CountFlow.UsedReaches.step ih (q : G₁.Production T) trivial hm

/-- Only reinstated rules of the first factor `G₁` are reachable from its reinstated start `s₁`.
Here the product is not refused. -/
theorem exists_eq_inr_of_reach_reinstate
    {x : sy.ProductRule s₁ s₂ hr ⊕ V₁}
    (h : (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
      (sy.factorRecord s₁ s₂ hr)).Reach (Sum.inr s₁) x) : ∃ R, x = Sum.inr R := by
  induction h with
  | refl => exact ⟨s₁, rfl⟩
  | @step T S _ q _ hm ih =>
    obtain ⟨R, rfl⟩ := ih
    cases S with
    | inl S => exact absurd rfl hm
    | inr S => exact ⟨S, rfl⟩

/-- **The reinstated first factor agrees with `G₁` from its start**: when every rule of `G₁` is
reachable from its start `s₁`, the rules reachable from the reinstated `s₁` are the reinstated rules
of `G₁`, with `G₁`'s productions, references and surcharges. Here the product is not refused. -/
noncomputable def factorAgreement (hpre : G₁.IsPreconditioned s₁) :
    G₁.ReachAgreement
      (ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) (sy.factorRecord s₁ s₂ hr)) s₁
      (Sum.inr s₁)
    where
  ruleEquiv := Equiv.ofBijective
    (fun S => ⟨Sum.inr S.1, sy.reach_reinstate_inr s₁ s₂ hr S.2⟩)
    ⟨fun S S' h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), fun x => by
      obtain ⟨R, hR⟩ := sy.exists_eq_inr_of_reach_reinstate s₁ s₂ hr x.2
      exact ⟨⟨R, hpre R⟩, Subtype.ext hR.symm⟩⟩
  ruleEquiv_root := rfl
  productionEquiv _ := Equiv.refl _
  mult_eq _ _ _ := rfl
  cost_eq _ _ := rfl

/-- **Reinstating the first factor and re-rooting at its start returns it**: when every rule of `G₁`
is reachable from its start `s₁`, some record of `G₁` over the product carries `G₁`'s productions
(through a bijection at each rule), references and surcharges, and no reference between a rule of
`G₁` and a rule of the product, and the reinstated skeleton, preconditioned at the reinstated `s₁`,
is isomorphic to `G₁`. Here the product is not refused. -/
theorem factorRecord_theory (hpre : G₁.IsPreconditioned s₁) :
    ∃ (r : ChangeRecord.RuleRecord (sy.product s₁ s₂ hr) V₁)
        (e : ∀ R, r.Production R ≃ G₁.Production R),
      (∀ (R : V₁) (p : r.Production R) (T : sy.ProductRule s₁ s₂ hr), r.multKept R p T = 0) ∧
      (∀ (T : sy.ProductRule s₁ s₂ hr) (q : (sy.product s₁ s₂ hr).Production T) (R : V₁),
          r.out T q R = 0) ∧
      (∀ (R : V₁) (p : r.Production R) (S : V₁), r.multDel R p S = G₁.mult R (e R p) S) ∧
      (∀ (R : V₁) (p : r.Production R), r.cost R p = G₁.cost R (e R p)) ∧
      Nonempty (GrammarIso.Iso
        ((ChangeRecord.reinstateRules (sy.product s₁ s₂ hr) r).precondition (Sum.inr s₁)) G₁) :=
  ⟨sy.factorRecord s₁ s₂ hr, fun _ => Equiv.refl _, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl,
    ⟨((sy.factorAgreement s₁ s₂ hr hpre).preconditionIso hpre).symm⟩⟩

/-- No rule of the product is reachable from the reinstated start of the first factor `G₁`. Here the
product is not refused. -/
theorem inl_not_mem_reachSet_reinstate {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {G₁ : PricedGrammars.Skeleton V₁}
    {G₂ : PricedGrammars.Skeleton V₂} (sy : G₁.Synchronization G₂) (s₁ : V₁)
    (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂) (T : sy.ProductRule s₁ s₂ hr) :
    Sum.inl T ∉
    (PricedGrammars.ChangeRecord.reinstateRules (sy.product s₁ s₂ hr)
    (sy.factorRecord s₁ s₂ hr)).reachSet (Sum.inr s₁) := fun h => by
  obtain ⟨R, hR⟩ := sy.exists_eq_inr_of_reach_reinstate s₁ s₂ hr ((mem_reachSet _).1 h)
  exact Sum.inl_ne_inr hR

end Synchronization

end Skeleton

end PricedGrammars
