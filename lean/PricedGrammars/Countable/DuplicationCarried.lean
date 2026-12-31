/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Duplication
public import PricedGrammars.Countable.FlatLaw

/-!
# The pricing of a duplication at a countable copy set, clause by clause

Duplicate a rule `A` other than the start `s` of a countable skeleton by a countable nonempty copy
set `F` under a copy assignment, and price the duplicate at the charge and shares of `G` carried
through forgetting the copies. Then the pricing is carried whole: every fixed point of `G` composed
with forgetting is a fixed point of the duplicate, the least fixed point of the duplicate is that of
`G` composed with forgetting (every copy `A_j` at `Γ̄(A)`, every other rule at its own value), every
production keeps its production charge and its pricing output at every vector, a copy that no
production references is not reached from the start, and where every rule has finitely many
productions the equal shares of the duplicate are the equal shares of `G` carried to the copies.

## Main results

* `CountableSkeleton.not_mem_reachSet_of_unreferenced` — a rule other than the start that no
  production references lies outside the reach of the start; any countable skeleton.
* `CountableSkeleton.duplicate_pricing_carried` — the clauses above together, for every countable
  skeleton, every charge and all shares, under a copy assignment with at least one copy and the
  start not duplicated; the equal-shares clause where every rule has finitely many productions.

## Modeling decisions

* **The duplicate** is `CountableSkeleton.duplicate` with a copy assignment
  (`CountableSkeleton.IsCopyAssignment`): the references of a production form a multiset, so the
  assignment of occurrences to copies is read as counts. Its start is the uncopied start `Sum.inl
  ⟨s, hs⟩`.
* **Carried pricing.** The charge and shares of the duplicate are those of `G` read through
  forgetting the copies (`fun R' p => γ (forgetCopies A F R') p`); a production of the duplicate is
  the production of `G` it copies.
* **Production charge** is `CountableSkeleton.prodCharge`; the matched pricing
  is stated at every vector `x` composed with forgetting, so it holds at every fixed point and at
  the least one.
* **Pruning** is read as absence from the reach set of the start; the unreferenced copies are not
  removed from the duplicate.
* **Equal shares** are `CountableSkeleton.equalShares` (`1/n_R` at a rule with finitely many
  productions); they exist only where every rule has finitely many productions, so that clause
  carries the instance of finitely many productions at every rule as its hypothesis.

## Scope

Exactness and boundedness of the carried profile are transferred, not established
(`CountableSkeleton.duplicate_pricing`); one rule is duplicated at a time; nothing is said about
cut preservation or a re-based charge. At a rule with infinitely many productions no share profile
is constant on the row (`CountableSkeleton.IsShareProfile.not_forall_eq`), so the equal-shares
clause has no countable-row counterpart.

## Tags

duplication, copy, forgetting copies, matched pricing, equal shares, pruning
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

open SplitGrammar
open Skeleton (forgetCopies)

variable {V : Type*} {G : CountableSkeleton V}

/-- **An unreferenced rule is not reached**: a rule other than the start that no production of the
skeleton references lies outside the reach of the start. -/
theorem not_mem_reachSet_of_unreferenced {s R : V} (hR : R ≠ s)
    (h : ∀ T (q : G.Production T), G.mult T q R = 0) : R ∉ G.reachSet s := by
  intro hr
  rcases Relation.ReflTransGen.cases_tail hr with h' | ⟨T, -, p, hp⟩
  · exact hR h'
  · exact hp (h T p)

variable {A : V} {F : Type*}
  {feat : ∀ R' : SplitRule V A F, G.Production (forgetCopies A F R') → F →₀ ℕ}

/-- **The pricing of a duplication is carried** (duplication × charge, at a countable copy set).
Under a copy assignment with at least one copy and the start `s ≠ A`, at the charge `γ` and shares
`m` of `G` carried to the duplicate: every fixed point `x` of `G` gives the fixed point
`x ∘ forget` of the duplicate; the least fixed point of the duplicate is `Γ̄ ∘ forget`, so every
copy `A_j` is at `Γ̄(A)` and every other rule at its own value; at every vector `x` every
production keeps its production charge and its pricing output (each copy prices `A`'s row); a rule
of the duplicate other than the start that no production references is not reached from the
start; and where every rule has finitely many productions the equal shares of the duplicate are
those of `G` carried to the copies. Any countable skeleton, any charge, any shares. -/
theorem duplicate_pricing_carried [Nonempty F] (hf : G.IsCopyAssignment A F feat) {s : V}
    (hs : s ≠ A) (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    (∀ x : V → ℝ≥0∞, G.chargedPhiAtShares γ m x = x →
      (G.duplicate A F feat).chargedPhiAtShares (fun R' p => γ (forgetCopies A F R') p)
          (fun R' p => m (forgetCopies A F R') p) (x ∘ forgetCopies A F) =
        x ∘ forgetCopies A F) ∧
    (G.duplicate A F feat).chargedLfp (fun R' p => γ (forgetCopies A F R') p)
        (fun R' p => m (forgetCopies A F R') p) =
      G.chargedLfp γ m ∘ forgetCopies A F ∧
    (∀ j : F, (G.duplicate A F feat).chargedLfp
        (fun R' p => γ (forgetCopies A F R') p) (fun R' p => m (forgetCopies A F R') p)
        (Sum.inr j) = G.chargedLfp γ m A) ∧
    (∀ R : {v : V // v ≠ A}, (G.duplicate A F feat).chargedLfp
        (fun R' p => γ (forgetCopies A F R') p) (fun R' p => m (forgetCopies A F R') p)
        (Sum.inl R) = G.chargedLfp γ m R.1) ∧
    (∀ (x : V → ℝ≥0∞) (R' : SplitRule V A F) (p : (G.duplicate A F feat).Production R'),
      (G.duplicate A F feat).prodCharge (fun R' p => γ (forgetCopies A F R') p)
          (x ∘ forgetCopies A F) p =
        G.prodCharge γ x p) ∧
    (∀ (x : V → ℝ≥0∞) (R' : SplitRule V A F) (p : (G.duplicate A F feat).Production R'),
      (G.duplicate A F feat).pricingOutput (fun R' p => γ (forgetCopies A F R') p)
          (fun R' p => m (forgetCopies A F R') p) (x ∘ forgetCopies A F) R' p =
        G.pricingOutput γ m x (forgetCopies A F R') p) ∧
    (∀ R' : SplitRule V A F, R' ≠ Sum.inl ⟨s, hs⟩ →
      (∀ T' (q : (G.duplicate A F feat).Production T'), (G.duplicate A F feat).mult T' q R' = 0) →
        R' ∉ (G.duplicate A F feat).reachSet (Sum.inl ⟨s, hs⟩)) ∧
    ∀ [∀ R, Fintype (G.Production R)],
      (G.duplicate A F feat).equalShares = fun R' p => G.equalShares (forgetCopies A F R') p := by
  obtain ⟨hΦ, hS, -⟩ := duplicate_pricing hf γ m
  have hP : ∀ (x : V → ℝ≥0∞) (R' : SplitRule V A F) (p : (G.duplicate A F feat).Production R'),
      (G.duplicate A F feat).prodCharge (fun R' p => γ (forgetCopies A F R') p)
          (x ∘ forgetCopies A F) p = G.prodCharge γ x p := by
    intro x R' p
    rw [CountableSkeleton.prodCharge_comp, prodCharge_eq_tsum,
      mapDomain_forgetCopies_duplicate_mult hf]
  refine ⟨fun x hx => by rw [hΦ x, hx], hS, fun j => by rw [hS]; rfl,
    fun R => by rw [hS]; rfl, hP, fun x R' p => ?_,
    fun R' hR' h => not_mem_reachSet_of_unreferenced hR' h, rfl⟩
  rw [pricingOutput_apply, pricingOutput_apply, hP]
  rfl

end CountableSkeleton

end PricedGrammars
