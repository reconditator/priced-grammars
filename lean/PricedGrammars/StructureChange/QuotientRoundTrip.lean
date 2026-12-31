/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.QuotientGrammar
public import PricedGrammars.StructureChange.SplitGrammar

/-!
# The production clause of the split-then-merge round trip

Refining a grammar along a reference labelling and then fusing every copy of a rule back into one
returns a grammar whose productions at a rule are the multiplicity rows of that rule's productions.
So the rule's productions correspond one to one with the quotient's, provided two things: every
rule keeps at least one copy, and no two productions of one rule carry the same multiplicity row.

## Main definitions

* `GrammarIso.multRow` — the multiplicity row of a production.
* `GrammarIso.refineQuotEmap` — the bijection between a rule's productions and the quotient's
  productions at that rule, in the round trip.

## Main results

* `GrammarIso.quotMult_refine` — the blockwise right-hand side of a refined production is the
  multiplicity row of the production it refines.
* `GrammarIso.quotMults_refine` — hence the quotient's production list at a rule that keeps a
  copy is the list of that rule's multiplicity rows.
* `GrammarIso.multRow_mem_quotMults`, `GrammarIso.refineQuotEmap_val` — when every rule keeps a
  copy, the multiplicity row of a rule's production is a production of the quotient at that rule;
  when moreover no two productions of one rule share a row, `refineQuotEmap` sends a production to
  its row.

## Modeling decisions

* **Productions are read through their multiplicity rows**: the quotient keeps one production per
  distinct row, so separation of the rows is a genuine hypothesis, not an artifact — productions
  differing only in data the multiplicity row does not record become one production of the
  quotient.

## Scope

Only the production clause of the round trip is proved: the bijection `refineQuotEmap` at each
rule, when every rule keeps at least one copy and no two productions of one rule share a
multiplicity row. No isomorphism between the quotient of a refinement and the original grammar
(`GrammarIso.Iso`) is constructed here. Charges are not compared (the quotient has cost `0`), and
no law on derivations is transported here.

## Tags

refinement, quotient, round trip, multiplicity row
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarIso

open PricedGrammars PricedGrammars.Skeleton
open PricedGrammars.QuotientGrammar PricedGrammars.SplitGrammar

variable {V : Type} [Fintype V]

/-! ### The quotient of a refinement by the rule it refines -/

/-- The **multiplicity row** of a production: how many children it has at each rule. -/
def multRow (G : Skeleton V) {R : V} (p : G.Production R) : V → ℕ := fun T => G.mult R p T

/-- The multiplicity row is invariant under a cast of the root rule. -/
theorem multRow_cast (G : Skeleton V) {R S : V} (h : R = S) (p : G.Production R) :
    multRow G (cast (congrArg G.Production h) p) = multRow G p := by
  subst h; rfl

variable [DecidableEq V] {G : Skeleton V} {V' : Type} [Fintype V'] [DecidableEq V']

/-- **The blockwise right-hand side of a refined production is the multiplicity row
of the production it refines.** The labelling partitions a production's references,
so counting the references whose label lies over a rule counts the references to that rule. -/
theorem quotMult_refine (ℓ : RefLabeling G V') (R' : V')
    (p : G.Production (ℓ.base R')) (T : V) :
    quotMult (refineGraph G ℓ) ℓ.base ⟨R', p⟩ T = G.mult (ℓ.base R') p T := by
  have hfst : ∀ x : Σ S : V, Fin (G.mult (ℓ.base R') p S),
      ℓ.base (((refineCoarsening G ℓ).ref R' p) x).1 = x.1 :=
    fun x => (refineCoarsening G ℓ).ref_fst R' p x
  have hE : {x : Σ S : V, Fin (G.mult (ℓ.base R') p S) // x.1 = T}
      ≃ {y : Σ S' : V', Fin ((refineGraph G ℓ).mult R' p S') // ℓ.base y.1 = T} :=
    Equiv.subtypeEquiv ((refineCoarsening G ℓ).ref R' p) fun x =>
      ⟨fun h => (hfst x).trans h, fun h => (hfst x).symm.trans h⟩
  have h1 : Fintype.card {x : Σ S : V, Fin (G.mult (ℓ.base R') p S) // x.1 = T}
      = G.mult (ℓ.base R') p T := card_refAt G p T
  have h2 : quotMult (refineGraph G ℓ) ℓ.base ⟨R', p⟩ T
      = Fintype.card
          {y : Σ S' : V', Fin ((refineGraph G ℓ).mult R' p S') // ℓ.base y.1 = T} := rfl
  rw [h2, ← h1]
  exact Fintype.card_congr hE.symm

/-- **The quotient's production list at a rule is that rule's list of multiplicity rows** — provided
the rule keeps at least one copy. Here the quotient merges the copies of the refinement of the
grammar by a reference labelling. -/
theorem quotMults_refine (ℓ : RefLabeling G V') {R : V} {R₀ : V'} (hR₀ : ℓ.base R₀ = R) :
    quotMults (refineGraph G ℓ) ℓ.base R
      = (Finset.univ : Finset (G.Production R)).image (multRow G) := by
  classical
  ext f
  rw [mem_quotMults]
  constructor
  · rintro ⟨⟨R', p⟩, hR', rfl⟩
    refine Finset.mem_image.mpr ⟨cast (congrArg G.Production hR') p, Finset.mem_univ _, ?_⟩
    rw [multRow_cast G hR' p]
    exact funext fun T => (quotMult_refine ℓ R' p T).symm
  · intro hf
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hf
    refine ⟨⟨R₀, cast (congrArg G.Production hR₀.symm) p⟩, hR₀, ?_⟩
    have hrow := multRow_cast G hR₀.symm p
    exact funext fun T => (quotMult_refine ℓ R₀ _ T).trans (congrFun hrow T)

/-- The multiplicity row of a rule's production lies in the quotient's production list at that rule.
Here the quotient merges the copies of the refinement of the grammar by a reference labelling, and
every rule keeps a copy. -/
theorem multRow_mem_quotMults (ℓ : RefLabeling G V')
    (hsurj : Function.Surjective ℓ.base) (R : V) (p : G.Production R) :
    multRow G p ∈ quotMults (refineGraph G ℓ) ℓ.base R := by
  obtain ⟨R₀, hR₀⟩ := hsurj R
  rw [quotMults_refine ℓ hR₀]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ p)

/-- **A rule's productions are exactly the quotient's productions at that rule.** Here the quotient
merges the copies of the refinement of the grammar by a reference labelling, every rule keeps a
copy, and no two productions of one rule share a multiplicity row. -/
noncomputable def refineQuotEmap (ℓ : RefLabeling G V')
    (hsurj : Function.Surjective ℓ.base)
    (hsep : ∀ (R : V) (p q : G.Production R), multRow G p = multRow G q → p = q) (R : V) :
    G.Production R ≃ (quotientGraph (refineGraph G ℓ) ℓ.base hsurj).Production R :=
  Equiv.ofBijective (fun p => ⟨multRow G p, multRow_mem_quotMults ℓ hsurj R p⟩)
    ⟨fun p q hpq => hsep R p q (congrArg Subtype.val hpq), by
      rintro ⟨f, hf⟩
      obtain ⟨R₀, hR₀⟩ := hsurj R
      rw [quotMults_refine ℓ hR₀] at hf
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hf
      exact ⟨p, Subtype.ext hp⟩⟩

/-- The quotient's production map sends a production to its multiplicity row. Here the quotient
merges the copies of the refinement of the grammar by a reference labelling, every rule keeps a
copy, and no two productions of one rule share a multiplicity row. -/
@[simp] theorem refineQuotEmap_val (ℓ : RefLabeling G V')
    (hsurj : Function.Surjective ℓ.base)
    (hsep : ∀ (R : V) (p q : G.Production R), multRow G p = multRow G q → p = q)
    (R : V) (p : G.Production R) : (refineQuotEmap ℓ hsurj hsep R p).1 = multRow G p := rfl

end GrammarIso

end PricedGrammars
