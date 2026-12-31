/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.StructureChange.CarriedTriple
import PricedGrammars.Diversity.DiversityLocality
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# Cut-preserving coarsenings carry the cut pricing and the Diversity base

Let `c : Coarsening G' G` be a coarsening of a fine grammar `G'` onto a coarse grammar `G` that
is *cut-preserving*: a reference of a fine production lies inside the component of its rule exactly
when its image lies inside the component of the image rule. The cut skeleton keeps exactly the
in-component references, so such a coarsening is again a coarsening of the cut skeletons. When the
production maps are moreover bijections (every fine rule carries its image's production list),
everything the cut pricing produces is carried: the from-zero cut solve at the pulled-back charge
and shares is the coarse one read at the image, and so is the pricing output.

For the Diversity charge this gives the tie without asking that the components of `G'` be the full
preimages of the components of `G`: the count below a production reads only the rules the production
references, so the charge at a tied field is the tied charge; the Diversity rows and the export map
commute with tying; and by uniqueness of the export vector the Diversity field, charge, from-zero
solve and rows of `G'` are those of `G` read at the images.

## Main definitions

* `GrammarCoarsening.Coarsening.cutCoarsening` — a cut-preserving coarsening, as a coarsening of
  the cut skeletons.

It reads `Condensation.cutRefEquiv` (the references of a production of the cut skeleton are the
references of the production whose rule lies in the component of the production's rule), defined
in `PricedGrammars.Skeleton.ReferenceComponents`.

## Main results

* `GrammarCoarsening.Coarsening.isCutPreserving_of_component_iff` — a coarsening whose rule map
  matches the components exactly is cut-preserving.
* `GrammarCoarsening.Coarsening.cut_chargedLfp_pullProdFun`,
  `GrammarCoarsening.Coarsening.cut_pricingOutput_pullProdFun` — the cut solve and the cut
  pricing output are carried along a cut-preserving coarsening with bijective production maps.
* `GrammarCoarsening.Coarsening.charge_tied_of_isCutPreserving` — the charge of a production at a
  tied field is the charge of its image.
* `GrammarCoarsening.Coarsening.diversityChargedLfp_tied`,
  `GrammarCoarsening.Coarsening.diversityRows_tied`,
  `GrammarCoarsening.Coarsening.exportMap_tied_of_isCutPreserving` — at a tied field and equal
  shares the Diversity from-zero solve, rows and export map are tied.
* `GrammarCoarsening.Coarsening.diversityExportVector_tied_of_isCutPreserving`,
  `GrammarCoarsening.Coarsening.diversityCharge_tied_of_isCutPreserving`,
  `GrammarCoarsening.Coarsening.diversityBaseSolvedCharge_tied_of_isCutPreserving`,
  `GrammarCoarsening.Coarsening.diversityBaseRows_tied_of_isCutPreserving` — the Diversity base
  of the fine grammar is the Diversity base of the coarse grammar read at the images.

## Modeling decisions

* **Pricing coordinates only.** The carried objects are a charge, shares and a state; the
  fine rows are the fine grammar's own pricing output at them, shown equal to the coarse output. No
  probability row is read, copied or edited.
* **References only.** Cut preservation is used only on references (its second clause); the
  components of the fine grammar need not be full preimages of the components of the coarse grammar,
  so two fine rules over one coarse rule may lie in different components.
* **No positivity, no productivity.** The operator identities hold at every real charge, share and
  state, junk values included, and the Diversity tie is closed by uniqueness of the
  export vector, which needs no productivity.

## Scope

All transports need bijective production maps (a fine rule carries exactly its image's productions).
Nothing here treats a coarsening whose production maps collide, or one that is not cut-preserving: a
coarsening that is not cut-preserving can move the Diversity pricing
(`Skeleton.ParentSplitWitness.split_not_isCutPreserving`, `Skeleton.ParentSplitWitness.grammar_rows`
and `Skeleton.ParentSplitWitness.split_rows`).

## Tags

cut skeleton, coarsening, cut-preserving, Diversity field, tied field, merge
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GrammarCoarsening

namespace Coarsening

open Condensation Skeleton

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
variable {G : Skeleton V} {G' : Skeleton V'}

/-- A coarsening whose rule map matches the components exactly (a fine rule lies in the component of
another exactly when its image lies in the component of the other's image) is cut-preserving. -/
theorem isCutPreserving_of_component_iff (c : Coarsening G' G)
    (h : ∀ R' S' : V', S' ∈ Condensation.component G' R' ↔ c.vmap S' ∈ Condensation.component G
        (c.vmap R')) :
    c.IsCutPreserving :=
  ⟨fun R' S' hS => (h R' S').mp hS, fun R' _ S' _ => h R' S'⟩

/-- Along a cut-preserving coarsening, a reference of the image of a fine production lies in the
component of the image rule exactly when the matched fine reference lies in the component of the
fine rule. -/
theorem ref_mem_component_iff (c : Coarsening G' G) (hcut : c.IsCutPreserving) (R' : V')
    (p' : G'.Production R') (x : Σ S : V, Fin (G.mult (c.vmap R') (c.emap R' p') S)) :
    x.1 ∈ Condensation.component G (c.vmap R') ↔ (c.ref R' p' x).1 ∈ Condensation.component G' R'
        := by
  have hne : G'.mult R' p' (c.ref R' p' x).1 ≠ 0 := fun h0 =>
    (Fin.cast h0 (c.ref R' p' x).2).elim0
  rw [hcut.2 R' p' _ hne, c.ref_fst R' p' x]

/-- **A cut-preserving coarsening is a coarsening of the cut skeletons**: the rule and production
maps are those of the coarsening, and a reference of the cut skeleton, which is an in-component
reference, corresponds to the in-component reference the coarsening matches with it. -/
noncomputable def cutCoarsening (c : Coarsening G' G) (hcut : c.IsCutPreserving) :
    Coarsening (cutGraph G') (cutGraph G) where
  vmap := c.vmap
  emap := c.emap
  ref R' p' := (cutRefEquiv G (c.emap R' p')).trans
    ((Equiv.subtypeEquiv (c.ref R' p') (c.ref_mem_component_iff hcut R' p')).trans
      (cutRefEquiv G' p').symm)
  ref_fst R' p' _ := c.ref_fst R' p' _

/-- The rule map of the cut coarsening of a cut-preserving coarsening is the coarsening's. -/
@[simp] theorem cutCoarsening_vmap (c : Coarsening G' G) (hcut : c.IsCutPreserving) (R' : V') :
    (c.cutCoarsening hcut).vmap R' = c.vmap R' := rfl

/-- The production maps of the cut coarsening of a cut-preserving coarsening are the coarsening's.
-/
@[simp] theorem cutCoarsening_emap (c : Coarsening G' G) (hcut : c.IsCutPreserving) (R' : V')
    (p' : G'.Production R') : (c.cutCoarsening hcut).emap R' p' = c.emap R' p' := rfl

/-- **The cut solve is carried**: along a cut-preserving coarsening with bijective production
maps, the from-zero solve of the fine cut skeleton at the pulled-back charge and shares is the
coarse cut solve read at the image rule (junk values included). -/
theorem cut_chargedLfp_pullProdFun (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (γ m : G.ProdFun) (R' : V') :
    (cutGraph G').chargedLfp (c.pullProdFun γ) (c.pullProdFun m) R' =
      (cutGraph G).chargedLfp γ m (c.vmap R') :=
  (c.cutCoarsening hcut).chargedLfp_pullProdFun_of_bijective hbij γ m R'

/-- **The cut pricing output is carried**: along a cut-preserving coarsening with bijective
production maps, at the pulled-back charge and shares and a tied state (every fine
rule reads its image's value), a fine production receives the cut pricing output of its image. -/
theorem cut_pricingOutput_pullProdFun (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (γ m : G.ProdFun) (Γ : V → ℝ) (R' : V') (p' : G'.Production R') :
    (cutGraph G').pricingOutput (c.pullProdFun γ) (c.pullProdFun m) (c.tiedState Γ) R' p' =
      (cutGraph G).pricingOutput γ m Γ (c.vmap R') (c.emap R' p') := by
  have h := (c.cutCoarsening hcut).pricingOutput_tiedState_of_injective
    (fun R' => (hbij R').1) γ m Γ R' p'
  rwa [(c.cutCoarsening hcut).tiedShareLift_eq_pullProdFun hbij m] at h

/-- **The count below a production is unchanged at the tied field** along a cut-preserving
coarsening: the count reads only the referenced rules outside the component, and cut preservation
decides that test on references alike on both sides. -/
theorem below_tied_of_isCutPreserving (c : Coarsening G' G) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) (R' : V') (p' : G'.Production R') :
    below G' (fun S' => pool (c.vmap S')) R' p' = below G pool (c.vmap R') (c.emap R' p') := by
  classical
  have hD : ∀ S ∈ (Finset.univ.filter fun S : V => S ∉ Condensation.component G (c.vmap R')),
      pool S ^ G.mult (c.vmap R') (c.emap R' p') S
        = ∏ S' ∈ Coarsening.ruleFiber c S, pool (c.vmap S') ^ G'.mult R' p' S' := by
    intro S _
    rw [mult_eq_sum_fiber G' G c R' p' S, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun S' hS' => by rw [(Coarsening.mem_ruleFiber c S S').mp hS']
  rw [below, below, Finset.prod_congr rfl hD,
    prod_fiber G' G c (Finset.univ.filter fun S : V => S ∉ Condensation.component G (c.vmap R'))
      fun S' => pool (c.vmap S') ^ G'.mult R' p' S', Finset.prod_filter, Finset.prod_filter]
  refine Finset.prod_congr rfl fun S' _ => ?_
  by_cases hk : G'.mult R' p' S' = 0
  · simp [hk]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcut.2 R' p' S' hk]

/-- **The charge of a production, the reciprocal of the count below it, is unchanged at the tied
field** along a cut-preserving coarsening. -/
theorem charge_tied_of_isCutPreserving (c : Coarsening G' G) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) (R' : V') (p' : G'.Production R') :
    charge G' (fun S' => pool (c.vmap S')) R' p' = charge G pool (c.vmap R') (c.emap R' p') := by
  rw [charge, charge, c.below_tied_of_isCutPreserving hcut pool R' p']

/-- Along a cut-preserving coarsening the charge at a tied field, the reciprocal of the count below
each production, is the pullback of the charge at the coarse field. -/
theorem charge_tied_eq_pullProdFun (c : Coarsening G' G) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) :
    charge G' (fun S' => pool (c.vmap S')) = c.pullProdFun (charge G pool) :=
  funext fun R' => funext fun p' => c.charge_tied_of_isCutPreserving hcut pool R' p'

/-- **The Diversity from-zero solve at a tied field is tied** along a cut-preserving coarsening
with bijective production maps, at equal shares. -/
theorem diversityChargedLfp_tied (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) :
    G'.diversityChargedLfp (fun S' => pool (c.vmap S')) G'.equalShares =
      c.tiedState (G.diversityChargedLfp pool G.equalShares) := by
  funext R'
  rw [diversityChargedLfp_eq, diversityChargedLfp_eq, c.charge_tied_eq_pullProdFun hcut,
    show G'.equalShares = c.pullProdFun G.equalShares from rfl,
    c.cut_chargedLfp_pullProdFun hbij hcut, tiedState_apply]

/-- **The Diversity rows at a tied field are tied** along a cut-preserving coarsening with
bijective production maps, at equal shares. -/
theorem diversityRows_tied (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) (R' : V') (p' : G'.Production R') :
    G'.diversityRows (fun S' => pool (c.vmap S')) G'.equalShares R' p' =
      G.diversityRows pool G.equalShares (c.vmap R') (c.emap R' p') := by
  rw [diversityRows_eq, diversityRows_eq, c.diversityChargedLfp_tied hbij hcut,
    c.charge_tied_eq_pullProdFun hcut,
    show G'.equalShares = c.pullProdFun G.equalShares from rfl]
  exact c.cut_pricingOutput_pullProdFun hbij hcut _ _ _ R' p'

/-- **The export map at equal shares commutes with tying** along a cut-preserving coarsening
with bijective production maps. -/
theorem exportMap_tied_of_isCutPreserving (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving)
    (pool : V → ℝ) (R' : V') :
    G'.exportMap G'.equalShares (fun S' => pool (c.vmap S')) R' =
      G.exportMap G.equalShares pool (c.vmap R') := by
  rw [exportMap_apply, exportMap_apply]
  have hrows : G'.diversityRows (fun S' => pool (c.vmap S')) G'.equalShares =
      fun S' p' => G.diversityRows pool G.equalShares (c.vmap S') (c.emap S' p') :=
    funext fun S' => funext fun p' => c.diversityRows_tied hbij hcut pool S' p'
  rw [hrows]
  exact G'.derivationDiversity_tied G c hbij _ R'

/-- **The Diversity field is tied** along a cut-preserving coarsening with bijective production
maps: the Diversity field of the fine grammar is the coarse Diversity field read at the images. -/
theorem diversityExportVector_tied_of_isCutPreserving (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving) :
    G'.diversityExportVector = fun S' => G.diversityExportVector (c.vmap S') := by
  have h := G.isDiversityExportVector_diversityExportVectorAt G.equalShares
  refine G'.eq_of_isDiversityExportVector (G'.isDiversityExportVector_diversityExportVectorAt _)
    ⟨fun S' => h.1 (c.vmap S'), funext fun R' => ?_⟩
  exact (c.exportMap_tied_of_isCutPreserving hbij hcut _ R').trans (congrFun h.2 (c.vmap R'))

/-- **The Diversity charge is tied** along a cut-preserving coarsening with bijective production
maps: it is the pullback of the coarse Diversity charge. -/
theorem diversityCharge_tied_of_isCutPreserving (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving) :
    G'.diversityCharge = c.pullProdFun G.diversityCharge := by
  rw [diversityCharge_eq, diversityCharge_eq, c.diversityExportVector_tied_of_isCutPreserving hbij
      hcut]
  exact c.charge_tied_eq_pullProdFun hcut _

/-- **The `solvedCharge` field of the Diversity base is tied** along a cut-preserving coarsening
with bijective production maps. -/
theorem diversityBaseSolvedCharge_tied_of_isCutPreserving (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving) :
    G'.diversityBase.solvedCharge = c.tiedState G.diversityBase.solvedCharge := by
  change G'.diversityChargedLfp G'.diversityExportVector G'.equalShares =
    c.tiedState (G.diversityChargedLfp G.diversityExportVector G.equalShares)
  rw [c.diversityExportVector_tied_of_isCutPreserving hbij hcut]
  exact c.diversityChargedLfp_tied hbij hcut _

/-- **The Diversity base rows are tied** along a cut-preserving coarsening with bijective
production maps: a fine production has the Diversity base row of its image. -/
theorem diversityBaseRows_tied_of_isCutPreserving (c : Coarsening G' G)
    (hbij : ∀ R' : V', Function.Bijective (c.emap R')) (hcut : c.IsCutPreserving) (R' : V')
    (p' : G'.Production R') :
    G'.diversityBase.rows R' p' = G.diversityBase.rows (c.vmap R') (c.emap R' p') := by
  change G'.diversityRows G'.diversityExportVector G'.equalShares R' p' =
    G.diversityRows G.diversityExportVector G.equalShares (c.vmap R') (c.emap R' p')
  rw [c.diversityExportVector_tied_of_isCutPreserving hbij hcut]
  exact c.diversityRows_tied hbij hcut _ R' p'

end Coarsening

end GrammarCoarsening

end PricedGrammars
