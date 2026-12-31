/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Skeleton.GrammarIso
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.StructureChange.CutPreservingCoarsening

/-!
# The Diversity pricing is read off the isomorphism class of a grammar

An isomorphism of grammars matches the rules, the productions of each rule and the
multiplicities; it carries no start and no surcharge field. That is enough for everything the
Diversity family reads: the components of the dependency graph are matched, so the arrow the
isomorphism induces is cut-preserving, and the Diversity export vector, charge, from-zero solve and
rows are carried along it. At equal shares the from-zero solves and the chart are carried
at every charge of the image grammar pulled back along the isomorphism.

## Main results

* `GrammarIso.Iso.isCutPreserving` — the arrow an isomorphism induces is cut-preserving.
* `GrammarIso.Iso.diversityPricing_transport` — **along an isomorphism, the Diversity charges,
  the from-zero solves and the charts at equal shares (at any pulled-back charge), and
  the Diversity base solved charges and rows correspond**, with no hypothesis on the grammars.

That an isomorphism matches references, reachability and the components of the dependency graph
(`GrammarIso.Iso.refs_iff`, `GrammarIso.Iso.reach_iff`, `GrammarIso.Iso.mem_component_iff`) is
proved in `PricedGrammars.Skeleton.GrammarIso`.

## Modeling decisions

* **Through the arrow.** The comparison is made along `GrammarIso.Iso.coarsening`,
  whose production maps are bijections; the Diversity objects are carried by the cut-preserving
  transports, the solve and the chart by the reference-closed embedding
  transports.
* **No hypothesis.** Every identity holds at every grammar, junk values included: the components are
  matched exactly, the Diversity export vector is identified by its uniqueness, and
  the solve is compared iterate by iterate.

## Scope

The solve and the chart are read at equal shares only, the shares of the Diversity base; the charge
of the source is the pullback of the image charge. Nothing here reads a surcharge field or a start.

## Tags

isomorphism, Diversity family, cut-preserving, reversibility, pricing transport
-/

@[expose] public section

namespace PricedGrammars

namespace GrammarIso

namespace Iso

open Skeleton GrammarCoarsening

variable {V : Type} [Fintype V] {W : Type} [Fintype W]
variable {G : Skeleton V} {H : Skeleton W}

variable [DecidableEq V] [DecidableEq W]

/-- **The arrow an isomorphism induces is cut-preserving.** -/
theorem isCutPreserving (φ : Iso G H) : φ.coarsening.IsCutPreserving :=
  Coarsening.isCutPreserving_of_component_iff _ fun R S => φ.mem_component_iff R S

/-- **The Diversity pricing is read off the isomorphism class.** Along an isomorphism of
grammars: the Diversity charges of corresponding productions agree; equal shares pull back to
equal shares; at equal shares and at any charge of the image, pulled back to the source, the
from-zero solves and the charts correspond; and the Diversity base solved charges and
rows correspond. No hypothesis on the grammars is needed. -/
theorem diversityPricing_transport (φ : Iso G H) :
    (∀ (R : V) (p : G.Production R),
      H.diversityCharge (φ.vmap R) (φ.emap R p) = G.diversityCharge R p) ∧
    φ.coarsening.pullProdFun H.equalShares = G.equalShares ∧
    (∀ γ' : H.ProdFun, ∀ R : V,
      H.chargedLfp γ' H.equalShares (φ.vmap R) =
        G.chargedLfp (φ.coarsening.pullProdFun γ') G.equalShares R) ∧
    (∀ (γ' : H.ProdFun) (R : V) (p : G.Production R),
      H.chart γ' H.equalShares (φ.vmap R) (φ.emap R p) =
        G.chart (φ.coarsening.pullProdFun γ') G.equalShares R p) ∧
    (∀ R : V, H.diversityBase.solvedCharge (φ.vmap R) = G.diversityBase.solvedCharge R) ∧
    ∀ (R : V) (p : G.Production R),
      H.diversityBase.rows (φ.vmap R) (φ.emap R p) = G.diversityBase.rows R p := by
  have hbij : ∀ R : V, Function.Bijective (φ.coarsening.emap R) := fun R => (φ.emap R).bijective
  have hout : ∀ (u : V) (p : G.Production u) (T : W), H.mult (φ.vmap u) (φ.emap u p) T ≠ 0 →
      ∃ v, φ.vmap v = T := fun _ _ T _ => ⟨φ.vmap.symm T, φ.vmap.apply_symm_apply T⟩
  have hcharge := φ.coarsening.diversityCharge_tied_of_isCutPreserving hbij φ.isCutPreserving
  have hexpCharge :=
      φ.coarsening.diversityBaseSolvedCharge_tied_of_isCutPreserving hbij φ.isCutPreserving
  refine ⟨fun R p => (congrFun (congrFun hcharge R) p).symm, rfl, fun γ' R => ?_,
    fun γ' R p => ?_, fun R => (congrFun hexpCharge R).symm, fun R p =>
      (φ.coarsening.diversityBaseRows_tied_of_isCutPreserving hbij φ.isCutPreserving R p).symm⟩
  · exact (chargedLfp_comap (e := φ.emap) φ.vmap.injective φ.mult_eq hout γ' H.equalShares
      R).symm
  · exact (chart_comap (e := φ.emap) φ.vmap.injective φ.mult_eq hout γ' H.equalShares R p).symm

end Iso

end GrammarIso

end PricedGrammars
