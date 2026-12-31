/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.SkeletonRuleIso
import PricedGrammars.Countable.FinishingCertificates
import PricedGrammars.Countable.SkeletonRuleIsoPricing

/-!
# Live parts and productive parts carried along an isomorphism of skeletons

The restriction of a countable skeleton to its productive part from a start `s` is read on the
unit table: the *productive table* of the unit table keeps the productions all of whose children
have a derivation, and its *live part* from `s` keeps the rules reached from `s` through them.
An isomorphism of skeletons carries live parts of corresponding tables, the productive table and
hence the productive part from corresponding starts. A productive skeleton every rule of which is
reached from `s` is its own productive part from `s`.

## Main results

* `CountableSkeleton.SkeletonRuleIso.isLive_ruleEquiv_iff` — liveness is carried.
* `CountableSkeleton.SkeletonRuleIso.livePartIso` — the live parts of corresponding tables from
  corresponding starts are isomorphic.
* `CountableSkeleton.SkeletonRuleIso.productiveTable_ruleEquiv` — the productive table is carried.
* `CountableSkeleton.livePartUnivIso` — from a start of nonzero tree total, a table nonzero at
  every production, every rule kept: the narrowed live part is the whole skeleton.
* `CountableSkeleton.nonempty_iso_productivePart_of_productive` — a productive skeleton every rule
  of which is reached from `s` is isomorphic to its productive part from `s`, the start having
  nonzero tree total under the unit table.

## Modeling decisions

* **The productive part from `s`** is the narrowed live part of the unit table,
  `narrowPart G 1 s _`, that is `G.livePart (G.productiveTable 1) s _`, the restriction the
  constrained grammars of the labelled copy are built from; it needs a start of nonzero tree
  total, that is, a productive start.
* **The live part of the countable layer is the narrowed one** (`CountableSkeleton.narrowPart`).
  The transport `livePartIso` is stated for the live-part constructor `livePart`, from which the
  narrowed part is formed at the productive table.

## Scope

* Isomorphisms here carry tables that correspond production by production; no other relation of
  tables is treated.

## Tags

countable skeleton, isomorphism, live part, productive part, preconditioning
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SkeletonRuleIso

variable {V V' : Type*} {G : CountableSkeleton V} {G' : CountableSkeleton V'}
  (e : SkeletonRuleIso G G') {ω : ∀ R, G.Production R → ℝ≥0∞} {ω' : ∀ R, G'.Production R → ℝ≥0∞}

/-- **Liveness is carried**: `S` is live from `s` under `ω` iff `ρ S` is live from `ρ s` under the
corresponding table. -/
theorem isLive_ruleEquiv_iff (hω : ∀ R p, ω' (e.ruleEquiv R) (e.productionEquiv R p) = ω R p)
    (s S : V) : G'.IsLive ω' (e.ruleEquiv s) (e.ruleEquiv S) ↔ G.IsLive ω s S := by
  constructor
  · intro h
    have h' := Relation.ReflTransGen.lift (r := fun R' S' => ∃ p' : G'.Production R',
        ω' R' p' ≠ 0 ∧ G'.mult R' p' S' ≠ 0)
      (p := fun R S => ∃ p : G.Production R, ω R p ≠ 0 ∧ G.mult R p S ≠ 0) e.ruleEquiv.symm
      (fun R' S' hRS => by
        obtain ⟨p', hp', hb'⟩ := hRS
        obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
        obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
        obtain ⟨p, rfl⟩ := (e.productionEquiv R).surjective p'
        change ∃ q : G.Production (e.ruleEquiv.symm (e.ruleEquiv R)), _
        rw [e.ruleEquiv.symm_apply_apply, e.ruleEquiv.symm_apply_apply]
        refine ⟨p, ?_, ?_⟩
        · rwa [hω] at hp'
        · simpa [e.mult_eq] using hb') _ _ h
    simp only [Function.onFun, Equiv.symm_apply_apply] at h'
    exact h'
  · exact fun h => Relation.ReflTransGen.lift (r := fun R S => ∃ p : G.Production R,
        ω R p ≠ 0 ∧ G.mult R p S ≠ 0)
      (p := fun R' S' => ∃ p' : G'.Production R', ω' R' p' ≠ 0 ∧ G'.mult R' p' S' ≠ 0)
      e.ruleEquiv (fun R S hRS => by
        obtain ⟨p, hp, hb⟩ := hRS
        exact ⟨e.productionEquiv R p, by rwa [hω], by rwa [e.mult_eq]⟩) _ _ h

/-- **The live parts of corresponding tables are isomorphic**, from corresponding starts. Here every
rule live from either start has nonzero tree total under its table. -/
def livePartIso (hω : ∀ R p, ω' (e.ruleEquiv R) (e.productionEquiv R p) = ω R p) (s : V)
    (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0)
    (h0' : ∀ R, G'.IsLive ω' (e.ruleEquiv s) R → G'.extinctionVector ω' R ≠ 0) :
    SkeletonRuleIso (G.livePart ω s h0) (G'.livePart ω' (e.ruleEquiv s) h0') :=
  ofMultEq (e.ruleEquiv.subtypeEquiv fun S => (e.isLive_ruleEquiv_iff hω s S).symm)
    (fun R => (e.productionEquiv R.1).subtypeEquiv fun p => by
      change ω R.1 p ≠ 0 ↔ ω' (e.ruleEquiv R.1) (e.productionEquiv R.1 p) ≠ 0
      rw [hω])
    fun R p S => by
      change G'.mult (e.ruleEquiv R.1) (e.productionEquiv R.1 p.1) (e.ruleEquiv S.1) =
        G.mult R.1 p.1 S.1
      exact e.mult_eq R.1 p.1 S.1

theorem livePartIso_ruleEquiv (hω : ∀ R p, ω' (e.ruleEquiv R) (e.productionEquiv R p) = ω R p)
    (s : V) (h0 : ∀ R, G.IsLive ω s R → G.extinctionVector ω R ≠ 0)
    (h0' : ∀ R, G'.IsLive ω' (e.ruleEquiv s) R → G'.extinctionVector ω' R ≠ 0)
    (R : {R // G.IsLive ω s R}) : ((e.livePartIso hω s h0 h0').ruleEquiv R).1 = e.ruleEquiv R.1 :=
  rfl

/-- **The productive table is carried** for tables that correspond production by production. -/
theorem productiveTable_ruleEquiv (hω : ∀ R p, ω' (e.ruleEquiv R) (e.productionEquiv R p) = ω R p)
    (R : V) (p : G.Production R) :
    G'.productiveTable ω' (e.ruleEquiv R) (e.productionEquiv R p) = G.productiveTable ω R p := by
  classical
  have hq : ∀ S, G'.extinctionVector ω' (e.ruleEquiv S) = G.extinctionVector ω S :=
    e.extinctionVector_ruleEquiv hω
  simp only [productiveTable, e.prod_mult_ruleEquiv, hq, hω]

end SkeletonRuleIso

variable {V : Type*} {G : CountableSkeleton V}

/-- **A live part with everything kept is the skeleton**: from a start of nonzero tree total, when
the table is nonzero at every production and every rule is kept, the narrowed live part is
isomorphic to the skeleton. -/
def livePartUnivIso {ω : ∀ R, G.Production R → ℝ≥0∞} {s : V}
    (hs : G.extinctionVector ω s ≠ 0) (hω : ∀ R p, ω R p ≠ 0)
    (hkept : ∀ R, IsKept ω s R) : SkeletonRuleIso (narrowPart G ω s hs) G :=
  SkeletonRuleIso.ofMultEq (Equiv.subtypeUnivEquiv hkept)
    (fun R => Equiv.subtypeUnivEquiv fun p => (productiveTable_ne_zero_iff ω R.1 p).mpr
      ⟨hω R.1 p, fun T _ => IsKept.canFinish hs (hkept T)⟩) fun _ _ _ => rfl

/-- **A productive skeleton reached from `s` is its own productive part from `s`**: every rule
reached from `s`, every rule productive. The start then has nonzero tree total under the unit
table, and the narrowed live part of the unit table from `s` is isomorphic to the skeleton. -/
theorem nonempty_iso_productivePart_of_productive {s : V} (hG : G.Productive)
    (hs : G.IsPreconditioned s) :
    ∃ hq, Nonempty (SkeletonRuleIso (narrowPart G (fun _ _ => 1) s hq) G) := by
  classical
  have hq : ∀ R, G.extinctionVector (fun _ _ => (1 : ℝ≥0∞)) R ≠ 0 := fun R =>
    (extinctionVector_pos (fun _ _ => one_ne_zero) (hG R)).ne'
  have hω : ∀ R p, G.productiveTable (fun _ _ => 1) R p ≠ 0 := fun R p => by
    rw [productiveTable, if_neg]
    · exact one_ne_zero
    · exact Finsupp.prod_ne_zero_iff.mpr fun S _ => pow_ne_zero _ (hq S)
  exact ⟨hq s, ⟨livePartUnivIso (hq s) (fun _ _ => one_ne_zero) fun R =>
    Relation.ReflTransGen.lift (r := G.Refs)
    (p := fun R S => ∃ p : G.Production R, G.productiveTable (fun _ _ => 1) R p ≠ 0 ∧
      G.mult R p S ≠ 0) id (fun R S hRS => by
        obtain ⟨p, hp⟩ := hRS
        exact ⟨p, hω _ p, hp⟩) _ _ (hs R)⟩⟩

end CountableSkeleton

end PricedGrammars

end
