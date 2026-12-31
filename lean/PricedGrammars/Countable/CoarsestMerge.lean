/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Order.CountingBisimulation
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Countable.Merge
public import PricedGrammars.StructureChange.CoarsestMerge

/-!
# The coarsest merge of a countable skeleton

Two rules of a countable skeleton are *twins* under an equivalence `E` on the rules when some
bijection of their productions keeps a given production datum `d` (the charge, when pricing) and
the class counts of the references under `E`. The *coarsest merge* with start `s` is the
greatest equivalence in which `s` is alone and related rules are twins under it: the coarsest
counting bisimulation of `CountingBisimulation` below the partition `{s}`, rest. Its rounds split
from the one-class relation; the component-respecting variant splits inside the components.

Twin bijections compose at rules with countably many productions, so the coarsest merge exists on
every countable skeleton, and the class map of every equivalence that is a post-fixed point of the
splitting — the coarsest merge, the component-respecting one — is a bisimulation merge onto the
*merged grammar* (the classes, the productions of a representative, references counted per class),
with the datum kept. On a skeleton with finitely many productions at every rule the splitting
reaches the coarsest merge after `ω` rounds. Every bisimulation merge with the datum pulled back has
its kernel inside the coarsest merge, so a skeleton with a merge onto finitely many rules has a
finite coarsest merge (exactness on it is read in
`PricedGrammars.Countable.ExactnessFromRestriction`). The finite library's coarsest merge is the
instance on the countable skeleton of a finite skeleton with the surcharge as the datum.

## Main definitions

* `CountableSkeleton.startSetoid` — the partition `{s}`, rest.
* `CountableSkeleton.Twins`, `CountableSkeleton.twinSplitHom`, `CountableSkeleton.coarsestMerge`,
  `CountableSkeleton.splitRound`, `CountableSkeleton.coarsestMergeInComponents`.
* `CountableSkeleton.twinQuotient`, `CountableSkeleton.twinQuotientData` — the merged grammar of
  an equivalence and the datum on it.
* `CountableSkeleton.twinQuotientEquiv` — the production maps of the merge onto it.

## Main results

* `CountableSkeleton.Twins.trans` — twin bijections compose; no hypothesis.
* `CountableSkeleton.le_coarsestMerge`, `CountableSkeleton.twinSplitHom_coarsestMerge`,
  `CountableSkeleton.coarsestMerge_start_iff`, `CountableSkeleton.twins_of_coarsestMerge` — the
  coarsest merge exists on every countable skeleton, with its start alone.
* `CountableSkeleton.coarsestMergeInComponents_le`,
  `CountableSkeleton.coarsestMergeInComponents_le_componentSetoid` — `E*_c ⊆ E*`, inside the
  components.
* `CountableSkeleton.isBisimulationMerge_twinQuotient`,
  `CountableSkeleton.twinQuotientData_twinQuotientEquiv` — the class map of a post-fixed
  equivalence is a bisimulation merge keeping the datum;
  `CountableSkeleton.isBisimulationMerge_coarsestMerge` and
  `CountableSkeleton.isBisimulationMerge_coarsestMergeInComponents` for `E*`, `E*_c`.
* `CountableSkeleton.coarsestMerge_spec` — the facts above together.
* `CountableSkeleton.iInf_splitRound_eq_coarsestMerge` — on a skeleton with finitely many
  productions at every rule the coarsest merge is reached after `ω` rounds.
* `CountableSkeleton.IsBisimulationMerge.ker_le_coarsestMerge`,
  `CountableSkeleton.IsBisimulationMerge.finite_coarsestMerge` — the kernel of every merge with the
  datum pulled back lies in the coarsest merge; such a merge onto finitely many rules gives a finite
  coarsest merge.
* `CountableSkeleton.hasFiniteProductions_twinQuotient` — the merged grammar of a skeleton with
  finitely many productions at every rule has finitely many productions at every rule. Exactness on
  a finite coarsest merge
  (`CountableSkeleton.isExactProfile_of_shareConsistent_finite_coarsestMerge` and its two
  companions) is in `PricedGrammars.Countable.ExactnessFromRestriction`.
* `Skeleton.coarsestMerge_toCountableSkeleton`, `Skeleton.splitRound_toCountableSkeleton` — the
  finite coarsest merge and its rounds are the countable ones at the surcharge.

## Modeling decisions

* **The datum is a parameter** `d : ∀ R, G.Production R → D` of any type: a countable skeleton
  carries no production data. With `d` the charge, a merge onto the merged grammar pulls the
  charge back.
* **The merged grammar keeps every production of the representative**; identical productions are
  not fused. The representative is `Quotient.out`, and the production maps are chosen twin
  bijections, so share-consistency is read along these chosen maps.
* **Rounds from the one-class relation**, as in the finite library: the first round puts the start
  alone.

## Scope

The `ω`-round theorem assumes finitely many productions at every rule. Which countable skeletons
have a finite coarsest merge is not characterised; factorisation of every merge through the coarsest
one, minimality, uniqueness, and admissibility of the merged grammar are not stated on countable
skeletons.

## Tags

coarsest merge, counting bisimulation, partition refinement, twins, merged grammar, exact profile
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V) {D : Type*} (d : ∀ R, G.Production R → D)

/-- **The start alone**: the partition of the rules into `{s}` and the rest. -/
def startSetoid (s : V) : Setoid V where
  r R R' := (R = s ↔ R' = s)
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

/-- **Twins under `E`**: a bijection of the productions of `R` onto those of `R'` keeping the
datum `d` and the class counts of the references under `E`. -/
def Twins (E : Setoid V) (R R' : V) : Prop := CountingBisimulation.Twins d G.mult E R R'

/-- **One splitting round** as a monotone map on equivalences: the start alone, and any two
related rules twins under the current equivalence. -/
def twinSplitHom (s : V) : Setoid V →o Setoid V :=
  CountingBisimulation.refine d G.mult (startSetoid s)

/-- **The coarsest merge**: the greatest equivalence in which the start is alone and related
rules are twins under it. -/
def coarsestMerge (s : V) : Setoid V := CountingBisimulation.coarsest d G.mult (startSetoid s)

/-- **The `n`-th round of splitting** from the one-class relation. -/
def splitRound (s : V) (n : ℕ) : Setoid V :=
  CountingBisimulation.round d G.mult (startSetoid s) n

/-- **The component-respecting coarsest merge**: the same, with related rules in one component. -/
def coarsestMergeInComponents (s : V) : Setoid V :=
  CountingBisimulation.coarsest d G.mult (startSetoid s ⊓ G.componentSetoid)

variable {G d}

/-- **Twin bijections compose.** -/
theorem Twins.trans {E : Setoid V} {R R' R'' : V} (h : G.Twins d E R R')
    (h' : G.Twins d E R' R'') : G.Twins d E R R'' :=
  CountingBisimulation.Twins.trans h h'

/-- Related rules under one splitting round: the start alone, and twins. -/
theorem twinSplitHom_apply_iff (s : V) (E : Setoid V) {R R' : V} :
    G.twinSplitHom d s E R R' ↔ (R = s ↔ R' = s) ∧ G.Twins d E R R' :=
  Iff.rfl

/-- **The fixed-point equation** of the coarsest merge. -/
theorem twinSplitHom_coarsestMerge (s : V) :
    G.twinSplitHom d s (G.coarsestMerge d s) = G.coarsestMerge d s :=
  CountingBisimulation.refine_coarsest _

/-- The coarsest merge is a post-fixed point of the splitting. -/
theorem coarsestMerge_le_twinSplitHom (s : V) :
    G.coarsestMerge d s ≤ G.twinSplitHom d s (G.coarsestMerge d s) :=
  (twinSplitHom_coarsestMerge s).ge

/-- **Every post-fixed equivalence lies below the coarsest merge.** -/
theorem le_coarsestMerge {s : V} {E : Setoid V} (h : E ≤ G.twinSplitHom d s E) :
    E ≤ G.coarsestMerge d s :=
  CountingBisimulation.le_coarsest h

/-- Rules related by the coarsest merge are twins under it. -/
theorem twins_of_coarsestMerge {s R R' : V} (h : G.coarsestMerge d s R R') :
    G.Twins d (G.coarsestMerge d s) R R' :=
  CountingBisimulation.twins_of_coarsest h

/-- **The start's class is a singleton** in the coarsest merge. -/
theorem coarsestMerge_start_iff (s R : V) : G.coarsestMerge d s R s ↔ R = s :=
  ⟨fun h => (CountingBisimulation.coarsest_le_initial _ h).2 rfl,
    by rintro rfl; exact (G.coarsestMerge d _).iseqv.refl _⟩

/-- **The component-respecting coarsest merge is finer than the coarsest merge.** -/
theorem coarsestMergeInComponents_le (s : V) :
    G.coarsestMergeInComponents d s ≤ G.coarsestMerge d s := by
  refine le_coarsestMerge fun R R' h => ?_
  have h' := (CountingBisimulation.refine_coarsest (ℓ := d) (b := G.mult)
    (startSetoid s ⊓ G.componentSetoid)).ge h
  exact ⟨h'.1.1, h'.2⟩

/-- The classes of the component-respecting coarsest merge lie inside components. -/
theorem coarsestMergeInComponents_le_componentSetoid (s : V) :
    G.coarsestMergeInComponents d s ≤ G.componentSetoid :=
  fun _ _ h => (CountingBisimulation.coarsest_le_initial _ h).2

/-- The component-respecting coarsest merge is a post-fixed point of the splitting. -/
theorem coarsestMergeInComponents_le_twinSplitHom (s : V) :
    G.coarsestMergeInComponents d s ≤ G.twinSplitHom d s (G.coarsestMergeInComponents d s) :=
  fun R R' h => by
    have h' := (CountingBisimulation.refine_coarsest (ℓ := d) (b := G.mult)
      (startSetoid s ⊓ G.componentSetoid)).ge h
    exact ⟨h'.1.1, h'.2⟩

/-- **Partition refinement in `ω` rounds**: on a skeleton with finitely many productions at every
rule the coarsest merge is the intersection of the splitting rounds. -/
theorem iInf_splitRound_eq_coarsestMerge (hG : G.HasFiniteProductions) (s : V) :
    ⨅ n, G.splitRound d s n = G.coarsestMerge d s := by
  have : ∀ R, Finite (G.Production R) := hG
  exact CountingBisimulation.iInf_round_eq_coarsest _

/-! ### The merged grammar -/

variable (G) in
/-- **The merged grammar** of an equivalence `E`: the classes as rules, the productions of the
representative `Quotient.out` of each class, and each production's references counted per class. For
an `E` that is not a post-fixed point of the splitting the class map need not be a merge onto it. -/
def twinQuotient (E : Setoid V) : CountableSkeleton (Quotient E) where
  Production c := G.Production c.out
  countable c := G.countable c.out
  nonempty c := G.nonempty c.out
  mult c p := (G.mult c.out p).mapDomain (Quotient.mk E)

variable (d) in
/-- **The datum on the merged grammar**: the representative's. -/
def twinQuotientData (E : Setoid V) : ∀ c, (G.twinQuotient E).Production c → D :=
  fun c p => d c.out p

/-- In a post-fixed equivalence, a rule and the representative of its class are twins. -/
theorem twins_out {s : V} {E : Setoid V} (hE : E ≤ G.twinSplitHom d s E) (R : V) :
    G.Twins d E R (Quotient.mk E R).out :=
  (hE (E.symm (Quotient.mk_out R))).2

variable (d) in
/-- **The production maps of the merge onto the merged grammar** of a post-fixed equivalence: a
chosen twin bijection onto the productions of the representative. -/
def twinQuotientEquiv (s : V) {E : Setoid V} (hE : E ≤ G.twinSplitHom d s E) (R : V) :
    G.Production R ≃ (G.twinQuotient E).Production (Quotient.mk E R) :=
  Classical.choose (twins_out hE R)

/-- The production maps of a post-fixed equivalence keep the datum and the class counts. -/
theorem twinQuotientEquiv_spec {s : V} {E : Setoid V} (hE : E ≤ G.twinSplitHom d s E) (R : V)
    (p : G.Production R) :
    d (Quotient.mk E R).out (G.twinQuotientEquiv d s hE R p) = d R p ∧
      (G.mult (Quotient.mk E R).out (G.twinQuotientEquiv d s hE R p)).mapDomain (Quotient.mk E) =
        (G.mult R p).mapDomain (Quotient.mk E) :=
  Classical.choose_spec (twins_out hE R) p

/-- **The datum is pulled back** along the merge onto the merged grammar of a post-fixed
equivalence. -/
theorem twinQuotientData_twinQuotientEquiv {s : V} {E : Setoid V}
    (hE : E ≤ G.twinSplitHom d s E) (R : V) (p : G.Production R) :
    d R p = G.twinQuotientData d E (Quotient.mk E R) (G.twinQuotientEquiv d s hE R p) :=
  (twinQuotientEquiv_spec hE R p).1.symm

/-- **The class map of a post-fixed equivalence is a bisimulation merge** onto the merged
grammar. -/
theorem isBisimulationMerge_twinQuotient {s : V} {E : Setoid V}
    (hE : E ≤ G.twinSplitHom d s E) :
    G.IsBisimulationMerge (G.twinQuotient E) s (Quotient.mk E)
      (fun R => G.twinQuotientEquiv d s hE R) where
  surjective := Quotient.mk_surjective
  start_fiber _ h := ((hE (Quotient.exact h)).1).2 rfl
  bijective R := (G.twinQuotientEquiv d s hE R).bijective
  mult_eq R p := (twinQuotientEquiv_spec hE R p).2

/-- **The coarsest merge is a bisimulation merge** onto its merged grammar. -/
theorem isBisimulationMerge_coarsestMerge (s : V) :
    G.IsBisimulationMerge (G.twinQuotient (G.coarsestMerge d s)) s
      (Quotient.mk (G.coarsestMerge d s))
      (fun R => G.twinQuotientEquiv d s (coarsestMerge_le_twinSplitHom s) R) :=
  isBisimulationMerge_twinQuotient _

/-- **The component-respecting coarsest merge is a bisimulation merge** onto its merged
grammar. -/
theorem isBisimulationMerge_coarsestMergeInComponents (s : V) :
    G.IsBisimulationMerge (G.twinQuotient (G.coarsestMergeInComponents d s)) s
      (Quotient.mk (G.coarsestMergeInComponents d s))
      (fun R => G.twinQuotientEquiv d s (coarsestMergeInComponents_le_twinSplitHom s) R) :=
  isBisimulationMerge_twinQuotient _

/-- **The coarsest merge at rules with countably many productions**: on every countable skeleton,
for every datum and start, the coarsest merge is a fixed point of the splitting above every
post-fixed equivalence, the component-respecting one lies inside it and inside the components, and
the class maps of both are bisimulation merges onto their merged grammars keeping the datum. -/
theorem coarsestMerge_spec (s : V) :
    G.twinSplitHom d s (G.coarsestMerge d s) = G.coarsestMerge d s ∧
      (∀ E : Setoid V, E ≤ G.twinSplitHom d s E → E ≤ G.coarsestMerge d s) ∧
      G.coarsestMergeInComponents d s ≤ G.coarsestMerge d s ∧
      G.coarsestMergeInComponents d s ≤ G.componentSetoid ∧
      G.IsBisimulationMerge (G.twinQuotient (G.coarsestMerge d s)) s
        (Quotient.mk (G.coarsestMerge d s))
        (fun R => G.twinQuotientEquiv d s (coarsestMerge_le_twinSplitHom s) R) ∧
      G.IsBisimulationMerge (G.twinQuotient (G.coarsestMergeInComponents d s)) s
        (Quotient.mk (G.coarsestMergeInComponents d s))
        (fun R => G.twinQuotientEquiv d s (coarsestMergeInComponents_le_twinSplitHom s) R) :=
  ⟨twinSplitHom_coarsestMerge s, fun _ => le_coarsestMerge, coarsestMergeInComponents_le s,
    coarsestMergeInComponents_le_componentSetoid s, isBisimulationMerge_coarsestMerge s,
    isBisimulationMerge_coarsestMergeInComponents s⟩

/-! ### Every merge lies below the coarsest merge -/

namespace IsBisimulationMerge

variable {W : Type*} {G' : CountableSkeleton W} {s : V} {π : V → W}
  {f : ∀ R, G.Production R → G'.Production (π R)}

/-- **The kernel of a merge lies in the coarsest merge**: rules with one image are related by the
coarsest merge, for every merge along which the datum is pulled back. -/
theorem ker_le_coarsestMerge (h : G.IsBisimulationMerge G' s π f)
    {d' : ∀ a, G'.Production a → D} (hd : ∀ R p, d R p = d' (π R) (f R p)) :
    Setoid.ker π ≤ G.coarsestMerge d s := by
  refine le_coarsestMerge fun R R' hRR' => ?_
  have hRR : π R = π R' := hRR'
  refine ⟨⟨fun hR => h.start_fiber R' (hR ▸ hRR.symm), fun hR' => h.start_fiber R
    (hR' ▸ hRR)⟩, ?_⟩
  have hbody : ∀ (a b : W) (hab : a = b) (q : G'.Production a),
      G'.mult b (cast (congrArg G'.Production hab) q) = G'.mult a q := by
    rintro a b rfl q; rfl
  have hdat : ∀ (a b : W) (hab : a = b) (q : G'.Production a),
      d' b (cast (congrArg G'.Production hab) q) = d' a q := by
    rintro a b rfl q; rfl
  let eR := Equiv.ofBijective _ (h.bijective R)
  let eR' := Equiv.ofBijective _ (h.bijective R')
  refine ⟨(eR.trans (Equiv.cast (congrArg G'.Production hRR))).trans eR'.symm, fun p => ?_⟩
  have hf : f R' (eR'.symm (cast (congrArg G'.Production hRR) (eR p))) =
      cast (congrArg G'.Production hRR) (eR p) := eR'.apply_symm_apply _
  have heR : eR p = f R p := rfl
  simp only [Equiv.trans_apply, Equiv.cast_apply]
  refine ⟨by rw [hd, hd, hf, hdat _ _ hRR, heR], ?_⟩
  have hinj := Finsupp.mapDomain_injective (M := ℕ) (Setoid.kerLift_injective π)
  apply hinj
  have hcomp : ∀ c : V →₀ ℕ,
      (c.mapDomain (Quotient.mk (Setoid.ker π))).mapDomain (Setoid.kerLift π) = c.mapDomain π :=
    fun c => by rw [← Finsupp.mapDomain_comp]; rfl
  simp only [hcomp]
  rw [← h.mult_eq, ← h.mult_eq, hf, hbody _ _ hRR, heR]

/-- **A merge onto finitely many rules, with the datum pulled back, gives a finite coarsest merge.**
-/
theorem finite_coarsestMerge [Finite W] (h : G.IsBisimulationMerge G' s π f)
    {d' : ∀ a, G'.Production a → D} (hd : ∀ R p, d R p = d' (π R) (f R p)) :
    Finite (Quotient (G.coarsestMerge d s)) := by
  have : Finite (Quotient (Setoid.ker π)) :=
    Finite.of_injective _ (Setoid.kerLift_injective π)
  exact Finite.of_surjective (Quotient.map' id (h.ker_le_coarsestMerge hd))
    fun c => Quotient.inductionOn c fun R => ⟨Quotient.mk _ R, rfl⟩

end IsBisimulationMerge

/-! ### The merged grammar of a skeleton with finitely many productions -/

/-- The merged grammar of a skeleton with finitely many productions at every rule has finitely
many productions at every rule. -/
theorem hasFiniteProductions_twinQuotient (hG : G.HasFiniteProductions) (E : Setoid V) :
    (G.twinQuotient E).HasFiniteProductions :=
  fun c => hG c.out

end CountableSkeleton

/-! ### The finite coarsest merge as an instance -/

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

open Classical in
/-- The class counts of the references of a production of the countable skeleton of a finite
skeleton are the class profile. -/
theorem mapDomain_quotientMk_toCountableSkeleton (E : Setoid V) (R : V) (p : G.Production R)
    (t : Quotient E) :
    ((G.toCountableSkeleton).mult R p).mapDomain (Quotient.mk E) t = G.classProfile E R p t := by
  induction t using Quotient.ind with
  | _ u =>
  rw [Finsupp.mapDomain_quotientMk_apply, classProfile_eq_sum_mult]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Quotient.eq]
    rfl
  · intro S _ hS
    rw [Finsupp.notMem_support_iff.1 hS]
    simp

/-- Twins of the finite library are twins of the countable skeleton at the surcharge. -/
theorem twins_toCountableSkeleton_iff (E : Setoid V) (R R' : V) :
    (G.toCountableSkeleton).Twins (fun R p => G.cost R p) E R R' ↔ G.Twins E R R' := by
  refine exists_congr fun e => forall_congr' fun p => and_congr Iff.rfl ?_
  constructor
  · intro h
    funext t
    rw [← mapDomain_quotientMk_toCountableSkeleton G, ← mapDomain_quotientMk_toCountableSkeleton
      G, h]
  · intro h
    ext t
    rw [mapDomain_quotientMk_toCountableSkeleton G,
      mapDomain_quotientMk_toCountableSkeleton G, h]

/-- The finite splitting round is the countable one at the surcharge. -/
theorem twinSplitHom_toCountableSkeleton (s : V) :
    (G.toCountableSkeleton).twinSplitHom (fun R p => G.cost R p) s = G.twinSplitHom s := by
  ext E R R'
  change ((R = s ↔ R' = s) ∧ (G.toCountableSkeleton).Twins (fun R p => G.cost R p) E R R') ↔
    (R = R' ∨ (R ≠ s ∧ R' ≠ s ∧ G.Twins E R R'))
  rw [twins_toCountableSkeleton_iff]
  constructor
  · rintro ⟨hs, ht⟩
    by_cases hRR : R = R'
    · exact Or.inl hRR
    · refine Or.inr ⟨fun hR => hRR ?_, fun hR' => hRR ?_, ht⟩
      · rw [hR, hs.1 hR]
      · rw [hR', hs.2 hR']
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact ⟨Iff.rfl, Twins.refl E R⟩
    · exact ⟨⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩, h3⟩

/-- **The finite coarsest merge is the countable one** of the countable skeleton at the
surcharge. -/
theorem coarsestMerge_toCountableSkeleton (s : V) :
    (G.toCountableSkeleton).coarsestMerge (fun R p => G.cost R p) s = G.coarsestMerge s :=
  congrArg OrderHom.gfp (twinSplitHom_toCountableSkeleton G s)

/-- **The finite splitting rounds are the countable ones** at the surcharge. -/
theorem splitRound_toCountableSkeleton (s : V) (n : ℕ) :
    (G.toCountableSkeleton).splitRound (fun R p => G.cost R p) s n = G.splitRound s n :=
  congrArg (fun F : Setoid V →o Setoid V => F^[n] ⊤) (twinSplitHom_toCountableSkeleton G s)

end Skeleton

end PricedGrammars
