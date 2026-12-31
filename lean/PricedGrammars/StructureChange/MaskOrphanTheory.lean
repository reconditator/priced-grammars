/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredMask
import PricedGrammars.DerivationLaw.Visitation.ExpectedCounts
import PricedGrammars.Estimation.CountTest
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Masks and restrictions: cycles, shapes and orphans

A kept set `A` on a grammar `G` (a family of productions keeping one at every rule)
deletes, at every rule, the productions outside `A R`; the masked grammar is `G.maskSub A`.
This file collects what such a deletion does to the reference structure and to the rules still
reachable from a start `s`, and what the support of the counts of a corpus of derivations does.
Nothing is assumed of `G` unless a statement says so.

## Main results

* `Condensation.isAcyclicComponent_maskSub`,
  `Condensation.isAcyclicComponent_or_isLinearComponent_maskSub` — a
  mask keeps an acyclic component acyclic, and turns a linear component into an acyclic or linear
  one (for a kept set, on its masked grammar).
* `Condensation.not_usedReaches_of_isAcyclicComponent` — for every family of productions, at a
  rule whose component in `G` is acyclic, no production of the family leads to a rule that reaches
  the rule back along the family.
* `Condensation.isAcyclicComponent_restrictToKept`,
  `Condensation.isAcyclicComponent_or_isLinearComponent_restrictToKept` — for every family of
  productions within which the start derives, the restriction of `G` along the family keeps an
  acyclic component acyclic, and turns a linear component into an acyclic or linear one.
* `Skeleton.IsMaskOrphan.unreferenced` — for every family of productions, a rule the mask orphans
  is not reached from `s` along the family and is referenced by no production of the family at a
  rule reached from `s` along it.
* `Skeleton.isMaskOrphan_of_forall_not_mem` — the converse, for rules other than `s`: a rule
  reachable from `s` in `G`, every referencing production of which at a rule reached from `s`
  along the family lies outside the family, is orphaned.
* `Skeleton.reach_maskSub_of_usedReaches` — reachability along the productions of a kept set is
  reachability in the masked grammar.
* `Skeleton.isMaskProductive_of_derivProductionCount` — a complete derivation all of whose
  productions lie in a family witnesses productivity of its root within the family.
* `Skeleton.usedReaches_supportMask_of_derivVisits_ne_zero` — a rule a derivation of the
  corpus visits is reached from `s` along the productions the corpus counts positively.
* `Skeleton.usedReaches_of_isAnchored` — a nonnegative flow vanishing outside a family and
  anchored at the unit mass `e_s` of `s` is positive only at rules reached from `s` along the
  family.
* `Skeleton.isAnchored_of_face` — a flow positive on the productions of a family at the rules
  reached from `s` along it, and zero elsewhere, is anchored at `e_s`.
* `Skeleton.not_isMaskOrphan_supportMask_of_visitCount_ne_zero` — no rule a derivation of the
  corpus visits is reachable from `s` in `G` without being reached along the corpus's support.
* `Skeleton.exists_derivVisits_ne_zero_of_usedReaches_supportMask` — on a nonempty corpus,
  every rule reached from `s` along the support is visited by a derivation of the corpus.
* `Skeleton.isMaskProductive_supportMask_of_usedReaches` — on a nonempty corpus, every rule
  reached from `s` along the support derives through the support.
* `Skeleton.nonempty_supportMask_of_usedReaches` — for a nonempty
  corpus, every rule reached from `s` along the support keeps a production of the support.

## Modeling decisions

* A mask is a kept set (`Skeleton.KeptSet`); the masked grammar keeps every rule, and a kept
  production keeps its multiplicities. The masked grammar is formed only on a kept set.
* The support of the counts of a corpus keeps nothing at a rule no derivation visits, so it is not
  a kept set in general: what it does is stated along the family itself, through reach along its
  productions (`CountFlow.UsedReaches`) and productivity within it (`Skeleton.IsMaskProductive`),
  with no masked grammar formed. The anchored-flow statements are read the same way, for every
  family.
* A rule orphaned by a mask (`Skeleton.IsMaskOrphan`) is read along any family of productions:
  reachable from `s` in `G` and not reached from `s` along the family. The two orphan statements
  hold for every family, a family keeping nothing at some rule included; for a kept set they read
  the same on its masked grammar (`Skeleton.isMaskOrphan_iff_maskSub`).
* "Never creates a cycle" is read as reachability: a reach in the mask is a reach in `G`; acyclic
  and linear components are read through `Condensation.component` and `Condensation.stayMult`. That
  a kept production stays inside its component at most as often as in `G` is
  `Condensation.stayMult_maskSub_le` (module `ReachAcyclicDerivations`). The two component
  statements are made twice: on the masked grammar, which takes a kept set, and on the restriction
  along an arbitrary family (`Skeleton.restrictToKept`), whose rules are those the start reaches.
  The acyclic one is also read through reach along the family, with no restriction formed
  (`Condensation.not_usedReaches_of_isAcyclicComponent`).
* A corpus is an unweighted finite family of complete derivations from `s`
  (`Skeleton.Corpus.unweighted`); its support keeps the productions of positive count.
  A rule is visited when its visit count in some derivation is nonzero.

## Scope

* The clause that the support keeps a production at every rule it reaches needs the corpus
  nonempty: an empty corpus keeps no production. The productivity clause needs the corpus
  nonempty, for the same reason.
* The converse orphan clause excludes `s`, which is never orphaned.
* No gate statement for a mask is made here; when the mask then the pruning is formed, and that it
  is then admissible, is `Skeleton.maskSub_precondition_isAdmissibleGrammar_iff`.
* The round trip of a mask (unmasking by its record) is not restated here; see
  `MaskOrphanRecord.maskOrphanSkeletonIso`.
-/

@[expose] public section

namespace PricedGrammars

open DerivationLaw

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V) (A : G.KeptSet)

/-- **A mask never creates a cycle**: an acyclic component of `G` stays acyclic under a mask. -/
theorem isAcyclicComponent_maskSub {R : V} (h : IsAcyclicComponent G R) :
    IsAcyclicComponent (G.maskSub A) R :=
  (isAcyclicComponent_iff_not_reach_self _ R).2 fun h' =>
    (isAcyclicComponent_iff_not_reach_self G R).1 h (reach_of_reach_maskSub_keptSet G A h')

/-- **A family never creates a cycle**, read along the family with no masked grammar formed: for
any family `B` of productions (possibly empty at some rule), at a rule `R` whose component in `G` is
acyclic, no production of `B R` references a rule that reaches `R` back along `B`.

Kept, though the proof does not read it: that the first production lies in `B R`. The statement is
about a cycle within the family; the first reference alone may also use any production of `R`. -/
theorem not_usedReaches_of_isAcyclicComponent (B : ∀ R, Finset (G.Production R)) {R : V}
    (h : IsAcyclicComponent G R) :
    ∀ p ∈ B R, ∀ T, G.mult R p T ≠ 0 →
      ¬ CountFlow.UsedReaches G (fun X q => q ∈ B X) T R :=
  fun p _ _ hT hTR =>
    (isAcyclicComponent_iff_not_reach_self G R).1 h (reach_of_reach_maskSub G B ⟨p, hT⟩ hTR)

/-- **A mask never raises a linear component's shape**: under a mask, the component of a rule whose
component in `G` is linear is acyclic or linear. -/
theorem isAcyclicComponent_or_isLinearComponent_maskSub {R : V} (h : IsLinearComponent G R) :
    IsAcyclicComponent (G.maskSub A) R ∨ IsLinearComponent (G.maskSub A) R := by
  by_cases hA : IsAcyclicComponent (G.maskSub A) R
  · exact Or.inl hA
  · exact Or.inr ⟨hA, fun S hS p =>
      (stayMult_maskSub_le G A p).trans (h.2 S (mem_component_of_mem_component_maskSub G A hS) p.1)⟩

variable (B : ∀ R, Finset (G.Production R)) {s : V} (hs : G.IsMaskProductive B s)

omit [DecidableEq V] in
/-- A nonempty path of references in a restriction of `G` along a family, at a start that derives
within the family, is one in `G`. -/
theorem reachByStep_of_restrictToKept {x y : {R : V // R ∈ G.keptReachSet B s hs}}
    (h : ReachByStep (G.restrictToKept B s hs) x y) : ReachByStep G x.1 y.1 := by
  induction h with
  | single h => exact .single (h.elim fun p hp => ⟨p.1, hp⟩)
  | tail _ h ih => exact ih.tail (h.elim fun p hp => ⟨p.1, hp⟩)

/-- Two rules of a restriction of `G` along a family, at a start that derives within the family,
that share a component there share one in `G`. -/
theorem mem_component_of_mem_component_restrictToKept {x y : {R : V // R ∈ G.keptReachSet B s hs}}
    (h : y ∈ component (G.restrictToKept B s hs) x) : y.1 ∈ component G x.1 := by
  rw [mem_component_iff] at h ⊢
  exact h.imp (congrArg Subtype.val) fun h =>
    ⟨reachByStep_of_restrictToKept G B hs h.1, reachByStep_of_restrictToKept G B hs h.2⟩

/-- A kept production has in a restriction of `G` along a family, at a start that derives within the
family, at most the in-component references it has in `G`. -/
theorem stayMult_restrictToKept_le (x : {R : V // R ∈ G.keptReachSet B s hs})
    (p : (G.restrictToKept B s hs).Production x) :
    stayMult (G.restrictToKept B s hs) x p ≤ stayMult G x.1 p.1 := by
  calc stayMult (G.restrictToKept B s hs) x p
      = ∑ S ∈ (component (G.restrictToKept B s hs) x).map (Function.Embedding.subtype _),
          G.mult x.1 p.1 S := (Finset.sum_map (component (G.restrictToKept B s hs) x)
            (Function.Embedding.subtype _) (fun S => G.mult x.1 p.1 S)).symm
    _ ≤ stayMult G x.1 p.1 := Finset.sum_le_sum_of_subset fun S hS => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hS
        exact mem_component_of_mem_component_restrictToKept G B hs hy

/-- **A restriction along a family never creates a cycle**: for any family `B` of productions, empty
at some rules or not, a rule of the restriction of `G` along `B`, at a start that derives within
`B`, whose component in `G` is acyclic has an acyclic component in the restriction. -/
theorem isAcyclicComponent_restrictToKept (x : {R : V // R ∈ G.keptReachSet B s hs})
    (h : IsAcyclicComponent G x.1) : IsAcyclicComponent (G.restrictToKept B s hs) x :=
  (isAcyclicComponent_iff_not_reach_self _ x).2 fun h' =>
    (isAcyclicComponent_iff_not_reach_self G x.1).1 h (reachByStep_of_restrictToKept G B hs h')

/-- **A restriction along a family never raises a linear component's shape**: for any family `B` of
productions, empty at some rules or not, a rule of the restriction of `G` along `B`, at a start that
derives within `B`, whose component in `G` is linear has an acyclic or a linear component in the
restriction. -/
theorem isAcyclicComponent_or_isLinearComponent_restrictToKept
    (x : {R : V // R ∈ G.keptReachSet B s hs}) (h : IsLinearComponent G x.1) :
    IsAcyclicComponent (G.restrictToKept B s hs) x ∨
      IsLinearComponent (G.restrictToKept B s hs) x := by
  by_cases hA : IsAcyclicComponent (G.restrictToKept B s hs) x
  · exact Or.inl hA
  · exact Or.inr ⟨hA, fun y hy p => (stayMult_restrictToKept_le G B hs y p).trans
      (h.2 y.1 (mem_component_of_mem_component_restrictToKept G B hs hy) p.1)⟩
end Condensation

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V) (A : ∀ R, Finset (G.Production R))

/-- Reachability along the productions of a kept set is reachability in the masked skeleton. -/
theorem reach_maskSub_of_usedReaches (A : G.KeptSet) {s R : V}
    (h : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R) : (G.maskSub A).Reach s R :=
  (mem_reachSet _).1 (mem_reachSet_maskSub_iff_usedReaches.2 h)

/-- **A mask orphan is read by no kept production of a surviving rule**: for any family `A` of
productions, a rule the mask orphans is not reached from the start `s` along `A`, and no production
of `A` at a rule reached from `s` along `A` references it. -/
theorem IsMaskOrphan.unreferenced {s R : V} (h : G.IsMaskOrphan A s R) :
    ¬ CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧
      ∀ T, CountFlow.UsedReaches G (fun T q => q ∈ A T) s T → ∀ p ∈ A T, G.mult T p R = 0 :=
  ⟨h.2, fun _ hT p hp => Classical.byContradiction fun hm => h.2 (hT.step p hp hm)⟩

/-- **A rule every reference to which from the surviving rules is removed is orphaned**: for any
family `A` of productions, a rule other than the start `s` is orphaned when it is reachable from `s`
in `G` and every production that references it, at a rule reached from `s` along `A`, lies outside
`A`. -/
theorem isMaskOrphan_of_forall_not_mem {s R : V} (hR : G.Reach s R) (hne : R ≠ s)
    (h : ∀ T, CountFlow.UsedReaches G (fun T q => q ∈ A T) s T →
      ∀ p : G.Production T, G.mult T p R ≠ 0 → p ∉ A T) :
    G.IsMaskOrphan A s R := by
  refine (G.isMaskOrphan_iff A s R).2 ⟨hR, fun hm => ?_⟩
  cases hm with
  | refl => exact hne rfl
  | step hT q hq hm => exact h _ hT q hm hq

/-- A complete derivation every production of which lies in a family `A` of productions witnesses
productivity of its root within `A`. -/
theorem isMaskProductive_of_derivProductionCount [DecidableEq V] {R : V} (u : G.Derivation R)
    (hu : ∀ (T : V) (q : G.Production T), derivProductionCount G q u ≠ 0 → q ∈ A T) :
    G.IsMaskProductive A R := by
  induction u with
  | @node R p ch ih =>
      refine .step p (hu R p ?_) fun S hS => ih S ⟨0, Nat.pos_of_ne_zero hS⟩ fun T q hq => ?_
      · rw [CountFlow.derivProductionCount_node]
        simp
      · refine hu T q ?_
        rw [CountFlow.derivProductionCount_node]
        intro h0
        simp only [add_eq_zero, Finset.sum_eq_zero_iff] at h0
        exact hq (h0.2 ⟨S, ⟨0, Nat.pos_of_ne_zero hS⟩⟩ (Finset.mem_univ _))

section Corpus

variable [DecidableEq V] {s : V}

/-- A rule visited by a derivation of a corpus is reachable from the start along the productions
the corpus counts positively. -/
theorem usedReaches_supportMask_of_derivVisits_ne_zero {n : ℕ} (𝒟 : Fin n → G.Derivation s)
    (i : Fin n) {R : V} (h : derivVisits G (𝒟 i) R ≠ 0) :
    CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (Corpus.unweighted 𝒟).count T) s R :=
  (CountFlow.usedReaches_of_derivVisits_ne_zero G (𝒟 i) h).mono fun _ _ hq =>
    (G.mem_supportMask _ _).2 (Corpus.count_pos_of_derivProductionCount_ne_zero
      (Corpus.unweighted 𝒟) i hq)

/-- **The support mask of a corpus orphans no visited rule**: a rule a derivation of the corpus
visits is not reachable from the start in `G` without being reached along the productions the
corpus counts positively. -/
theorem not_isMaskOrphan_supportMask_of_visitCount_ne_zero {n : ℕ}
    (𝒟 : Fin n → G.Derivation s) {R : V}
    (h : ∃ i, ResidualLedger.visitCount G R (𝒟 i) ≠ 0) :
    ¬ (G.Reach s R ∧ ¬ CountFlow.UsedReaches G
      (fun T q => q ∈ G.supportMask (Corpus.unweighted 𝒟).count T) s R) := by
  obtain ⟨i, hi⟩ := h
  have hv : derivVisits G (𝒟 i) R ≠ 0 := by
    rw [← ResidualLedger.visitCount_cast]
    exact_mod_cast hi
  exact fun ho => ho.2 (G.usedReaches_supportMask_of_derivVisits_ne_zero 𝒟 i hv)

/-- Every rule reachable from the start along the productions a nonempty corpus counts positively
is visited by a derivation of the corpus. -/
theorem exists_derivVisits_ne_zero_of_usedReaches_supportMask {n : ℕ}
    (𝒟 : Fin n → G.Derivation s) (hn : 0 < n) {R : V}
    (h : CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (Corpus.unweighted 𝒟).count T)
      s R) :
    ∃ i, derivVisits G (𝒟 i) R ≠ 0 := by
  induction h with
  | refl =>
      refine ⟨⟨0, hn⟩, ?_⟩
      rw [CountFlow.derivVisits_eq_single_add_productionCount]
      simp
  | @step T S _ q hq hm _ =>
      obtain ⟨i, hi⟩ := Corpus.exists_derivProductionCount_ne_zero_of_count_pos _
        ((G.mem_supportMask _ q).1 hq)
      refine ⟨i, ?_⟩
      rw [CountFlow.derivVisits_eq_single_add_productionCount]
      intro h0
      simp only [add_eq_zero, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
        mul_eq_zero] at h0
      rcases h0.2 T q with h1 | h1
      · exact hi h1
      · exact hm (by exact_mod_cast h1)

/-- **The support mask of a nonempty corpus keeps a production at every rule it reaches**:
every rule reachable from the start along the productions the corpus counts
positively has a production the corpus counts positively. -/
theorem nonempty_supportMask_of_usedReaches {n : ℕ}
    (𝒟 : Fin n → G.Derivation s) (hn : 0 < n) :
    ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (Corpus.unweighted 𝒟).count T)
      s R → (G.supportMask (Corpus.unweighted 𝒟).count R).Nonempty := by
  intro R hR
  obtain ⟨i, hi⟩ := G.exists_derivVisits_ne_zero_of_usedReaches_supportMask 𝒟 hn hR
  rw [← CountFlow.sum_derivProductionCount_eq_derivVisits G (𝒟 i)] at hi
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact ⟨p, (G.mem_supportMask _ p).2
    (Corpus.count_pos_of_derivProductionCount_ne_zero (Corpus.unweighted 𝒟) i hp)⟩

/-- **The support mask of a nonempty corpus is productive at every rule it reaches**: every rule
reachable from the start along the productions the corpus counts positively derives through those
productions. -/
theorem isMaskProductive_supportMask_of_usedReaches {n : ℕ} (𝒟 : Fin n → G.Derivation s)
    (hn : 0 < n) :
    ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask (Corpus.unweighted 𝒟).count T)
      s R → G.IsMaskProductive (G.supportMask (Corpus.unweighted 𝒟).count) R := by
  intro R hR
  obtain ⟨i, hi⟩ := G.exists_derivVisits_ne_zero_of_usedReaches_supportMask 𝒟 hn hR
  obtain ⟨u, hu⟩ := ExpectedCounts.exists_subderivation_of_derivVisits_ne_zero G (𝒟 i) hi
  exact G.isMaskProductive_of_derivProductionCount _ u fun T q hq =>
    (G.mem_supportMask _ q).2
      (Corpus.count_pos_of_derivProductionCount_ne_zero (Corpus.unweighted 𝒟) i (hu T q hq))

open MeasureTheory in
open scoped ENNReal in
/-- A nonnegative flow vanishing outside a family `A` of productions and anchored at the unit mass
`e_s` of the start `s` is positive only at rules the start reaches along the productions of `A`. -/
theorem usedReaches_of_isAnchored {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {A : (R : V) → Finset (G.Production R)} {s : V}
    {N : G.ProdFun} (hnn : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ N R p)
    (hA : ∀ (R : V), ∀ p ∉ A R, N R p = (0 : ℝ)) (hanc : G.IsAnchored N (Pi.single s (1 : ℝ)))
    {R : V} {p : G.Production R} (hp : (0 : ℝ) < N R p) :
    CountFlow.UsedReaches G (fun T q => q ∈ A T) s R := by
  have hm : 0 < G.ruleMass N R := by
    rw [ruleMass_apply]
    exact lt_of_lt_of_le hp (Finset.single_le_sum (fun q _ => hnn R q) (Finset.mem_univ p))
  obtain ⟨T, hT, hreach⟩ := hanc R hm
  have hTs : T = s := by
    by_contra h
    rw [Pi.single_eq_of_ne h] at hT
    exact lt_irrefl _ hT
  subst hTs
  refine hreach.mono fun T q hq => ?_
  by_contra hq'
  rw [hA T q hq'] at hq
  exact lt_irrefl _ hq

open MeasureTheory in
open scoped ENNReal in
/-- A flow positive on the productions of a family `A` at the rules the start `s` reaches along the
productions of `A`, and zero elsewhere, is anchored at the unit mass `e_s` of `s`. -/
theorem isAnchored_of_face {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {A : (R : V) → Finset (G.Production R)} {s : V}
    {N : G.ProdFun}
    (hpos : ∀ (R : V) (p : G.Production R),
      CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R → (0 : ℝ) < N R p)
    (hzero : ∀ (R : V) (p : G.Production R),
      ¬(CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R) → N R p = (0 : ℝ)) :
    G.IsAnchored N (Pi.single s (1 : ℝ)) := by
  intro R hR
  obtain ⟨p, -, hp⟩ : ∃ p ∈ Finset.univ, N R p ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← ruleMass_apply]; exact hR.ne')
  have hface : CountFlow.UsedReaches G (fun T q => q ∈ A T) s R ∧ p ∈ A R := by
    by_contra h
    exact hp (hzero R p h)
  refine ⟨s, by simp, ?_⟩
  have key : ∀ {S : V}, CountFlow.UsedReaches G (fun T q => q ∈ A T) s S →
      CountFlow.UsedReaches G (fun T q => 0 < N T q) s S := by
    intro S hS
    induction hS with
    | refl => exact CountFlow.UsedReaches.refl
    | step h q hq hm ih => exact CountFlow.UsedReaches.step ih q (hpos _ _ ⟨h, hq⟩) hm
  exact key hface.1

end Corpus

end Skeleton

end PricedGrammars
