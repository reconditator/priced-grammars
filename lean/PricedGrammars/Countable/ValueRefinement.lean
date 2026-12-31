/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LivePartDerivations
public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.PricingLumping
public import PricedGrammars.Countable.SkeletonRuleIso
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.AutomatonCopy
import PricedGrammars.Countable.ConditionedLawChart

/-!
# Annotations by countably many values: unbounded counts, value refinements

Two annotations of a countable skeleton `G` by countably many values per rule, on the rooted
labelled copy.

*A count that never rises inside a component.* Label every rule by values carrying a count, with
finitely many values per count (a remaining number of laps and a bit, the count unbounded). On a
skeleton in class WF, if along every production of nonzero weight a child in the parent's component
of `G` carries a count at most the parent's, chains of references descend lexicographically in
(component of `G`, count), and the narrowed part of the table from the root is in class WF wherever
the root's tree total is nonzero. The general tool is a rank lemma with finite levels: a rank into a
well-founded order that never rises along a reference and takes each value on finitely many of the
rules a rule reaches puts a skeleton in class WF.

*A refinement by infinitely many values* is not well-founded at a cyclic rule: if `R` lies on a
cycle, every copy `⟨R, j⟩` reaches every copy `⟨R, k⟩`, one infinite component. Its pricing is exact
all the same, by lumping: a value share vector `ν` (a share vector on the values of every rule) and
a share profile `sp` give the value share profile `sp_p·Π_z ν(c_z)`, whose masses of (charge,
reference multiset with the values forgotten) at a copy `⟨R, a⟩` do not depend on `a`; on finitely
many rules, under a charge floor and a positive fresh-start charge, the value share profile is
exact.

## Main definitions

* `CountableSkeleton.LabeledCopy.valueShares` — the value share profile.

## Main results

* `CountableSkeleton.isClassWF_of_rank_le` — the rank lemma with finite levels.
* `CountableSkeleton.LabeledCopy.isClassWF_livePart_of_count_le` — on a skeleton in class WF, a
  count annotation with finitely many values per count that never rises inside a component gives a
  narrowed part in class WF at every table whose root total is nonzero (no hypothesis at any other
  copy); the count may be unbounded.
* `CountableSkeleton.SkeletonRuleIso.isClassWF` — class WF carries along an isomorphism of
  skeletons.
* `CountableSkeleton.LabeledCopy.refs_rootedCopy_of_refs`,
  `CountableSkeleton.LabeledCopy.transGen_rootedCopy_of_transGen` — references and paths lift to
  every pair of values.
* `CountableSkeleton.LabeledCopy.not_isClassWF_rootedCopy` — a rule on a cycle with infinitely
  many values puts the copy outside class WF.
* `CountableSkeleton.LabeledCopy.isPricingLumpable_valueShares` — the value share profile is
  lumpable along forgetting the values, at the copy charge; any skeleton, charge and shares.
* `CountableSkeleton.LabeledCopy.isShareProfile_valueShares`,
  `CountableSkeleton.LabeledCopy.productive_rootedCopy`,
  `CountableSkeleton.LabeledCopy.hasChargeFloor_copyCharge` — a share profile, productivity and
  a charge floor carry to the copy.
* `CountableSkeleton.LabeledCopy.isExactProfile_valueShares` — on finitely many rules
  with a charge floor, a positive value share vector and `γ₀ > 0`, the value share profile is
  exact.

## Modeling decisions

* **Value share vector, not a law.** `ν` only builds shares on the copy: at every rule a strictly
  positive vector summing to one on the values; nothing is drawn from it and no row is edited.
* **Forgetting the values** is the rule map `Option.map Sigma.fst` from the copy's rules to
  `Option V` (the root to `none`); the lumping is along it, at the copy charge (`γ` at the copies,
  `γ₀` at the fresh start).
* **The count** is any map from the values to `ℕ` with finite fibres; Laps' remaining count with
  its reach bit (values `ℕ × Bool`, count the first coordinate) is one.

## Scope

* The countable decorated skeleton of Laps itself (its allowed productions at an unbounded count)
  is not built; the class-WF statement covers every table on the copy whose kept productions do
  not raise the count inside a component.
* Exactness of the value share profile is stated on finitely many rules of `G` (through the
  lumping onto finitely many classes); at countably many rules it is not stated.
* Labelling every node by its whole subtree, and the depth-indexed unrolling without a bound, are
  not treated here.

## Tags

class WF, rank, count, value refinement, value share vector, lumping, exact profile, labelled copy
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

/-! ### A rank that never rises, with finite levels -/

section RankLe

variable {V : Type*} {G : CountableSkeleton V} {α : Type*} [PartialOrder α]

theorem rank_le_of_reach_of_le {r : V → α} (hr : ∀ R S, G.Refs R S → r S ≤ r R) {R S : V}
    (h : G.Reach R S) : r S ≤ r R := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (hr _ _ hbc).trans ih

/-- **The rank lemma with finite levels**: a rank into a well-founded order that never rises
along a reference, and takes each value on finitely many of the rules a rule reaches, puts a
countable skeleton in class WF; its components lie within one level. -/
theorem isClassWF_of_rank_le [WellFoundedLT α] (r : V → α)
    (hr : ∀ R S, G.Refs R S → r S ≤ r R)
    (hfin : ∀ R, {S | G.Reach R S ∧ r S = r R}.Finite) : G.IsClassWF := by
  have hcomp : ∀ R, G.component R ⊆ {S | G.Reach R S ∧ r S = r R} := fun R S hS =>
    ⟨hS.1, le_antisymm (rank_le_of_reach_of_le hr hS.1) (rank_le_of_reach_of_le hr hS.2)⟩
  refine ⟨fun R => (hfin R).subset (hcomp R), ?_⟩
  let lvl : V → Set V := fun R => {S | G.Reach R S ∧ r S = r R}
  have hinv : ∀ R S, G.componentSetoid R S → (r R, (lvl R).ncard) = (r S, (lvl S).ncard) := by
    intro R S h
    have hrs : r R = r S := le_antisymm (rank_le_of_reach_of_le hr h.2)
      (rank_le_of_reach_of_le hr h.1)
    have hl : lvl R = lvl S := by
      ext T
      simp only [lvl, Set.mem_ofPred_eq, hrs]
      exact ⟨fun hT => ⟨h.2.trans hT.1, hT.2⟩, fun hT => ⟨h.1.trans hT.1, hT.2⟩⟩
    rw [hrs, hl]
  let f : G.Component → α × ℕ := Quotient.lift (fun R => (r R, (lvl R).ncard)) hinv
  have hf : ∀ C D : G.Component, C < D → Prod.Lex (· < ·) (· < ·) (f C) (f D) := by
    intro C D
    induction C using Quotient.inductionOn with
    | h S =>
    induction D using Quotient.inductionOn with
    | h R =>
    intro hlt
    have hRS : G.Reach R S := hlt.le
    have hSR : ¬ G.Reach S R := fun h => hlt.ne (Quotient.sound ⟨h, hRS⟩)
    change Prod.Lex (· < ·) (· < ·) (r S, (lvl S).ncard) (r R, (lvl R).ncard)
    rcases (rank_le_of_reach_of_le hr hRS).lt_or_eq with h | h
    · exact Prod.Lex.left _ _ h
    · rw [h]
      refine Prod.Lex.right _ (Set.ncard_lt_ncard ?_ (hfin R))
      refine ⟨fun T hT => ⟨hRS.trans hT.1, hT.2.trans h⟩, fun hsub => hSR ?_⟩
      exact (hsub ⟨Relation.ReflTransGen.refl, rfl⟩).1
  exact ⟨Subrelation.wf (fun {C D} h => hf C D h)
    (InvImage.wf f (WellFounded.prod_lex wellFounded_lt wellFounded_lt))⟩

/-- **Class WF carries along an isomorphism of skeletons**: the component of the corresponding
rule is a rank that never rises along a reference, with finite levels. -/
theorem SkeletonRuleIso.isClassWF {V' : Type*} {G' : CountableSkeleton V'}
    (e : SkeletonRuleIso G G') (hG : G.IsClassWF) : G'.IsClassWF := by
  have := hG.2
  refine isClassWF_of_rank_le (fun R' => G.toComponent (e.ruleEquiv.symm R'))
    (fun R' S' ⟨p', hp'⟩ => ?_) fun R' => ?_
  · obtain ⟨R, rfl⟩ := e.ruleEquiv.surjective R'
    obtain ⟨S, rfl⟩ := e.ruleEquiv.surjective S'
    obtain ⟨p, rfl⟩ := (e.productionEquiv R).surjective p'
    rw [e.mult_eq] at hp'
    simp only [Equiv.symm_apply_apply]
    exact Relation.ReflTransGen.single ⟨p, hp'⟩
  · refine ((hG.1 (e.ruleEquiv.symm R')).image e.ruleEquiv).subset fun S' hS' => ?_
    exact ⟨e.ruleEquiv.symm S', toComponent_eq_toComponent_iff.mp hS'.2.symm, by simp⟩

end RankLe

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-! ### A count that never rises inside a component -/

/-- **A count annotation that never rises inside a component is well-founded**: on a skeleton in
class WF, label every rule by countably many values with a count, finitely many values per count
(the remaining laps and a bit, say). If along every production of nonzero weight a child in the
parent's component carries a count at most the parent's, then wherever the root's tree total is
nonzero the narrowed part of the table from the root is in class WF: chains descend
lexicographically in (component, count). The count may be unbounded. -/
theorem isClassWF_livePart_of_count_le (hG : G.IsClassWF) (κ : ∀ R, Φ R → ℕ)
    (hκ : ∀ R n, {a : Φ R | κ R a = n}.Finite) (s : V)
    (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    (hs : (rootedCopy G Φ s).extinctionVector ω none ≠ 0)
    (hω : ∀ (R : V) (a : Φ R) (e : ReplicatedProduction G Φ R) z, ω (some ⟨R, a⟩) e ≠ 0 →
      z.1.1 ∈ G.component R → κ z.1.1 (e.2 z) ≤ κ R a) :
    ((rootedCopy G Φ s).narrowPart ω none hs).IsClassWF := by
  classical
  let r₀ : Option (Σ R : V, Φ R) → WithTop (Lex (G.Component × ℕ)) :=
    fun x => x.elim ⊤ fun y => ((toLex (G.toComponent y.1, κ y.1 y.2) : Lex (G.Component × ℕ)) :
      WithTop (Lex (G.Component × ℕ)))
  have hstep : ∀ x (e : (rootedCopy G Φ s).Production x) y,
      (rootedCopy G Φ s).productiveTable ω x e ≠ 0 →
      (rootedCopy G Φ s).mult x e y ≠ 0 → r₀ y ≤ r₀ x := by
    intro x e y he' hy
    have he := ((productiveTable_ne_zero_iff ω x e).mp he').1
    cases x with
    | none => exact le_top
    | some x =>
      obtain ⟨R, a⟩ := x
      rw [rootedCopy_mult_some] at hy
      obtain ⟨z, rfl⟩ := exists_refTarget_of_copyMult_ne_zero _ hy
      change ((toLex (G.toComponent z.1.1, κ z.1.1 (e.2 z)) : Lex (G.Component × ℕ)) :
          WithTop (Lex (G.Component × ℕ))) ≤
        ((toLex (G.toComponent R, κ R a) : Lex (G.Component × ℕ)) :
          WithTop (Lex (G.Component × ℕ)))
      rw [WithTop.coe_le_coe]
      have href : G.Refs R z.1.1 := ⟨e.1, Finsupp.mem_support_iff.mp z.1.2⟩
      by_cases hz : z.1.1 ∈ G.component R
      · have hc : G.toComponent z.1.1 = G.toComponent R :=
          (toComponent_eq_toComponent_iff.mpr hz).symm
        exact Prod.Lex.toLex_mono ⟨hc.le, hω R a e z he hz⟩
      · refine (Prod.Lex.lt_iff.mpr (Or.inl ?_)).le
        refine lt_of_le_of_ne (toComponent_le_toComponent_iff.mpr
          (Relation.ReflTransGen.single href)) fun hc => hz ?_
        exact toComponent_eq_toComponent_iff.mp hc.symm
  have := hG.2
  refine isClassWF_of_rank_le (fun x => r₀ x.1) (fun x y ⟨e, he⟩ => hstep x.1 e.1 y.1 e.2 he)
    fun x => ?_
  have hT : {y | r₀ y = r₀ x.1}.Finite := by
    obtain ⟨x, hx⟩ := x
    cases x with
    | none =>
      refine (Set.finite_singleton none).subset fun y hy => ?_
      cases y with
      | none => rfl
      | some y => exact absurd hy WithTop.coe_ne_top
    | some x =>
      obtain ⟨R, a⟩ := x
      refine ((hG.1 R).biUnion fun S _ => (hκ S (κ R a)).image fun b =>
        (some ⟨S, b⟩ : Option (Σ R : V, Φ R))).subset fun y hy => ?_
      cases y with
      | none => exact absurd hy.symm WithTop.coe_ne_top
      | some y =>
        obtain ⟨S, b⟩ := y
        have h' := Prod.ext_iff.mp (toLex.injective (WithTop.coe_injective hy))
        exact Set.mem_biUnion (x := S) (toComponent_eq_toComponent_iff.mp h'.1.symm)
          ⟨b, h'.2, rfl⟩
  exact (hT.preimage Subtype.val_injective.injOn).subset fun S hS => hS.2

/-! ### A refinement by countably many values of a cyclic rule is one infinite component -/

/-- **A reference lifts to every pair of values**: if `R` references `S`, every copy `⟨R, a⟩`
references every copy `⟨S, b⟩` of the rooted labelled copy. -/
theorem refs_rootedCopy_of_refs (s : V) {R S : V} (h : G.Refs R S) (a : Φ R) (b : Φ S) :
    (rootedCopy G Φ s).Refs (some ⟨R, a⟩) (some ⟨S, b⟩) := by
  classical
  obtain ⟨p, hp⟩ := h
  let c : ValueTuple G Φ p := fun z => if hz : z.1.1 = S then hz ▸ b else Classical.arbitrary _
  refine ⟨(⟨p, c⟩ : ReplicatedProduction G Φ R), ?_⟩
  rw [rootedCopy_mult_some, copyMult_apply, Ne, Finset.card_eq_zero, ← Ne,
    ← Finset.nonempty_iff_ne_empty]
  refine ⟨⟨⟨S, Finsupp.mem_support_iff.mpr hp⟩, ⟨0, Nat.pos_of_ne_zero hp⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [refTarget, c]

/-- **A path lifts to every pair of values**: a path of references from `R` to `S` of positive
length lifts to a path from every copy `⟨R, a⟩` to every copy `⟨S, b⟩`. -/
theorem transGen_rootedCopy_of_transGen (s : V) {R S : V} (h : Relation.TransGen G.Refs R S)
    (a : Φ R) (b : Φ S) :
    Relation.TransGen (rootedCopy G Φ s).Refs (some ⟨R, a⟩) (some ⟨S, b⟩) := by
  induction h with
  | single h => exact .single (refs_rootedCopy_of_refs s h a b)
  | tail _ hbc ih => exact .tail (ih (Classical.arbitrary _)) (refs_rootedCopy_of_refs s hbc _ b)

/-- **A refinement by infinitely many values of a cyclic rule is not well-founded**: if `R` lies
on a cycle of references and has infinitely many values, all copies `⟨R, b⟩` lie in one
component of the rooted labelled copy, an infinite one, so the copy is not in class WF (on
`R → ⟨R⟩ | a` by `ℕ` every `⟨R, j⟩` reaches every `⟨R, k⟩`). -/
theorem not_isClassWF_rootedCopy (s : V) {R : V} (hR : Relation.TransGen G.Refs R R)
    [Infinite (Φ R)] : ¬ (rootedCopy G Φ s).IsClassWF := by
  intro hWF
  let a : Φ R := Classical.arbitrary _
  have hsub : Set.range (fun b : Φ R => (some ⟨R, b⟩ : Option (Σ R : V, Φ R))) ⊆
      (rootedCopy G Φ s).component (some ⟨R, a⟩) := by
    rintro _ ⟨b, rfl⟩
    exact ⟨(transGen_rootedCopy_of_transGen s hR a b).to_reflTransGen,
      (transGen_rootedCopy_of_transGen s hR b a).to_reflTransGen⟩
  have hinj : Function.Injective fun b : Φ R => (some ⟨R, b⟩ : Option (Σ R : V, Φ R)) :=
    fun b₁ b₂ h => by simpa using h
  exact ((Set.infinite_range_of_injective hinj).mono hsub) (hWF.1 _)

/-! ### The value share profile: exactness by lumping along forgetting -/

variable (Φ) in
/-- **The value share profile** of a share profile `sp` of `G` and a value share vector `ν` (a share
vector on the values of every rule): the start value `a` gets `ν_s(a)`, and the replicated
production `⟨p, c⟩` at a copy gets `sp_p·Π_z ν(c_z)`, the product over the references. -/
def valueShares (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (s : V) :
    ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞
  | none, a => ν s (ULift.down a)
  | some x, e => sp x.1 (e : ReplicatedProduction G Φ x.1).1 *
      ∏ z, ν z.1.1 ((e : ReplicatedProduction G Φ x.1).2 z)

omit [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)] in
/-- Forgetting the values sends the reference multiset of a replicated production to the rules that
its production references. -/
theorem mapDomain_copyMult {R : V} (e : ReplicatedProduction G Φ R) :
    (copyMult G Φ e).mapDomain (Option.map Sigma.fst) =
      ∑ z : Σ S : (G.mult R e.1).support, Fin (G.mult R e.1 S),
        Finsupp.single (some (z.1.1 : V)) 1 := by
  rw [copyMult, Finsupp.mapDomain_finsetSum]
  simp [Finsupp.mapDomain_single, refTarget]

open Classical in
/-- The value share profile at a copy: the masses of (charge, forgotten reference multiset) are
`sp`'s. Here the value shares `ν` have total one at every rule. -/
theorem tsum_ite_valueShares_some (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1)
    (s : V) (R : V) (a : Φ R) (k : ℝ≥0 × (Option V →₀ ℕ)) :
    ∑' e : (rootedCopy G Φ s).Production (some ⟨R, a⟩),
        (if (copyCharge Φ γ s γ₀ (some ⟨R, a⟩) e,
            ((rootedCopy G Φ s).mult (some ⟨R, a⟩) e).mapDomain (Option.map Sigma.fst)) = k
          then valueShares Φ sp ν s (some ⟨R, a⟩) e else 0) =
      ∑' p : G.Production R,
        if (γ R p, ∑ z : Σ S : (G.mult R p).support, Fin (G.mult R p S),
            Finsupp.single (some (z.1.1 : V)) 1) = k then sp R p else 0 := by
  change ∑' e : ReplicatedProduction G Φ R, _ = _
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun p => ?_
  change ∑' c : ValueTuple G Φ p, (if (γ R p, (copyMult G Φ ⟨p, c⟩).mapDomain
    (Option.map Sigma.fst)) = k then sp R p * ∏ z, ν z.1.1 (c z) else 0) = _
  simp_rw [mapDomain_copyMult]
  split_ifs
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod
      (fun (z : Σ S : (G.mult R p).support, Fin (G.mult R p S)) (b : Φ z.1.1) => ν z.1.1 b)]
    simp [hν]
  · simp

/-- **The value share profile is lumpable along forgetting the values**: at the copy charge, the
masses of (charge, forgotten reference multiset) at a copy `⟨R, a⟩` do not depend on the value `a`.
Here the value shares `ν` have total one at every rule. -/
theorem isPricingLumpable_valueShares (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (sp : ∀ R, G.Production R → ℝ≥0∞) (ν : ∀ R, Φ R → ℝ≥0∞) (hν : ∀ R, ∑' a, ν R a = 1)
    (s : V) :
    (rootedCopy G Φ s).IsPricingLumpable (copyCharge Φ γ s γ₀) (valueShares Φ sp ν s)
      (Option.map Sigma.fst) := by
  intro x x' hxx' k
  cases x with
  | none =>
    cases x' with
    | none => rfl
    | some x' => exact absurd hxx' (by simp)
  | some x =>
    cases x' with
    | none => exact absurd hxx' (by simp)
    | some x' =>
      obtain ⟨R, a⟩ := x
      obtain ⟨R', a'⟩ := x'
      have hR : R = R' := by simpa using hxx'
      subst hR
      convert (tsum_ite_valueShares_some γ γ₀ sp ν hν s R a k).trans
        (tsum_ite_valueShares_some γ γ₀ sp ν hν s R a' k).symm

/-- **The value share profile is a share profile** for a share profile `sp` and a positive value
share vector `ν`. -/
theorem isShareProfile_valueShares {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    {ν : ∀ R, Φ R → ℝ≥0∞} (hν : ∀ R, ∑' a, ν R a = 1) (hν0 : ∀ R a, ν R a ≠ 0) (s : V) :
    (rootedCopy G Φ s).IsShareProfile (valueShares Φ sp ν s) := by
  have hνt : ∀ R a, ν R a ≠ ⊤ := fun R a =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum a).trans (hν R).le)
  refine ⟨fun x e => ?_, fun x => ?_⟩
  · cases x with
    | none => exact ⟨pos_iff_ne_zero.mpr (hν0 _ _), hνt _ _⟩
    | some x =>
      refine ⟨ENNReal.mul_pos (hsp.1 _ _).1.ne' (Finset.prod_ne_zero_iff.mpr fun z _ =>
        hν0 _ _), ENNReal.mul_ne_top (hsp.1 _ _).2 (ENNReal.prod_ne_top fun z _ => hνt _ _)⟩
  · cases x with
    | none =>
      exact (Equiv.ulift.tsum_eq (fun a => ν s a)).trans (hν s)
    | some x =>
      obtain ⟨R, a⟩ := x
      change ∑' e : ReplicatedProduction G Φ R, sp R e.1 * ∏ z, ν z.1.1 (e.2 z) = 1
      rw [ENNReal.tsum_sigma']
      refine (tsum_congr fun p => ?_).trans (hsp.2 R)
      change ∑' b : ValueTuple G Φ p, sp R p * ∏ z, ν z.1.1 (b z) = sp R p
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_pi_prod
        (fun (z : Σ S : (G.mult R p).support, Fin (G.mult R p S)) (b : Φ z.1.1) => ν z.1.1 b)]
      simp [hν]

/-- Under the table `1` every fibre mass is at least one. -/
theorem one_le_fiberMass_one (s : V) {R : V} (τ : G.Derivation R) (a : Φ R) :
    1 ≤ fiberMass s (fun _ _ => (1 : ℝ≥0∞)) τ a := by
  induction τ with
  | @node R p ch ih =>
    rw [fiberMass_node]
    refine le_trans ?_ (ENNReal.le_tsum (fun _ => Classical.arbitrary _))
    rw [one_mul]
    exact Finset.one_le_prod' fun z _ => ih z.1.1 z.2 _

/-- **The rooted labelled copy of a productive skeleton is productive.** -/
theorem productive_rootedCopy (hG : G.Productive) (s : V) : (rootedCopy G Φ s).Productive := by
  have hsome : ∀ (R : V) (a : Φ R),
      (rootedCopy G Φ s).extinctionVector (fun _ _ => (1 : ℝ≥0∞)) (some ⟨R, a⟩) ≠ 0 := by
    intro R a
    obtain ⟨τ⟩ := nonempty_derivation_of_isProductive G (hG R)
    rw [extinctionVector_rootedCopy_some]
    exact ne_of_gt (lt_of_lt_of_le one_pos ((one_le_fiberMass_one s τ a).trans
      (ENNReal.le_tsum τ)))
  intro x
  refine isProductive_of_extinctionVector_ne_zero (Q := fun _ _ => (1 : ℝ≥0∞)) ?_
  cases x with
  | none =>
    rw [extinctionVector_rootedCopy_none]
    refine fun h => hsome s (Classical.arbitrary _) ?_
    have := ENNReal.tsum_eq_zero.mp h (Classical.arbitrary _)
    rwa [one_mul] at this
  | some x => exact hsome x.1 x.2

/-- **The copy charge keeps a charge floor** on the rooted labelled copy: a floor of `γ` and a
positive fresh-start charge give it one. -/
theorem hasChargeFloor_copyCharge {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hγ₀ : 0 < γ₀) (s : V) :
    (rootedCopy G Φ s).HasChargeFloor (copyCharge Φ γ s γ₀) := by
  obtain ⟨c, hc, hcle⟩ := hfl
  refine ⟨min c γ₀, lt_min hc hγ₀, fun x e => ?_⟩
  cases x with
  | none => exact min_le_right _ _
  | some x => exact (min_le_left _ _).trans (hcle x.1 _)

/-- **A refinement by countably many values is exact by lumping**: on a skeleton with finitely many
rules, productive or not, and a charge floor, for a share profile `sp`, a positive value share
vector `ν` and a positive fresh-start charge, the value share profile on the rooted labelled copy
(by any countable value sets) is exact; no well-foundedness of the copy is used. -/
theorem isExactProfile_valueShares [Finite V] {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀) {sp : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : G.IsShareProfile sp) {ν : ∀ R, Φ R → ℝ≥0∞} (hν : ∀ R, ∑' a, ν R a = 1)
    (hν0 : ∀ R a, ν R a ≠ 0) (s : V) :
    (rootedCopy G Φ s).IsExactProfile (copyCharge Φ γ s γ₀) (valueShares Φ sp ν s) :=
  (isPricingLumpable_valueShares γ γ₀ sp ν hν s).isExactProfile
    (isShareProfile_valueShares hsp hν hν0 s) (hasChargeFloor_copyCharge hfl hγ₀ s)

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
