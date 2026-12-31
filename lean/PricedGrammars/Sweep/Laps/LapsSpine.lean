/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Skeleton.NodeSubtree
public import PricedGrammars.Sweep.Laps.DecoratedLaw
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# The chain of a cyclic component: forced stays along the paths below a node

In a derivation of the replicating duplication by the count labels that has nonzero likelihood
under the decorated skeleton's rows (`Laps.DecoratedSkeleton.rows`), every production applied is
allowed. Fix a cyclic component `C`. A *forced-stay copy* of `C` is a copy `⟨R, (ℓ, b)⟩` with
`R ∈ C`, `R` an exit rule (`Laps.IsCyclicExitRule`: a rule of `C` with at least one exit) and `ℓ ≠
0`. This file proves that, below a node whose rule lies in `C`, every path meets at most the node's
count of forced-stay copies (counted at the parent copy of each step), and that some path meets
exactly that many.

## Main results

* `Laps.DecoratedSkeleton.spine_forcedStays` — the two statements above, at every node of a labelled
  derivation of nonzero likelihood whose rule lies in a cyclic component `C`.
* `Laps.DecoratedSkeleton.forcedStays_le_count`,
  `Laps.DecoratedSkeleton.exists_forcedStays_eq_count` — the same, at the root of a labelled
  derivation of nonzero likelihood rooted in `C`.
* `Laps.DecoratedSkeleton.forcedStays_eq_zero_of_not_reach` — below a copy whose rule is outside `C`
  and reaches no rule of `C`, no path meets a forced-stay copy of `C`.

## Modeling decisions

* The forced stays of a path are counted on `DerivationNodes.Node.path`, which records at every step
  the parent copy; the node itself is not counted. The predicate is decided classically, so the
  count is a `List.filter` length of a `Classical.propDecidable` test.
* "Positive likelihood" is `Derivation.prob ≠ 0` under the decorated skeleton's rows; it makes every
  applied production allowed (`Laps.DecoratedSkeleton.allowed_of_rows_ne_zero`), which is all the
  argument uses: no hypothesis on the law `P` is needed.
* The node need not be an entry into `C`: the statement holds at every node whose rule is in `C`.

## Scope

The statements are about paths of one labelled derivation; nothing here is a statement about the
law of forced-stay counts, about the derivations of `G` themselves, or about components other than
the fixed `C`.

## Tags

decorated skeleton, forced stay, exit rule, chain, continuation, cyclic component, path
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation DerivationNodes

namespace DecoratedSkeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {σ : DecoratedSkeleton G}

/-- A production of a copy with a child at a copy references, in `G`, that copy's rule. -/
theorem refs_of_mult_ne_zero {x : Σ _ : V, σ.Label} {e : σ.replicate.Production x}
    {y : Σ _ : V, σ.Label} (h : σ.replicate.mult x e y ≠ 0) : Refs G x.1 y.1 := by
  refine ⟨e.1, fun h0 => h ?_⟩
  change (Finset.univ.filter fun i : Fin (G.mult x.1 e.1 y.1) => e.2 ⟨y.1, i⟩ = y.2).card = 0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i
  exact Fin.elim0 (Fin.cast h0 i)

/-- A derivation of nonzero likelihood has every sub-derivation of nonzero likelihood. -/
theorem prob_subtree_ne_zero {Q : σ.replicate.ProdFun} {x : Σ _ : V, σ.Label}
    {t : σ.replicate.Derivation x} (n : Node t) (ht : t.prob Q ≠ 0) : n.subtree.prob Q ≠ 0 := by
  induction n with
  | root => exact ht
  | child S i n ih =>
    rw [Derivation.prob_node] at ht
    refine ih fun h => ht ?_
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := ⟨S, i⟩) (Finset.mem_univ _) h)

open Classical in
/-- **No forced stay of `C` below a copy that cannot reach `C`**: below a copy whose rule lies
outside `C` and reaches no rule of `C`, no path meets a forced-stay copy of `C`. -/
theorem forcedStays_eq_zero_of_not_reach {C : Finset V} {x : Σ _ : V, σ.Label}
    {t : σ.replicate.Derivation x} (k : Node t) (hx : x.1 ∉ C)
    (hC : ∀ T ∈ C, ¬ Condensation.ReachByStep G x.1 T) :
    (k.path.filter fun st => @decide (st.1.1.1 ∈ C ∧ IsCyclicExitRule G st.1.1.1 ∧
      (st.1.1.2.1 : ℕ) ≠ 0) (Classical.propDecidable _)).length = 0 := by
  induction k with
  | root => rfl
  | @child x e ch S i k ih =>
    have href : Refs G x.1 S.1 := refs_of_mult_ne_zero (Fin.pos i).ne'
    rw [Node.path, List.filter_cons, if_neg (by simp [hx])]
    refine ih (fun hS => hC S.1 hS (Relation.TransGen.single href)) fun T hT hr =>
      hC T hT (Relation.TransGen.head href hr)

/-- A production of nonzero mass in the decorated skeleton's rows is allowed. -/
theorem allowed_of_rows_ne_zero {P : G.ProdFun} {x : Σ _ : V, σ.Label} {e : σ.replicate.Production
    x}
    (h : σ.rows P x e ≠ 0) : σ.Allowed x e := by
  by_contra he
  exact h (rows_eq_zero_of_not_allowed P he)

open Classical in
/-- **At most the drawn count of forced stays**: in a labelled derivation of nonzero likelihood
under the decorated skeleton's rows, rooted at a copy of a rule of the cyclic component `C`, every
path from the root meets at most as many forced-stay copies of `C` as the root's count. -/
theorem forcedStays_le_count {P : G.ProdFun} {C : Finset V} (hC : C ∈ cycComponents G)
    {x : Σ _ : V, σ.Label} {t : σ.replicate.Derivation x} (k : Node t)
    (ht : t.prob (σ.rows P) ≠ 0) (hx : x.1 ∈ C) :
    (k.path.filter fun st => @decide (st.1.1.1 ∈ C ∧ IsCyclicExitRule G st.1.1.1 ∧
      (st.1.1.2.1 : ℕ) ≠ 0) (Classical.propDecidable _)).length ≤ (x.2.1 : ℕ) := by
  induction k with
  | root => exact Nat.zero_le _
  | @child x e ch S i k ih =>
    rw [Derivation.prob_node] at ht
    have hrow : σ.rows P x e ≠ 0 := left_ne_zero_of_mul ht
    have hch : (ch S i).prob (σ.rows P) ≠ 0 := fun h =>
      ht (mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := ⟨S, i⟩) (Finset.mem_univ _) h))
    have he := allowed_of_rows_ne_zero hrow
    have hcomp : component G x.1 = C := CensusShape.component_eq_of_mem_cycComponents hC hx
    have hcyc : ¬ IsAcyclicComponent G x.1 :=
      CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hx
    have href : Refs G x.1 S.1 := refs_of_mult_ne_zero (Fin.pos i).ne'
    obtain ⟨i', hi'⟩ := (occIndex (Φ := fun _ => σ.Label) e.2 S.1 S.2).symm i
    rw [Node.path, List.filter_cons]
    by_cases hS : S.1 ∈ C
    · have hS' : S.1 ∈ component G x.1 := hcomp ▸ hS
      have hle := (count_le_of_allowed (o := ⟨S.1, i'⟩) he hcyc hS').1
      simp only at hle
      rw [hi'] at hle
      have hk := ih hch hS
      by_cases hr : x.1 ∈ C ∧ IsCyclicExitRule G x.1 ∧ (x.2.1 : ℕ) ≠ 0
      · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hr), List.length_cons]
        have hlt := count_lt_of_allowed_of_isCyclicExitRule (o := ⟨S.1, i'⟩) he hr.2.1 hr.2.2 hS'
        simp only at hlt
        rw [hi'] at hlt
        omega
      · rw [if_neg fun h => hr (@of_decide_eq_true _ (Classical.propDecidable _) h)]
        omega
    · have h0 := forcedStays_eq_zero_of_not_reach k hS fun T hT hr =>
        not_reach_component_of_not_mem G (hcomp ▸ hS) (Relation.TransGen.single href)
          (hcomp ▸ hT) hr
      by_cases hr : x.1 ∈ C ∧ IsCyclicExitRule G x.1 ∧ (x.2.1 : ℕ) ≠ 0
      · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) hr), List.length_cons, h0]
        have := hr.2.2
        omega
      · rw [if_neg fun h => hr (@of_decide_eq_true _ (Classical.propDecidable _) h), h0]
        exact Nat.zero_le _

open Classical in
/-- **A path with exactly the drawn count of forced stays**: in a labelled derivation of nonzero
likelihood under the decorated skeleton's rows, rooted at a copy of a rule of the cyclic component
`C`, some path from the root meets exactly as many forced-stay copies of `C` as the root's count. -/
theorem exists_forcedStays_eq_count {P : G.ProdFun} {C : Finset V} (hC : C ∈ cycComponents G)
    {x : Σ _ : V, σ.Label} (t : σ.replicate.Derivation x) (ht : t.prob (σ.rows P) ≠ 0)
    (hx : x.1 ∈ C) :
    ∃ k : Node t, (k.path.filter fun st => @decide (st.1.1.1 ∈ C ∧ IsCyclicExitRule G st.1.1.1 ∧
      (st.1.1.2.1 : ℕ) ≠ 0) (Classical.propDecidable _)).length = (x.2.1 : ℕ) := by
  induction t with
  | @node x e ch ih =>
    by_cases h0 : (x.2.1 : ℕ) = 0
    · exact ⟨Node.root _, by rw [h0]; rfl⟩
    rw [Derivation.prob_node] at ht
    have hrow : σ.rows P x e ≠ 0 := left_ne_zero_of_mul ht
    have he := allowed_of_rows_ne_zero hrow
    have hcomp : component G x.1 = C := CensusShape.component_eq_of_mem_cycComponents hC hx
    have hcyc : ¬ IsAcyclicComponent G x.1 :=
      CensusShape.not_isAcyclicComponent_of_mem_cycComponents hC hx
    have hstay : IsStay G x.1 e.1 := by
      by_cases hex : HasExit G x.1
      · have hne : (σ.keptCandidates x.1 x.2).Nonempty := by
          obtain ⟨p, S, hS, hm⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hx
          refine ⟨p, ?_⟩
          unfold keptCandidates
          rw [if_pos ⟨hcyc, h0, hex⟩, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, S, hcomp ▸ hS, hm⟩
        have hk := he.1
        rw [keptSet_eq_ite_keptCandidates] at hk
        rw [if_pos hne] at hk
        unfold keptCandidates at hk
        rw [if_pos ⟨hcyc, h0, hex⟩, Finset.mem_filter] at hk
        exact hk.2
      · by_contra hns
        exact hex ⟨e.1, hns⟩
    obtain ⟨S₀, hS₀, hm₀⟩ := hstay
    obtain ⟨o, ho, hot⟩ := exists_continuation_of_allowed (o₀ := ⟨S₀, ⟨0, Nat.pos_of_ne_zero hm₀⟩⟩)
      he hcyc h0 hS₀
    have hch : (ch ⟨o.1, e.2 o⟩ (occIndex (Φ := fun _ => σ.Label) e.2 o.1 (e.2 o) ⟨o.2, rfl⟩)).prob
        (σ.rows P) ≠ 0 := fun h =>
      ht (mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (i := ⟨⟨o.1, e.2 o⟩, occIndex (Φ := fun _ => σ.Label) e.2 o.1 (e.2 o) ⟨o.2, rfl⟩⟩)
        (Finset.mem_univ _) h))
    obtain ⟨k, hk⟩ := ih _ _ hch (hcomp ▸ ho)
    refine ⟨Node.child _ _ k, ?_⟩
    change (List.filter _ (⟨⟨x, e⟩, ⟨_, _⟩⟩ :: k.path)).length = _
    rw [List.filter_cons]
    simp only at hk hot
    rw [hot] at hk
    by_cases hex : HasExit G x.1
    · rw [if_pos (@decide_eq_true _ (Classical.propDecidable _) ⟨hx, ⟨hcyc, hex⟩, h0⟩),
        List.length_cons, hk]
      unfold target
      rw [if_pos hex]
      omega
    · rw [if_neg (fun h => hex (@of_decide_eq_true _ (Classical.propDecidable _) h).2.1.2), hk]
      unfold target
      rw [if_neg hex]

open Classical in
/-- **The chain**: in a labelled derivation of nonzero likelihood under the decorated skeleton's
rows, at every node whose rule lies in the cyclic component `C`, every path from that node down its
sub-derivation meets at most the node's count of forced-stay copies of `C` (counted at the parents
along the path), and some path meets exactly that many. -/
theorem spine_forcedStays {P : G.ProdFun} {C : Finset V} (hC : C ∈ cycComponents G)
    {x : Σ _ : V, σ.Label} (u : σ.replicate.Derivation x) (hu : u.prob (σ.rows P) ≠ 0)
    (n : Node u) (hn : n.rule.1 ∈ C) :
    (∀ k : Node n.subtree, (k.path.filter fun st => @decide (st.1.1.1 ∈ C ∧ IsCyclicExitRule G
        st.1.1.1 ∧
      (st.1.1.2.1 : ℕ) ≠ 0) (Classical.propDecidable _)).length ≤ (n.rule.2.1 : ℕ)) ∧
    ∃ k : Node n.subtree, (k.path.filter fun st => @decide (st.1.1.1 ∈ C ∧ IsCyclicExitRule G
        st.1.1.1 ∧
      (st.1.1.2.1 : ℕ) ≠ 0) (Classical.propDecidable _)).length = (n.rule.2.1 : ℕ) :=
  ⟨fun k => forcedStays_le_count hC k (prob_subtree_ne_zero n hu) hn,
    exists_forcedStays_eq_count hC n.subtree (prob_subtree_ne_zero n hu) hn⟩

end DecoratedSkeleton

end Laps

end PricedGrammars
