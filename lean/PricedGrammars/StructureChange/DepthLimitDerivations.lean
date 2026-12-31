/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.ChargedSplit
public import PricedGrammars.StructureChange.DepthLimit
import PricedGrammars.StructureChange.Annotation
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.DepthEnvelope
import PricedGrammars.StructureChange.UnionComposeAdmissibility

/-!
# Depth-limited skeletons: admissibility and the derivations they keep

The depth replication at a bound `K` replicates every rule once per depth `d < K`; the depth kept
set keeps, at the copy `(R, d)`, the replicated productions whose child occurrences all go to depth
`d + 1`; the grow skeleton is the restriction of the depth replication along the depth kept set at
the start at depth `0`, and the full skeleton the restriction along the full kept set (the depth
kept set without the terminal productions above the deepest level). This file proves what these
skeletons are, as grammars.

* **Refusal.** On a skeleton, the grow skeleton is refused exactly when the start
  has no derivation of height at most `K`.
* **Admissibility.** When not refused, each is preconditioned and productive, and is an
  admissible grammar at the charge that gives the copy of a production the charge of the production
  it copies, whenever that charge is active on the base grammar.
* **Derivations.** Forgetting the depth is a coarsening onto the base skeleton; its tree map from
  the start is a bijection onto the base derivations of height at most `K` (grow), respectively
  onto those whose terminal productions all sit at depth `K - 1` (full); it keeps the number of
  production nodes and turns accumulated charge into accumulated pulled-back charge.
* **The ramp.** Over a nonempty ramp of bounds, the union of the unrefused grow (or full) skeletons
  under a fresh start is an admissible grammar at the copied charges of a charge active on the base
  grammar and at positive start charges.

## Main definitions

* `Skeleton.growForget`, `Skeleton.fullForget` — forgetting the depth, as a coarsening from the
  grow (resp. full) skeleton onto the base skeleton.
* `Skeleton.Derivation.LeafLevel` — every terminal production of a derivation, read from
  a root at a given depth, sits at the deepest level `K - 1`.
* `Skeleton.ReachesIn` — a rule reached from the start in exactly `k` steps.

## Main results

* `Skeleton.height_growForget_add_le`, `Skeleton.height_fullForget_add_le` — the image of a
  derivation from a copy at depth `d` has height at most `K - d`.
* `Skeleton.height_forget_fullStart` — the image of a derivation of the full skeleton at `K` from
  its start has height exactly `K`.
* `Skeleton.isMaskProductive_depthMask_iff`, `Skeleton.depthCopy_mem_keptProductiveMask_iff` — a
  copy `(R, d)` derives within the depth kept set exactly when `R` has a derivation of height at
  most `K - d`; a production, at a depth with room for its children, survives exactly when every
  rule it references derives one level down.
* `Skeleton.isGrowRefused_iff`, `Skeleton.isFullRefused_iff` — refusal of the grow (resp. full)
  skeleton read on the base derivations (none of height at most `K`, resp. none with every terminal
  production at depth `K - 1`), on a skeleton.
* `Skeleton.growGrammar_isAdmissibleGrammar`, `Skeleton.fullGrammar_isAdmissibleGrammar` —
  admissibility, at an unrefused bound, at the copied charge of a charge active on the base grammar.
* `Skeleton.growGrammar_derivations`, `Skeleton.fullGrammar_derivations` — the forgetting
  coarsening, its bijection on derivations and the accumulated charge; the first states the size too
  (`Coarsening.nodeCount_forget` gives it for every coarsening).
* `Skeleton.rampedGrow_isAdmissibleGrammar`, `Skeleton.rampedFull_isAdmissibleGrammar` — the ramped
  union over a nonempty ramp of unrefused bounds is an admissible grammar, at the copied charges of
  a charge active on the base grammar and at positive start charges.
* `Skeleton.growProductionEquivOfLt`, `Skeleton.growProductionEquivOfLast` — the productions
  of a surviving copy: all productions of the rule above the deepest level when every referenced
  copy derives within the depth kept set, and the terminal productions at the deepest level.
* `Skeleton.reach_depthUnrolled_iff`, `Skeleton.reachesIn_of_mem_reachSet`,
  `Skeleton.mem_reachSet_of_reachesIn` — a copy reached along the depth kept set sits at the number
  of steps it took; on a productive skeleton, above the largest productive depth every such copy is
  a rule of the grow skeleton.
* `Skeleton.not_isGrowRefused_of_sup_depth_le` — on a productive skeleton, the grow
  skeleton is not refused at a bound at least the largest productive depth.

## Modeling decisions

* **The forgetting coarsening is a composite.** `growForget` is the coarsening of the restriction
  along the depth kept set onto the depth replication followed by the coarsening of the replication
  onto `G`.
* **Unrefused bounds are proofs.** The grow and full skeletons, their rules and starts take the
  proof that the bound is not refused, and so does every statement about them here; a grow ramp
  takes it at its first bound, a full ramp at every bound of its range. Where a statement's other
  hypotheses already give the proof (a bound above the largest productive depth on a productive
  skeleton), it is built from them (`Skeleton.not_isGrowRefused_of_sup_depth_le`).
* **Derivations, not strings.** Every statement is about complete derivations read through the
  tree map `Coarsening.forget`; height is `DerivationLaw.height`, in which a single
  terminal node has height one.
* **Charges are production functions.** The copied charge is the production function
  `fun x e => γ x.1 (depthForgetProduction e)` on the depth replication read on the restriction
  by `keptProdFun`; no probability is read.

## Scope

The ramped clause needs a nonempty ramp (`K₁ ≤ K₂`): over an empty ramp the fresh start has
no production. Nothing is said here about the solved charges of the
depth-limited skeletons or their behaviour as the bound grows.

## Tags

grammar, depth limit, bounded height, coarsening, derivations, admissible grammar, union
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening DerivationLaw

/-! ### Forgetting the depth, as a coarsening -/

section Forget

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

variable {G} in
/-- **Reach along kept productions forgets to reach in the base skeleton**: a copy reached from
`t` along productions of the depth replication lying in the depth kept set is a copy of a rule
reached from the rule of `t`. -/
theorem reach_of_usedReaches_depthReplicate {K : ℕ} [NeZero K]
    {P : ∀ x, (G.depthReplicate K).Production x → Prop} (hP : ∀ x q, P x q → q ∈ G.depthMask K x)
    {t y : Σ _ : V, Fin K} (h : CountFlow.UsedReaches (G.depthReplicate K) P t y) :
    G.Reach t.1 y.1 := by
  induction h with
  | refl => exact CountFlow.UsedReaches.refl
  | step _ q hq hm ih =>
    exact CountFlow.UsedReaches.step ih q.1 trivial (depthReplicate_mult_ne_zero (hP _ q hq) hm).2

variable (s : V) (K : ℕ) [NeZero K]

/-- **Forgetting the depth on the grow skeleton**: the coarsening onto `G` of the restriction along
the depth kept set onto the depth replication, followed by the replication onto `G`. A copy `(R, d)`
goes to `R`, a production to the base production it replicates. Here the grow skeleton from the
start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def growForget (hs : ¬ G.IsGrowRefused s K) : Coarsening (G.growGrammar s K hs) G :=
  ((G.depthReplicate K).restrictToKeptCoarsening (G.depthMask K) (depthStart s K)
    (isMaskProductive_of_not_isGrowRefused hs)).comp
      (ReplicatingDuplication.replicateCoarsening G fun _ => Fin K)

/-- Forgetting the depth sends a copy to its rule. Here the grow skeleton from the start `s` is not
refused at the bound `K ≥ 1`. -/
@[simp]
theorem growForget_vmap (hs : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hs) :
    (G.growForget s K hs).vmap x = x.1.1 := rfl

/-- Forgetting the depth sends a production to the production it replicates. Here the grow skeleton
from the start `s` is not refused at the bound `K ≥ 1`. -/
@[simp]
theorem growForget_emap (hs : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hs)
    (e : (G.growGrammar s K hs).Production x) :
    (G.growForget s K hs).emap x e = G.depthForgetProduction e.1 := rfl

variable {G s K} in
/-- **A reference of the grow skeleton goes one level down.** Here the grow skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem growGrammar_child_depth {hs : ¬ G.IsGrowRefused s K} (x : G.GrowRule s K hs)
    (p : (G.growGrammar s K hs).Production x)
    (y : Σ S : G.GrowRule s K hs, Fin ((G.growGrammar s K hs).mult x p S)) :
    (y.1.1.2 : ℕ) = (x.1.2 : ℕ) + 1 :=
  (depthReplicate_mult_ne_zero (((G.depthReplicate K).mem_keptProductiveMask _).1 p.2).1
    (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))).1

/-- **The image of a derivation of the grow skeleton from a copy at depth `d` has height at most
`K - d`**: every production goes one level down, and there are `K` levels. Here the grow skeleton
from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem height_growForget_add_le (hs : ¬ G.IsGrowRefused s K) :
    ∀ {x : G.GrowRule s K hs} (τ' : (G.growGrammar s K hs).Derivation x),
      height ((G.growForget s K hs).forget x τ') + (x.1.2 : ℕ) ≤ K := by
  intro x τ'
  induction τ' with
  | @node x p' ch' ih =>
    rw [Coarsening.forget_node]
    have hlt := x.1.2.isLt
    have hle : height (Derivation.node ((G.growForget s K hs).emap x p') fun S i =>
        relabel ((G.growForget s K hs).ref_fst x p' ⟨S, i⟩)
          ((G.growForget s K hs).forget ((G.growForget s K hs).ref x p' ⟨S, i⟩).1
            (ch' ((G.growForget s K hs).ref x p' ⟨S, i⟩).1
              ((G.growForget s K hs).ref x p' ⟨S, i⟩).2))) ≤
                (K - (x.1.2 : ℕ) - 1) + 1 := by
      rw [height_node_le_succ]
      intro c
      rw [Annotation.height_relabel]
      have h1 := ih ((G.growForget s K hs).ref x p' ⟨c.1, c.2⟩).1
        ((G.growForget s K hs).ref x p' ⟨c.1, c.2⟩).2
      have h2 := growGrammar_child_depth x p' ((G.growForget s K hs).ref x p' ⟨c.1, c.2⟩)
      omega
    omega

/-- **Forgetting the depth keeps the derivation**: the tree map of `growForget` is injective at
every copy. Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem growForget_forget_injective (hs : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hs) :
    Function.Injective ((G.growForget s K hs).forget x) :=
  fun a b h => (G.growForget s K hs).forget_inj (fun _ e₁ e₂ he => Subtype.ext
    (eq_of_mem_depthMask (((G.depthReplicate K).mem_keptProductiveMask _).1 e₁.2).1
      (((G.depthReplicate K).mem_keptProductiveMask _).1 e₂.2).1 he)) a b h

/-- **Forgetting the depth on the full skeleton**: the coarsening onto `G` of the restriction along
the full kept set onto the depth replication, followed by the replication onto `G`. Here the full
skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def fullForget (hs : ¬ G.IsFullRefused s K) : Coarsening (G.fullGrammar s K hs) G :=
  ((G.depthReplicate K).restrictToKeptCoarsening (G.fullMask K) (depthStart s K)
    (isMaskProductive_of_not_isFullRefused hs)).comp
      (ReplicatingDuplication.replicateCoarsening G fun _ => Fin K)

/-- Forgetting the depth sends a copy to its rule. -/
@[simp]
theorem fullForget_vmap (hs : ¬ G.IsFullRefused s K) (x : G.FullRule s K hs) :
    (G.fullForget s K hs).vmap x = x.1.1 := rfl

/-- Forgetting the depth sends a production to the production it replicates. Here the full skeleton
from the start `s` is not refused at the bound `K ≥ 1`. -/
@[simp]
theorem fullForget_emap (hs : ¬ G.IsFullRefused s K) (x : G.FullRule s K hs)
    (e : (G.fullGrammar s K hs).Production x) :
    (G.fullForget s K hs).emap x e = G.depthForgetProduction e.1 := rfl

variable {G s K} in
/-- **A reference of the full skeleton goes one level down.** Here the full skeleton from the start
`s` is not refused at the bound `K ≥ 1`. -/
theorem fullGrammar_child_depth {hs : ¬ G.IsFullRefused s K} (x : G.FullRule s K hs)
    (p : (G.fullGrammar s K hs).Production x)
    (y : Σ S : G.FullRule s K hs, Fin ((G.fullGrammar s K hs).mult x p S)) :
    (y.1.1.2 : ℕ) = (x.1.2 : ℕ) + 1 :=
  (depthReplicate_mult_ne_zero
    (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 p.2).1)
    (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))).1

/-- **The image of a derivation of the full skeleton from a copy at depth `d` has height at most
`K - d`.** Here the full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem height_fullForget_add_le (hs : ¬ G.IsFullRefused s K) :
    ∀ {x : G.FullRule s K hs} (τ' : (G.fullGrammar s K hs).Derivation x),
      height ((G.fullForget s K hs).forget x τ') + (x.1.2 : ℕ) ≤ K := by
  intro x τ'
  induction τ' with
  | @node x p' ch' ih =>
    rw [Coarsening.forget_node]
    have hlt := x.1.2.isLt
    have hle : height (Derivation.node ((G.fullForget s K hs).emap x p') fun S i =>
        relabel ((G.fullForget s K hs).ref_fst x p' ⟨S, i⟩)
          ((G.fullForget s K hs).forget ((G.fullForget s K hs).ref x p' ⟨S, i⟩).1
            (ch' ((G.fullForget s K hs).ref x p' ⟨S, i⟩).1
              ((G.fullForget s K hs).ref x p' ⟨S, i⟩).2))) ≤
                (K - (x.1.2 : ℕ) - 1) + 1 := by
      rw [height_node_le_succ]
      intro c
      rw [Annotation.height_relabel]
      have h1 := ih ((G.fullForget s K hs).ref x p' ⟨c.1, c.2⟩).1
        ((G.fullForget s K hs).ref x p' ⟨c.1, c.2⟩).2
      have h2 := fullGrammar_child_depth x p' ((G.fullForget s K hs).ref x p' ⟨c.1, c.2⟩)
      omega
    omega

/-- **Forgetting the depth keeps the derivation** on the full skeleton. Here the full skeleton from
the start `s` is not refused at the bound `K ≥ 1`. -/
theorem fullForget_forget_injective (hs : ¬ G.IsFullRefused s K) (x : G.FullRule s K hs) :
    Function.Injective ((G.fullForget s K hs).forget x) :=
  fun a b h => (G.fullForget s K hs).forget_inj (fun _ e₁ e₂ he => Subtype.ext
    (eq_of_mem_depthMask
      (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 e₁.2).1)
      (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 e₂.2).1) he)) a b h

end Forget

end Skeleton

/-! ### Lifting derivations along a coarsening -/

namespace GrammarCoarsening.Coarsening

open Skeleton

variable {W W' : Type*} [Fintype W] [Fintype W'] {H : Skeleton W} {H' : Skeleton W'}

/-- **Derivations satisfying a predicate lift along a coarsening** when, at every node the
predicate holds, the coarse production has a fine production over it and the predicate passes to
the children read at the fine references: such a coarse derivation at the image of a fine rule is,
up to relabelling, the image of a fine derivation. -/
theorem exists_relabel_forget_eq_of_good (c : Coarsening H' H)
    (Good : ∀ R' : W', H.Derivation (c.vmap R') → Prop)
    (hsurj : ∀ (R' : W') (p : H.Production (c.vmap R'))
      (ch : ∀ S, Fin (H.mult (c.vmap R') p S) → H.Derivation S),
      Good R' (.node p ch) → ∃ p' : H'.Production R', c.emap R' p' = p)
    (hstep : ∀ (R' : W') (p' : H'.Production R')
      (ch : ∀ S, Fin (H.mult (c.vmap R') (c.emap R' p') S) → H.Derivation S),
      Good R' (.node (c.emap R' p') ch) → ∀ y : Σ S' : W', Fin (H'.mult R' p' S'),
        Good y.1 (relabel (Condensation.ref_symm_fst H' H c R' p' y).symm
          (ch ((c.ref R' p').symm y).1 ((c.ref R' p').symm y).2))) :
    ∀ {R : W} (τ : H.Derivation R) (R' : W') (h : c.vmap R' = R),
      Good R' (relabel h.symm τ) → ∃ τ' : H'.Derivation R', relabel h (c.forget R' τ') = τ := by
  intro R τ
  induction τ with
  | @node R₀ p ch ih =>
    intro R' h hg
    subst h
    obtain ⟨p', rfl⟩ := hsurj R' p ch hg
    have hfst : ∀ y : Σ S' : W', Fin (H'.mult R' p' S'),
        c.vmap y.1 = ((c.ref R' p').symm y).1 := Condensation.ref_symm_fst H' H c R' p'
    choose ch' hch' using fun (S' : W') (i : Fin (H'.mult R' p' S')) =>
      ih ((c.ref R' p').symm ⟨S', i⟩).1 ((c.ref R' p').symm ⟨S', i⟩).2 S' (hfst ⟨S', i⟩)
        (hstep R' p' ch hg ⟨S', i⟩)
    refine ⟨.node p' ch', ?_⟩
    rw [relabel_rfl, forget_node]
    congr 1
    funext S i
    have key : ∀ (x : Σ T : W, Fin (H.mult (c.vmap R') (c.emap R' p') T))
        (_ : x = ⟨S, i⟩) (h : c.vmap (c.ref R' p' ⟨S, i⟩).1 = x.1),
        relabel h (c.forget _ (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)) =
          ch x.1 x.2 →
        relabel (c.ref_fst R' p' ⟨S, i⟩)
            (c.forget _ (ch' (c.ref R' p' ⟨S, i⟩).1 (c.ref R' p' ⟨S, i⟩).2)) = ch S i := by
      rintro x rfl h e
      exact e
    exact key _ (Equiv.symm_apply_apply _ _) _ (hch' _ _)

end GrammarCoarsening.Coarsening

/-! ### The grow skeleton -/

namespace Skeleton

open GrammarCoarsening DerivationLaw

section Grow

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) {K : ℕ}

variable {G}

omit [DecidableEq V] in
/-- On a skeleton every derivation has height at least one. -/
theorem one_le_height {R : V} (τ : G.Derivation R) : 1 ≤ height τ := by
  cases τ with
  | node p ch => rw [height_node]; omega

omit [DecidableEq V] in
/-- A node of height at most `K - k` with a child occurrence has room for its children at depth
`k + 1`, on a skeleton. -/
theorem succ_lt_of_height_node_add_le {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {k : ℕ}
    (hk : height (Derivation.node p ch) + k ≤ K) (y : Σ S : V, Fin (G.mult R p S)) :
    k + 1 < K := by
  have h1 := one_le_height (ch y.1 y.2)
  have h2 := Annotation.height_child_lt G p ch y.1 y.2
  omega

/-- **A copy derives within the depth kept set when its rule has a derivation fitting below it**:
on a skeleton, if `R` has a derivation of height at most `K - k`, the copy `(R, k)`
derives within the depth kept set of the depth replication. -/
theorem isMaskProductive_depthMask_of_height [NeZero K] :
    ∀ {R : V} (τ : G.Derivation R) (k : Fin K), height τ + (k : ℕ) ≤ K →
      (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨R, k⟩ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k hk
    refine .step (G.depthCopy p k (succ_lt_of_height_node_add_le p ch hk))
      (G.depthCopy_mem_depthMask p k _) fun S'' hS'' => ?_
    obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hS''
    dsimp only at hd
    have h2 := Annotation.height_child_lt G p ch S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩
    exact ih S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩ S''.2 (by omega)

/-- **The lifted production survives the restriction**: the copy at depth `k` of the root
production of a derivation of height at most `K - k` is a kept production all of whose referenced
copies derive within the depth kept set. -/
theorem depthCopy_mem_keptProductiveMask [NeZero K] {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : Fin K)
    (hk : height (Derivation.node p ch) + (k : ℕ) ≤ K) :
    G.depthCopy p k (succ_lt_of_height_node_add_le p ch hk) ∈
      (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, k⟩ := by
  refine ((G.depthReplicate K).mem_keptProductiveMask _).2
    ⟨G.depthCopy_mem_depthMask p k _, fun S'' hS'' => ?_⟩
  obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hS''
  dsimp only at hd
  have h2 := Annotation.height_child_lt G p ch S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩
  exact isMaskProductive_depthMask_of_height (ch S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩) S''.2
    (by omega)

/-- **A copy that derives within the depth kept set has a derivation fitting below it**: if the copy
`(R, d)` derives within the depth kept set, `R` has a derivation of height at most `K - d`. -/
theorem exists_height_of_isMaskProductive_depthMask [NeZero K] {x : Σ _ : V, Fin K}
    (h : (G.depthReplicate K).IsMaskProductive (G.depthMask K) x) :
    ∃ τ : G.Derivation x.1, height τ + (x.2 : ℕ) ≤ K := by
  induction h with
  | @step x q hq _ ih =>
    have key : ∀ S, G.mult x.1 q.1 S ≠ 0 →
        ∃ τ : G.Derivation S, height τ + ((x.2 : ℕ) + 1) ≤ K := by
      intro S hS
      by_cases hx : (x.2 : ℕ) + 1 < K
      · exact ih ⟨S, ⟨(x.2 : ℕ) + 1, hx⟩⟩ fun h0 =>
          hS ((depthReplicate_mult_succ hx hq S).symm.trans h0)
      · exact absurd ((G.mem_depthMask_of_last (by have := x.2.isLt; omega) q).1 hq S) hS
    choose f hf using key
    have hlt := x.2.isLt
    refine ⟨.node q.1 fun S i => f S fun h0 => absurd i.isLt (by omega), ?_⟩
    have hle : height (Derivation.node q.1 fun S i => f S fun h0 => absurd i.isLt (by omega)) ≤
        (K - (x.2 : ℕ) - 1) + 1 := by
      rw [height_node_le_succ]
      intro c
      have := hf c.1 fun h0 => absurd c.2.isLt (by omega)
      omega
    omega

/-- **A copy derives within the depth kept set exactly when its rule has a derivation fitting below
it**: the copy `(R, d)` derives within it exactly when `R` has a derivation of height at most
`K - d`. -/
theorem isMaskProductive_depthMask_iff [NeZero K] {R : V} (d : Fin K) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨R, d⟩ ↔
      ∃ τ : G.Derivation R, height τ + (d : ℕ) ≤ K :=
  ⟨exists_height_of_isMaskProductive_depthMask, fun ⟨τ, hτ⟩ =>
    isMaskProductive_depthMask_of_height τ d hτ⟩

/-- **A production survives at a depth exactly when every rule it references derives one level
down**: the copy of `p` at depth `d` is a kept production all of whose referenced copies derive
within the depth kept set exactly when, for every child occurrence of `p`, the copy of its rule at
depth `d + 1` does. Here `d + 1 < K` if `p` has a child occurrence. -/
theorem depthCopy_mem_keptProductiveMask_iff [NeZero K] {R : V} (p : G.Production R) (d : Fin K)
    (hd : ∀ _ : (Σ S : V, Fin (G.mult R p S)), (d : ℕ) + 1 < K) :
    G.depthCopy p d hd ∈ (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨R, d⟩ ↔
      ∀ y : Σ S : V, Fin (G.mult R p S),
        (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨y.1, ⟨(d : ℕ) + 1, hd y⟩⟩ := by
  rw [mem_keptProductiveMask, and_iff_right (G.depthCopy_mem_depthMask p d hd)]
  constructor
  · intro h y
    refine h _ fun h0 => ?_
    have := (depthReplicate_mult_succ (hd y) (G.depthCopy_mem_depthMask p d hd) y.1).symm.trans h0
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.isLt) this
  · intro h x hx
    obtain ⟨h1, h2⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask p d hd) hx
    have := h ⟨x.1, ⟨0, Nat.pos_of_ne_zero h2⟩⟩
    convert this using 1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h1))

variable (s : V) [NeZero K]

/-- **Base derivations of height at most `K - d` lift to the grow skeleton** from a surviving copy
at depth `d`, along forgetting the depth. Here the grow skeleton from the start `s` is not refused
at the bound `K ≥ 1`. -/
theorem exists_relabel_forget_growGrammar (hr : ¬ G.IsGrowRefused s K)
    {R : V} (τ : G.Derivation R) (x : G.GrowRule s K hr)
    (h : (G.growForget s K hr).vmap x = R) (hτ : height τ + (x.1.2 : ℕ) ≤ K) :
    ∃ τ' : (G.growGrammar s K hr).Derivation x,
      relabel h ((G.growForget s K hr).forget x τ') = τ := by
  refine (G.growForget s K hr).exists_relabel_forget_eq_of_good
    (fun x t => height t + (x.1.2 : ℕ) ≤ K) ?_ ?_ τ x h (by rwa [Annotation.height_relabel])
  · intro x p ch hg
    exact ⟨⟨G.depthCopy p x.1.2 (succ_lt_of_height_node_add_le p ch hg),
      depthCopy_mem_keptProductiveMask p ch x.1.2 hg⟩, rfl⟩
  · intro x p' ch hg y
    rw [Annotation.height_relabel]
    have h1 := Annotation.height_child_lt G _ ch
      (((G.growForget s K hr).ref x p').symm y).1
      (((G.growForget s K hr).ref x p').symm y).2
    have h2 := growGrammar_child_depth x p' y
    omega

/-- **The grow skeleton is refused exactly when the start has no derivation of height at most
`K`**, on a skeleton. -/
theorem isGrowRefused_iff :
    G.IsGrowRefused s K ↔ ¬ ∃ τ : G.Derivation s, height τ ≤ K := by
  constructor
  · rintro hr ⟨τ, hτ⟩
    exact hr (isMaskProductive_depthMask_of_height τ 0 (by simpa using hτ))
  · intro h
    by_contra hr
    obtain ⟨-, hprod⟩ := restrictToKept_isPreconditioned_productive
      (G.depthReplicate K) (G.depthMask K) (isMaskProductive_of_not_isGrowRefused hr)
    obtain ⟨τ'⟩ := ((G.growGrammar s K hr).nonempty_derivation_iff (G.growStart s K hr)).2 (hprod _)
    have := G.height_growForget_add_le s K hr τ'
    exact h ⟨_, Nat.le_trans (Nat.le_add_right _ _) this⟩

/-- **The grow skeleton is an admissible grammar** at the copied charge (every copy of a production
charged as the production it copies), when the charge is active on the base from `s` and the
grow skeleton is not refused. -/
theorem growGrammar_isAdmissibleGrammar {γ : G.ProdFun} (hγ : G.IsActiveCharge s γ)
    (hr : ¬ G.IsGrowRefused s K) :
    (G.growGrammar s K hr).IsAdmissibleGrammar (G.growStart s K hr)
      ((G.depthReplicate K).keptProdFun (G.depthMask K) (depthStart s K)
        (isMaskProductive_of_not_isGrowRefused hr)
        fun x e => γ x.1 (G.depthForgetProduction e)) := by
  obtain ⟨h2, h3⟩ := restrictToKept_isPreconditioned_productive
    (G.depthReplicate K) (G.depthMask K) (isMaskProductive_of_not_isGrowRefused hr)
  exact ⟨h2, h3, fun x _ p => hγ x.1.1
    (reach_of_usedReaches_depthReplicate
      (fun _ _ hq => (((G.depthReplicate K).mem_keptProductiveMask _).1 hq).1)
      (((G.depthReplicate K).mem_keptReachSet _ _).1 x.2)) _⟩

/-- **Forgetting the depth, on the grow skeleton.** On a skeleton, when the grow
skeleton is not refused, there is a coarsening onto `G` relabelling every copy by its rule, whose
pullback of any production function is the copied production function, whose tree map from the
start is a bijection onto the base derivations of height at most `K`, keeping the number of
production nodes and turning accumulated charge into accumulated copied charge. -/
theorem growGrammar_derivations (hr : ¬ G.IsGrowRefused s K) (γ : G.ProdFun) :
    ∃ (c : Coarsening (G.growGrammar s K hr) G) (hst : c.vmap (G.growStart s K hr) = s),
      (∀ x : G.GrowRule s K hr, c.vmap x = depthForget x.1) ∧
      c.pullProdFun γ = (G.depthReplicate K).keptProdFun (G.depthMask K) (depthStart s K)
        (isMaskProductive_of_not_isGrowRefused hr)
        (fun x e => γ x.1 (G.depthForgetProduction e)) ∧
      Set.BijOn (fun τ' => relabel hst (c.forget (G.growStart s K hr) τ'))
        Set.univ {τ : G.Derivation s | height τ ≤ K} ∧
      (∀ τ' : (G.growGrammar s K hr).Derivation (G.growStart s K hr),
        DerivationLaw.nodeCount (c.forget (G.growStart s K hr) τ') = DerivationLaw.nodeCount τ') ∧
      ∀ τ' : (G.growGrammar s K hr).Derivation (G.growStart s K hr),
        BlockLift.derivCharge ((G.depthReplicate K).keptProdFun (G.depthMask K)
          (depthStart s K) (isMaskProductive_of_not_isGrowRefused hr)
            fun x e => γ x.1 (G.depthForgetProduction e)) τ' =
          BlockLift.derivCharge γ (c.forget (G.growStart s K hr) τ') := by
  refine ⟨G.growForget s K hr, rfl, fun _ => rfl, rfl,
    ⟨fun τ' _ => ?_, fun a _ b _ hab => ?_, fun τ hτ => ?_⟩,
    fun τ' => (G.growForget s K hr).nodeCount_forget τ',
    fun τ' => ((G.growForget s K hr).derivCharge_forget γ τ').symm⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) (G.height_growForget_add_le s K hr τ')
  · exact G.growForget_forget_injective s K hr _ (relabel_inj rfl hab)
  · obtain ⟨τ', hτ'⟩ := exists_relabel_forget_growGrammar s hr τ (G.growStart s K hr) rfl
      (by change height τ + ((0 : Fin K) : ℕ) ≤ K; simpa using hτ)
    exact ⟨τ', Set.mem_univ _, hτ'⟩

/-! ### The productions of a surviving copy -/

/-- **Above the deepest level a surviving copy keeps every production of its rule** when every copy
one level down that the rule's productions reference derives within the depth kept set: forgetting
the depth is then a bijection on productions. Here the grow skeleton from the start `s` is not
refused at the bound `K ≥ 1`. -/
noncomputable def growProductionEquivOfLt (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (hx : (x.1.2 : ℕ) + 1 < K)
    (hgen : ∀ (p : G.Production x.1.1) (S : V), G.mult x.1.1 p S ≠ 0 →
      (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩) :
    (G.growGrammar s K hr).Production x ≃ G.Production x.1.1 where
  toFun e := G.depthForgetProduction e.1
  invFun p := ⟨((G.depthProductionEquiv x.1 hx).symm p).1,
    ((G.depthReplicate K).mem_keptProductiveMask _).2 ⟨((G.depthProductionEquiv x.1 hx).symm p).2,
      fun S'' hS'' => by
        obtain ⟨hd, hm⟩ :=
          depthReplicate_mult_ne_zero ((G.depthProductionEquiv x.1 hx).symm p).2 hS''
        have hS : S'' = ⟨S''.1, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext hd))
        rw [hS]
        exact hgen p S''.1 hm⟩⟩
  left_inv e := Subtype.ext (eq_of_mem_depthMask ((G.depthProductionEquiv x.1 hx).symm _).2
    (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 rfl)
  right_inv _ := rfl

/-- The bijection above the deepest level is forgetting the depth. Here the grow skeleton from the
start `s` is not refused at the bound `K ≥ 1`, and every copy one level down that a production of
the rule references derives within the depth kept set. -/
@[simp]
theorem growProductionEquivOfLt_apply (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (hx : (x.1.2 : ℕ) + 1 < K)
    (hgen : ∀ (p : G.Production x.1.1) (S : V), G.mult x.1.1 p S ≠ 0 →
      (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩)
    (e : (G.growGrammar s K hr).Production x) :
    G.growProductionEquivOfLt s hr x hx hgen e = G.depthForgetProduction e.1 := rfl

/-- **At the deepest level a surviving copy keeps exactly the terminal productions of its rule.**
Here the grow skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
noncomputable def growProductionEquivOfLast (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (hx : (x.1.2 : ℕ) + 1 = K) :
    (G.growGrammar s K hr).Production x ≃
      {p : G.Production x.1.1 // ∀ S, G.mult x.1.1 p S = 0} where
  toFun e := ⟨G.depthForgetProduction e.1,
    (G.mem_depthMask_of_last hx _).1 (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1⟩
  invFun p := ⟨⟨p.1, fun y =>
      (Nat.not_lt_zero _ (lt_of_lt_of_eq y.2.isLt (p.2 y.1))).elim⟩,
    ((G.depthReplicate K).mem_keptProductiveMask _).2 ⟨(G.mem_depthMask_of_last hx _).2 p.2,
      fun S'' hS'' => absurd (p.2 S''.1)
        (depthReplicate_mult_ne_zero ((G.mem_depthMask_of_last hx _).2 p.2) hS'').2⟩⟩
  left_inv e := by
    refine Subtype.ext (eq_of_mem_depthMask ?_
      (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1 rfl)
    exact (G.mem_depthMask_of_last hx _).2
      ((G.mem_depthMask_of_last hx e.1).1
        (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1)
  right_inv _ := rfl

/-- **The references of a surviving copy one level down**, when every copy at that level survives:
summing a function of the copies against the multiplicities of a production is summing it against
the multiplicities of the base production it copies. Here the grow skeleton from the start `s` is
not refused at the bound `K ≥ 1`. -/
theorem sum_growGrammar_mult_mul (hr : ¬ G.IsGrowRefused s K) (x : G.GrowRule s K hr)
    (hx : (x.1.2 : ℕ) + 1 < K)
    (hnext : ∀ S : V, (⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩ : Σ _ : V, Fin K) ∈ G.growReachSet s K hr)
    (e : (G.growGrammar s K hr).Production x) (y : G.GrowRule s K hr → ℝ) :
    ∑ S', ((G.growGrammar s K hr).mult x e S' : ℝ) * y S' =
      ∑ S, (G.mult x.1.1 (G.depthForgetProduction e.1) S : ℝ) *
        y ⟨⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩, hnext S⟩ := by
  have he := (((G.depthReplicate K).mem_keptProductiveMask _).1 e.2).1
  symm
  refine Fintype.sum_of_injective
    (fun S => (⟨⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩, hnext S⟩ : G.GrowRule s K hr))
    (fun S T h => congrArg Sigma.fst (congrArg Subtype.val h)) _ _ (fun b hb => ?_) (fun S => ?_)
  · by_contra hne
    have hm : (G.depthReplicate K).mult x.1 e.1 b.1 ≠ 0 := by
      intro h0
      apply hne
      change (((G.depthReplicate K).mult x.1 e.1 b.1 : ℕ) : ℝ) * y b = 0
      rw [h0, Nat.cast_zero, zero_mul]
    obtain ⟨hd, -⟩ := depthReplicate_mult_ne_zero he hm
    exact hb ⟨b.1.1, Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hd.symm)))⟩
  · change (G.mult x.1.1 (G.depthForgetProduction e.1) S : ℝ) * _ =
      ((G.depthReplicate K).mult ⟨x.1.1, x.1.2⟩ e.1 ⟨S, ⟨(x.1.2 : ℕ) + 1, hx⟩⟩ : ℝ) * _
    rw [depthReplicate_mult_succ (R := x.1.1) (d := x.1.2) hx he S]
    rfl

end Grow

/-! ### The full skeleton -/

section Full

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {K : ℕ}

/-- **Every terminal production at the deepest level**: read from a root at depth `k`, every node
of the derivation applying a terminal production (one referencing no rule) sits at depth `K - 1`,
i.e. its depth `j` below the root has `k + j + 1 = K`. -/
def Derivation.LeafLevel (K : ℕ) : ∀ {R : V}, G.Derivation R → ℕ → Prop
  | R, .node p ch, k => ((∀ S, G.mult R p S = 0) → k + 1 = K) ∧
      ∀ S i, Derivation.LeafLevel K (ch S i) (k + 1)

omit [DecidableEq V] in
/-- Unfolding the deepest-level condition at a node. -/
theorem Derivation.leafLevel_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : ℕ) :
    (Derivation.node p ch).LeafLevel K k ↔
      ((∀ S, G.mult R p S = 0) → k + 1 = K) ∧ ∀ S i, (ch S i).LeafLevel K (k + 1) := Iff.rfl

omit [DecidableEq V] in
/-- The deepest-level condition does not see a relabelling of the root. -/
theorem Derivation.leafLevel_relabel {U S : V} (h : U = S) (τ : G.Derivation U) (k : ℕ) :
    (relabel h τ).LeafLevel K k ↔ τ.LeafLevel K k := by
  subst h; rfl

omit [DecidableEq V] in
/-- **The deepest-level condition read on nodes**: a derivation meets it from depth `k` exactly when
every node applying a terminal production sits at a depth `j` below the root with `j + k + 1 = K`.
-/
theorem Derivation.leafLevel_iff_forall_node :
    ∀ {R : V} (τ : G.Derivation R) (k : ℕ), τ.LeafLevel K k ↔
      ∀ x : DerivationNodes.Node τ, ∀ e ∈ x.prod, (∀ S, G.mult e.1 e.2 S = 0) →
        x.depth + k + 1 = K := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k
    rw [Derivation.leafLevel_node]
    constructor
    · rintro ⟨h1, h2⟩ x e he ht
      cases x with
      | root =>
        simp only [DerivationNodes.Node.prod_root_node, Option.mem_def, Option.some.injEq] at he
        subst he
        have := h1 ht
        simp only [DerivationNodes.Node.depth]
        omega
      | child S i x =>
        have := (ih S i (k + 1)).1 (h2 S i) x e he ht
        simp only [DerivationNodes.Node.depth]
        omega
    · intro H
      refine ⟨fun ht => ?_, fun S i => (ih S i (k + 1)).2 fun x e he ht => ?_⟩
      · have := H (.root _) ⟨R, p⟩ rfl ht
        simp only [DerivationNodes.Node.depth] at this
        omega
      · have := H (.child S i x) e he ht
        simp only [DerivationNodes.Node.depth] at this
        omega

omit [DecidableEq V] in
/-- A derivation meeting the deepest-level condition from depth `k` has height at least `K - k`: it
has a node applying a terminal production, and that node sits at depth `K - 1`. -/
theorem Derivation.le_height_add_of_leafLevel : ∀ {R : V} (τ : G.Derivation R) (k : ℕ),
    τ.LeafLevel K k → K ≤ height τ + k := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k h
    rw [Derivation.leafLevel_node] at h
    by_cases h0 : ∀ S, G.mult R p S = 0
    · have h1 := h.1 h0
      have h2 : 1 ≤ height (Derivation.node p ch) := by
        rw [height_node]; omega
      omega
    · push Not at h0
      obtain ⟨S, hS⟩ := h0
      have h1 := ih S ⟨0, Nat.pos_of_ne_zero hS⟩ (k + 1) (h.2 S ⟨0, Nat.pos_of_ne_zero hS⟩)
      have h2 := Annotation.height_child_lt G p ch S ⟨0, Nat.pos_of_ne_zero hS⟩
      omega

omit [DecidableEq V] in
/-- On a skeleton, a derivation meeting the deepest-level condition from depth `k`
has `k < K`: it has a terminal node, at depth `K - 1`. -/
theorem Derivation.add_one_le_of_leafLevel :
    ∀ {R : V} (τ : G.Derivation R) (k : ℕ), τ.LeafLevel K k → k + 1 ≤ K := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k hk
    rw [Derivation.leafLevel_node] at hk
    by_cases ht : ∀ S, G.mult R p S = 0
    · exact (hk.1 ht).le
    · push Not at ht
      obtain ⟨S, hS⟩ := ht
      have := ih S ⟨0, Nat.pos_of_ne_zero hS⟩ (k + 1) (hk.2 S _)
      omega

omit [DecidableEq V] in
/-- A node meeting the deepest-level condition from depth `k` has room for its children at depth
`k + 1`. -/
theorem Derivation.succ_lt_of_leafLevel_node {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) {k : ℕ}
    (hk : (Derivation.node p ch).LeafLevel K k) (y : Σ S : V, Fin (G.mult R p S)) :
    k + 1 < K := by
  have := Derivation.add_one_le_of_leafLevel (ch y.1 y.2) (k + 1) (hk.2 y.1 y.2)
  omega

/-- The copy at depth `k` of the root production of a derivation meeting the deepest-level condition
from depth `k` is kept by the full kept set. -/
theorem depthCopy_mem_fullMask [NeZero K] {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : Fin K)
    (hk : (Derivation.node p ch).LeafLevel K k) :
    G.depthCopy p k (Derivation.succ_lt_of_leafLevel_node p ch hk) ∈ G.fullMask K ⟨R, k⟩ := by
  refine (G.mem_fullMask _).2 ⟨G.depthCopy_mem_depthMask p k _, ?_⟩
  by_cases ht : ∀ S, G.mult R p S = 0
  · exact Or.inl (hk.1 ht)
  · push Not at ht
    exact Or.inr ht

/-- **A copy derives within the full kept set when its rule has a derivation meeting the
deepest-level condition from its depth**, on a skeleton. -/
theorem isMaskProductive_fullMask_of_leafLevel [NeZero K] :
    ∀ {R : V} (τ : G.Derivation R) (k : Fin K), τ.LeafLevel K k →
      (G.depthReplicate K).IsMaskProductive (G.fullMask K) ⟨R, k⟩ := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro k hk
    refine .step (G.depthCopy p k (Derivation.succ_lt_of_leafLevel_node p ch hk))
      (depthCopy_mem_fullMask p ch k hk) fun S'' hS'' => ?_
    obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hS''
    dsimp only at hd
    have h2 := hk.2 S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩
    rw [← hd] at h2
    exact ih S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩ S''.2 h2

/-- The copy at depth `k` of the root production of a derivation meeting the deepest-level condition
from depth `k` is a production of the full kept set all of whose referenced copies derive within it.
-/
theorem depthCopy_mem_keptProductiveMask_full [NeZero K] {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (k : Fin K)
    (hk : (Derivation.node p ch).LeafLevel K k) :
    G.depthCopy p k (Derivation.succ_lt_of_leafLevel_node p ch hk) ∈
      (G.depthReplicate K).keptProductiveMask (G.fullMask K) ⟨R, k⟩ := by
  refine ((G.depthReplicate K).mem_keptProductiveMask _).2
    ⟨depthCopy_mem_fullMask p ch k hk, fun S'' hS'' => ?_⟩
  obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hS''
  dsimp only at hd
  have h2 := hk.2 S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩
  rw [← hd] at h2
  exact isMaskProductive_fullMask_of_leafLevel (ch S''.1 ⟨0, Nat.pos_of_ne_zero hm⟩) S''.2 h2

variable (s : V) [NeZero K]

/-- **The image of a derivation of the full skeleton meets the deepest-level condition** from the
depth of its root copy, at every start copy `t` that derives within the full kept set: a
derivation of the restriction of the depth replication along the full kept set from `t`, read in
`G` by forgetting the depth. The full skeleton is the case `t = (s, 0)`
(`leafLevel_forget_fullStart`). -/
theorem leafLevel_forget_fullGrammar (t : Σ _ : V, Fin K)
    (ht : (G.depthReplicate K).IsMaskProductive (G.fullMask K) t) :
    ∀ {x : {x // x ∈ (G.depthReplicate K).keptReachSet (G.fullMask K) t ht}}
      (τ' : ((G.depthReplicate K).restrictToKept (G.fullMask K) t ht).Derivation x),
      ((((G.depthReplicate K).restrictToKeptCoarsening (G.fullMask K) t ht).comp
        (ReplicatingDuplication.replicateCoarsening G fun _ => Fin K)).forget x τ').LeafLevel K
          x.1.2 := by
  intro x τ'
  induction τ' with
  | @node x p' ch' ih =>
    rw [Coarsening.forget_node, Derivation.leafLevel_node]
    refine ⟨fun ht => ?_, fun S i => ?_⟩
    · rcases ((G.mem_fullMask _).1
        (((G.depthReplicate K).mem_keptProductiveMask _).1 p'.2).1).2 with h | ⟨S, hS⟩
      · exact h
      · exact absurd (ht S) hS
    · rw [Derivation.leafLevel_relabel]
      have hd : ∀ y : Σ S' : {x // x ∈ (G.depthReplicate K).keptReachSet (G.fullMask K) t ht},
          Fin (((G.depthReplicate K).restrictToKept (G.fullMask K) t ht).mult x p' S'),
          (y.1.1.2 : ℕ) = (x.1.2 : ℕ) + 1 := fun y =>
        (depthReplicate_mult_ne_zero
          (G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 p'.2).1)
          (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))).1
      have h1 := ih
        ((((G.depthReplicate K).restrictToKeptCoarsening (G.fullMask K) t ht).comp
          (ReplicatingDuplication.replicateCoarsening G fun _ => Fin K)).ref x p' ⟨S, i⟩).1
        ((((G.depthReplicate K).restrictToKeptCoarsening (G.fullMask K) t ht).comp
          (ReplicatingDuplication.replicateCoarsening G fun _ => Fin K)).ref x p' ⟨S, i⟩).2
      rw [hd] at h1
      exact h1

/-- The image of a derivation of the full skeleton from its start meets the deepest-level condition
from depth `0`. Here the full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem leafLevel_forget_fullStart (hr : ¬ G.IsFullRefused s K)
    (τ' : (G.fullGrammar s K hr).Derivation (G.fullStart s K hr)) :
    ((G.fullForget s K hr).forget (G.fullStart s K hr) τ').LeafLevel K 0 := by
  have : ((G.fullForget s K hr).forget (G.fullStart s K hr) τ').LeafLevel K ((0 : Fin K) : ℕ) :=
    leafLevel_forget_fullGrammar (depthStart s K) (isMaskProductive_of_not_isFullRefused hr) τ'
  simpa using this

/-- **The full skeleton at the bound `K` derives only derivations of height `K`**: the image in `G`
of a derivation of the full skeleton from its start has height exactly `K`. So a derivation of `G`
is derived by the full skeleton at one bound at most, its own height. Here the full skeleton from
the start `s` is not refused at the bound `K ≥ 1`. -/
theorem height_forget_fullStart (hr : ¬ G.IsFullRefused s K)
    (τ' : (G.fullGrammar s K hr).Derivation (G.fullStart s K hr)) :
    height ((G.fullForget s K hr).forget (G.fullStart s K hr) τ') = K :=
  le_antisymm ((Nat.le_add_right _ _).trans (height_fullForget_add_le G s K hr τ'))
    (Derivation.le_height_add_of_leafLevel _ 0 (leafLevel_forget_fullStart s hr τ'))

/-- **Base derivations meeting the deepest-level condition lift to the full skeleton** from a
surviving copy, along forgetting the depth, when they meet it from the depth of that copy. Here the
full skeleton from the start `s` is not refused at the bound `K ≥ 1`. -/
theorem exists_relabel_forget_fullGrammar (hr : ¬ G.IsFullRefused s K)
    {R : V} (τ : G.Derivation R) (x : G.FullRule s K hr)
    (h : (G.fullForget s K hr).vmap x = R) (hτ : τ.LeafLevel K x.1.2) :
    ∃ τ' : (G.fullGrammar s K hr).Derivation x,
      relabel h ((G.fullForget s K hr).forget x τ') = τ := by
  refine (G.fullForget s K hr).exists_relabel_forget_eq_of_good
    (fun x t => t.LeafLevel K x.1.2) ?_ ?_ τ x h (by rwa [Derivation.leafLevel_relabel])
  · intro x p ch hg
    exact ⟨⟨G.depthCopy p x.1.2 (Derivation.succ_lt_of_leafLevel_node p ch hg),
      depthCopy_mem_keptProductiveMask_full p ch x.1.2 hg⟩, rfl⟩
  · intro x p' ch hg y
    rw [Derivation.leafLevel_relabel]
    have h1 := hg.2
      (((G.fullForget s K hr).ref x p').symm y).1
      (((G.fullForget s K hr).ref x p').symm y).2
    have h2 := fullGrammar_child_depth x p' y
    rw [h2]
    exact h1

/-- **The full skeleton is refused exactly when the start has no derivation with every leaf at
depth `K`** (every node applying a terminal production at depth `K - 1`, the root at depth `0`),
on a skeleton. -/
theorem isFullRefused_iff :
    G.IsFullRefused s K ↔ ¬ ∃ τ : G.Derivation s, ∀ x : DerivationNodes.Node τ,
      ∀ e ∈ x.prod, (∀ S, G.mult e.1 e.2 S = 0) → x.depth + 1 = K := by
  constructor
  · rintro hr ⟨τ, hτ⟩
    have hl : τ.LeafLevel K ((0 : Fin K) : ℕ) :=
      (Derivation.leafLevel_iff_forall_node τ _).2 fun x e he ht => by
        simpa using hτ x e he ht
    exact hr (isMaskProductive_fullMask_of_leafLevel τ 0 hl)
  · intro h
    by_contra hr
    obtain ⟨-, hprod⟩ := restrictToKept_isPreconditioned_productive
      (G.depthReplicate K) (G.fullMask K) (isMaskProductive_of_not_isFullRefused hr)
    obtain ⟨τ'⟩ := ((G.fullGrammar s K hr).nonempty_derivation_iff (G.fullStart s K hr)).2 (hprod _)
    refine h ⟨(G.fullForget s K hr).forget (G.fullStart s K hr) τ', fun x e he ht => ?_⟩
    exact (Derivation.leafLevel_iff_forall_node _ 0).1
      (leafLevel_forget_fullStart s hr τ') x e he ht

/-- **The full skeleton is an admissible grammar** at the copied charge, when the charge is active
on the base from `s` and the full skeleton is not refused. -/
theorem fullGrammar_isAdmissibleGrammar {γ : G.ProdFun} (hγ : G.IsActiveCharge s γ)
    (hr : ¬ G.IsFullRefused s K) :
    (G.fullGrammar s K hr).IsAdmissibleGrammar (G.fullStart s K hr)
      ((G.depthReplicate K).keptProdFun (G.fullMask K) (depthStart s K)
        (isMaskProductive_of_not_isFullRefused hr)
        fun x e => γ x.1 (G.depthForgetProduction e)) := by
  obtain ⟨h2, h3⟩ := restrictToKept_isPreconditioned_productive
    (G.depthReplicate K) (G.fullMask K) (isMaskProductive_of_not_isFullRefused hr)
  exact ⟨h2, h3, fun x _ p => hγ x.1.1
    (reach_of_usedReaches_depthReplicate
      (fun _ _ hq => G.fullMask_subset K _ (((G.depthReplicate K).mem_keptProductiveMask _).1 hq).1)
      (((G.depthReplicate K).mem_keptReachSet _ _).1 x.2)) _⟩

/-- **Forgetting the depth, on the full skeleton.** On a skeleton, when the full
skeleton is not refused, there is a coarsening onto `G` relabelling every copy by its rule, whose
pullback of any production function is the copied production function, whose tree map from the
start is a bijection onto the base derivations all of whose terminal productions sit at depth
`K - 1`, turning accumulated charge into accumulated copied charge (it keeps the number of
production nodes, as every coarsening does: `Coarsening.nodeCount_forget`). -/
theorem fullGrammar_derivations (hr : ¬ G.IsFullRefused s K) (γ : G.ProdFun) :
    ∃ (c : Coarsening (G.fullGrammar s K hr) G) (hst : c.vmap (G.fullStart s K hr) = s),
      (∀ x : G.FullRule s K hr, c.vmap x = depthForget x.1) ∧
      c.pullProdFun γ = (G.depthReplicate K).keptProdFun (G.fullMask K) (depthStart s K)
        (isMaskProductive_of_not_isFullRefused hr)
        (fun x e => γ x.1 (G.depthForgetProduction e)) ∧
      Set.BijOn (fun τ' => relabel hst (c.forget (G.fullStart s K hr) τ'))
        Set.univ {τ : G.Derivation s | ∀ x : DerivationNodes.Node τ,
          ∀ e ∈ x.prod, (∀ S, G.mult e.1 e.2 S = 0) → x.depth + 1 = K} ∧
      ∀ τ' : (G.fullGrammar s K hr).Derivation (G.fullStart s K hr),
        BlockLift.derivCharge ((G.depthReplicate K).keptProdFun (G.fullMask K)
          (depthStart s K) (isMaskProductive_of_not_isFullRefused hr)
            fun x e => γ x.1 (G.depthForgetProduction e)) τ' =
          BlockLift.derivCharge γ (c.forget (G.fullStart s K hr) τ') := by
  refine ⟨G.fullForget s K hr, rfl, fun _ => rfl, rfl,
    ⟨fun τ' _ => ?_, fun a _ b _ hab => ?_, fun τ hτ => ?_⟩,
    fun τ' => ((G.fullForget s K hr).derivCharge_forget γ τ').symm⟩
  · intro x e he ht
    exact (Derivation.leafLevel_iff_forall_node _ _).1 (leafLevel_forget_fullStart s hr τ') x e
      he ht
  · exact G.fullForget_forget_injective s K hr _ (relabel_inj rfl hab)
  · obtain ⟨τ', hτ'⟩ := exists_relabel_forget_fullGrammar s hr τ (G.fullStart s K hr) rfl
      (by
        have h0 : τ.LeafLevel K 0 := (Derivation.leafLevel_iff_forall_node τ _).2 hτ
        change τ.LeafLevel K ((0 : Fin K) : ℕ)
        simpa using h0)
    exact ⟨τ', Set.mem_univ _, hτ'⟩

end Full

/-! ### The ramped families -/

section Ramp

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (s : V)

/-- **The ramped grow family is an admissible grammar** at the fresh start: over a nonempty ramp
`K₁ ≤ K₂` from an unrefused first bound, at the copied charges of a charge active on the base
from `s` and positive start charges. -/
theorem rampedGrow_isAdmissibleGrammar {γ : G.ProdFun} (hγ : G.IsActiveCharge s γ)
    (K₁ K₂ : ℕ) [NeZero K₁] (hK : K₁ ≤ K₂)
    (γ₀ : Fin (K₂ + 1 - K₁) → ℝ) (hγ₀ : ∀ i, 0 < γ₀ i) (hr : ¬ G.IsGrowRefused s K₁) :
    (G.rampedGrow s K₁ K₂ hK hr).IsAdmissibleGrammar none
      (haveI : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
      unionProdFun
        (fun i => G.growGrammar s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
        (fun i => G.growStart s (rampBound K₁ K₂ i) (not_isGrowRefused_rampBound s hr i))
        (fun i => (G.depthReplicate (rampBound K₁ K₂ i)).keptProdFun
          (G.depthMask (rampBound K₁ K₂ i)) (depthStart s (rampBound K₁ K₂ i))
          (isMaskProductive_of_not_isGrowRefused (not_isGrowRefused_rampBound s hr i))
          fun x e => γ x.1 (G.depthForgetProduction e)) γ₀) := by
  have : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  have hadm := fun i => growGrammar_isAdmissibleGrammar (K := rampBound K₁ K₂ i) s hγ
    (not_isGrowRefused_rampBound s hr i)
  refine ⟨unionGraph_isPreconditioned _ _ fun i => (hadm i).preconditioned,
    unionGraph_productive _ _ fun i => (hadm i).productive, fun x _ p => ?_⟩
  rcases x with _ | ⟨i, R⟩
  · exact hγ₀ p
  · exact (hadm i).charge_pos R p

/-- **The ramped full family is an admissible grammar** at the fresh start: over a nonempty ramp
`K₁ ≤ K₂` every bound of which is unrefused, at the copied charges of a charge active on the base
from `s` and positive start charges. -/
theorem rampedFull_isAdmissibleGrammar {γ : G.ProdFun} (hγ : G.IsActiveCharge s γ)
    (K₁ K₂ : ℕ) [NeZero K₁] (hK : K₁ ≤ K₂)
    (γ₀ : Fin (K₂ + 1 - K₁) → ℝ) (hγ₀ : ∀ i, 0 < γ₀ i)
    (hr : ∀ (K : ℕ) [NeZero K], K ∈ Finset.Icc K₁ K₂ → ¬ G.IsFullRefused s K) :
    (G.rampedFull s K₁ K₂ hK hr).IsAdmissibleGrammar none
      (haveI : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
      unionProdFun (fun i => G.fullGrammar s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
        (fun i => G.fullStart s (rampBound K₁ K₂ i) (hr _ (rampBound_mem_Icc i)))
        (fun i => (G.depthReplicate (rampBound K₁ K₂ i)).keptProdFun
          (G.fullMask (rampBound K₁ K₂ i)) (depthStart s (rampBound K₁ K₂ i))
          (isMaskProductive_of_not_isFullRefused (hr _ (rampBound_mem_Icc i)))
          fun x e => γ x.1 (G.depthForgetProduction e))
        γ₀) := by
  have : Nonempty (Fin (K₂ + 1 - K₁)) := ⟨⟨0, by omega⟩⟩
  have hadm := fun i => fullGrammar_isAdmissibleGrammar (K := rampBound K₁ K₂ i) s hγ
    (hr _ (rampBound_mem_Icc i))
  refine ⟨unionGraph_isPreconditioned _ _ fun i => (hadm i).preconditioned,
    unionGraph_productive _ _ fun i => (hadm i).productive, fun x _ p => ?_⟩
  rcases x with _ | ⟨i, R⟩
  · exact hγ₀ p
  · exact (hadm i).charge_pos R p

end Ramp

section Steps

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Reached in exactly `k` steps**: `G.ReachesIn s k R` holds when there is a chain of `k`
references from `s` to `R`, each step going from a rule to a rule some production of it
references. -/
inductive ReachesIn (s : V) : ℕ → V → Prop
  | zero : ReachesIn s 0 s
  | step {k : ℕ} {T S : V} (p : G.Production T) :
      ReachesIn s k T → G.mult T p S ≠ 0 → ReachesIn s (k + 1) S

variable {G}

/-- **A copy reached along the depth kept set sits at the number of steps it took**: the copy
`(R, k)` is reached from the start at depth `0` along productions of the depth kept set exactly when
`R` is reached from `s` in exactly `k` steps. -/
theorem reach_depthUnrolled_iff (s : V) {K : ℕ} [NeZero K] {R : V} {k : ℕ} (hk : k < K) :
    CountFlow.UsedReaches (G.depthReplicate K) (fun T q => q ∈ G.depthMask K T) (depthStart s K)
      ⟨R, ⟨k, hk⟩⟩ ↔ G.ReachesIn s k R := by
  constructor
  · intro h
    suffices H : ∀ y : Σ _ : V, Fin K, CountFlow.UsedReaches (G.depthReplicate K)
        (fun T q => q ∈ G.depthMask K T) (depthStart s K) y → G.ReachesIn s (y.2 : ℕ) y.1 from
      H _ h
    intro y hy
    induction hy with
    | refl =>
      change G.ReachesIn s ((0 : Fin K) : ℕ) s
      rw [Fin.val_zero]
      exact .zero
    | @step T U _ q hq hm ih =>
      obtain ⟨hd, hm'⟩ := depthReplicate_mult_ne_zero hq hm
      rw [hd]
      exact .step q.1 ih hm'
  · intro h
    induction h with
    | zero =>
      have : (⟨s, ⟨0, hk⟩⟩ : Σ _ : V, Fin K) = depthStart s K :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.val_zero K).symm))
      rw [this]
      exact CountFlow.UsedReaches.refl
    | @step k T S p _ hm ih =>
      have hk' : k < K := by omega
      refine CountFlow.UsedReaches.step (ih hk') (G.depthCopy p ⟨k, hk'⟩ (fun _ => hk))
        (G.depthCopy_mem_depthMask p _ _) ?_
      rw [depthReplicate_mult_succ (R := T) (d := ⟨k, hk'⟩) hk (G.depthCopy_mem_depthMask p _ _) S]
      exact hm

/-- **A kept copy sits at the number of steps it took**: a copy that is a rule of the grow skeleton
is a copy `(R, k)` of a rule `R` reached from `s` in exactly `k` steps. Here the grow skeleton from
the start `s` is not refused at the bound `K ≥ 1`. -/
theorem reachesIn_of_mem_reachSet (s : V) {K : ℕ} [NeZero K] (hr : ¬ G.IsGrowRefused s K)
    {y : Σ _ : V, Fin K} (hy : y ∈ G.growReachSet s K hr) :
    G.ReachesIn s (y.2 : ℕ) y.1 := by
  have h := ((G.depthReplicate K).mem_keptReachSet _ _).1 hy
  clear hy
  induction h with
  | refl =>
    change G.ReachesIn s ((0 : Fin K) : ℕ) s
    rw [Fin.val_zero]
    exact .zero
  | @step T U _ q hq hm ih =>
    obtain ⟨hd, hm'⟩ :=
      depthReplicate_mult_ne_zero (((G.depthReplicate K).mem_keptProductiveMask _).1 hq).1 hm
    rw [hd]
    exact .step q.1 ih hm'

/-- **A rule of the productive stage `n` has a copy deriving within the depth kept set at every
depth leaving room for `n` levels**: on a skeleton, if `R ∈ G.prodStage n` and
`n + k ≤ K` then the copy `(R, k)` derives within the depth kept set. -/
theorem isMaskProductive_depthMask_of_mem_prodStage {K : ℕ} [NeZero K] :
    ∀ (n : ℕ) {R : V}, R ∈ G.prodStage n → ∀ k : Fin K, n + (k : ℕ) ≤ K →
      (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨R, k⟩ := by
  intro n
  induction n with
  | zero =>
    intro R hR
    exact absurd hR (DepthEnvelope.not_mem_prodStage_zero R)
  | succ n ih =>
    intro R hR k hk
    rcases (DepthEnvelope.mem_prodStage_succ_iff n R).1 hR with hR | ⟨p, hp⟩
    · exact ih hR k (by omega)
    · have hn : ∀ S, G.mult R p S ≠ 0 → 1 ≤ n := by
        intro S hS
        by_contra h0
        have h0' : n = 0 := by omega
        subst h0'
        exact DepthEnvelope.not_mem_prodStage_zero S (hp S hS)
      have hk' : ∀ y : Σ S : V, Fin (G.mult R p S), (k : ℕ) + 1 < K := by
        intro y
        have := hn y.1 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.2))
        omega
      refine .step (G.depthCopy p k hk') (G.depthCopy_mem_depthMask p k _) fun U hU => ?_
      obtain ⟨hd, hm⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hU
      exact ih (hp U.1 hm) U.2 (by dsimp only at hd; omega)

/-- **Every copy leaving room for the largest productive depth derives within the depth kept
set**: on a productive skeleton, when `dpt + k ≤ K` for the largest productive depth
`dpt`, every copy `(R, k)` derives within the depth kept set. -/
theorem isMaskProductive_depthMask_of_sup_depth (hprod : G.Productive)
    {K : ℕ} [NeZero K] (R : V) (k : Fin K) (hk : Finset.univ.sup G.depth + (k : ℕ) ≤ K) :
    (G.depthReplicate K).IsMaskProductive (G.depthMask K) ⟨R, k⟩ :=
  isMaskProductive_depthMask_of_mem_prodStage _
    (G.prodStage_mono (Finset.le_sup (Finset.mem_univ R)) (G.mem_prodStage_depth (hprod R))) k hk

/-- **From the largest productive depth on, the grow skeleton is not refused**: on a productive
skeleton, at a bound `K` at least the largest productive depth, the start `(s, 0)`
derives within the depth kept set. -/
theorem not_isGrowRefused_of_sup_depth_le (hprod : G.Productive) (s : V)
    {K : ℕ} [NeZero K] (hK : Finset.univ.sup G.depth ≤ K) : ¬ G.IsGrowRefused s K := fun h =>
  h (isMaskProductive_depthMask_of_sup_depth hprod s 0 (by rw [Fin.val_zero]; omega))

/-- **Above the largest productive depth, every copy reached is kept**: on a productive skeleton,
when `dpt + k ≤ K` for the largest productive depth `dpt`, the copy `(R, k)` of a rule reached from
`s` in exactly `k` steps is a rule of the grow skeleton. -/
theorem mem_reachSet_of_reachesIn (hprod : G.Productive) (s : V) {K : ℕ}
    [NeZero K] {R : V} {k : ℕ} (h : G.ReachesIn s k R)
    (hk : k < K) (hdk : Finset.univ.sup G.depth + k ≤ K) :
    (⟨R, ⟨k, hk⟩⟩ : Σ _ : V, Fin K) ∈
      G.growReachSet s K
        (not_isGrowRefused_of_sup_depth_le hprod s ((Nat.le_add_right _ _).trans hdk)) := by
  rw [mem_keptReachSet]
  induction h with
  | zero =>
    have : (⟨s, ⟨0, hk⟩⟩ : Σ _ : V, Fin K) = depthStart s K :=
      Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.val_zero K).symm))
    rw [this]
    exact CountFlow.UsedReaches.refl
  | @step k T S p _ hm ih =>
    have hk' : k < K := by omega
    have he : G.depthCopy p ⟨k, hk'⟩ (fun _ => hk) ∈
        (G.depthReplicate K).keptProductiveMask (G.depthMask K) ⟨T, ⟨k, hk'⟩⟩ := by
      refine ((G.depthReplicate K).mem_keptProductiveMask _).2
        ⟨G.depthCopy_mem_depthMask p _ _, fun U hU => ?_⟩
      obtain ⟨hd, -⟩ := depthReplicate_mult_ne_zero (G.depthCopy_mem_depthMask _ _ _) hU
      exact isMaskProductive_depthMask_of_sup_depth hprod U.1 U.2 (by
        dsimp only at hd; omega)
    refine CountFlow.UsedReaches.step (ih hk' (by omega)) _ he ?_
    rw [depthReplicate_mult_succ (R := T) (d := ⟨k, hk'⟩) hk (G.depthCopy_mem_depthMask p _ _) S]
    exact hm

end Steps

end Skeleton

end PricedGrammars
