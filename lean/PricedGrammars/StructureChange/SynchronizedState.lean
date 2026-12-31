/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.DepthLimitDerivations
public import PricedGrammars.StructureChange.Synchronized
import PricedGrammars.StructureChange.Annotation

/-!
# The state synchronizer: the constraint and the depth limits

The *state synchronizer* of a grammar `G` by a finite state type `Q` labels a production `p` at a
copy `⟨R, q⟩` by the state tuples on the references of `p` and keeps the production's own
surcharge (`Synchronizer`). Its skeleton is the replicating duplication of `G` by the constant value
family `Q`. The constraint by a tree automaton restricts that skeleton under a fresh start, its kept
set at every copy the transition kept set; the grow and full depth limits at the bound `K` restrict
the skeleton at `Q = Fin K` along the depth and full kept sets; all definitionally.
On `G`, runs at these kept sets are unique, and exist exactly on the derivations that
evaluate to the run's state, on those whose height fits below the run's depth, and on those whose
terminal productions all sit at the deepest level.

## Main definitions

* `Skeleton.stateSynchronizer` — the state synchronizer.

## Main results

* `stateSynchronizer_graph`, `stateGraph_eq_masked`, `growGrammar_eq_atStart`,
  `fullGrammar_eq_atStart` — the skeleton is the replicating duplication (at `Q = Fin K`, the depth
  replication `depthReplicate K`), the constraint's product skeleton is it with the fresh start and
  the transition kept set at every copy, and the grow and full grammars are its synchronised
  grammars at the depth and full kept sets from the start at depth `0`; all definitional.
* `run_transitionMask_subsingleton`, `run_transitionMask_nonempty_iff` — at a tree automaton's
  transition kept set, on `G`: a run from `q` is unique and exists iff the derivation
  evaluates to `q`.
* `run_depthMask_subsingleton`, `run_depthMask_nonempty_iff` — at the depth kept set a run from the
  depth `d` is unique, and on `G` it exists iff the height is at most `K - d`.
* `run_fullMask_subsingleton`, `run_fullMask_nonempty_iff` — at the full kept set a run from the
  depth `d` is unique, and on `G` it exists iff every node applying a terminal
  production lies `K - 1 - d` below the root (`Derivation.LeafLevel`).
* `card_stateSynchronizer_label` — `|Q| ^ refs(p)` labels on a production with `refs(p)`
  references.

## Modeling decisions

* **One construction.** The state synchroniser's skeleton, references and forgetting are the
  replicating duplication's, definitionally, so the constraint's product skeleton and the depth
  limits' grammars are read as synchronised ones with no transport.
* **The constraint's fresh start** is added on top of the synchroniser's skeleton, with one
  production per state; the constraint keeps those of the accepting states there and the transition
  kept set at every copy.
* **Depths as states.** The depth kept set forces every child of a production at depth `d` to depth
  `d + 1`, so at most one label is kept per production; runs are unique for that reason alone, with
  no hypothesis on `G`.

## Scope

* The constrained grammar is not shown to be an instance of the synchronised grammar (it carries a
  fresh start); only its product skeleton and kept family are identified here.
* Nothing here concerns laws, pricing or size-weighted totals.

## Tags

state synchronizer, tree automaton, constraint, depth limit, run, replicating duplication
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

open GrammarCoarsening

variable {V : Type} [Fintype V]

/-- **The state synchronizer** by `Q`: the labels of a production are the state tuples on its
references, and the surcharge is the production's own. Its skeleton is the replicating
duplication of `G` by the constant value family `Q` (`stateSynchronizer_graph`). -/
def stateSynchronizer [DecidableEq V] (G : Skeleton V) (Q : Type) [Fintype Q] :
    G.Synchronizer Q where
  Label _ p := ReplicatingDuplication.ValueTuple G (fun _ => Q) p
  fin _ _ := inferInstance
  labelsTotal x _ := ⟨fun _ => x.2⟩
  next _ _ c := c
  cost x p _ := G.cost x.1 p
  cost_nonneg x p _ := G.cost_nonneg x.1 p

section State

variable [DecidableEq V] (G : Skeleton V) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- **The state synchroniser's skeleton is the replicating duplication**, definitionally. -/
theorem stateSynchronizer_graph :
    (G.stateSynchronizer Q).graph = ReplicatingDuplication.replicateGraph G (fun _ => Q) := rfl

variable {G Q}

/-- **CONSTRAIN's product skeleton is the state synchronizer's with the fresh start**, and its kept
family at every copy is the transition kept set, definitionally. -/
theorem stateGraph_eq_masked (𝒜 : G.TreeAutomaton Q) (s : V) :
    TreeAutomaton.productStart G Q s =
        (G.stateSynchronizer Q).graph.addStart (TreeAutomaton.stateTarget s) ∧
      ∀ x, 𝒜.constraintKept s (some x) = 𝒜.transitionMask x :=
  ⟨rfl, fun _ => rfl⟩

variable (G)

/-- **The grow grammar is the synchronised grammar at the depth kept set** from the start at depth
`0`, definitionally: both are the restriction of the depth replication (the state synchroniser's
skeleton by the depths `Fin K`, `stateSynchronizer_graph`) along the depth kept set. Here the depth
bound `K` is positive and the grow skeleton is not refused at it. -/
theorem growGrammar_eq_atStart (s : V) (K : ℕ) [NeZero K] (hs : ¬ G.IsGrowRefused s K) :
    G.growGrammar s K hs =
      (G.stateSynchronizer (Fin K)).atStart (G.depthMask K) (depthStart s K)
        ((G.not_isGrowRefused_iff s K).mp hs) :=
  rfl

/-- **The full grammar is the synchronised grammar at the full kept set** from the start at depth
`0`, definitionally: both are the restriction of the depth replication along the full kept set. Here
the depth bound is positive and the full skeleton is not refused at it. -/
theorem fullGrammar_eq_atStart (s : V) (K : ℕ) [NeZero K] (hs : ¬ G.IsFullRefused s K) :
    G.fullGrammar s K hs =
      (G.stateSynchronizer (Fin K)).atStart (G.fullMask K) (depthStart s K)
        ((G.not_isFullRefused_iff s K).mp hs) :=
  rfl

variable {G}

/-- A run of the state synchronizer at CONSTRAIN's kept set from a state `q` lies on a derivation
evaluating to `q`, on `G`. -/
theorem evalState_of_run (𝒜 : G.TreeAutomaton Q) :
    ∀ {R : V} {τ : G.Derivation R} {q : Q},
      (G.stateSynchronizer Q).Run 𝒜.transitionMask R τ q → 𝒜.evalState τ = some q := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    rintro q ⟨c, hc, rs⟩
    have hs : ∀ y : Σ S : V, Fin (G.mult R p S), (𝒜.evalState (ch y.1 y.2)).isSome :=
      fun y => Option.isSome_iff_exists.2 ⟨_, ih y.1 y.2 (rs y.1 y.2)⟩
    rw [TreeAutomaton.evalState, dif_pos hs]
    refine congrArg some (Eq.trans ?_ ((𝒜.mem_transitionMask R q p c).1 hc))
    congr 1
    funext y
    exact Option.some_inj.1 ((Option.some_get _).trans (ih y.1 y.2 (rs y.1 y.2)))

/-- **CONSTRAIN: runs are unique.** On `G`, a derivation has at most one run of the
state synchronizer at the transition kept set from each state. -/
theorem run_transitionMask_subsingleton (𝒜 : G.TreeAutomaton Q) :
    ∀ (R : V) (τ : G.Derivation R) (q : Q),
      Subsingleton ((G.stateSynchronizer Q).Run 𝒜.transitionMask R τ q) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q
    constructor
    rintro ⟨c, hc, rs⟩ ⟨c', hc', rs'⟩
    obtain rfl : c = c' := funext fun y => Option.some_inj.1
      ((evalState_of_run 𝒜 (rs y.1 y.2)).symm.trans (evalState_of_run 𝒜 (rs' y.1 y.2)))
    obtain rfl : rs = rs' := funext fun S => funext fun i => (ih S i _).elim _ _
    rfl

/-- **CONSTRAIN: a run exists exactly on the derivations evaluating to its state.** A derivation has
a run of the state synchronizer at the transition kept set from a state `q` iff it evaluates to `q`.
-/
theorem run_transitionMask_nonempty_iff (𝒜 : G.TreeAutomaton Q) :
    ∀ {R : V} (τ : G.Derivation R) (q : Q),
      Nonempty ((G.stateSynchronizer Q).Run 𝒜.transitionMask R τ q) ↔
        𝒜.evalState τ = some q := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro q
    refine ⟨fun ⟨r⟩ => evalState_of_run 𝒜 r, fun he => ?_⟩
    rw [TreeAutomaton.evalState] at he
    split_ifs at he with hs
    refine ⟨⟨fun y => (𝒜.evalState (ch y.1 y.2)).get (hs y),
      (𝒜.mem_transitionMask R q p _).2 (Option.some_inj.1 he), fun S i => ?_⟩⟩
    exact Classical.choice ((ih S i _).2 (Option.some_get _).symm)

/-- **The depth limit: runs are unique.** A derivation has at most one run of the state
synchronizer at the depth kept set from each depth. -/
theorem run_depthMask_subsingleton (K : ℕ) [NeZero K] :
    ∀ (R : V) (τ : G.Derivation R) (d : Fin K),
      Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) R τ d) :=
  (G.stateSynchronizer (Fin K)).run_subsingleton _ fun _ _ _ _ hc hc' => funext fun y =>
    Fin.ext (((G.mem_depthMask _).1 hc y).trans ((G.mem_depthMask _).1 hc' y).symm)

/-- **The full depth limit: runs are unique.** A derivation has at most one run of the state
synchronizer at the full kept set from each depth. -/
theorem run_fullMask_subsingleton (K : ℕ) [NeZero K] :
    ∀ (R : V) (τ : G.Derivation R) (d : Fin K),
      Subsingleton ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) R τ d) :=
  (G.stateSynchronizer (Fin K)).run_subsingleton _ fun x _ _ _ hc hc' => funext fun y =>
    Fin.ext (((G.mem_depthMask _).1 (G.fullMask_subset K x hc) y).trans
      ((G.mem_depthMask _).1 (G.fullMask_subset K x hc') y).symm)

/-- **The depth limit: a run exists exactly on the derivations that fit.** On `G`, a derivation from
`R` has a run of the state synchronizer at the depth kept set of the bound `K` from the depth `d`
iff its height is at most `K - d`. -/
theorem run_depthMask_nonempty_iff (K : ℕ) [NeZero K] :
    ∀ {R : V} (τ : G.Derivation R) (d : Fin K),
      Nonempty ((G.stateSynchronizer (Fin K)).Run (G.depthMask K) R τ d) ↔
        DerivationLaw.height τ + (d : ℕ) ≤ K := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro d
    constructor
    · rintro ⟨c, hc, rs⟩
      have hd := d.isLt
      have hch : ∀ y : Σ S : V, Fin (G.mult R p S),
          DerivationLaw.height (ch y.1 y.2) ≤ K - ((d : ℕ) + 1) := fun y => by
        have h1 := (ih y.1 y.2 (c y)).1 ⟨rs y.1 y.2⟩
        have h2 : ((c y : Fin K) : ℕ) = (d : ℕ) + 1 := (G.mem_depthMask _).1 hc y
        omega
      rw [DerivationLaw.height_node]
      have := Finset.sup_le fun y (_ : y ∈ Finset.univ) => hch y
      omega
    · intro hk
      have hlt := succ_lt_of_height_node_add_le p ch hk
      refine ⟨⟨(G.depthCopy p d hlt).2, G.depthCopy_mem_depthMask p d hlt, fun S i => ?_⟩⟩
      refine Classical.choice ((ih S i _).2 ?_)
      have := Annotation.height_child_lt G p ch S i
      change _ + ((d : ℕ) + 1) ≤ K
      omega

/-- **The full depth limit: a run exists exactly on the derivations whose terminal productions all
sit at the deepest level.** On `G`, a derivation from `R` has a run of the state synchronizer at the
full kept set of the bound `K` from the depth `d` iff every node of it applying a terminal
production lies `K - 1 - d` below its root. -/
theorem run_fullMask_nonempty_iff (K : ℕ) [NeZero K] :
    ∀ {R : V} (τ : G.Derivation R) (d : Fin K),
      Nonempty ((G.stateSynchronizer (Fin K)).Run (G.fullMask K) R τ d) ↔
        τ.LeafLevel K (d : ℕ) := by
  intro R τ
  induction τ with
  | @node R p ch ih =>
    intro d
    constructor
    · rintro ⟨c, hc, rs⟩
      obtain ⟨hdm, hor⟩ := (G.mem_fullMask _).1 hc
      refine ⟨fun ht => hor.resolve_right fun ⟨S, hS⟩ => hS (ht S), fun S i => ?_⟩
      have h1 := (ih S i (c ⟨S, i⟩)).1 ⟨rs S i⟩
      rwa [(G.mem_depthMask _).1 hdm ⟨S, i⟩] at h1
    · intro hk
      refine ⟨⟨_, G.depthCopy_mem_fullMask p ch d hk, fun S i => ?_⟩⟩
      exact Classical.choice ((ih S i _).2 (hk.2 S i))

omit [DecidableEq Q] [Nonempty Q] in
/-- **The labels of the state synchronizer by a state type `Q`**: a production `p` with `refs(p)`
references has `|Q| ^ refs(p)` labels at every copy. -/
theorem card_stateSynchronizer_label (x : Σ _ : V, Q) (p : G.Production x.1) :
    Fintype.card ((G.stateSynchronizer Q).Label x p) = Fintype.card Q ^ ∑ S, G.mult x.1 p S := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact (Fintype.card_congr (Equiv.refl _)).trans
    (ReplicatingDuplication.card_valueTuple G (fun _ => Q) p)

end State

end Skeleton

end PricedGrammars
