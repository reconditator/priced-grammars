/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.DepthLimitDerivations
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Counter automata: the node counter and the height automaton

Two deterministic bottom-up tree automata over the productions of a grammar `G`, each counting a
size of a derivation up to a bound.

* The **node counter** saturating at `J ≥ 1` has the states `1, …, J` (the size class of a
  derivation: its number of production nodes, the last class saturated, size at least `J`); the
  state of a node with child classes `k_1, …, k_r` is `min(1 + Σ_i k_i, J)`; every state is
  accepting.
* The **height automaton** with bound `K` has the states `1, …, K + 1` (the height of a derivation,
  the last state saturated, height above `K`); the state of a node with child heights
  `h_1, …, h_r` is `min(1 + max_i h_i, K + 1)` (`1` at a production without references); the
  accepting states are the heights at most `K`.

On a grammar every derivation has a state, and the state is the saturated size
(respectively height) of the derivation.

## Main definitions

* `Skeleton.nodeCounter G J` — the node counter, states `Fin J`, index `i` the class `i + 1`.
* `Skeleton.sizeClass J τ` — the saturated size class of a derivation, as a state.
* `Skeleton.heightAutomaton G K` — the height automaton, states `Fin (K + 1)`, index `i` the
  height `i + 1`.
* `Skeleton.heightClass K τ` — the saturated height of a derivation, as a state.

## Main results

* `Skeleton.nodeCounter_evalState` — the state of a derivation under the node counter is its
  saturated size class; `nodeCounter_evalState_eq_some_iff` — the state is the index `k` iff
  `min(|τ|, J) = k + 1`; `nodeCounter_evalProb_eq` — under a proper subcritical law the evaluation
  probabilities are the size-class probabilities; `nodeCounter_isAcceptedBy` — every derivation is
  accepted.
* `Skeleton.heightAutomaton_evalState` — the state of a derivation under the height automaton
  is its saturated height; `heightAutomaton_evalState_eq_some_iff` — the same as an equivalence;
  `heightAutomaton_isAcceptedBy_iff` — a derivation is accepted iff its height is at most `K`.
* `Skeleton.heightAutomaton_evalState_eq_some_iff_of_lt` — below the bound, the state of a
  derivation is the index `i` exactly when its height is `i + 1`.
* `Skeleton.heightAutomaton_step_lt`, `Skeleton.exists_heightAutomaton_step_eq` — at an unsaturated
  state every child index is lower, and at an unsaturated state of positive index some child index
  is exactly one lower.
* `Skeleton.nodeCounter_not_isConstrainRefused` — at a start with a derivation the constraint of the
  node counter is never refused.

## Modeling decisions

* **Sizes and heights are the library's.** The size of a derivation is
  `DerivationLaw.nodeCount` (the number of production nodes; the number of production
  applications), and its height is `DerivationLaw.height` (a single terminal production has
  height `1`), so "height at most `K`" is the depth-limit reading of
  `PricedGrammars.StructureChange.DepthLimitDerivations`.
* **States counted from zero.** The states are `Fin J` (resp. `Fin (K + 1)`), the index `i`
  standing for the class (resp. height) `i + 1`; the node counter asks `[NeZero J]` so that its
  state type is nonempty.

## Scope

The two automata, the identification of their states on grammars, and the step structure of the
height automaton. The evaluation probabilities are identified for the node counter only
(`nodeCounter_evalProb_eq`). Beyond the fact that the constraint of the node counter is never
refused at a start with a derivation, their constrained grammars, laws and probabilities are not
treated here.

## Tags

tree automaton, node counter, size class, height, saturation
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### Saturated sums and maxima -/

/-- Saturating every summand at `J` does not change a sum saturated at `J - 1`. -/
theorem min_sum_min_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (J : ℕ) :
    min (∑ i ∈ s, min (a i) J) (J - 1) = min (∑ i ∈ s, a i) (J - 1) := by
  by_cases h : ∃ i ∈ s, J ≤ a i
  · obtain ⟨i, hi, hJ⟩ := h
    have h₁ : J ≤ ∑ j ∈ s, min (a j) J :=
      (min_eq_right hJ).symm.le.trans
        (Finset.single_le_sum (f := fun j => min (a j) J) (fun _ _ => Nat.zero_le _) hi)
    have h₂ : J ≤ ∑ j ∈ s, a j := hJ.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    omega
  · push Not at h
    rw [Finset.sum_congr rfl fun i hi => min_eq_left (h i hi).le]

/-- Saturating every term at `K + 1` does not change a maximum saturated at `K`. -/
theorem min_sup_min_eq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (K : ℕ) :
    min (s.sup fun i => min (a i) (K + 1)) K = min (s.sup a) K := by
  have h : (s.sup fun i => min (a i) (K + 1)) = min (s.sup a) (K + 1) :=
    (Finset.apply_sup_eq_sup_comp (fun n => min n (K + 1))
      (fun m n => min_max_distrib_right m n (K + 1)) (by simp)).symm
  rw [h]
  omega

/-! ### The node counter -/

section NodeCounter

variable {V : Type} [Fintype V] (G : Skeleton V)

/-- **The node counter saturating at `J`**: the states `Fin J`, the index `i` standing for the
size class `i + 1` (classes `1, …, J`, the class `J` saturated: size at least `J`). At a production
whose references carry the indices `c_x` (classes `c_x + 1`) the class is
`min(1 + Σ_x (c_x + 1), J)`, i.e. the index `min(Σ_x (c_x + 1), J − 1)`; a production without
references gets the class `1`. Every state is accepting. No junk value. -/
def nodeCounter (J : ℕ) [NeZero J] : G.TreeAutomaton (Fin J) where
  step _ _ c := ⟨min (∑ x, ((c x : ℕ) + 1)) (J - 1), by have := NeZero.pos J; omega⟩
  accepting := Finset.univ

variable {G}

/-- Unfolding the transition of the node counter. -/
theorem nodeCounter_step_val (J : ℕ) [NeZero J] (R : V) (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => Fin J) p) :
    ((G.nodeCounter J).step R p c : ℕ) = min (∑ x, ((c x : ℕ) + 1)) (J - 1) := rfl

/-- Every state of the node counter is accepting. -/
@[simp]
theorem nodeCounter_accepting (J : ℕ) [NeZero J] :
    (G.nodeCounter J).accepting = Finset.univ := rfl

/-- **The saturated size class of a derivation**, as a state of the node counter with bound `J`:
the index `min(|τ| − 1, J − 1)`, i.e. the class `min(|τ|, J)`, with `|τ|` the number of production
nodes (`DerivationLaw.nodeCount`); every derivation has at least its root production node. -/
def sizeClass (J : ℕ) [NeZero J] {R : V} (τ : G.Derivation R) : Fin J :=
  ⟨min (DerivationLaw.nodeCount τ - 1) (J - 1), by have := NeZero.pos J; omega⟩

/-- Unfolding the size class. -/
theorem sizeClass_val (J : ℕ) [NeZero J] {R : V} (τ : G.Derivation R) :
    (sizeClass J τ : ℕ) = min (DerivationLaw.nodeCount τ - 1) (J - 1) := rfl

/-- **The class of the size class** of a derivation `τ` with a production node, saturated at `J`, is
`min(|τ|, J)`. -/
theorem sizeClass_val_add_one (J : ℕ) [NeZero J] {R : V} {τ : G.Derivation R}
    (hτ : 1 ≤ DerivationLaw.nodeCount τ) :
    (sizeClass J τ : ℕ) + 1 = min (DerivationLaw.nodeCount τ) J := by
  have := NeZero.pos J
  rw [sizeClass_val]
  omega

/-- **The state of a derivation under the node counter is its saturated size class**. -/
theorem nodeCounter_evalState (J : ℕ) [NeZero J] :
    ∀ {R : V} (τ : G.Derivation R), (G.nodeCounter J).evalState τ = some (sizeClass J τ)
  | R, .node p ch => by
    have ih : ∀ x : Σ S, Fin (G.mult R p S),
        (G.nodeCounter J).evalState (ch x.1 x.2) = some (sizeClass J (ch x.1 x.2)) :=
      fun x => nodeCounter_evalState J (ch x.1 x.2)
    refine ((G.nodeCounter J).evalState_node_eq_some_iff p (fun x => ch x.1 x.2) _).2
      ⟨fun x => sizeClass J (ch x.1 x.2), ?_, ih⟩
    apply Fin.ext
    rw [nodeCounter_step_val, sizeClass_val, DerivationLaw.nodeCount_node]
    have hsum : ∀ x : Σ S, Fin (G.mult R p S), (sizeClass J (ch x.1 x.2) : ℕ) + 1 =
        min (DerivationLaw.nodeCount (ch x.1 x.2)) J :=
      fun x => sizeClass_val_add_one J
        (Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero _))
    rw [Finset.sum_congr rfl fun x _ => hsum x, min_sum_min_eq]
    congr 1
    omega

/-- **The state of the node counter is the index `k` iff the size class is `k + 1`**:
`min(|τ|, J) = k + 1`, for a derivation `τ` and the counter saturating at `J`. -/
theorem nodeCounter_evalState_eq_some_iff (J : ℕ) [NeZero J] {R : V}
    (τ : G.Derivation R) (k : Fin J) :
    (G.nodeCounter J).evalState τ = some k ↔ min (DerivationLaw.nodeCount τ) J = k + 1 := by
  rw [nodeCounter_evalState J, Option.some_inj, ← sizeClass_val_add_one J
    (Nat.one_le_iff_ne_zero.2 (BranchingGap.nodeCount_ne_zero τ)), Fin.ext_iff]
  omega

/-- **The evaluation probabilities of the node counter are the size-class probabilities**: under a
proper subcritical law `P` of a grammar, the evaluation probability `β(R, k)` of the counter
saturating at `J` is the probability that a derivation `τ` from `R` has `min(|τ|, J) = k + 1` (size
`k + 1` below the bound, size at least `J` at the saturated class). -/
theorem nodeCounter_evalProb_eq [DecidableEq V] (J : ℕ) [NeZero J] {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P) (R : V) (k : Fin J) :
    (G.nodeCounter J).evalProb P R k = (G.derivationMeasure P hP R
      {τ | min (DerivationLaw.nodeCount τ) J = k + 1}).toReal := by
  rw [(G.nodeCounter J).evalProb_eq_derivationMeasure hP hsub R k]
  congr 2
  ext τ
  exact nodeCounter_evalState_eq_some_iff J τ k

/-- **The node counter accepts every derivation**, on a grammar. -/
theorem nodeCounter_isAcceptedBy (J : ℕ) [NeZero J] {R : V}
    (τ : G.Derivation R) : (G.nodeCounter J).IsAcceptedBy τ :=
  ⟨sizeClass J τ, Finset.mem_univ _, nodeCounter_evalState J τ⟩

end NodeCounter

/-! ### The height automaton -/

section HeightAutomaton

variable {V : Type} [Fintype V] (G : Skeleton V)

/-- **The height automaton with bound `K`**: the states `Fin (K + 1)`, the index `i` standing for
the height `i + 1` (heights `1, …, K + 1`, the height `K + 1` saturated: height above the bound).
At a production whose references carry the indices `c_x` (heights `c_x + 1`) the height is
`min(1 + max_x (c_x + 1), K + 1)`, i.e. the index `min(max_x (c_x + 1), K)`; a production without
references gets the height `1`. The accepting states are the heights at most `K`, the indices
below `K`. No junk value. -/
def heightAutomaton (K : ℕ) : G.TreeAutomaton (Fin (K + 1)) where
  step _ _ c := ⟨min (Finset.univ.sup fun x => (c x : ℕ) + 1) K, by omega⟩
  accepting := Finset.univ.filter fun i => (i : ℕ) < K

variable {G}

/-- Unfolding the transition of the height automaton. -/
theorem heightAutomaton_step_val (K : ℕ) (R : V) (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => Fin (K + 1)) p) :
    ((G.heightAutomaton K).step R p c : ℕ) = min (Finset.univ.sup fun x => (c x : ℕ) + 1) K :=
  rfl

/-- The accepting states of the height automaton are the indices below the bound. -/
@[simp]
theorem mem_heightAutomaton_accepting (K : ℕ) (i : Fin (K + 1)) :
    i ∈ (G.heightAutomaton K).accepting ↔ (i : ℕ) < K := by
  simp [heightAutomaton]

/-- **The saturated height of a derivation `τ`**, as a state of the height automaton with bound `K`:
the index `min(height(τ) − 1, K)`, i.e. the height `min(height(τ), K + 1)`, with `height(τ)` the
library's `DerivationLaw.height`; every derivation has height at least `1`. -/
def heightClass (K : ℕ) {R : V} (τ : G.Derivation R) : Fin (K + 1) :=
  ⟨min (DerivationLaw.height τ - 1) K, by omega⟩

/-- Unfolding the saturated height. -/
theorem heightClass_val (K : ℕ) {R : V} (τ : G.Derivation R) :
    (heightClass K τ : ℕ) = min (DerivationLaw.height τ - 1) K := rfl

/-- **The height of the saturated height** of a derivation `τ` of positive height, at the bound `K`,
is `min(height(τ), K + 1)`. -/
theorem heightClass_val_add_one (K : ℕ) {R : V} {τ : G.Derivation R}
    (hτ : 1 ≤ DerivationLaw.height τ) :
    (heightClass K τ : ℕ) + 1 = min (DerivationLaw.height τ) (K + 1) := by
  rw [heightClass_val]
  omega

/-- **The state of a derivation under the height automaton is its saturated height**. -/
theorem heightAutomaton_evalState (K : ℕ) :
    ∀ {R : V} (τ : G.Derivation R), (G.heightAutomaton K).evalState τ = some (heightClass K τ)
  | R, .node p ch => by
    have ih : ∀ x : Σ S, Fin (G.mult R p S),
        (G.heightAutomaton K).evalState (ch x.1 x.2) = some (heightClass K (ch x.1 x.2)) :=
      fun x => heightAutomaton_evalState K (ch x.1 x.2)
    refine ((G.heightAutomaton K).evalState_node_eq_some_iff p (fun x => ch x.1 x.2) _).2
      ⟨fun x => heightClass K (ch x.1 x.2), ?_, ih⟩
    apply Fin.ext
    rw [heightAutomaton_step_val, heightClass_val, DerivationLaw.height_node]
    have hsup : ∀ x : Σ S, Fin (G.mult R p S), (heightClass K (ch x.1 x.2) : ℕ) + 1 =
        min (DerivationLaw.height (ch x.1 x.2)) (K + 1) :=
      fun x => heightClass_val_add_one K (one_le_height _)
    simp only [hsup]
    rw [min_sup_min_eq]
    congr 1
    omega

/-- **The state of the height automaton is the index `k` iff the saturated height is `k + 1`**, on a
grammar: `min(height(τ), K + 1) = k + 1`, for a derivation `τ` and the bound `K`. -/
theorem heightAutomaton_evalState_eq_some_iff (K : ℕ) {R : V}
    (τ : G.Derivation R) (k : Fin (K + 1)) :
    (G.heightAutomaton K).evalState τ = some k ↔
      min (DerivationLaw.height τ) (K + 1) = k + 1 := by
  rw [heightAutomaton_evalState K, Option.some_inj, ← heightClass_val_add_one K
    (one_le_height τ), Fin.ext_iff]
  omega

/-- **The height automaton accepts exactly the derivations of height at most `K`**. -/
theorem heightAutomaton_isAcceptedBy_iff (K : ℕ) {R : V}
    (τ : G.Derivation R) :
    (G.heightAutomaton K).IsAcceptedBy τ ↔ DerivationLaw.height τ ≤ K := by
  have h1 := one_le_height τ
  constructor
  · rintro ⟨q, hq, he⟩
    rw [heightAutomaton_evalState K, Option.some_inj] at he
    rw [← he, mem_heightAutomaton_accepting, heightClass_val] at hq
    omega
  · intro hK
    refine ⟨heightClass K τ, ?_, heightAutomaton_evalState K τ⟩
    rw [mem_heightAutomaton_accepting, heightClass_val]
    omega

/-- **At an unsaturated state of the height automaton every child index is lower**: if a production
with the child indices `c` is sent to an index `i` below the bound `K`, every child index is below
`i`. -/
theorem heightAutomaton_step_lt {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} {K : ℕ} {R : V} {p : G.Production R}
    {c : PricedGrammars.ReplicatingDuplication.ValueTuple G (fun _ ↦ Fin (K + (1 : ℕ))) p}
    {i : Fin (K + (1 : ℕ))} (h : (G.heightAutomaton K).step R p c = i) (hi : (↑i : ℕ) < K)
    (z : (S : V) × Fin (G.mult R p S)) : (↑(c z) : ℕ) < (↑i : ℕ) := by
  have hv := heightAutomaton_step_val K R p c
  rw [h] at hv
  have hz : (c z : ℕ) + 1 ≤ Finset.univ.sup fun x => (c x : ℕ) + 1 :=
    Finset.le_sup (f := fun x => (c x : ℕ) + 1) (Finset.mem_univ z)
  omega

open MeasureTheory in
open scoped ENNReal NNReal in
/-- **The node counter is never refused** at a start with a derivation, on a grammar:
it accepts every derivation. -/
theorem nodeCounter_not_isConstrainRefused {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s : V} (hs : G.IsProductive s)
    (J : ℕ) [NeZero J] : ¬(G.nodeCounter J).IsConstrainRefused s := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hs
  exact fun hr => ((G.nodeCounter J).isConstrainRefused_iff s).1 hr
    ⟨τ, nodeCounter_isAcceptedBy J τ⟩

/-- **Below the bound `K` of the height automaton the state of a derivation is its exact height**,
on a grammar: at an index `i < K` the state is `i` exactly when the height is `i + 1`. -/
theorem heightAutomaton_evalState_eq_some_iff_of_lt {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} (K : ℕ) {R : V}
    (τ : G.Derivation R) (i : Fin (K + (1 : ℕ))) (hi : (↑i : ℕ) < K) : (G.heightAutomaton
    K).evalState τ = Option.some i ↔ PricedGrammars.DerivationLaw.height τ = (↑i : ℕ)
    + (1 : ℕ) := by
  rw [heightAutomaton_evalState_eq_some_iff K]
  omega

/-- **At an unsaturated state of the height automaton of positive index one child index is exactly
one lower**: if a production with the child indices `c` is sent to an index `j + 1` below the bound
`K`, some child index is `j`. -/
theorem exists_heightAutomaton_step_eq {V : Type} [Fintype V]
    {G : PricedGrammars.Skeleton V} {K : ℕ} {R : V} {p : G.Production R}
    {c : PricedGrammars.ReplicatingDuplication.ValueTuple G (fun _ ↦ Fin (K + (1 : ℕ))) p}
    {i : Fin (K + (1 : ℕ))} (h : (G.heightAutomaton K).step R p c = i) (hi : (↑i : ℕ) < K) {j : ℕ}
    (hj : (↑i : ℕ) = j + (1 : ℕ)) : ∃ z, (↑(c z) : ℕ) = j := by
  have hv := heightAutomaton_step_val K R p c
  rw [h] at hv
  have hsup : (Finset.univ.sup fun x => (c x : ℕ) + 1) = j + 1 := by omega
  have hne : (Finset.univ : Finset (Σ S, Fin (G.mult R p S))).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sup_empty] at hsup
    exact absurd hsup (by simp)
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup _ hne fun x => (c x : ℕ) + 1
  exact ⟨z, by omega⟩

end HeightAutomaton

end Skeleton

end PricedGrammars
