/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import PricedGrammars.Skeleton.Basic

/-!
# Productivity and admission depth

The productive set of a skeleton, the stages of its worklist computation and the
admission depth of a productive rule, with the termination bound `depth R ≤ |V|`; and the two
crude structural constants (the largest out-degree and the largest reference multiplicity
of a production). No charge, share vector or law is in force: these are properties of the
skeleton alone.

## Main definitions

* `Skeleton.IsProductive` — the productive set `P(G)` as an inductive predicate, and
  `Skeleton.Productive` — the skeleton-level property `P(G) = V`.
* `Skeleton.prodStage`, `Skeleton.depth` — the worklist stages and the admission
  depth.
* `Skeleton.maxDeg`, `Skeleton.maxMult` — the largest out-degree and the largest
  total reference multiplicity of a production.

## Main results

* `Skeleton.exists_mem_prodStage`, `Skeleton.mem_prodStage_depth`,
  `Skeleton.depth_le` — a productive rule is admitted at some stage, at its depth, and
  its depth is the least admitting stage.
* `Skeleton.prodStage_stationary` — once a round admits nothing new, no later round
  does.
* `Skeleton.depth_le_card` — the admission depth of a productive rule is at most `|V|`.
* `ShrinkMargins.depth_le_one_of_terminal` — a rule with a production referencing no rule is
  admitted at the first stage.

## Modeling decisions

* **Productivity is inductive.** A rule is productive when some production has all its
  references productive; a production referencing no rule makes its rule productive. Stage `0`
  admits nothing (every rule of a skeleton has a production).
* **Productivity is skeleton-wide.** `Skeleton.Productive` asks every rule to be
  productive, not only the rules reachable from a start.
* **Junk depth.** `depth R` is `0` for a rule admitted at no stage; every statement about the
  depth carries the productivity of the rule or an admitting stage.

## Scope

The termination bound counts rounds of the stage iteration; the cost of a particular
scheduling of the rounds is a machine-model statement and has no counterpart here. The
constants `maxDeg` and `maxMult` are crude uniform bounds; nothing here relates them to a
charge or a fixed point.

## Tags

skeleton, productivity, admission depth, worklist
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- The *productive set* `P(G)` of the skeleton `G`, inductively: a rule `R` is productive whenever
some production `p` of `R` has all references productive. -/
inductive IsProductive : V → Prop
  | step {R : V} (p : G.Production R) (h : ∀ S, G.mult R p S ≠ 0 → IsProductive S) :
      IsProductive R

/-- A *productive skeleton*: every rule is productive. -/
def Productive : Prop := ∀ R, G.IsProductive R

/-- Stages of the worklist computation of `P(G)`: `prodStage k` is the set of
rules admitted within `k` rounds (`prodStage 0 = ∅`). -/
def prodStage : ℕ → Set V
  | 0 => ∅
  | k + 1 =>
      prodStage k ∪ {R | ∃ p : G.Production R, ∀ S, G.mult R p S ≠ 0 → S ∈ prodStage k}

/-- Every stage is contained in the next. -/
lemma prodStage_subset_succ (k : ℕ) : G.prodStage k ⊆ G.prodStage (k + 1) := by
  intro R hR
  simp only [prodStage, Set.mem_union]
  exact Or.inl hR

/-- The stages are monotone. -/
lemma prodStage_mono : Monotone G.prodStage :=
  monotone_nat_of_le_succ G.prodStage_subset_succ

/-- Every productive rule is admitted at some stage. -/
lemma exists_mem_prodStage {R : V} (h : G.IsProductive R) :
    ∃ k, R ∈ G.prodStage k := by
  induction h with
  | @step R p _ ih =>
      choose f hf using ih
      refine ⟨(Finset.univ.sup fun S : V =>
        if hS : G.mult R p S ≠ 0 then f S hS else 0) + 1, ?_⟩
      simp only [prodStage, Set.mem_union, Set.mem_ofPred_eq]
      refine Or.inr ⟨p, fun S hS => ?_⟩
      refine G.prodStage_mono ?_ (hf S hS)
      have h' := Finset.le_sup (f := fun S : V =>
        if hS : G.mult R p S ≠ 0 then f S hS else 0) (Finset.mem_univ S)
      rwa [dif_pos hS] at h'

open Classical in
/-- Admission depth: the least stage containing `R` (junk value `0` if none). -/
noncomputable def depth (R : V) : ℕ :=
  if h : ∃ k, R ∈ G.prodStage k then Nat.find h else 0

open Classical in
/-- A productive rule is admitted at its depth. -/
lemma mem_prodStage_depth {R : V} (h : G.IsProductive R) :
    R ∈ G.prodStage (G.depth R) := by
  have h' := G.exists_mem_prodStage h
  rw [depth, dif_pos h']
  exact Nat.find_spec h'

open Classical in
/-- `depth` is minimal among admitting stages. -/
lemma depth_le {R : V} {k : ℕ} (hk : R ∈ G.prodStage k) : G.depth R ≤ k := by
  have h' : ∃ k, R ∈ G.prodStage k := ⟨k, hk⟩
  rw [depth, dif_pos h']
  exact Nat.find_min' h' hk

/-! ### Termination of the stage iteration

The stages are the rounds of the naive worklist computation of `P(G)`. Once a
round admits nothing new the chain is stationary (`prodStage_stationary`), so
every round strictly below a rule's depth admits at least one new rule;
counting gives `depth R ≤ |V|` (`depth_le_card`). This is the *termination* half of the
computation's correctness; the cost of a particular scheduling of the rounds is
a machine-model statement and has no counterpart here. -/

/-- Equal stages have equal successors: a round reads only the previous
stage. -/
lemma prodStage_succ_congr {j k : ℕ} (h : G.prodStage j = G.prodStage k) :
    G.prodStage (j + 1) = G.prodStage (k + 1) := by
  simp only [prodStage, h]

/-- **Stationarity.** If one round admits nothing new, no later round does
either. -/
lemma prodStage_stationary {k : ℕ} (h : G.prodStage (k + 1) = G.prodStage k)
    (j : ℕ) : G.prodStage (k + j) = G.prodStage k := by
  induction j with
  | zero => rfl
  | succ j ih =>
      calc G.prodStage (k + (j + 1)) = G.prodStage (k + j + 1) := by
            rw [← Nat.add_assoc]
        _ = G.prodStage (k + 1) := G.prodStage_succ_congr ih
        _ = G.prodStage k := h

/-- Below a rule's depth every round is strict: a round that admitted
nothing would freeze the chain short of the depth. -/
lemma prodStage_ssubset_of_lt_depth {R : V} (h : G.IsProductive R) {k : ℕ}
    (hk : k < G.depth R) : G.prodStage k ⊂ G.prodStage (k + 1) := by
  refine (G.prodStage_subset_succ k).ssubset_of_ne fun heq => ?_
  have hstat := G.prodStage_stationary heq.symm (G.depth R - k)
  rw [show k + (G.depth R - k) = G.depth R by omega] at hstat
  have hmem := G.mem_prodStage_depth h
  rw [hstat] at hmem
  exact absurd (G.depth_le hmem) (by omega)

/-- Each round below the depth of a productive rule `R` admits at least one rule, so the stage at
round `k ≤ depth R` has at least `k` members. -/
lemma le_ncard_prodStage {R : V} (h : G.IsProductive R) (k : ℕ)
    (hk : k ≤ G.depth R) : k ≤ (G.prodStage k).ncard := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have h1 := ih (by omega)
      have h2 := Set.ncard_lt_ncard
        (G.prodStage_ssubset_of_lt_depth h (by omega : k < G.depth R))
        (Set.toFinite _)
      omega

/-- **The depth is bounded by the rule count**: the stage iteration reaches
its fixed point within `|V|` rounds. -/
theorem depth_le_card {R : V} (h : G.IsProductive R) :
    G.depth R ≤ Fintype.card V := by
  have h1 := G.le_ncard_prodStage h (G.depth R) le_rfl
  have h2 : (G.prodStage (G.depth R)).ncard ≤ Fintype.card V := by
    calc (G.prodStage (G.depth R)).ncard
        ≤ (Set.univ : Set V).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- The maximum out-degree over all rules. -/
def maxDeg : ℕ := Finset.univ.sup fun R : V => G.n R

/-- The maximum total reference multiplicity over all productions. -/
def maxMult : ℕ :=
  Finset.univ.sup fun R : V => Finset.univ.sup fun p : G.Production R => ∑ S, G.mult R p S

end Skeleton

/-- **Grounded rules have depth at most one.** A rule with a production referencing nothing is
admitted at the first stage. -/
theorem ShrinkMargins.depth_le_one_of_terminal {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {R : V} (p : G.Production R)
    (hp : ∀ (S : V), G.mult R p S = (0 : ℕ)) : G.depth R ≤ (1 : ℕ) :=
  G.depth_le (Or.inr ⟨p, fun S hS => absurd (hp S) hS⟩)

end PricedGrammars
