/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SizeSemigroupFekete
public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.Skeleton.FragmentHoleGraft

/-!
# Completed runs inside a set of rules, their composition, and the additive closure of return sizes

A **completed run** from the rule `R` to the rule `T` inside a set of rules `C` is a derivation
fragment rooted at `R` carrying one distinguished hole at `T`, no other hole
— so every subtree hanging off the path is a complete derivation — and every rule on the
path from the root down to the distinguished hole inside `C`. A completed run from a rule to
itself is a completed return. Its **size** is its number of production applications, the nodes of
the hanging subtrees counted with the nodes on the path.

Runs **compose**: substituting a run from `T` to `U` at the distinguished hole of a run from
`R` to `T` gives a run from `R` to `U`, and the sizes add. Composing two returns at one rule gives a
return at that rule, so the set of sizes of the completed returns at a rule is closed under
addition — an additive semigroup, in the form Fekete's lemma on a size semigroup takes.

One production of a rule of `C` referencing a rule of `C`, with the remaining references filled by
complete derivations, is a run of positive size; composing runs along a cycle of `C` therefore gives
a return of positive size, and then the greatest common divisor of the return sizes — the span — is
positive.

## Main definitions

* `Skeleton.CompletedRun` — a fragment at `R` with a distinguished hole at
  `T`, no other hole, and the path to it inside a set of rules;
  `Skeleton.CompletedRun.size` — its number of production applications.
* `Skeleton.CompletedRun.ofPointed` — any fragment with a distinguished hole
  whose root-to-hole rules lie in `C`, with every other hole filled by a complete
  derivation.
* `Skeleton.CompletedRun.ofProduction` — the run given by a single production, a named reference of
  it and a complete derivation at every other reference.
* `Skeleton.CompletedRun.comp` — the composition of two runs.
* `Skeleton.CompletedRun.toCompletedReturn`,
  `Skeleton.CompletedReturn.toCompletedRun` — a run from a rule to itself read as a return,
  and back.
* `Skeleton.CompletedReturn.graft` — the composition of two returns at one rule.
* `Skeleton.StepsWithin` — one rule references another and both lie in the set of rules.

## Main results

* `Skeleton.CompletedRun.size_comp` — the size of a composition is the sum of the sizes.
* `Skeleton.CompletedRun.le_size_ofPointed`,
  `Skeleton.CompletedRun.one_le_size_ofProduction` — a filled pointed fragment keeps the
  production nodes it started with, and the run of a single production applies a production.
* `Skeleton.CompletedReturn.size_graft` — the size of a graft of returns is the sum of the
  sizes.
* `Skeleton.add_mem_returnSizes`, `Skeleton.addClosed_returnSizes` — the sizes of the
  completed returns at a rule are closed under addition, in plain form and in the form the
  size-semigroup Fekete engine takes.
* `Skeleton.returnSpan_pos_of_mem`, `Skeleton.componentReturnSpan_pos_of_mem` — one
  return
  of positive size makes the span, and the rule-free span, positive.
* `Skeleton.exists_pos_mem_returnSizes` — a run from a rule of `C` back to itself, built from
  at least one production, gives a return of positive size.
* `Skeleton.exists_completedRun_of_transGen` — a chain of references inside `C` gives a
  completed run of positive size, once every rule has a complete derivation.
* `Skeleton.returnSpan_pos_of_transGen`, `Skeleton.componentReturnSpan_pos_of_transGen` — a cycle of
  references inside `C` makes the span, and the rule-free span, positive, once every rule has a
  complete derivation.
* `Skeleton.exists_pos_size_completedReturn_univ` — on a productive skeleton, a rule on a cycle has
  a completed return of positive size.
* `Skeleton.transGen_stepsWithin_univ`, `Skeleton.mul_mem_returnSizes_univ` — at the
  full set of rules reachability is a chain of references, and the multiples of a return size are
  return sizes.

## Modeling decisions

* **No law enters.** Runs, returns and their sizes are read off the skeleton and its complete
  derivations; no charge, solved charge, share or probability appears in any statement.
* **The size is the number of production nodes of the fragment.** `CompletedRun.size` is the
  `BlockLift.Fragment.order`, which counts the nodes of the complete subtrees hanging off the path
  as well as the nodes on the path, and agrees with the size of a return.
* **Runs are the composable object; returns are the special case.** A return's distinguished
  hole is at the root's own rule, which is not preserved by composing a step with a step; the
  run, whose source and target rules are separate, is. The two structures carry the same fields, and
  the conversions at equal rules are field-by-field.
* **Composition substitutes at the distinguished hole and leaves the rest alone.** The outer
  run has no other hole, so the composite's only one is the distinguished hole of the inner run.
* **Filling asks for a complete derivation at every rule.** `ofPointed` takes a family of
  complete derivations indexed by the rules and hangs one at every hole other than
  the distinguished one. A skeleton from which every rule has a complete derivation supplies such a
  family; nothing weaker does, because a hole at any rule may have to be filled.
* **Positivity, not nonemptiness.** A fragment that is a bare hole is a completed
  return of size `0`, so the existence of a return says nothing. Every statement here that needs a
  return to go somewhere asks for a positive size, and concludes a positive span.
* **The span is not the period of the dependency graph.** The size counts the complete branches
  hanging off the path; the period of the dependency graph counts the steps of a closed walk and
  ignores them. This file neither uses nor imports that layer.

## Scope

Not proved here: that the chain relation `StepsWithin` used to assemble runs along a cycle is the
same as, or is implied by, any of the library's reachability or component relations inside a proper
set of rules — at the full set of rules reachability gives a chain
(`Skeleton.transGen_stepsWithin_univ`), and elsewhere the bridge is left to the reader, who has the
component structure; that the span is the same at every rule of a component; that the union over the
rules of `C` of the return sizes is closed under addition — only the per-rule closure is claimed,
`Skeleton.CompletedReturn.graft` composing returns at one rule; that the sizes of the returns at a
rule are *exactly* an additive semigroup with a prescribed generator set, or any statement about
which multiples of the span are realised (the closure results of the size-semigroup engine and the
Frobenius layer take it from here); any supermultiplicativity of the strata along the return sizes,
and any Fekete limit. No witness grammar is built.

## Tags

derivation fragment, completed run, completed return, size, additive closure, span
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open BlockLift

variable {V : Type*} [Fintype V]

/-! ### Completed runs inside a set of rules -/

/-- **A completed run** from the rule `R` to the rule `T` inside the set of rules `C`: a fragment
rooted at `R` carrying a distinguished hole at `T` and no other
hole — so every subtree hanging off the path is a complete derivation — and whose path
from the root down to the distinguished hole uses rules of `C` only. -/
structure CompletedRun (G : Skeleton V) (C : Finset V) (R T : V) where
  /-- The fragment. -/
  toFragment : Fragment G R
  /-- The distinguished hole, at the target rule. -/
  targetHole : toFragment.Hole T
  /-- There is no other hole. -/
  unique_hole : ∀ (S : V) (u : toFragment.Hole S),
    (⟨S, u⟩ : Σ S, toFragment.Hole S) ≠ ⟨T, targetHole⟩ → False
  /-- Every rule on the path from the root to the distinguished hole lies in `C`. -/
  path_mem : ∀ W ∈ toFragment.pathRules targetHole, W ∈ C

namespace CompletedRun

variable {G : Skeleton V} {C : Finset V} {R T U : V}

/-- **The size of a completed run**: the number of production applications of its fragment,
counting the nodes of the complete subtrees hanging off the path together with the nodes on it. -/
def size (l : G.CompletedRun C R T) : ℕ := l.toFragment.order

/-- The target rule of a completed run lies in the set of rules it stays inside. -/
theorem target_mem (l : G.CompletedRun C R T) : T ∈ C :=
  l.path_mem T (Fragment.hole_mem_pathRules _ _)

section Build

variable [DecidableEq V]

/-- **Filling a pointed fragment**: a fragment with a distinguished hole at
`T` whose root-to-hole rules lie in `C` becomes a completed run once a complete derivation is
hung at every other hole. -/
noncomputable def ofPointed (β : Fragment G R) (t : β.Hole T)
    (hpath : ∀ W ∈ β.pathRules t, W ∈ C) (w : ∀ S : V, G.Derivation S) :
    G.CompletedRun C R T where
  toFragment := β.plugAt t (Fragment.hole T) fun S => Fragment.ofDeriv (w S)
  targetHole := β.plugHole t (Fragment.hole T) (fun S => Fragment.ofDeriv (w S)) (Fragment.bareHole
      T)
  unique_hole := by
    intro S y hne
    rcases β.plugAt_hole_cases t (Fragment.hole T) (fun S => Fragment.ofDeriv (w S)) y with
      ⟨a, ha⟩ | ⟨W, u, _, ⟨x⟩⟩
    · have hS : T = S := a.2
      subst hS
      rw [Fragment.eq_bareHole a] at ha
      exact absurd (by rw [← ha]) hne
    · exact Fragment.isFinished_ofDeriv (w W) S x
  path_mem := by
    intro W hW
    rw [Fragment.pathRules_plugHole, Fragment.pathRules_hole] at hW
    simp only [List.tail_cons, List.append_nil] at hW
    exact hpath W hW

/-- Filling a pointed fragment keeps the production nodes it started with. -/
theorem le_size_ofPointed (β : Fragment G R) (t : β.Hole T)
    (hpath : ∀ W ∈ β.pathRules t, W ∈ C) (w : ∀ S : V, G.Derivation S) :
    β.order ≤ (ofPointed β t hpath w).size :=
  Fragment.le_order_plugAt β t _ _

/-- **The run of a single production**: one production of a rule of `C`, a named reference of it to
a rule of `C`, and a complete derivation hung at every other reference. -/
noncomputable def ofProduction (hR : R ∈ C) (hT : T ∈ C) (p : G.Production R) (i : Fin (G.mult R p
    T))
    (w : ∀ S : V, G.Derivation S) : G.CompletedRun C R T :=
  ofPointed (Fragment.ofProduction p) (Fragment.productionHole p i)
    (by
      intro W hW
      rw [Fragment.pathRules_productionHole] at hW
      rcases List.mem_cons.mp hW with h | h
      · exact h ▸ hR
      · exact (List.mem_singleton.mp h) ▸ hT)
    w

/-- The run of a single production applies at least one production. -/
theorem one_le_size_ofProduction (hR : R ∈ C) (hT : T ∈ C) (p : G.Production R) (i : Fin (G.mult R p
    T))
    (w : ∀ S : V, G.Derivation S) : 1 ≤ (ofProduction hR hT p i w).size :=
  (Fragment.order_ofProduction p).symm.trans_le (le_size_ofPointed _ _ _ _)

/-- **The composition of two completed runs**: the run from `T` to `U` is substituted at the
distinguished hole of the run from `R` to `T`. -/
noncomputable def comp (l : G.CompletedRun C R T) (m : G.CompletedRun C T U) :
    G.CompletedRun C R U where
  toFragment := l.toFragment.plugAt l.targetHole m.toFragment fun S => Fragment.hole S
  targetHole := l.toFragment.plugHole l.targetHole m.toFragment (fun S => Fragment.hole S)
      m.targetHole
  unique_hole := by
    intro S y hne
    rcases l.toFragment.plugAt_hole_cases l.targetHole m.toFragment (fun S => Fragment.hole S) y
        with
      ⟨a, ha⟩ | ⟨W, u, hu, ⟨x⟩⟩
    · refine m.unique_hole S a ?_
      intro hEq
      obtain ⟨hS, hb⟩ := Sigma.mk.inj hEq
      subst hS
      cases eq_of_heq hb
      exact absurd (by rw [← ha]) hne
    · have hS : W = S := x.2
      subst hS
      exact l.unique_hole _ u hu
  path_mem := by
    intro W hW
    rw [Fragment.pathRules_plugHole] at hW
    rcases List.mem_append.mp hW with h | h
    · exact l.path_mem W h
    · exact m.path_mem W (List.mem_of_mem_tail h)

/-- **The size of a composition is the sum of the sizes.** -/
theorem size_comp (l : G.CompletedRun C R T) (m : G.CompletedRun C T U) :
    (l.comp m).size = l.size + m.size :=
  Fragment.order_plugAt l.toFragment l.targetHole m.toFragment

end Build

/-- A completed run from a rule to itself, read as a completed return. -/
def toCompletedReturn (l : G.CompletedRun C R R) : G.CompletedReturn C R where
  toFragment := l.toFragment
  targetHole := l.targetHole
  unique_hole := l.unique_hole
  path_mem := l.path_mem

/-- The reading as a return keeps the size. -/
@[simp]
theorem size_toCompletedReturn (l : G.CompletedRun C R R) :
    l.toCompletedReturn.size = l.size := rfl

end CompletedRun

namespace CompletedReturn

variable {G : Skeleton V} {C : Finset V} {R : V}

/-- A completed return, read as a completed run from its rule to itself. -/
def toCompletedRun (ρ : G.CompletedReturn C R) : G.CompletedRun C R R where
  toFragment := ρ.toFragment
  targetHole := ρ.targetHole
  unique_hole := ρ.unique_hole
  path_mem := ρ.path_mem

/-- The reading as a run keeps the size. -/
@[simp]
theorem size_toCompletedRun (ρ : G.CompletedReturn C R) : ρ.toCompletedRun.size = ρ.size := rfl

variable [DecidableEq V]

/-- **The graft of two completed returns**: the second return is substituted at the distinguished
hole of the first, and the result returns to the same rule. -/
noncomputable def graft (ρ σ : G.CompletedReturn C R) : G.CompletedReturn C R :=
  (ρ.toCompletedRun.comp σ.toCompletedRun).toCompletedReturn

/-- **The size of a graft of returns is the sum of the sizes.** -/
theorem size_graft (ρ σ : G.CompletedReturn C R) : (ρ.graft σ).size = ρ.size + σ.size :=
  CompletedRun.size_comp ρ.toCompletedRun σ.toCompletedRun

end CompletedReturn

/-! ### The additive closure of the return sizes, and a positive span -/

section Closure

variable {G : Skeleton V} {C : Finset V} {R : V}

/-- **The sizes of the completed returns at a rule are closed under addition**: two returns graft
into one whose size is their sum. -/
theorem add_mem_returnSizes {m n : ℕ} (hm : m ∈ G.returnSizes C R) (hn : n ∈ G.returnSizes C R) :
    m + n ∈ G.returnSizes C R := by
  classical
  obtain ⟨ρ, hρ⟩ := mem_returnSizes.mp hm
  obtain ⟨σ, hσ⟩ := mem_returnSizes.mp hn
  refine mem_returnSizes.mpr ⟨ρ.graft σ, ?_⟩
  rw [CompletedReturn.size_graft, hρ, hσ]

/-- **The sizes of the completed returns at a rule form an additive semigroup**, in the form the
size-semigroup Fekete engine takes. -/
theorem addClosed_returnSizes :
    Fekete.AddClosed (G.returnSizes C R) :=
  fun _ hm _ hn => add_mem_returnSizes hm hn

/-- **One return of positive size makes the span positive.** -/
theorem returnSpan_pos_of_mem {n : ℕ} (hn : n ∈ G.returnSizes C R) (hpos : 0 < n) :
    0 < G.returnSpan C R := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨ρ, hρ⟩ := mem_returnSizes.mp hn
  exact absurd (hρ.symm.trans (returnSpan_eq_zero_iff.mp h ρ)) hpos.ne'

/-- **One return of positive size makes the rule-free span positive.** -/
theorem componentReturnSpan_pos_of_mem {n : ℕ} (hn : n ∈ G.returnSizes C R) (hpos : 0 < n) :
    0 < G.componentReturnSpan C := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨ρ, hρ⟩ := mem_returnSizes.mp hn
  exact absurd (hρ.symm.trans (componentReturnSpan_eq_zero_iff.mp h R ρ)) hpos.ne'

/-- **A run from a rule back to itself that applies a production gives a return of positive
size.** -/
theorem exists_pos_mem_returnSizes (l : G.CompletedRun C R R)
    (hl : 0 < l.size) : ∃ n ∈ G.returnSizes C R, 0 < n :=
  ⟨l.toCompletedReturn.size, size_mem_returnSizes _, hl⟩

end Closure

/-! ### A cycle inside the set of rules gives a return of positive size -/

section Cycle

variable {G : Skeleton V} {C : Finset V} {R T : V}

/-- A rule **steps within** `C` to another when both lie in `C` and some production of the first
references the second. -/
def StepsWithin (G : Skeleton V) (C : Finset V) (R T : V) : Prop :=
  R ∈ C ∧ T ∈ C ∧ ∃ p : G.Production R, 0 < G.mult R p T

/-- **A chain of references inside `C` gives a completed run of positive size**, once every rule has
a complete derivation to fill the other references with. -/
theorem exists_completedRun_of_transGen (w : ∀ S : V, G.Derivation S)
    (h : Relation.TransGen (G.StepsWithin C) R T) :
    ∃ l : G.CompletedRun C R T, 0 < l.size := by
  classical
  induction h with
  | single hst =>
      obtain ⟨hR, hT, p, hp⟩ := hst
      exact ⟨CompletedRun.ofProduction hR hT p ⟨0, hp⟩ w,
        Nat.lt_of_lt_of_le Nat.zero_lt_one (CompletedRun.one_le_size_ofProduction hR hT p ⟨0, hp⟩
            w)⟩
  | tail _ hst ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨hR, hT, p, hp⟩ := hst
      refine ⟨l.comp (CompletedRun.ofProduction hR hT p ⟨0, hp⟩ w), ?_⟩
      rw [CompletedRun.size_comp]
      exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)

/-- **A cycle of references inside `C` makes the span at a rule of the cycle positive**, once every
rule has a complete derivation. -/
theorem returnSpan_pos_of_transGen (w : ∀ S : V, G.Derivation S)
    (h : Relation.TransGen (G.StepsWithin C) R R) : 0 < G.returnSpan C R := by
  obtain ⟨l, hl⟩ := exists_completedRun_of_transGen w h
  obtain ⟨n, hn, hpos⟩ := exists_pos_mem_returnSizes l hl
  exact returnSpan_pos_of_mem hn hpos

/-- **A cycle of references inside `C` makes the rule-free span positive**, once every rule has a
complete derivation. -/
theorem componentReturnSpan_pos_of_transGen (w : ∀ S : V, G.Derivation S)
    (h : Relation.TransGen (G.StepsWithin C) R R) : 0 < G.componentReturnSpan C := by
  obtain ⟨l, hl⟩ := exists_completedRun_of_transGen w h
  obtain ⟨n, hn, hpos⟩ := exists_pos_mem_returnSizes l hl
  exact componentReturnSpan_pos_of_mem hn hpos

open PricedGrammars.Condensation PricedGrammars.DerivationLaw in
/-- A reference chain is a chain of steps inside all rules. -/
lemma transGen_stepsWithin_univ {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R T : V}
    (h : PricedGrammars.Condensation.ReachByStep G R T) : Relation.TransGen (G.StepsWithin
    Finset.univ) R T :=
  Relation.TransGen.mono (fun a b (hab : Condensation.Refs G a b) =>
    ⟨Finset.mem_univ a, Finset.mem_univ b, hab.choose, Nat.pos_of_ne_zero hab.choose_spec⟩) R T h

section

open PricedGrammars.Condensation PricedGrammars.DerivationLaw
variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A rule on a cycle has a completed return of positive size**, inside all rules, once every
rule is productive. -/
theorem exists_pos_size_completedReturn_univ (hG : G.Productive) {R : V}
    (h : Condensation.ReachByStep G R R) : ∃ ρ : G.CompletedReturn Finset.univ R, 0 < ρ.size := by
  obtain ⟨l, hl⟩ := exists_completedRun_of_transGen
    (fun S => (G.nonempty_derivation_of_isProductive (hG S)).some)
    (transGen_stepsWithin_univ h)
  exact ⟨l.toCompletedReturn, hl⟩

/-- The multiples of a return size inside all rules are return sizes. -/
lemma mul_mem_returnSizes_univ {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} {m : ℕ}
    (hm : m ∈ G.returnSizes Finset.univ R) (k : ℕ) : k * m ∈ G.returnSizes Finset.univ R := by
  induction k with
  | zero => simpa using zero_mem_returnSizes (G := G) (Finset.mem_univ R)
  | succ k ih => simpa [add_mul] using add_mem_returnSizes ih hm

end

end Cycle

end Skeleton

end PricedGrammars
