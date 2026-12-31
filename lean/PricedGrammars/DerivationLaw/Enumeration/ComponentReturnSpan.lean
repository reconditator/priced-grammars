/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.NumberTheory.FrobeniusNumber
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Skeleton.DerivationNodes
public import PricedGrammars.StructureChange.BlockLift

/-!
# Returns to a rule inside a set of rules, the span of their sizes, and the occupied sizes

A **completed return** at a rule `R` inside a set of rules `C` is a derivation fragment rooted at
`R` carrying one distinguished hole, at `R` again, and no other hole — so every subtree hanging off
the path is a complete derivation — and every rule on the path from the root down to the
distinguished hole inside `C`. Its **size** is its number of production
applications, the nodes of the hanging subtrees counted with the nodes on the path. The **span** of
`C` at `R` is the greatest common divisor of the sizes of the completed returns at `R`.

The **occupied sizes** of `R` from a start rule are the sizes of the complete derivations from
the start that have a node carrying `R`, and the **occupied residues** are their residues modulo
the span. The sizes lying above a threshold in an occupied residue class form a set with bounded
gaps.

Fragments carry no reader of the rules along the path from their root to one of their holes; this
file adds one, with its two unfolding equations, because the path condition of a return is stated
through it.

## Main definitions

* `BlockLift.Fragment.pathRules` — the list of rules, from the root down, along the path to one
  hole of a fragment.
* `Skeleton.CompletedReturn` — a fragment at `R` with a distinguished hole at `R`, no other hole,
  and the path to it inside a set of rules;
  `Skeleton.CompletedReturn.size` — its number of production applications.
* `Skeleton.returnSizes`, `Skeleton.returnSpan` — the sizes of the completed returns
  at a rule, and their greatest common divisor.
* `Skeleton.componentReturnSpan` — the greatest common divisor of the sizes of the completed
  returns at every rule of the set of rules at once, a reading that names no rule.
* `Skeleton.occupiedSizes`, `Skeleton.occupiedResidues`,
  `Skeleton.occupiedClasses` — the sizes of the complete derivations from a start having a
  node at a given rule, their residues modulo the span, and the sizes above a threshold whose
  residue is occupied.

## Main results

* `BlockLift.Fragment.pathRules_hole`, `BlockLift.Fragment.pathRules_node` — the two unfolding
  equations of the path reader; `BlockLift.Fragment.root_mem_pathRules`,
  `BlockLift.Fragment.hole_mem_pathRules` — the rule of the root and the rule of the hole
  are both on the path.
* `Skeleton.CompletedReturn.root_mem` — the rule of a completed return lies in the set of
  rules; `Skeleton.zero_mem_returnSizes` — the bare fragment is a completed return, of size `0`.
* `Skeleton.returnSpan_dvd`, `Skeleton.returnSpan_eq_zero_iff` — the span divides
  every return size, and vanishes exactly when every completed return has size `0`.
* `Skeleton.componentReturnSpan_eq_zero_iff`,
  `Skeleton.componentReturnSpan_dvd_returnSpan` —
  the rule-free span vanishes exactly when every completed return has size `0`, and it divides the
  span at every rule of the set of rules.
* `Skeleton.hasBoundedGaps_occupiedClasses` — above any threshold the sizes whose residue
  modulo the span is occupied have bounded gaps, whenever the span is positive and some size is
  occupied.
* `Skeleton.strataSum_pos_of_derivation` — one derivation of size `n` of positive probability
  makes the stratum sum at `n` positive, at every order.

## Modeling decisions

* **The skeleton, and one reading of given rows.** The returns, their sizes and the occupied sizes
  are read off the skeleton and its derivations; the one statement about the strata measures the
  law of rows `Q` taken as a hypothesis, and no law is indexed by the order.
* **The carrier of a return is a fragment with a distinguished hole.** The distinguished hole is
  the only one, which is exactly "every subtree hanging off the path is a complete derivation".
* **The size of a return counts the hanging subtrees.** `CompletedReturn.size` is the
  `BlockLift.Fragment.order`, the number of production nodes of the fragment, which counts the
  nodes of the complete subtrees hanging off the path as well as the nodes on the path.
* **The span is NOT the period of the dependency graph.** `returnSpan` is the greatest common
  divisor of fragment *orders*. The period of a nonnegative matrix at a coordinate
  (`Matrix.IsPeriod`) is the greatest common divisor of the *lengths of the closed walks* of a
  digraph, which counts the steps along the walk and ignores everything hanging off it. The two
  differ as soon as a production returning to its own rule carries a second reference: that
  production hangs a whole complete subtree onto the return, so where that subtree is one node the
  return has size `2` while the closed walk has length `1` — digraph period `1`, span `2`. Reading
  the span through the matrix period would silently restrict every statement about it to the rules
  whose productions carry at most one reference. This file therefore neither uses nor imports the
  matrix-period layer.
* **Two sizes.** The size of a return is a fragment order; the size of a complete
  derivation, the one the strata are graded by, is the `DerivationLaw.nodeCount`.
  The equation relating the two — the node count of a fragment filled with derivations is the
  fragment's order plus the node counts of the fillings — is not used here; it is
  `BlockLift.Fragment.nodeCount_fill`, and for a return
  `Skeleton.CompletedReturn.nodeCount_splice`.
* **The degenerate return.** A bare hole at `R` satisfies every clause of `CompletedReturn`
  whenever `R` lies in the set of rules, and has size `0` (`zero_mem_returnSizes`). The greatest
  common divisor is blind to it (every number divides `0`), so the span is unaffected; but a
  statement that needs a return to go somewhere must ask for one of positive size, never merely
  for existence.
* **Two readings of the span, one rule-free.** `returnSpan` is read at a rule; `componentReturnSpan`
  is the greatest common divisor of the return sizes at all the rules of the set at once, so it
  names no rule and needs no choice. The rule-free reading divides every per-rule reading
  (`componentReturnSpan_dvd_returnSpan`); that the two agree — the span is the same at every rule of
  a cyclic component — is a theorem and is not proved here.
* **Returns are read at an arbitrary set of rules.** Nothing in the definition of a return, a
  span or an occupied residue asks the set of rules to be a class of the dependency graph;
  a statement about a cyclic component applies them to its set of rules.
* **Residues are natural numbers.** `occupiedResidues` is the image of the occupied sizes under
  `· % span`, a set of naturals, not a set in a quotient ring: the span varies with the set of
  rules and the rule, and at span `0` the reading `n % 0 = n` is the junk value. No order enters
  the occupied sizes, the residues or the classes, so their independence of the order is
  definitional.

## Scope

Not proved here: that the completed returns at a rule graft into one another, hence that their sizes
are closed under addition or form an additive semigroup; that the span is the same at every rule of
a class, equivalently that the rule-free span equals the span at each rule (only the divisibility of
one by the other is proved); that a return of positive size exists inside a reachable cyclic
component; that filling the distinguished hole of a return with a derivation gives a
derivation of a size read off the return's size (that is
`Skeleton.CompletedReturn.nodeCount_splice`, not used here); that the occupied sizes above a
threshold are exactly the sizes whose residue is occupied, in either direction; that the strata are
positive exactly at the occupied sizes (only the easy half, from one derivation of positive
probability, is proved); any supermultiplicativity of the strata along return sizes, any Fekete
limit, and any convergence of the normalised logarithms of the strata along the occupied classes. No
witness is built here: the grammar separating the span from the period of the dependency graph is
described in the modeling decisions and stated nowhere in Lean in this file.

## Tags

derivation fragment, return, size, greatest common divisor, span, occupied residues, bounded gaps
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace BlockLift

namespace Fragment

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The rules along the path to a hole -/

/-- **The rules along the path to a hole** of a fragment: the rule of the root,
then the rules of the nodes passed through, ending with the rule of the hole itself. -/
def pathRules : ∀ {R : V} (β : Fragment G R) {S : V}, β.Hole S → List V
  | R, .hole _, _, _ => [R]
  | R, .node _ ch, _, s => R :: (ch s.1 s.2.1).pathRules s.2.2

/-- The path to the hole of a bare fragment is its rule alone. -/
@[simp]
theorem pathRules_hole (R S : V) (s : (Fragment.hole R : Fragment G R).Hole S) :
    (Fragment.hole R : Fragment G R).pathRules s = [R] := rfl

/-- The path to a hole below a production node starts at the node's rule. -/
@[simp]
theorem pathRules_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → Fragment G S)
    {S : V} (s : (Fragment.node p ch).Hole S) :
    (Fragment.node p ch).pathRules s = R :: (ch s.1 s.2.1).pathRules s.2.2 := rfl

/-- The rule of the root is on the path to every hole. -/
theorem root_mem_pathRules : ∀ {R : V} (β : Fragment G R) {S : V} (s : β.Hole S),
    R ∈ β.pathRules s
  | _, .hole _, _, _ => List.mem_singleton_self _
  | _, .node _ _, _, _ => List.mem_cons_self

/-- The rule of the hole is on the path to it. -/
theorem hole_mem_pathRules : ∀ {R : V} (β : Fragment G R) {S : V} (s : β.Hole S),
    S ∈ β.pathRules s
  | R, .hole _, S, s => by
      have h : R = S := s.2
      subst h
      exact List.mem_singleton_self _
  | _, .node p ch, _, s => by
      rw [pathRules_node]
      exact List.mem_cons_of_mem _ (hole_mem_pathRules (ch s.1 s.2.1) s.2.2)

/-- **Every rule on the path to a hole is reached from the root's rule and
reaches the hole's rule**, in the dependency graph. -/
theorem pathRules_reach {R : V} (β : Fragment G R) {S : V} (u : β.Hole S) :
    ∀ W ∈ β.pathRules u, Relation.ReflTransGen (Condensation.Refs G) R W ∧
      Relation.ReflTransGen (Condensation.Refs G) W S := by
  induction β with
  | hole B =>
      obtain ⟨_, h⟩ := u
      intro W hW
      obtain rfl : W = B := List.mem_singleton.1 hW
      subst h
      exact ⟨.refl, .refl⟩
  | @node A p ch ih =>
      obtain ⟨T, i, u'⟩ := u
      intro W hW
      have href : Condensation.Refs G A T := ⟨p, (Fin.pos i).ne'⟩
      have ih' := ih T i u'
      rcases List.mem_cons.mp hW with h | h
      · subst h
        exact ⟨.refl, (Relation.ReflTransGen.single href).trans
          (ih' T (root_mem_pathRules _ _)).2⟩
      · exact ⟨(Relation.ReflTransGen.single href).trans (ih' W h).1, (ih' W h).2⟩

end Fragment

end BlockLift

namespace Skeleton

variable {V : Type*} [Fintype V]

/-! ### Completed returns inside a set of rules, and their span -/

/-- **A completed return** at the rule `R` inside the set of rules `C`: a fragment rooted at `R`
carrying a distinguished hole at `R` itself and no other hole — so every subtree hanging off the
path is a complete derivation — and whose path from the root down to the distinguished hole uses
rules of `C` only. -/
structure CompletedReturn (G : Skeleton V) (C : Finset V) (R : V) where
  /-- The fragment. -/
  toFragment : BlockLift.Fragment G R
  /-- The distinguished hole, at the root's own rule. -/
  targetHole : toFragment.Hole R
  /-- There is no other hole. -/
  unique_hole : ∀ (S : V) (t : toFragment.Hole S),
    (⟨S, t⟩ : Σ S, toFragment.Hole S) ≠ ⟨R, targetHole⟩ → False
  /-- Every rule on the path from the root to the distinguished hole lies in `C`. -/
  path_mem : ∀ T ∈ toFragment.pathRules targetHole, T ∈ C

namespace CompletedReturn

variable {G : Skeleton V} {C : Finset V} {R : V}

/-- **The size of a completed return**: the number of production applications of its fragment,
counting the nodes of the complete subtrees hanging off the path together with the nodes on
it. -/
def size (ρ : G.CompletedReturn C R) : ℕ := ρ.toFragment.order

/-- The rule of a completed return lies in the set of rules the return stays inside. -/
theorem root_mem (ρ : G.CompletedReturn C R) : R ∈ C :=
  ρ.path_mem R (BlockLift.Fragment.root_mem_pathRules _ _)

/-- **The degenerate completed return**: the bare hole at a rule of `C`, which returns to its own
rule without applying a production. -/
def bare (hR : R ∈ C) : G.CompletedReturn C R where
  toFragment := BlockLift.Fragment.hole R
  targetHole := ⟨PUnit.unit, rfl⟩
  unique_hole := by
    rintro S ⟨u, rfl⟩ hne
    exact absurd (by cases u; rfl) hne
  path_mem := by
    intro T hT
    exact (List.mem_singleton.mp hT) ▸ hR

/-- The degenerate completed return has size `0`. -/
@[simp]
theorem size_bare (hR : R ∈ C) : (bare (G := G) hR).size = 0 := rfl

end CompletedReturn

section Returns

variable {G : Skeleton V}

/-- **The sizes of the completed returns** at the rule `R` inside the set of rules `C`. -/
def returnSizes (G : Skeleton V) (C : Finset V) (R : V) : Set ℕ :=
  Set.range fun ρ : G.CompletedReturn C R => ρ.size

/-- Membership in the sizes of the completed returns, unfolded. -/
theorem mem_returnSizes {C : Finset V} {R : V} {n : ℕ} :
    n ∈ G.returnSizes C R ↔ ∃ ρ : G.CompletedReturn C R, ρ.size = n := Iff.rfl

/-- The size of a completed return is one of the return sizes. -/
theorem size_mem_returnSizes {C : Finset V} {R : V} (ρ : G.CompletedReturn C R) :
    ρ.size ∈ G.returnSizes C R := ⟨ρ, rfl⟩

/-- **The span** of the set of rules `C` at the rule `R`: the greatest common divisor of the sizes
of the completed returns at `R` inside `C`. JUNK VALUE `0` when every completed return has size
`0`, in particular when there is none. -/
noncomputable def returnSpan (G : Skeleton V) (C : Finset V) (R : V) : ℕ :=
  Nat.setGcd (G.returnSizes C R)

/-- Unfolding the span. -/
theorem returnSpan_eq (C : Finset V) (R : V) :
    G.returnSpan C R = Nat.setGcd (G.returnSizes C R) := rfl

/-- The span divides the size of every completed return. -/
theorem returnSpan_dvd {C : Finset V} {R : V} (ρ : G.CompletedReturn C R) :
    G.returnSpan C R ∣ ρ.size :=
  Nat.setGcd_dvd_of_mem (size_mem_returnSizes ρ)

/-- The degenerate return puts `0` among the return sizes at every rule of `C`. The greatest
common divisor is blind to it, every number dividing `0`. -/
theorem zero_mem_returnSizes {C : Finset V} {R : V} (hR : R ∈ C) : 0 ∈ G.returnSizes C R :=
  ⟨CompletedReturn.bare hR, CompletedReturn.size_bare hR⟩

/-- The span vanishes exactly when every completed return has size `0` (in particular when there
is no completed return at all). -/
theorem returnSpan_eq_zero_iff {C : Finset V} {R : V} :
    G.returnSpan C R = 0 ↔ ∀ ρ : G.CompletedReturn C R, ρ.size = 0 := by
  rw [returnSpan_eq, Nat.setGcd_eq_zero_iff]
  constructor
  · intro h ρ
    exact h (size_mem_returnSizes ρ)
  · intro h n hn
    obtain ⟨ρ, rfl⟩ := hn
    exact h ρ

/-- **The rule-free span** of the set of rules `C`: the greatest common divisor of the sizes of the
completed returns at every rule of `C` at once. It names no rule of `C`, so no rule has to be
chosen. JUNK VALUE `0` when every completed return at every rule of `C` has size `0`. -/
noncomputable def componentReturnSpan (G : Skeleton V) (C : Finset V) : ℕ :=
  Nat.setGcd (⋃ R ∈ C, G.returnSizes C R)

/-- Unfolding the rule-free span. -/
theorem componentReturnSpan_eq (C : Finset V) :
    G.componentReturnSpan C = Nat.setGcd (⋃ R ∈ C, G.returnSizes C R) := rfl

/-- The rule-free span divides the span at every rule of the set of rules. -/
theorem componentReturnSpan_dvd_returnSpan {C : Finset V} {R : V} (hR : R ∈ C) :
    G.componentReturnSpan C ∣ G.returnSpan C R :=
  Nat.setGcd_mono fun _ hn => Set.mem_biUnion hR hn

/-- The rule-free span vanishes exactly when every completed return, at every rule, has size `0`
(in particular when there is none). -/
theorem componentReturnSpan_eq_zero_iff {C : Finset V} :
    G.componentReturnSpan C = 0 ↔ ∀ (R : V) (ρ : G.CompletedReturn C R), ρ.size = 0 := by
  rw [componentReturnSpan_eq, Nat.setGcd_eq_zero_iff]
  constructor
  · intro h R ρ
    exact h (Set.mem_biUnion ρ.root_mem (size_mem_returnSizes ρ))
  · intro h n hn
    obtain ⟨R, -, ρ, rfl⟩ := Set.mem_iUnion₂.mp hn
    exact h R ρ

/-! ### The occupied sizes of a rule, their residues, and the classes above a threshold -/

/-- **The occupied sizes** of the rule `R` from the start rule `s`: the sizes of the complete
derivations from `s` that have a node carrying `R`. No order enters. -/
def occupiedSizes (G : Skeleton V) (s R : V) : Set ℕ :=
  {n | ∃ τ : G.Derivation s,
    DerivationLaw.nodeCount τ = n ∧ ∃ x : DerivationNodes.Node τ, x.rule = R}

/-- **The occupied residues** of the set of rules `C` at the rule `R` from the start `s`: the
residues, modulo the span, of the occupied sizes. No order enters. -/
noncomputable def occupiedResidues (G : Skeleton V) (C : Finset V) (s R : V) : Set ℕ :=
  (· % G.returnSpan C R) '' G.occupiedSizes s R

/-- **The occupied classes above a threshold**: the sizes at least `n₀` whose residue modulo the
span is occupied. No order enters. -/
noncomputable def occupiedClasses (G : Skeleton V) (C : Finset V) (s R : V) (n₀ : ℕ) :
    Set ℕ :=
  {n | n₀ ≤ n ∧ n % G.returnSpan C R ∈ G.occupiedResidues C s R}

/-- A window of the modulus around a point: from `m`, the first step of size `d` past `b` lands in
`[b, b + d]`, for `d > 0` and `m ≤ b`. -/
private theorem le_add_mul_div_succ {d m b : ℕ} (hd : 0 < d) (hmb : m ≤ b) :
    b ≤ m + d * ((b - m) / d + 1) ∧ m + d * ((b - m) / d + 1) ≤ b + d := by
  have h1 : d * ((b - m) / d) + (b - m) % d = b - m := Nat.div_add_mod (b - m) d
  have h2 : (b - m) % d < d := Nat.mod_lt _ hd
  rw [Nat.mul_succ]
  omega

/-- **The occupied classes have bounded gaps**: above any threshold, once the span is positive and
some size is occupied, every long enough window of sizes contains a size at least the threshold
whose residue modulo the span is occupied. -/
theorem hasBoundedGaps_occupiedClasses {C : Finset V} {s R : V} (n₀ : ℕ)
    (hd : 0 < G.returnSpan C R) (hne : (G.occupiedSizes s R).Nonempty) :
    HasBoundedGaps (G.occupiedClasses C s R n₀) := by
  obtain ⟨m, hm⟩ := hne
  refine ⟨n₀ + m + G.returnSpan C R, fun n => ?_⟩
  have hmb : m ≤ max (max n n₀) m := le_max_right _ _
  obtain ⟨hlow, hhigh⟩ := le_add_mul_div_succ (d := G.returnSpan C R) hd hmb
  refine ⟨m + G.returnSpan C R * ((max (max n n₀) m - m) / G.returnSpan C R + 1),
    ⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (le_trans (le_max_right n n₀) (le_max_left _ _)) hlow
  · exact ⟨m, hm, (Nat.add_mul_mod_self_left m _ _).symm⟩
  · exact le_trans (le_trans (le_max_left n n₀) (le_max_left _ _)) hlow
  · have hb : max (max n n₀) m ≤ n + (n₀ + m) := by
      simp only [max_le_iff]
      omega
    omega

/-! ### One derivation makes its stratum positive -/

/-- **One derivation of positive probability makes its stratum positive**, at every order: the
stratum sum at the size of a derivation of positive probability is positive. The converse — that
the strata are positive only at the occupied sizes — is not proved here. -/
theorem strataSum_pos_of_derivation (Q : G.ProdFun) {s : V} {n : ℕ} (β : ℝ) (τ : G.Derivation s)
    (hn : DerivationLaw.nodeCount τ = n) (hτ : 0 < τ.prob Q) :
    0 < G.strataSum Q s n β := by
  have hterm : (0 : ℝ≥0∞) < ENNReal.ofReal (τ.prob Q) ^ β :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hτ) ENNReal.ofReal_ne_top
  refine lt_of_lt_of_le hterm ?_
  rw [strataSum_eq]
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum τ)
  rw [if_pos hn]

end Returns

end Skeleton

open PricedGrammars.Skeleton in
/-- The path to a hole below a production node has at least two rules. -/
theorem BlockLift.Fragment.two_le_length_pathRules_node {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {R : V} (p : G.Production R)
    (ch : (S : V) → Fin (G.mult R p S) → PricedGrammars.BlockLift.Fragment G S) {S : V}
    (s : (PricedGrammars.BlockLift.Fragment.node p ch).Hole S) : (2 : ℕ) ≤
    ((PricedGrammars.BlockLift.Fragment.node p ch).pathRules s).length := by
  rw [pathRules_node, List.length_cons]
  have := List.length_pos_of_mem (root_mem_pathRules (ch s.1 s.2.1) s.2.2)
  omega

end PricedGrammars
