/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.Skeleton.DerivationComponentForest

/-!
# Peeling a repeated rule off a derivation

A derivation in which some node has a strict descendant at its own rule contains a completed
return: the partial derivation from the upper node down to the lower one, the subtrees hanging off
the path between them kept complete. Cutting it out — hanging the lower node's subtree where the
upper node was — leaves a derivation from the same rule, shorter by the return's size and less
likely by exactly the return's own factor. A derivation with no such pair is short: along every
path its rules are distinct, so its height is at most the number of rules.

## Main definitions

* `Skeleton.RepeatsRule` — some node of a derivation has a strict descendant at its own
  rule.
* `Skeleton.repeatFreeBound` — the size bound for derivations repeating no rule along a path.

## Main results

* `PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan`'s
  `BlockLift.Fragment.pathRules_reach` — every rule
  on the path to a hole is reached from the root's rule and reaches the
  hole's rule.
* `PricedGrammars.Skeleton.NodeSubtree`'s `DerivationNodes.Node.nodeCount_subtree_lt`
  — the subtree
  at a node other than the root is strictly smaller than the derivation.
* `Skeleton.exists_peel_of_repeatsRule` — **the peel**: a derivation repeating a rule `X`
  along a path is a completed return at `X` inside the component of `X`, of positive size, spliced
  into a derivation from the same root; sizes add and likelihoods multiply, at every row assignment.
* `Skeleton.nodeCount_le_of_not_repeatsRule` — a derivation repeating no rule along a path has
  at most `repeatFreeBound G (card V)` nodes.

## Modeling decisions

* **Pure combinatorics.** No law is formed or read except through the multiplicativity of the
  likelihood, which holds for every family of row entries `Q`.
* **The component of a rule** is `Condensation.component G X`; the peeled return has its whole path
  inside
  it, because every rule between two nodes at `X` is reached from `X` and reaches `X`.
* **The size bound** uses the largest number of child occurrences of a production,
  `Skeleton.maxMult`: `b(0) = 0`, `b(k + 1) = 1 + maxMult · b(k)`.

## Scope

The peel exists; no canonical choice of the repeated pair is made and no uniqueness is claimed.
The size bound is crude (exponential in the number of rules) and is used only for finiteness.

## Tags

derivation, repeated rule, completed return, peeling, height bound
-/

@[expose] public section

namespace PricedGrammars

namespace DerivationNodes

namespace Node

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

end Node

end DerivationNodes

namespace Skeleton

open BlockLift DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A derivation repeats a rule** when some node of it has a strict descendant carrying the
node's own rule. -/
def RepeatsRule {A : V} (τ : G.Derivation A) : Prop :=
  ∃ x : Node τ, ∃ y : Node x.subtree, y ≠ Node.root _ ∧ y.rule = x.rule

/-- Moving a hole along an equality of rules. -/
theorem exists_spliceAt_of_eq {R X Y : V} (h : Y = X) (β : Fragment G R) (u : β.Hole Y)
    (hs : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨Y, u⟩ → False)
    (w : G.Derivation Y) :
    ∃ (u' : β.Hole X)
      (hs' : ∀ (S : V) (s : β.Hole S), (⟨S, s⟩ : Σ S, β.Hole S) ≠ ⟨X, u'⟩ → False)
      (w' : G.Derivation X),
      β.spliceAt u' hs' w' = β.spliceAt u hs w ∧
      DerivationLaw.nodeCount w' = DerivationLaw.nodeCount w ∧
      (∀ Q : G.ProdFun, w'.prob Q = w.prob Q) ∧ β.pathRules u' = β.pathRules u := by
  subst h
  exact ⟨u, hs, w, rfl, rfl, fun _ => rfl, rfl⟩

/-- A rule reached from `X` and reaching `X` lies in the component of `X`. -/
theorem mem_component_of_reflTransGen [DecidableEq V] {X W : V}
    (h1 : Relation.ReflTransGen (Condensation.Refs G) X W)
    (h2 : Relation.ReflTransGen (Condensation.Refs G) W X) : W ∈ Condensation.component G X := by
  rw [Condensation.mem_component_iff]
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h | h
  · exact Or.inl h
  · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr ⟨h, h'⟩

/-- **The peel.** A derivation from `A` repeating a rule `X` along a path is a completed return at
`X`, inside the component of `X`, of positive size, spliced into a derivation from `A`: the sizes
add and, at every row assignment, the likelihoods multiply. The rule `X` is reached from `A`. -/
theorem exists_peel_of_repeatsRule [DecidableEq V] {A : V} (τ : G.Derivation A)
    (h : RepeatsRule τ) :
    ∃ (X : V) (σ : G.CompletedReturn (Condensation.component G X) X) (τ' : G.Derivation A),
      (X = A ∨ Condensation.ReachByStep G A X) ∧ 0 < σ.size ∧
      DerivationLaw.nodeCount τ = σ.size + DerivationLaw.nodeCount τ' ∧
      ∀ Q : G.ProdFun, τ.prob Q = Fragment.nodeProd Q σ.toFragment * τ'.prob Q := by
  obtain ⟨x, y, hy0, hy⟩ := h
  obtain ⟨βx, ux, hsx, h1, -, -⟩ := x.exists_spliceAt_eq (fun _ _ => (0 : ℝ))
  obtain ⟨βy, uy, hsy, h2, -, -⟩ := y.exists_spliceAt_eq (fun _ _ => (0 : ℝ))
  obtain ⟨u', hs', w', hw', hwn, hwp, hsr⟩ := exists_spliceAt_of_eq hy βy uy hsy y.subtree
  let σ : G.CompletedReturn (Condensation.component G x.rule) x.rule :=
    { toFragment := βy
      targetHole := u'
      unique_hole := hs'
      path_mem := fun W hW =>
        mem_component_of_reflTransGen (Fragment.pathRules_reach βy u' W hW).1
          (Fragment.pathRules_reach βy u' W hW).2 }
  have hlt := Node.nodeCount_subtree_lt y hy0
  have e1 := Fragment.nodeCount_spliceAt βx ux hsx x.subtree
  have e2 := Fragment.nodeCount_spliceAt βy uy hsy y.subtree
  rw [h1] at e1
  rw [h2] at e2
  refine ⟨x.rule, σ, βx.spliceAt ux hsx w', ?_, ?_, ?_, fun Q => ?_⟩
  · rcases Node.rule_eq_or_reach G x with h | h
    · exact Or.inl h
    · exact Or.inr h
  · change 0 < βy.order
    omega
  · rw [Fragment.nodeCount_spliceAt, hwn]
    change _ = βy.order + _
    omega
  · have p1 := Fragment.prob_spliceAt Q βx ux hsx x.subtree
    have p2 := Fragment.prob_spliceAt Q βy uy hsy y.subtree
    rw [h1] at p1
    rw [h2] at p2
    rw [Fragment.prob_spliceAt, hwp, p1, p2]
    change _ = Fragment.nodeProd Q βy * _
    ring

/-- **The size bound for derivations repeating no rule**: `b(0) = 0`,
`b(k + 1) = 1 + maxMult · b(k)`. -/
def repeatFreeBound (G : Skeleton V) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + G.maxMult * repeatFreeBound G k

/-- The bound is monotone in its argument. -/
theorem repeatFreeBound_mono (G : Skeleton V) : Monotone (repeatFreeBound G) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      change 1 + G.maxMult * repeatFreeBound G k ≤ 1 + G.maxMult * repeatFreeBound G (k + 1)
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

/-- **The size bound with a set `anc` of rules already met on the way down.** A derivation in which
no node has a strict descendant at its own rule, and no node has a rule in `anc`, has at most
`repeatFreeBound G (card V - card anc)` nodes. -/
theorem nodeCount_le_of_not_repeatsRule_aux {A : V} (τ : G.Derivation A) :
    ∀ anc : Finset V,
      (∀ x : Node τ, ∀ y : Node x.subtree, y ≠ Node.root _ → y.rule ≠ x.rule) →
      (∀ z : Node τ, z.rule ∉ anc) →
      DerivationLaw.nodeCount τ ≤ repeatFreeBound G (Fintype.card V - anc.card) := by
  classical
  induction τ with
  | @node A p ch ih =>
      intro anc hrep hanc
      have hA : A ∉ anc := hanc (Node.root _)
      have hcard : (insert A anc).card = anc.card + 1 := Finset.card_insert_of_notMem hA
      have hlt : (insert A anc).card ≤ Fintype.card V := Finset.card_le_univ _
      have hchild : ∀ (S : V) (i : Fin (G.mult A p S)), DerivationLaw.nodeCount (ch S i) ≤
          repeatFreeBound G (Fintype.card V - (insert A anc).card) := by
        intro S i
        refine ih S i (insert A anc) ?_ ?_
        · intro x y hy
          exact hrep (Node.child S i x) y hy
        · intro z hz
          rcases Finset.mem_insert.1 hz with h | h
          · exact hrep (Node.root _) (Node.child S i z) (by intro h; cases h) h
          · exact hanc (Node.child S i z) h
      rw [DerivationLaw.nodeCount_node]
      have hsum : ∑ c : Σ U : V, Fin (G.mult A p U), DerivationLaw.nodeCount (ch c.1 c.2) ≤
          G.maxMult * repeatFreeBound G (Fintype.card V - (insert A anc).card) := by
        calc ∑ c : Σ U : V, Fin (G.mult A p U), DerivationLaw.nodeCount (ch c.1 c.2)
            ≤ ∑ _c : Σ U : V, Fin (G.mult A p U),
                repeatFreeBound G (Fintype.card V - (insert A anc).card) :=
              Finset.sum_le_sum fun c _ => hchild c.1 c.2
          _ = (∑ U, G.mult A p U) * repeatFreeBound G (Fintype.card V - (insert A anc).card) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, smul_eq_mul]
              simp
          _ ≤ G.maxMult * repeatFreeBound G (Fintype.card V - (insert A anc).card) :=
              Nat.mul_le_mul_right _ (G.sum_mult_le_maxMult p)
      have hk : Fintype.card V - anc.card = (Fintype.card V - (insert A anc).card) + 1 := by
        omega
      rw [hk]
      change _ ≤ 1 + G.maxMult * _
      omega

/-- **A derivation repeating no rule along a path is short**: it has at most
`repeatFreeBound G (card V)` nodes. -/
theorem nodeCount_le_of_not_repeatsRule {A : V} (τ : G.Derivation A)
    (h : ¬ RepeatsRule τ) :
    DerivationLaw.nodeCount τ ≤ repeatFreeBound G (Fintype.card V) := by
  have := nodeCount_le_of_not_repeatsRule_aux τ ∅
    (fun x y hy hxy => h ⟨x, y, hy, hxy⟩) (fun _ => Finset.notMem_empty _)
  simpa using this

end Skeleton

end PricedGrammars
