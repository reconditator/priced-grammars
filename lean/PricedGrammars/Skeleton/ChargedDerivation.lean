/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Entropy.ResidualLedger
public import PricedGrammars.Skeleton.ComponentStructure

/-!
# Complete derivations under the charged base: node factors, circulation, minimal derivations

A **complete derivation** from a rule `R` of a skeleton is a complete
derivation from `R`, i.e. a term of `G.Derivation R`. This file defines the
probability of a complete derivation at an arbitrary assignment, the two class-relative
factors of that probability — a *class-local* node-factor product and a *hanging*
product — and the two purely syntactic invariants of a derivation: its circulation
level relative to a component, and minimality of that level all the way down. It
proves the reference facts these objects rest on.

Standing objects: a skeleton `G : Skeleton V` over a finite rule type, the reference components
`component G R` and the stay/exit dichotomy of `PricedGrammars.Skeleton.ReferenceComponents`, and
the count `below G pool R p` a production carries beneath itself. Hypotheses are named where they
are used.

## Main definitions

* `derivProbAt G P τ` — the derivation probability of `τ` at an arbitrary
  assignment `P` of reals to productions: the product of `P` over `τ`'s
  application nodes. Written `derivProbAt G (baseAssign G pool) τ` this is the
  derivation probability of `τ` under the base assignment of
  `PricedGrammars.Pricing.ChargedCertificate`.
* `circ G C τ` — the number of application nodes of `τ` whose rule lies in `C`
  and whose production is a stay of that rule. At `C = component G R` it is the
  number of times `τ` goes around `R`'s own component.
* `unitProd G C pool P τ` — the product of the node factors `P R p / below G pool R p`
  over the nodes of `τ` at rules of `C`.
* `hangProd G C pool P τ` — the product, over the maximal sub-derivations of `τ`
  rooted outside `C`, of what the hanging rule exports times that
  sub-derivation's own probability at `P`.
* `circMin G R` — the least circulation level over the complete derivations from `R`.
* `IsHanging G C τ u` — `u` is a sub-derivation of `τ` rooted outside `C`, reached from the root
  through intermediate nodes at rules of `C` only.
* `IsMinimalDeriv G pool τ` — `τ` attains `circMin` at its own root and every
  sub-derivation hanging outside the root's component is itself a minimal derivation.

## Main results

* `not_reach_component_of_not_mem` — a rule reachable from `R` but outside `R`'s
  component never references back into it.
* `below_eq_prod_sigma` — the count below a production, read as a product over
  its reference occurrences rather than over references with multiplicity.
* `reach_of_mult_ne_zero` — every reference of a production is reached by its rule.
* `PoweredDivergence.mem_downClosure_of_mult` — the reach of a start is closed under
  the references.

## Modeling decisions

* **`derivProbAt` is `ResidualLedger.treeProb`, not a new recursion.** The
  derivation probability at an arbitrary real assignment is defined in
  `ResidualLedger`; `derivProbAt` is a definitional alias, introduced so that the
  charged base's statements read in its own vocabulary. Every lemma proved of
  `treeProb` therefore applies to it verbatim. At an arbitrary real assignment
  it is a product of reals, a probability only when the assignment is one.
* **The component is a parameter, not the rule's own component.** `circ`, `unitProd`
  and `hangProd` take an arbitrary `C : Finset V`; the intended
  instance is `C = component G R`. Carrying `C` lets a recursion descend through a
  derivation whose nodes sit at *different* rules of one component.
* **`unitProd` and `hangProd` descend only into children whose rule lies in
  `C`.** A child outside `C` contributes the empty product `1` to `unitProd`
  and the single factor `pool · derivProbAt` to `hangProd`; the nodes the two
  recursions visit are exactly the maximal `C`-connected block containing the
  root, and the maximal sub-derivations hanging off it are exactly the factors
  of `hangProd`.
* **`circMin` is a `sInf` over `ℕ`, hence total.** It is `0` by default at a
  rule with no complete derivation, so the definition carries no productivity proof
  inside it.
* **`IsMinimalDeriv` does not read the exports.** Being a minimal derivation is
  a property of a derivation's shape alone — minimal circulation at the root,
  recursively minimal below — and `pool` appears in the signature only so that
  the predicate carries the same arguments as the pricing objects it is used
  with.

## Scope

* No identity relating `derivProbAt`, `unitProd` and `hangProd` is proved here:
  the file defines the factors and proves only the reference facts listed above.
* Neither the existence of minimal derivations nor any bound on their probabilities is
  proved here.
* `circ`, `circMin` and `IsMinimalDeriv` are syntactic: they read no charge, no
  export and no assignment.

## Implementation notes

The skeleton is the first explicit argument of every definition here, so these
objects instantiate at a derived skeleton without any type-ascribed intermediate.
`circ`'s node test is decided classically.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V]

/-! ### The derivation probability at an arbitrary assignment -/

/-- The probability of a complete derivation under an arbitrary assignment of
reals to productions: the product of the assigned values over the derivation's
application nodes. -/
noncomputable def derivProbAt (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) :
    ∀ {R : V}, G.Derivation R → ℝ :=
  fun {_} τ => ResidualLedger.treeProb G P τ

lemma derivProbAt_node (G : Skeleton V) (P : ∀ R : V, G.Production R → ℝ) {R : V} (p :
    G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivProbAt G P (.node p ch)
      = P R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivProbAt G P (ch c.1 c.2) := rfl

/-- Every rule a production references is reached from its rule in the dependency graph. -/
lemma reach_of_mult_ne_zero (G : Skeleton V) {R S : V} (p : G.Production R)
    (h : G.mult R p S ≠ 0) : ReachByStep G R S :=
  Relation.TransGen.single ⟨p, h⟩

/-! ### Class-relative node counts and products -/

section Class

variable [DecidableEq V]

open scoped Classical in
/-- The **circulation level of a complete derivation relative to a component `C`**: the
number of application nodes of the derivation whose rule lies in `C` and whose
production is a stay of that rule. At `C = component G R` this counts the times a
derivation from `R` goes around `R`'s own component. -/
noncomputable def circ (G : Skeleton V) (C : Finset V) :
    ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
      (if R ∈ C ∧ IsStay G R p then 1 else 0)
        + ∑ c : Σ S : V, Fin (G.mult R p S), circ G C (ch c.1 c.2)

/-- The **node-factor product of a complete derivation relative to a component `C`**: the product,
over the derivation's application nodes at rules of `C`, of the unit factor
`P R p / below G pool R p` of the production applied there. The value is `1` when the root's rule is
outside `C`. The recursion descends only into children whose rule lies in `C`, so the nodes it
visits are exactly the maximal `C`-connected block of nodes containing the root. JUNK VALUE: a node
of `C` with `below G pool R p = 0` enters as `0`. -/
noncomputable def unitProd (G : Skeleton V) (C : Finset V) (pool : V → ℝ)
    (P : ∀ R : V, G.Production R → ℝ) : ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      if R ∈ C then
        P R p / below G pool R p
          * ∏ c : Σ S : V, Fin (G.mult R p S),
              (if c.1 ∈ C then unitProd G C pool P (ch c.1 c.2) else 1)
      else 1

/-- The **hanging product of a complete derivation relative to a component `C`**: the product, over
the derivation's application nodes at rules of `C`, of what each off-`C` child rule exports times
the derivation probability of the sub-derivation hanging there. The recursion descends only into
children whose rule lies in `C`, so its factors are indexed by the maximal sub-derivations rooted
outside `C`. The value is `1` when the root's rule is outside `C`. -/
noncomputable def hangProd (G : Skeleton V) (C : Finset V) (pool : V → ℝ)
    (P : ∀ R : V, G.Production R → ℝ) : ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      if R ∈ C then
        ∏ c : Σ S : V, Fin (G.mult R p S),
          (if c.1 ∈ C then hangProd G C pool P (ch c.1 c.2)
           else pool c.1 * derivProbAt G P (ch c.1 c.2))
      else 1

/-! ### No component node lies below the component -/

/-- **A rule strictly below a component never references back into it.** If `S` is
reachable from `R` but lies outside `R`'s component, then no member of `R`'s component
is reachable from `S`. -/
lemma not_reach_component_of_not_mem (G : Skeleton V) {R S : V} (hS : S ∉ component G R)
    (hRS : ReachByStep G R S) {T : V} (hT : T ∈ component G R) : ¬ ReachByStep G S T := by
  intro hST
  have hSR : ReachByStep G S R := by
    rcases (mem_component_iff G R T).mp hT with rfl | ⟨_, hTR⟩
    · exact hST
    · exact hST.trans hTR
  exact hS ((mem_component_iff G R S).mpr (Or.inr ⟨hRS, hSR⟩))

/-! ### The count below a production, by occurrence -/

/-- **The count below a production, as a product over its reference
occurrences.** Each occurrence of an off-component reference contributes what it
exports; occurrences inside the component contribute nothing. -/
lemma below_eq_prod_sigma (G : Skeleton V) (pool : V → ℝ) (R : V) (p : G.Production R) :
    below G pool R p
      = ∏ c : Σ S : V, Fin (G.mult R p S), (if c.1 ∈ component G R then 1 else pool c.1) := by
  rw [Fintype.prod_sigma' (fun (S : V) (_ : Fin (G.mult R p S)) =>
    (if S ∈ component G R then (1 : ℝ) else pool S))]
  rw [below, Finset.prod_filter]
  refine Finset.prod_congr rfl fun S _ => ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : S ∈ component G R
  · rw [if_pos h, if_neg (not_not_intro h), one_pow]
  · rw [if_neg h, if_pos h]

/-! ### The circulation minimum -/

/-- The **minimum circulation level** over the complete derivations from a rule: the
least number of times a complete derivation from `R` must go around `R`'s own
component. JUNK VALUE: `0` where `R` has no complete derivation. -/
noncomputable def circMin (G : Skeleton V) (R : V) : ℕ :=
  sInf {n : ℕ | ∃ τ : G.Derivation R, circ G (component G R) τ = n}

/-! ### Hanging sub-derivations and minimal derivations -/

/-- **A hanging sub-derivation of a complete derivation relative to a component `C`**: a
sub-derivation rooted at a rule outside `C`, reached from the root through intermediate nodes at
rules of `C` only; the root's own rule is not constrained. -/
inductive IsHanging (G : Skeleton V) (C : Finset V) :
    ∀ {R : V}, G.Derivation R → (Σ S : V, G.Derivation S) → Prop
  | child {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
      (S : V) (i : Fin (G.mult R p S)) (hS : S ∉ C) :
      IsHanging G C (.node p ch) ⟨S, ch S i⟩
  | deeper {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S)
      (S : V) (i : Fin (G.mult R p S)) (hS : S ∈ C)
      {u : Σ T : V, G.Derivation T} (h : IsHanging G C (ch S i) u) :
      IsHanging G C (.node p ch) u

/-- **A minimal derivation from `R`**: a complete derivation from `R` of least circulation
level whose every hanging sub-derivation is itself a minimal derivation from its own
root. -/
inductive IsMinimalDeriv (G : Skeleton V) (pool : V → ℝ) :
    ∀ {R : V}, G.Derivation R → Prop
  | mk {R : V} {τ : G.Derivation R} (hmin : circ G (component G R) τ = circMin G R)
      (hhang : ∀ u : Σ S : V, G.Derivation S,
        IsHanging G (component G R) τ u → IsMinimalDeriv G pool u.2) :
      IsMinimalDeriv G pool τ


end Class

end Condensation

open scoped BigOperators ENNReal in
open Matrix in
open Skeleton Condensation in
/-- **The reach of a start is closed under the references.** -/
theorem PoweredDivergence.mem_downClosure_of_mult {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {s T S : V}
    (hT : T ∈ PricedGrammars.Condensation.downClosure G s) {p : G.Production T}
    (hp : G.mult T p S ≠ (0 : ℕ)) : S ∈ PricedGrammars.Condensation.downClosure G s := by
  have hTS : Condensation.ReachByStep G T S := Condensation.reach_of_mult_ne_zero G p hp
  rw [Condensation.mem_downClosure]
  rcases (Condensation.mem_downClosure G s T).1 hT with rfl | hsT
  · exact Or.inr hTS
  · exact Or.inr (hsT.trans hTS)

end PricedGrammars
