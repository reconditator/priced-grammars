/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ChargedCertificate
public import PricedGrammars.Skeleton.ChargedDerivation
import PricedGrammars.Pricing.ChargedMaxDerivationProb

/-!
# Cyclic rules, and the closed form of a derivation's probability

This file answers one question about the base assignment of the charged base: *what is an
arbitrary complete derivation's probability, in closed form?* Every application node at a rule that
lies on no cycle contributes the reciprocal of what its own rule exports, and
that reciprocal cancels against the export contributed for it by the production applied at its
parent. What survives is a product of node factors over the nodes at rules that lie on cycles, a
product of exports over the nodes at such rules whose parent lies in another component, and
one leftover factor at the root.

Standing objects: a skeleton `G : Skeleton V` over a finite rule type, the reference
components `component G R`, the stay/exit dichotomy and the count `below` of `Condensation`, the
base assignment `baseAssign G pool` of `ChargedCertificate`, and the derivation probability
`derivProbAt` of `ChargedDerivation`. Two hypotheses recur: `hpool : ∀ S, 0 < pool S`
and `hG : G.Productive`.

## Main definitions

* `IsOnCycle G R` — the rule `R` carries a stay, i.e. it lies on a cycle of the reference
  digraph. Its negation, `∀ p, IsExit G R p`, is the *acyclic* case.
* `cycUnitProd G pool τ` — the product, over the application nodes of `τ` at rules that lie on
  cycles, of the node factor `baseAssign R p / below G pool R p` of the production applied there.
* `cycHangProd G pool τ` — the product, over the references in `τ` whose referenced rule lies
  on a cycle and outside the component of the rule referencing it, of what that rule
  exports.

## Main results

* `baseDerivProb_closedForm` — **the closed form**: under `hpool`, `hG` and the acyclic-rule
  equation `hacyc` at every rule at or below the start rule `s`, the probability under the base
  assignment of a complete derivation from `s` is the cyclic node-factor product times the cyclic
  hanging product, divided by what `s` exports when `s` lies on no cycle.
* `derivProbAt_mul_rootFactor` — the multiplied-out form the closed form is read off, under the
  same hypotheses, for every derivation rooted at or below `s`.
* `Skeleton.cycUnitProd_eq_prob`, `Skeleton.cycHangProd_eq_prob` — each of the two
  products is the product of a production function over the derivation's nodes (`Derivation.prob`
  of that function); neither function is claimed to be a probability row.

## Modeling decisions

* **The two closed-form products are structural recursions on the derivation, not sums over a
  set of nodes.** A node contributes its own node factor when its rule lies on a cycle, and for
  each of its references it contributes what that child exports when the child's rule lies
  on a cycle and outside the parent's component. Reading them as recursions is what makes the
  telescoping an induction on the derivation with no bookkeeping of node addresses.
* **The closed form is stated in a multiplied-out form and the division form is derived.**
  `derivProbAt_mul_rootFactor` states the identity as `derivProbAt τ * (root factor) =
  cycUnitProd τ * cycHangProd τ`, where the root factor is what the root exports when the
  root lies on no cycle and `1` otherwise. Only the root's factor appears, not a product over all
  acyclic nodes: every other acyclic node's reciprocal has already cancelled inside the
  induction. `baseDerivProb_closedForm` is the division form, obtained by dividing by a factor that
  is manifestly nonzero.
* **The acyclic-rule input is stated as an equation on `pool`.** The closed form takes, at each
  acyclic rule at or below the start rule, the hypothesis that what it exports is the sum of the
  counts below its productions, i.e. `pool R = walkCount G (baseChargedLfp G pool) R`, and
  no consistency condition at the rules that lie on cycles.
* **Derivation probabilities are outputs.** `derivProbAt G (baseAssign G pool) τ` is the product of
  the base assignment's values over the derivation; the base assignment is computed from the export
  field `pool` (`ChargedCertificate`), and nothing here edits it.

## Scope

* The closed form is proved for the base assignment `baseAssign G pool` only, under positive
  exports (`hpool`), productivity (`hG`) and the acyclic-rule equation
  `hacyc`; whether `hacyc` holds for a given `pool` is not decided here. The positivity
  hypothesis is used to divide by the counts below and by `pool`; whether it can
  be weakened is not examined.
* The two products are identified as products over the derivation (`Derivation.prob`); no statement
  here sums them over derivations, normalises them, or claims they define a law.

## Implementation notes

The skeleton is the first explicit argument of every declaration here. The `if`s inside
`cycUnitProd` and `cycHangProd` are decided classically where their conditions
are not otherwise decidable, matching the convention of `circ`; the corresponding node
equations hold by `rfl`. `eq_or_reach_trans` is the transitivity of "at or below" and is what
lets the two induction hypotheses be handed to a child rule.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Rules at or below a rule -/

omit [DecidableEq V] in
/-- **"At or below" is transitive.** -/
lemma eq_or_reach_trans (G : Skeleton V) {R S T : V} (hS : S = R ∨ ReachByStep G R S)
    (hT : T = S ∨ ReachByStep G S T) : T = R ∨ ReachByStep G R T := by
  rcases hS with rfl | hS
  · exact hT
  · rcases hT with rfl | hT
    · exact Or.inr hS
    · exact Or.inr (hS.trans hT)

/-! ### Rules that lie on a cycle -/

/-- A rule is **cyclic** (it lies on a cycle of the dependency graph) when one of its productions
is a stay — equivalently, when it reaches itself. The rules that are not cyclic are those all of
whose productions are exits. -/
def IsOnCycle (G : Skeleton V) (R : V) : Prop := ∃ p : G.Production R, IsStay G R p

lemma not_isOnCycle_iff (G : Skeleton V) (R : V) :
    ¬ IsOnCycle G R ↔ ∀ p : G.Production R, IsExit G R p := not_exists

/-- **A rule that reaches itself is cyclic**: the first step of a cycle through `R` lands in
`R`'s own component. -/
lemma isOnCycle_of_reach_self (G : Skeleton V) {R : V} (h : ReachByStep G R R) :
    IsOnCycle G R := by
  have h' : Relation.TransGen (Refs G) R R := h
  obtain ⟨T, hRT, hTR⟩ := Relation.TransGen.head'_iff.mp h'
  obtain ⟨p, hp⟩ := hRT
  refine ⟨p, T, ?_, hp⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hTR with rfl | hTR'
  · exact mem_component_self G _
  · exact (mem_component_iff G R T).mpr (Or.inr ⟨Relation.TransGen.single ⟨p, hp⟩, hTR'⟩)

/-- **A referenced rule of one's own component lies on a cycle.** -/
lemma isOnCycle_of_refs_of_mem_component (G : Skeleton V) {R S : V} (h : Refs G R S)
    (hS : S ∈ component G R) : IsOnCycle G S := by
  refine isOnCycle_of_reach_self G ?_
  rcases (mem_component_iff G R S).mp hS with rfl | ⟨hRS, hSR⟩
  · exact Relation.TransGen.single h
  · exact hSR.trans hRS

/-- **A referenced rule that lies on no cycle lies outside the referencing rule's component.** This
is the combinatorial fact behind the telescoping of the closed form: an acyclic child is always
a hanging child. -/
lemma not_mem_component_of_not_isOnCycle (G : Skeleton V) {R S : V} (h : Refs G R S)
    (hS : ¬ IsOnCycle G S) : S ∉ component G R :=
  fun hmem => hS (isOnCycle_of_refs_of_mem_component G h hmem)

/-! ### Minimal productions -/

/-! ### The two products of the closed form -/

open scoped Classical in
/-- The **cyclic node-factor product** of a complete derivation: the product, over the application
nodes whose rule lies on a cycle, of the node factor of the production applied there. JUNK VALUE: a
cycle node with `below G pool R p = 0` enters as `0`. -/
noncomputable def cycUnitProd (G : Skeleton V) (pool : V → ℝ) :
    ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      (if IsOnCycle G R then baseAssign G pool R p / below G pool R p else 1)
        * ∏ c : Σ S : V, Fin (G.mult R p S), cycUnitProd G pool (ch c.1 c.2)

open scoped Classical in
lemma cycUnitProd_node (G : Skeleton V) (pool : V → ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    cycUnitProd G pool (.node p ch)
      = (if IsOnCycle G R then baseAssign G pool R p / below G pool R p else 1)
        * ∏ c : Σ S : V, Fin (G.mult R p S), cycUnitProd G pool (ch c.1 c.2) := rfl

open scoped Classical in
/-- The **cyclic hanging product** of a complete derivation: the product, over the references
whose referenced rule lies on a cycle and outside the component of the rule referencing it, of what
that rule exports. -/
noncomputable def cycHangProd (G : Skeleton V) (pool : V → ℝ) :
    ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      ∏ c : Σ S : V, Fin (G.mult R p S),
        ((if IsOnCycle G c.1 ∧ c.1 ∉ component G R then pool c.1 else 1)
          * cycHangProd G pool (ch c.1 c.2))

open scoped Classical in
lemma cycHangProd_node (G : Skeleton V) (pool : V → ℝ) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    cycHangProd G pool (.node p ch)
      = ∏ c : Σ S : V, Fin (G.mult R p S),
          ((if IsOnCycle G c.1 ∧ c.1 ∉ component G R then pool c.1 else 1)
            * cycHangProd G pool (ch c.1 c.2)) := rfl

/-! ### The per-node identity at a rule that lies on no cycle -/

/-- **At a rule all of whose productions are exits the base assignment is the count below the
production divided by what the rule exports**, as soon as that export is the sum of the counts below
the rule's productions. Here `G` is productive and `pool` is strictly positive. -/
lemma baseAssign_acyclic_eq (G : Skeleton V) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) {R : V} (hR : ∀ p : G.Production R, IsExit G R
        p)
    (hcount : pool R = walkCount G (baseChargedLfp G pool) R) (p : G.Production R) :
    baseAssign G pool R p * pool R = below G pool R p := by
  obtain ⟨hP, hA⟩ :=
    chargedBase_acyclic_eq_count G pool hpool (basePhi_baseChargedLfp G pool hpool hG) hR
  have hsum : (0 : ℝ) < ∑ q : G.Production R, below G pool R q :=
    Finset.sum_pos' (fun q _ => (below_pos G pool hpool R q).le)
      ⟨p, Finset.mem_univ p, below_pos G pool hpool R p⟩
  have hPp : baseAssign G pool R p = below G pool R p / ∑ q : G.Production R, below G pool R q := hP
      p
  rw [hPp, hcount, hA, div_mul_cancel₀ _ hsum.ne']

/-! ### The closed form of a derivation's probability -/

open scoped Classical in
/-- **The closed form, multiplied out.** The derivation probability of a complete derivation under
the base assignment, times what its root exports when the root lies on no cycle, is the cyclic
node-factor product times the cyclic hanging product. Every acyclic node other than the root has
already cancelled: the reciprocal count it contributes is matched by the count the production
applied at its parent contributes for it. Here `G` is productive, `pool` is strictly positive,
`pool` is the walk count at each rule among `s` and the rules reached from it whose productions are
all exits, and the root of the derivation is `s` or a rule reached from `s`. -/
lemma derivProbAt_mul_rootFactor (G : Skeleton V) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (s : V)
    (hacyc : ∀ R : V, (R = s ∨ ReachByStep G s R) → (∀ p : G.Production R, IsExit G R p) →
      pool R = walkCount G (baseChargedLfp G pool) R) :
    ∀ {R : V} (τ : G.Derivation R), (R = s ∨ ReachByStep G s R) →
      derivProbAt G (baseAssign G pool) τ * (if IsOnCycle G R then 1 else pool R)
        = cycUnitProd G pool τ * cycHangProd G pool τ
  | R, .node p ch, hR => by
      have hb : below G pool R p ≠ 0 := (below_pos G pool hpool R p).ne'
      have hIH : ∀ c : Σ S : V, Fin (G.mult R p S),
          derivProbAt G (baseAssign G pool) (ch c.1 c.2)
              * (if IsOnCycle G c.1 then 1 else pool c.1)
            = cycUnitProd G pool (ch c.1 c.2) * cycHangProd G pool (ch c.1 c.2) := fun c =>
        derivProbAt_mul_rootFactor G pool hpool hG s hacyc (ch c.1 c.2)
          (eq_or_reach_trans G hR
            (Or.inr (reach_of_mult_ne_zero G p (mult_ne_zero_of_fin G c.2))))
      have hprod : (∏ c : Σ S : V, Fin (G.mult R p S), cycUnitProd G pool (ch c.1 c.2))
            * ∏ c : Σ S : V, Fin (G.mult R p S),
                ((if IsOnCycle G c.1 ∧ c.1 ∉ component G R then pool c.1 else 1)
                  * cycHangProd G pool (ch c.1 c.2))
          = (∏ c : Σ S : V, Fin (G.mult R p S),
              derivProbAt G (baseAssign G pool) (ch c.1 c.2)) * below G pool R p := by
        rw [← Finset.prod_mul_distrib, below_eq_prod_sigma G pool R p, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun c _ => ?_
        have hrefs : Refs G R c.1 := ⟨p, mult_ne_zero_of_fin G c.2⟩
        have h1 := hIH c
        by_cases hcr : IsOnCycle G c.1
        · rw [if_pos hcr, mul_one] at h1
          by_cases hmem : c.1 ∈ component G R
          · rw [if_neg fun h => h.2 hmem, if_pos hmem, one_mul, mul_one]
            exact h1.symm
          · rw [if_pos ⟨hcr, hmem⟩, if_neg hmem, h1]
            ring
        · rw [if_neg hcr] at h1
          rw [if_neg fun h => hcr h.1,
            if_neg (not_mem_component_of_not_isOnCycle G hrefs hcr), one_mul, ← h1]
      have hroot : baseAssign G pool R p * (if IsOnCycle G R then (1 : ℝ) else pool R)
          = (if IsOnCycle G R then baseAssign G pool R p / below G pool R p else 1)
              * below G pool R p := by
        by_cases hcr : IsOnCycle G R
        · rw [if_pos hcr, if_pos hcr, mul_one, div_mul_cancel₀ _ hb]
        · rw [if_neg hcr, if_neg hcr, one_mul]
          exact baseAssign_acyclic_eq G pool hpool hG ((not_isOnCycle_iff G R).mp hcr)
            (hacyc R hR ((not_isOnCycle_iff G R).mp hcr)) p
      rw [derivProbAt_node, cycUnitProd_node, cycHangProd_node]
      linear_combination
        (∏ c : Σ S : V, Fin (G.mult R p S), derivProbAt G (baseAssign G pool) (ch c.1 c.2)) * hroot
          - (if IsOnCycle G R then baseAssign G pool R p / below G pool R p else 1) * hprod

open scoped Classical in
/-- **The closed-form sample probability.** A complete derivation's probability under the base
assignment is the product of the node factors of the productions applied at its nodes at rules that
lie on cycles, times what the references lying on cycles outside the component of the rule
referencing them export, divided by what the start rule itself exports when the start rule lies on
no cycle. Here `G` is productive and `pool` is strictly positive, and at every rule whose
productions are all exits, among `s` and the rules reached from it, `pool` equals the walk count. -/
theorem baseDerivProb_closedForm (G : Skeleton V) (pool : V → ℝ) (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) {s : V}
    (hacyc : ∀ R : V, (R = s ∨ ReachByStep G s R) → (∀ p : G.Production R, IsExit G R p) →
      pool R = walkCount G (baseChargedLfp G pool) R) (τ : G.Derivation s) :
    derivProbAt G (baseAssign G pool) τ
      = cycUnitProd G pool τ * cycHangProd G pool τ
          / (if ∀ p : G.Production s, IsExit G s p then pool s else 1) := by
  have hfac : (if ∀ p : G.Production s, IsExit G s p then pool s else 1)
      = (if IsOnCycle G s then (1 : ℝ) else pool s) := by
    by_cases hcr : IsOnCycle G s
    · rw [if_pos hcr, if_neg fun h => (not_isOnCycle_iff G s).mpr h hcr]
    · rw [if_neg hcr, if_pos ((not_isOnCycle_iff G s).mp hcr)]
  have hne : (if IsOnCycle G s then (1 : ℝ) else pool s) ≠ 0 := by
    by_cases hcr : IsOnCycle G s
    · rw [if_pos hcr]; exact one_ne_zero
    · rw [if_neg hcr]; exact (hpool s).ne'
  rw [hfac, eq_div_iff hne]
  exact derivProbAt_mul_rootFactor G pool hpool hG s hacyc τ (Or.inl rfl)

end Condensation

namespace BranchingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

end BranchingGap

open scoped Classical in
/-- The cyclic node-factor product of a derivation is its probability under the node factors at
rules carrying a stay, and `1` elsewhere. -/
theorem Skeleton.cycUnitProd_eq_prob {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (pool : V → ℝ) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Condensation.cycUnitProd G pool τ =
    PricedGrammars.Skeleton.Derivation.prob (fun T p ↦
      if PricedGrammars.Condensation.IsOnCycle G T then
        PricedGrammars.Condensation.baseAssign G pool T p /
    PricedGrammars.Condensation.below G pool T p else (1 : ℝ)) τ := by
  induction τ with
  | node p ch ih =>
      rw [Condensation.cycUnitProd_node, Derivation.prob_node]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

section

open PricedGrammars.Skeleton
variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- The cyclic hanging product of a derivation is its probability under the production function
that multiplies, over the references of a production, the exports of those carrying a
stay outside the component of the production's rule. -/
theorem Skeleton.cycHangProd_eq_prob (G : Skeleton V) (pool : V → ℝ) {R : V}
    (τ : G.Derivation R) :
    Condensation.cycHangProd G pool τ =
      τ.prob (fun U q => ∏ c : Σ S : V, Fin (G.mult U q S),
        (if Condensation.IsOnCycle G c.1 ∧ c.1 ∉ Condensation.component G U then pool c.1 else 1))
            := by
  induction τ with
  | node p ch ih =>
      rw [Condensation.cycHangProd_node, Derivation.prob_node, Finset.prod_mul_distrib]
      exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2)

end

end PricedGrammars
