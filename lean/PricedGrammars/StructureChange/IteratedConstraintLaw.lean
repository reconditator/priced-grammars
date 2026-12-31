/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.StructureChange.ConstraintProduct
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.ConstrainedConditionalLaw
import PricedGrammars.StructureChange.ConstrainedForget
import PricedGrammars.StructureChange.IteratedConstraint
import PricedGrammars.StructureChange.IteratedConstraintIso
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# The law of the iterated constraint

Constraining a grammar `G` by a deterministic bottom-up tree automaton `𝒜` gives `G_𝒜`, and the
law `P` of `G` conditioned on acceptance by `𝒜` is read on `G_𝒜` as the conditional rows
`Q_𝒜 = 𝒜.conditionalRows s hs P` (`G_𝒜` is formed when the constraint by `𝒜` is not refused,
`hs`).
Reading a second automaton `ℬ` on `G_𝒜` (`readOn`) and conditioning
`Q_𝒜` on acceptance by it gives the iterated constraint with its own conditional rows. This file
computes that iterated law in terms of the product automaton `𝒜 × ℬ`: its evaluation
probabilities, its conditional rows below the fresh roots and at the two fresh layers, and the
probability it gives a derivation. At the pricing output of an admissible grammar the result is
the law `P` conditioned on acceptance by both automata, the law the product constraint reads.

## Main results

* `TreeAutomaton.evalProb_mul_iterate_evalOp_readOn`, `TreeAutomaton.evalProb_readOn_mul_evalProb`
  — for every production function `P` whose evaluation probabilities under `𝒜` vanish at no
  copy that derives within its transitions, the iterates (and so the evaluation probabilities) of
  `ℬ` read on `G_𝒜` at `Q_𝒜`, at a copy `(R, q)` of `G_𝒜` and `q′`, times `P_𝒜(R, q)`, are those
  of `𝒜 × ℬ` at `(R, (q, q′))`.
* `TreeAutomaton.evalProb_readOn_none` — under a proper, subcritical `P` of `G`
  (and the same non-vanishing), from the start of `G_𝒜` the evaluation probability is
  `Σ_{q ∈ F_𝒜} P_{𝒜×ℬ}(s, (q, q′)) / Σ_{q ∈ F_𝒜} P_𝒜(s, q)`.
* `TreeAutomaton.conditionalRows_readOn_some`, `conditionalRows_readOn_none`,
  `conditionalRows_readOn_none_copy`, `conditionalRows_readOn_fresh_mul` — the conditional rows of
  the iterated constraint, at the same non-vanishing: below the fresh roots, the unrestricted
  conditional rows of `P` given acceptance by `𝒜 × ℬ` at the renamed production; at the two fresh
  layers, rows that multiply to the product constraint's start row (the fresh layers also need a
  proper, subcritical `P` and a nonzero acceptance probability `Σ_{q ∈ F_𝒜} P_𝒜(s, q)`). The rows of
  the iterated constraint are read where it is not refused (`hs'`), and then neither is the product
  constraint (`TreeAutomaton.not_isConstrainRefused_prod_of_readOn`).
* `TreeAutomaton.prob_conditionalRows_of_constrainedForget_of_ne_zero` — on every grammar, the
  conditional rows give a derivation of the constrained grammar the probability of its forgotten
  derivation over the acceptance probability, for every `P` whose evaluation probabilities vanish at
  no copy that derives within the transitions.
* `TreeAutomaton.evalProb_eq_zero_and_prod_evalProb_eq_zero` — at every `P`, at a copy no
  derivation evaluates to, the evaluation probabilities of `𝒜` and of `𝒜 × ℬ` vanish.
* `TreeAutomaton.readOn_evalProb_mul_evalProb_chart`, `TreeAutomaton.readOn_evalProb_none_chart`
  (evaluation probabilities), `TreeAutomaton.readOn_conditionalRows_some_chart`,
  `TreeAutomaton.readOn_conditionalRows_none_chart`,
  `TreeAutomaton.readOn_conditionalRows_none_copy_chart`,
  `TreeAutomaton.readOn_conditionalRows_fresh_mul_chart` (rows),
  `TreeAutomaton.prob_readOn_conditionalRows_chart`, `TreeAutomaton.prob_prod_conditionalRows_chart`
  (law) — the statements at the pricing output `P = G.chart γ m` of an admissible `G` at a share
  vector `m`; the fresh rows and the iterated law read the constraint by `𝒜` not refused, and the
  iterated law reads nonempty state sets; the product's law reads the product constraint not
  refused.

## Modeling decisions

* **The iterated rows are the measurement.** The iterated constraint's rows are
  `(𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs' (𝒜.conditionalRows s hs P)`,
  the conditional rows of the automaton `readOn` on `G_𝒜` at the law `Q_𝒜`; nothing is built
  from them, and no row is installed: they name a target law, whose share vector is the chart's
  read-off of it.
* **Iterates, not fixed points.** The evaluation probabilities are suprema of iterates from zero
  (`evalProb`), and the copies of `readOn` include copies that do not derive within its
  transitions, so the fixed-point facts for `readOn` are not available. The identities are proved
  on the iterates, by induction, at every copy of `G_𝒜` (reached or not by the iterated
  constraint), and pass to the suprema; at the fresh start the limit is taken through the
  convergence of the product's iterates, which reads a proper, subcritical `P` of `G`.
* **One hypothesis for the general statements.** The general identities assume only that the
  evaluation probabilities of `𝒜` vanish at no copy that derives within its transitions (they
  divide by them); at the pricing output of an admissible grammar this holds
  (`TreeAutomaton.chart_evalProb_ne_zero`), as it does for `ℬ` read on `G_𝒜` when the constraint
  by `𝒜` is not refused (`TreeAutomaton.readOn_chart_evalProb_ne_zero`).
* **The law identity on the iterated constraint** is `prob_conditionalRows_of_constrainedForget`
  with its hypotheses on the law replaced by the non-vanishing of the evaluation probabilities; the
  base grammar there is `G_𝒜` at the conditional rows.

## Scope

The rows at the fresh layers are stated at a proper, subcritical `P` with a nonzero acceptance
probability, and at the pricing output of an admissible grammar with the constraint by `𝒜` not
refused; the law of the iterated constraint at that pricing output, with nonempty state sets; the
general identities below the fresh roots read only the non-vanishing hypothesis. The rows and the
law of the iterated constraint read it not refused (`hs'`: some derivation is accepted by both
automata); where it is refused, no derivation is accepted by both
(`TreeAutomaton.isConstrainRefused_readOn_iff`, `TreeAutomaton.isConstrainRefused_prod_iff`) and it
is not formed. Share vectors and charges of the iterated constraint are not treated here
(`IteratedConstraintShares`).

## Tags

tree automaton, product automaton, iterated constraint, conditional law, evaluation probability
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace TreeAutomaton

section ConditionalRows

variable {W : Type} [Fintype W] [DecidableEq W] {H : Skeleton W} {Q : Type} [Fintype Q]
  [DecidableEq Q] [Nonempty Q] (𝒟 : H.TreeAutomaton Q)

/-- **The conditional rows give a derivation of the constrained grammar the conditional probability
of its forgotten derivation, on every grammar**: for every production function `P` whose evaluation
probabilities under `𝒟` vanish at no copy that derives within its transitions (no properness), a
derivation of the grammar constrained by `𝒟` forgotten to `τ` has probability
`P(τ) / Σ_{q accepting} P_𝒟(s, q)` under the conditional rows. Here `P_𝒟(s, q)` is the evaluation
probability of the state `q` from the start `s`, for the rows `P` and the tree automaton `𝒟`, and
the constraint of `𝒟` is not refused at `s`. -/
theorem prob_conditionalRows_of_constrainedForget_of_ne_zero (P : H.ProdFun)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph H fun _ => Q).IsMaskProductive
      𝒟.transitionMask x → 𝒟.evalProb P x.1 x.2 ≠ 0) (s : W)
    (hs : ¬ 𝒟.IsConstrainRefused s)
    {τ' : (𝒟.constrainedGrammar s hs).Derivation (𝒟.constrainedStart s hs)} {τ : H.Derivation s}
    (h : 𝒟.constrainedForget s hs τ' = some τ) :
    τ'.prob (𝒟.conditionalRows s hs P) = τ.prob P / ∑ q ∈ 𝒟.accepting, 𝒟.evalProb P s q := by
  obtain ⟨σ, h₂, hτ⟩ := (𝒟.constrainedForget_eq_some_iff s hs τ' τ).1 h
  have hu₁ : (τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart H Q s).Production x)) =
      ⟨none, σ.1⟩ ::ₘ σ.2.uses.map (fun u => ⟨some u.1, u.2⟩) :=
    (GrammarCoarsening.Coarsening.uses_forget _ _ τ').symm.trans
      (uses_of_addStartRoot_eq_some _ h₂)
  have hgen : ∀ u ∈ σ.2.uses, (ReplicatingDuplication.replicateGraph H fun _ => Q).IsMaskProductive
      𝒟.transitionMask u.1 := by
    intro u hu
    have hw : (⟨some u.1, u.2⟩ : Σ x, (productStart H Q s).Production x) ∈
        τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart H Q s).Production x) := by
      rw [hu₁]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hu)
    obtain ⟨v, -, hvw⟩ := Multiset.mem_map.1 hw
    have hvg :=
      (productStart H Q s).isMaskProductive_of_mem_keptReachSet (𝒟.constraintKept s) _ v.1.2
    have hv1 : v.1.1 = some u.1 := congrArg Sigma.fst hvw
    rw [hv1] at hvg
    exact (𝒟.isMaskProductive_productStart_some_iff s).1 hvg
  have hβu : ∀ u ∈ σ.2.uses, 𝒟.evalProb P u.1.1 u.1.2 ≠ 0 := fun u hu => hβ _ (hgen u hu)
  have hsq : 𝒟.evalProb P s σ.1 ≠ 0 := by
    have key : ∀ t : (ReplicatingDuplication.replicateGraph H fun _ => Q).Derivation
        (stateTarget s σ.1), (∀ u ∈ t.uses, 𝒟.evalProb P u.1.1 u.1.2 ≠ 0) →
        𝒟.evalProb P s σ.1 ≠ 0 := by
      intro t hst
      cases t with
      | node e' _ => exact hst ⟨_, e'⟩ (Multiset.mem_cons_self _ _)
    exact key σ.2 hβu
  have hT := prob_replicate_mul P (𝒟.evalProb P) _ σ.2 hβu
  have key : τ.prob P = σ.2.prob (replicateCondRows P (𝒟.evalProb P)) * 𝒟.evalProb P s σ.1 := by
    subst hτ; exact hT.symm
  have e₁ : τ'.prob (𝒟.conditionalRows s hs P) =
      ((τ'.uses.map fun u => (⟨u.1.1, u.2.1⟩ : Σ x, (productStart H Q s).Production x)).map
        fun v => 𝒟.conditionalRawRows s P v.1 v.2).prod := by
    rw [Derivation.prob_eq, Multiset.map_map]
    rfl
  have e₂ : σ.2.prob (replicateCondRows P (𝒟.evalProb P)) =
      (σ.2.uses.map fun u => 𝒟.conditionalRawRows s P (some u.1) u.2).prod := by
    rw [Derivation.prob_eq]
    rfl
  rw [e₁, hu₁, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map, key]
  rw [show (σ.2.uses.map ((fun v => 𝒟.conditionalRawRows s P v.1 v.2) ∘
      fun u => (⟨some u.1, u.2⟩ : Σ x, (productStart H Q s).Production x))).prod =
      (σ.2.uses.map fun u => 𝒟.conditionalRawRows s P (some u.1) u.2).prod from rfl, ← e₂]
  change 𝒟.evalProb P s σ.1 / _ * _ = _
  field_simp

end ConditionalRows

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q₁ Q₂ : Type}
  [Fintype Q₁] [DecidableEq Q₁] [Nonempty Q₁] [Fintype Q₂] [DecidableEq Q₂] [Nonempty Q₂]
  (𝒜 : G.TreeAutomaton Q₁)
  (ℬ : G.TreeAutomaton Q₂) (s : V) (hs : ¬ 𝒜.IsConstrainRefused s)

omit [Fintype Q₂] [DecidableEq Q₂] in
/-- The references of a production of `G_𝒜` at a copy `(R, q)` are the references of the production
of `G` it comes from. Here `G_𝒜` is the grammar constrained by the tree automaton `𝒜`, whose
constraint is not refused at the start `s`. -/
private noncomputable def constrainedRefEquiv (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (f : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩) :
    (Σ S, Fin (G.mult x.1 f.1.1 S)) ≃
      Σ S, Fin ((𝒜.constrainedGrammar s hs).mult ⟨some x, hx⟩ f S) :=
  ((ReplicatingDuplication.refEquiv G _ x f.1).trans
    ({ toFun := fun w => ⟨some w.1, w.2⟩
       invFun := fun w => match w with
        | ⟨none, i⟩ => i.elim0
        | ⟨some y, i⟩ => ⟨y, i⟩
       left_inv := fun _ => rfl
       right_inv := fun w => by
        rcases w with ⟨_ | y, i⟩
        · exact i.elim0
        · rfl } :
      (Σ y : Σ _ : V, Q₁, Fin ((ReplicatingDuplication.replicateGraph G fun _ => Q₁).mult x
        f.1 y)) ≃ Σ S, Fin ((productStart G Q₁ s).mult (some x) f.1 S))).trans
    (((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).ref ⟨some x, hx⟩ f)

omit [Fintype Q₂] [DecidableEq Q₂] in
/-- A product over the references of a production of `G_𝒜` at a copy is the product over the child
occurrences of its base production, read through the reference correspondence. Here `G_𝒜` is the
grammar constrained by the tree automaton `𝒜`, whose constraint is not refused at the start `s`. -/
theorem prod_constrainedGrammar_refs (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (f : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩)
    (F : (Σ S, Fin ((𝒜.constrainedGrammar s hs).mult ⟨some x, hx⟩ f S)) → ℝ) :
    ∏ z, F z = ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S),
      F ⟨⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1,
          𝒜.constrainedGrammar_child_mem s hs _ f
            ⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1,
              (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩⟩,
        (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩ :=
  (Equiv.prod_comp (𝒜.constrainedRefEquiv s hs x hx f) F).symm

/-- The iterates from zero of the evaluation operator of the product `𝒜 × ℬ` of two tree automata,
for any production function, vanish at a copy `(R, (q, q′))` whose copy `(R, q)` does not derive
within the transitions of `𝒜` in the product skeleton. -/
private theorem prod_iterate_evalOp_eq_zero (P : G.ProdFun) (k : ℕ) (R : V) (q : Q₁) (q' : Q₂)
    (h : ¬ (productStart G Q₁ s).IsMaskProductive (𝒜.constraintKept s) (some ⟨R, q⟩)) :
    ((𝒜.prod ℬ).evalOp P)^[k] 0 R (q, q') = 0 :=
  (𝒜.prod ℬ).iterate_evalOp_eq_zero_of_not_isMaskProductive s P k R (q, q') fun hg => h <| by
    obtain ⟨τ, hτ, -⟩ := (𝒜.isMaskProductive_prod_productStart_some_iff ℬ s R q q').1 hg
    exact (𝒜.isMaskProductive_productStart_some_iff_exists s R q).2 ⟨τ, hτ⟩

omit [Nonempty Q₁] [Nonempty Q₂] in
/-- The state tuples of the product at a production split into those of the two factors. -/
private theorem sum_filter_prod_step (R : V) (p : G.Production R) (a : Q₁) (b : Q₂)
    (g : ReplicatingDuplication.ValueTuple G (fun _ => Q₁ × Q₂) p → ℝ) :
    ∑ d ∈ Finset.univ.filter (fun d => (𝒜.prod ℬ).step R p d = (a, b)), g d =
      ∑ c ∈ Finset.univ.filter
          (fun c : ReplicatingDuplication.ValueTuple G (fun _ => Q₁) p => 𝒜.step R p c = a),
        ∑ c'' ∈ Finset.univ.filter
          (fun c'' : ReplicatingDuplication.ValueTuple G (fun _ => Q₂) p => ℬ.step R p c'' = b),
          g fun z => (c z, c'' z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun d => (fun z => (d z).1, fun z => (d z).2))
    (fun cc z => (cc.1 z, cc.2 z)) (fun d hd => ?_) (fun cc hc => ?_) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · have h := (Finset.mem_filter.1 hd).2
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.fst h⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg Prod.snd h⟩⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      Prod.ext (Finset.mem_filter.1 h₁).2 (Finset.mem_filter.1 h₂).2⟩

omit [Nonempty Q₂] in
/-- At a production of `G_𝒜` at a copy, the state tuples on which `ℬ` read on `G_𝒜` steps to the
state `q′` are, through the reference correspondence, those on which `ℬ` steps to `q′` at the
production of `G` it comes from. Here `𝒜` and `ℬ` are tree automata of `G`, and `G_𝒜` is the grammar
constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
private theorem sum_filter_readOn_step_some (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
    (f : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩) (q' : Q₂)
    (g : ReplicatingDuplication.ValueTuple G (fun _ => Q₂) f.1.1 → ℝ) :
    ∑ c' ∈ Finset.univ.filter (fun c' : ReplicatingDuplication.ValueTuple
        (𝒜.constrainedGrammar s hs) (fun _ => Q₂) f => (𝒜.readOn ℬ s hs).step ⟨some x, hx⟩ f c' =
            q'),
      g (fun z => c' (𝒜.constrainedRefEquiv s hs x hx f z)) =
      ∑ c'' ∈ Finset.univ.filter (fun c'' => ℬ.step x.1 f.1.1 c'' = q'), g c'' := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv ((𝒜.constrainedRefEquiv s hs x hx f).arrowCongr (Equiv.refl Q₂)).symm
    _ _ fun _ => rfl

/-- **The iterates of the evaluation equations of the iterated constraint, rescaled.** Whenever the
evaluation probabilities of a production function `P` under `𝒜` vanish at no copy that derives
within the transitions, the `k`-th iterate from zero of the evaluation operator of `ℬ` read on `G_𝒜`
at the conditional rows, at a copy `(R, q)` of `G_𝒜` and a state `q′` of `ℬ`, times `P_𝒜(R, q)`, is
the `k`-th iterate from zero of the evaluation operator of the product `𝒜 × ℬ` at `(R, (q, q′))`.
Here `𝒜` and `ℬ` are tree automata of `G`, `P_𝒜(R, q)` is the evaluation probability of the state
`q` from the rule `R` under `𝒜`, and `G_𝒜` is the grammar constrained by `𝒜`, whose constraint is
not refused at the start `s`.
-/
theorem evalProb_mul_iterate_evalOp_readOn (P : G.ProdFun)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0) (k : ℕ) :
    ∀ (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs))
      (q' : Q₂),
      𝒜.evalProb P x.1 x.2 *
          ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0 ⟨some x, hx⟩ q' =
        ((𝒜.prod ℬ).evalOp P)^[k] 0 x.1 (x.2, q') := by
  induction k with
  | zero => intro x hx q'; simp
  | succ k ih =>
    intro x hx q'
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change 𝒜.evalProb P x.1 x.2 * ∑ f : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩,
        𝒜.conditionalRows s hs P ⟨some x, hx⟩ f *
          ∑ c' ∈ Finset.univ.filter (fun c' : ReplicatingDuplication.ValueTuple
              (𝒜.constrainedGrammar s hs) (fun _ => Q₂) f =>
                (𝒜.readOn ℬ s hs).step ⟨some x, hx⟩ f c' = q'),
            ∏ z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult ⟨some x, hx⟩ f S),
              ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0 z.1 (c' z) =
      ∑ p : G.Production x.1, P x.1 p *
        ∑ d ∈ Finset.univ.filter (fun d : ReplicatingDuplication.ValueTuple G
            (fun _ => Q₁ × Q₂) p => (𝒜.prod ℬ).step x.1 p d = (x.2, q')),
          ∏ y : Σ S, Fin (G.mult x.1 p S), ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1 (d y)
    have hR : ∑ p : G.Production x.1, P x.1 p *
        ∑ d ∈ Finset.univ.filter (fun d : ReplicatingDuplication.ValueTuple G
            (fun _ => Q₁ × Q₂) p => (𝒜.prod ℬ).step x.1 p d = (x.2, q')),
          ∏ y : Σ S, Fin (G.mult x.1 p S), ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1 (d y) =
        ∑ f : (𝒜.constrainedGrammar s hs).Production ⟨some x, hx⟩, P x.1 f.1.1 *
          ∑ c'' ∈ Finset.univ.filter
              (fun c'' : ReplicatingDuplication.ValueTuple G (fun _ => Q₂) f.1.1 =>
                ℬ.step x.1 f.1.1 c'' = q'),
            ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S),
              ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1 (f.1.2 y, c'' y) := by
      refine (Finset.sum_congr rfl fun p _ => ?_).trans ((𝒜.sum_stateGraph_production x
        (fun e => P x.1 e.1 * ∑ c'' ∈ Finset.univ.filter
          (fun c'' : ReplicatingDuplication.ValueTuple G (fun _ => Q₂) e.1 =>
            ℬ.step x.1 e.1 c'' = q'),
        ∏ y : Σ S, Fin (G.mult x.1 e.1 S),
          ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1 (e.2 y, c'' y))).symm.trans ?_)
      · rw [𝒜.sum_filter_prod_step ℬ, Finset.mul_sum]
      change _ = ∑ e : {e // e ∈ (productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s)
        (some x)}, _
      rw [Finset.sum_coe_sort
        ((productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s) (some x))
        (fun e : (ReplicatingDuplication.replicateGraph G fun _ => Q₁).Production x =>
          P x.1 e.1 * ∑ c'' ∈ Finset.univ.filter
            (fun c'' : ReplicatingDuplication.ValueTuple G (fun _ => Q₂) e.1 =>
              ℬ.step x.1 e.1 c'' = q'),
          ∏ y : Σ S, Fin (G.mult x.1 e.1 S), ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1 (e.2 y, c'' y))]
      symm
      refine Finset.sum_subset (fun e he => ((mem_keptProductiveMask _ _).1 he).1)
        fun e he hne => ?_
      have hng : ¬ ∀ T, (productStart G Q₁ s).mult (some x) e T ≠ 0 →
          (productStart G Q₁ s).IsMaskProductive (𝒜.constraintKept s) T :=
        fun h => hne ((mem_keptProductiveMask _ _).2 ⟨he, h⟩)
      push Not at hng
      obtain ⟨T, hT, hTg⟩ := hng
      obtain ⟨z, rfl⟩ := exists_of_productStart_mult_ne_zero s e hT
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c'' _ =>
        Finset.prod_eq_zero (Finset.mem_univ z)
          (𝒜.prod_iterate_evalOp_eq_zero ℬ s P k _ _ _ hTg))
    rw [hR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hx₀ : 𝒜.evalProb P x.1 x.2 ≠ 0 :=
      hβ x (𝒜.isMaskProductive_stateGraph_of_production s hs hx f)
    refine (?_ : _ = P x.1 f.1.1 * ∑ c' ∈ Finset.univ.filter (fun c' :
        ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs) (fun _ => Q₂) f =>
          (𝒜.readOn ℬ s hs).step ⟨some x, hx⟩ f c' = q'),
        ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1
          (f.1.2 y, c' (𝒜.constrainedRefEquiv s hs x hx f y))).trans
      (congrArg _ (𝒜.sum_filter_readOn_step_some ℬ s hs x hx f q' fun c'' =>
        ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), ((𝒜.prod ℬ).evalOp P)^[k] 0 y.1
          (f.1.2 y, c'' y)))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    have hmem : ∀ y : Σ S, Fin (G.mult x.1 f.1.1 S),
        some ⟨y.1, f.1.2 y⟩ ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs) := fun y =>
      𝒜.constrainedGrammar_child_mem s hs _ f
        ⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1,
          (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩
    rw [prod_constrainedGrammar_refs 𝒜 s hs x hx f,
      Finset.prod_congr rfl fun y _ => (ih ⟨y.1, f.1.2 y⟩ (hmem y) _).symm,
      Finset.prod_mul_distrib]
    change 𝒜.evalProb P x.1 x.2 * (P x.1 f.1.1 *
        (∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), 𝒜.evalProb P y.1 (f.1.2 y)) /
          𝒜.evalProb P x.1 x.2 * _) = P x.1 f.1.1 * (_ * _)
    field_simp
    rfl

/-- **The evaluation probabilities at a copy, rescaled** (no hypothesis on the production function
`P` beyond the non-vanishing of its evaluation probabilities under `𝒜` at the copies that derive
within the transitions): the probability that `ℬ` read on `G_𝒜` evaluates to the state `q′` from the
copy `(R, q)` of `G_𝒜` under the conditional rows, times `P_𝒜(R, q)`, is `P_{𝒜×ℬ}(R, (q, q′))`. Here
`𝒜` and `ℬ` are tree automata of `G`, `P_𝒜` and `P_{𝒜×ℬ}` are the evaluation probabilities of `P`
under `𝒜` and under the product `𝒜 × ℬ`, and `G_𝒜` is the grammar constrained by `𝒜`, whose
constraint is not refused at the start `s`. -/
theorem evalProb_readOn_mul_evalProb (P : G.ProdFun)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂) :
    (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) ⟨some x, hx⟩ q' *
        𝒜.evalProb P x.1 x.2 =
      (𝒜.prod ℬ).evalProb P x.1 (x.2, q') := by
  rw [mul_comm, (𝒜.readOn ℬ s hs).evalProb_apply, (𝒜.prod ℬ).evalProb_apply,
    Real.mul_iSup_of_nonneg (𝒜.zero_le_evalProb P _ _)]
  exact iSup_congr fun k => 𝒜.evalProb_mul_iterate_evalOp_readOn ℬ s hs P hβ k x hx q'

omit [Fintype Q₂] [DecidableEq Q₂] in
/-- The one reference of a fresh production `q` of `G_𝒜` is to the copy `⟨s, q⟩`. Here `G_𝒜` is the
grammar constrained by the tree automaton `𝒜`, whose constraint is not refused at the start `s`. -/
private theorem constrainedStart_ref_eq
    (i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs))
    (z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S)) :
    z = ⟨⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
        ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩,
      Fin.cast (𝒜.constrainedGrammar_mult_none_self s hs i).symm 0⟩ := by
  have hw := (ReplicatingDuplication.replicateGraph G fun _ => Q₁).eq_addStart_ref
    (stateTarget s) i.1
    ((((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).ref _ i).symm z).1
    ((((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).ref _ i).symm z).2
  exact (Equiv.apply_symm_apply _ z).symm.trans
    (congrArg (((productStart G Q₁ s).restrictToKeptCoarsening (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)).ref _ i) hw)

omit [Nonempty Q₂] in
/-- Below a fresh production of `G_𝒜`, the state tuples on which `ℬ` read on `G_𝒜` steps to the
state `q′` are the one tuple `q′` on its one reference. Here `𝒜` and `ℬ` are tree automata of `G`,
and `G_𝒜` is the grammar constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
theorem sum_filter_readOn_step_none
    (i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs))
    (F : 𝒜.ConstrainedRule s hs → Q₂ → ℝ) (q' : Q₂) :
    ∑ c ∈ Finset.univ.filter (fun c : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs)
        (fun _ => Q₂) i => (𝒜.readOn ℬ s hs).step (𝒜.constrainedStart s hs) i c = q'),
      ∏ z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S),
        F z.1 (c z) =
      F ⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
        ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩ q' := by
  have hmem : (fun _ => q' : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs)
      (fun _ => Q₂) i) ∈ Finset.univ.filter (fun c : ReplicatingDuplication.ValueTuple
        (𝒜.constrainedGrammar s hs) (fun _ => Q₂) i =>
          (𝒜.readOn ℬ s hs).step (𝒜.constrainedStart s hs) i c = q') :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · exact Finset.prod_eq_single_of_mem (s := Finset.univ)
      (f := fun z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S) =>
        F z.1 q') _ (Finset.mem_univ _) fun z _ hz =>
          absurd (𝒜.constrainedStart_ref_eq s hs i z) hz
  · intro c hc hne
    refine absurd (funext fun z => ?_) hne
    rw [𝒜.constrainedStart_ref_eq s hs i z]
    exact (Finset.mem_filter.1 hc).2

omit [Fintype Q₂] [DecidableEq Q₂] in
/-- A fresh production `q` of the product skeleton, at an accepting state `q` of the tree automaton
`𝒜`, is kept productive when its copy `⟨s, q⟩` derives within the transitions of `𝒜`. -/
private theorem mem_keptProductiveMask_none_of_isMaskProductive (i : Q₁) (hi : i ∈ 𝒜.accepting)
    (h : (productStart G Q₁ s).IsMaskProductive (𝒜.constraintKept s) (some ⟨s, i⟩)) :
    i ∈ (productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s) none := by
  refine (mem_keptProductiveMask _ _).2 ⟨hi, fun S hS => ?_⟩
  by_cases hS' : S = some (stateTarget s i)
  · subst hS'
    exact h
  · refine absurd ?_ hS
    change (if S = some (stateTarget s i) then 1 else 0) = 0
    exact if_neg hS'

/-- **The iterates at the fresh start of `G_𝒜`.** Whenever the evaluation probabilities of a
production function `P` under `𝒜` vanish at no copy that derives within the transitions, the
`(k + 1)`-th iterate from zero of the evaluation operator of `ℬ` read on `G_𝒜` at the conditional
rows, at the start of `G_𝒜` and a state `q′` of `ℬ`, is `Σ_{q ∈ F_𝒜}` of the `k`-th iterate from
zero of the evaluation operator of the product `𝒜 × ℬ` at `(s, (q, q′))`, divided by
`Σ_{q ∈ F_𝒜} P_𝒜(s, q)`. Here `𝒜` and `ℬ` are tree automata of `G`, `F_𝒜` is the set of accepting
states of `𝒜`, `P_𝒜(s, q)` is the evaluation probability of the state `q` from the start `s` under
`𝒜`, and `G_𝒜` is the grammar constrained by `𝒜`, whose constraint is not refused at `s`. -/
theorem iterate_evalOp_readOn_none_succ (P : G.ProdFun)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0) (k : ℕ) (q' : Q₂) :
    ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k + 1] 0 (𝒜.constrainedStart s hs)
        q' =
      (∑ q ∈ 𝒜.accepting, ((𝒜.prod ℬ).evalOp P)^[k] 0 s (q, q')) /
        ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q := by
  rw [Function.iterate_succ_apply']
  change ∑ i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs),
    𝒜.conditionalRows s hs P (𝒜.constrainedStart s hs) i *
    ∑ c ∈ Finset.univ.filter (fun c : ReplicatingDuplication.ValueTuple (𝒜.constrainedGrammar s hs)
        (fun _ => Q₂) i => (𝒜.readOn ℬ s hs).step (𝒜.constrainedStart s hs) i c = q'),
      ∏ z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S),
        ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0 z.1 (c z) = _
  simp_rw [𝒜.sum_filter_readOn_step_none ℬ s hs _
    (((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0) q']
  have hterm : ∀ i : (𝒜.constrainedGrammar s hs).Production (𝒜.constrainedStart s hs),
      𝒜.conditionalRows s hs P (𝒜.constrainedStart s hs) i *
          ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0
            ⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
              ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩ q' =
        ((𝒜.prod ℬ).evalOp P)^[k] 0 s (i.1, q') / ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q := by
    intro i
    change 𝒜.evalProb P s i.1 / (∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q) * _ = _
    rw [div_mul_eq_mul_div, 𝒜.evalProb_mul_iterate_evalOp_readOn ℬ s hs P hβ k ⟨s, i.1⟩ _ q']
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_div]
  congr 1
  change ∑ i : {i // i ∈ (productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s) none},
    ((𝒜.prod ℬ).evalOp P)^[k] 0 s (i.1, q') = _
  rw [Finset.sum_coe_sort ((productStart G Q₁ s).keptProductiveMask (𝒜.constraintKept s) none)
    (fun i : Q₁ => ((𝒜.prod ℬ).evalOp P)^[k] 0 s (i, q'))]
  refine Finset.sum_subset (fun i hi => ((mem_keptProductiveMask _ _).1 hi).1) fun i hia hi => ?_
  have hng : ¬ (productStart G Q₁ s).IsMaskProductive (𝒜.constraintKept s) (some ⟨s, i⟩) :=
    fun h => hi (𝒜.mem_keptProductiveMask_none_of_isMaskProductive s i hia h)
  exact 𝒜.prod_iterate_evalOp_eq_zero ℬ s P k s i q' hng

/-- **The evaluation probabilities at the fresh start of `G_𝒜`.** For a proper, subcritical law `P`
of `G` whose evaluation probabilities under `𝒜` vanish at no copy that derives within the
transitions, the probability that `ℬ` read on `G_𝒜` evaluates to the state `q′` from the start of
`G_𝒜` under the conditional rows is `Σ_{q ∈ F_𝒜} P_{𝒜×ℬ}(s, (q, q′)) / Σ_{q ∈ F_𝒜} P_𝒜(s, q)`. Here
`𝒜` and `ℬ` are tree automata of `G`, `F_𝒜` is the set of accepting states of `𝒜`, `P_𝒜` and
`P_{𝒜×ℬ}` are the evaluation probabilities of `P` under `𝒜` and under the product `𝒜 × ℬ`, and `G_𝒜`
is the grammar constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
theorem evalProb_readOn_none {P : G.ProdFun} (hP : G.IsProperLaw P) (hsub : G.IsSubcriticalLaw P)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (q' : Q₂) :
    (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) (𝒜.constrainedStart s hs) q' =
      (∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q, q')) /
        ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q := by
  set Z := ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q with hZdef
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun q _ => 𝒜.zero_le_evalProb P s q
  set a : ℕ → ℝ := fun k => (∑ q ∈ 𝒜.accepting, ((𝒜.prod ℬ).evalOp P)^[k] 0 s (q, q')) / Z
    with ha
  have hJtend : ∀ q : Q₁, Filter.Tendsto (fun k => ((𝒜.prod ℬ).evalOp P)^[k] 0 s (q, q'))
      Filter.atTop (nhds ((𝒜.prod ℬ).evalProb P s (q, q'))) := fun q =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((𝒜.prod ℬ).tendsto_iterate_evalOp_evalProb hP hsub)
      s) (q, q')
  have ha_mono : Monotone a := fun k k' h =>
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun q _ =>
      (𝒜.prod ℬ).monotone_iterate_evalOp hP hsub s (q, q') h) hZ
  have ha_tend : Filter.Tendsto a Filter.atTop
      (nhds ((∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q, q')) / Z)) :=
    (tendsto_finsetSum _ fun q _ => hJtend q).div_const Z
  have hb : ∀ k, ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k + 1] 0
      (𝒜.constrainedStart s hs) q' = a k :=
    fun k => 𝒜.iterate_evalOp_readOn_none_succ ℬ s hs P hβ k q'
  have ha0 : a 0 = 0 := by simp [ha]
  have hb_mono : Monotone fun k => ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0
      (𝒜.constrainedStart s hs) q' := by
    refine monotone_nat_of_le_succ fun k => ?_
    rcases k with _ | k
    · rw [hb 0, ha0]
      simp
    · rw [hb k, hb (k + 1)]
      exact ha_mono (Nat.le_succ k)
  have hb_tend : Filter.Tendsto
      (fun k => ((𝒜.readOn ℬ s hs).evalOp (𝒜.conditionalRows s hs P))^[k] 0
        (𝒜.constrainedStart s hs) q') Filter.atTop
      (nhds ((∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q, q')) / Z)) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [hb]
    exact ha_tend
  rw [evalProb_apply]
  exact (isLUB_of_tendsto_atTop hb_mono hb_tend).ciSup_eq

/-! ### The conditional rows of the iterated constraint -/

/-- **The product constraint is formed when the iterated constraint is**: if the iterated constraint
is not refused, neither is the product constraint. Here the iterated constraint is the constraint by
a tree automaton `𝒜`, not refused at the start `s`, followed by the constraint by a second tree
automaton `ℬ` read on the constrained grammar, and the product constraint is the constraint by
`𝒜 × ℬ`. -/
theorem not_isConstrainRefused_prod_of_readOn
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs)) :
    ¬ (𝒜.prod ℬ).IsConstrainRefused s :=
  (𝒜.isConstrainRefused_readOn_iff ℬ s hs).not.1 hs'

/-- **Below the fresh roots, the conditional rows of the iterated constraint are the product's**:
whenever the evaluation probabilities of a production function `P` under `𝒜` vanish at no copy that
derives within the transitions, the conditional rows of `ℬ` read on `G_𝒜` at the conditional rows of
`P`, at a production of a copy `((R, q), q′)` of the iterated constraint, are the unrestricted
conditional rows of `P` given acceptance by `𝒜 × ℬ` at its renaming. Here `𝒜` and `ℬ` are tree
automata of `G`, `G_𝒜` is the grammar constrained by `𝒜`, and neither the constraint by `𝒜` at the
start `s` nor the iterated constraint is refused. -/
theorem conditionalRows_readOn_some (P : G.ProdFun)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (E : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩) :
    (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs' (𝒜.conditionalRows s hs P)
        ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩ E =
      (𝒜.prod ℬ).conditionalRawRows s P (some ⟨x.1, (x.2, q')⟩)
        (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' E).1 := by
  obtain ⟨⟨f, c'⟩, hk⟩ := E
  have hmem : ∀ y : Σ S, Fin (G.mult x.1 f.1.1 S),
      some ⟨y.1, f.1.2 y⟩ ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs) := fun y =>
    𝒜.constrainedGrammar_child_mem s hs _ f
      ⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1,
        (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩
  change 𝒜.conditionalRows s hs P ⟨some x, hx⟩ f *
      (∏ z, (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) z.1 (c' z)) /
        (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) ⟨some x, hx⟩ q' =
    P x.1 f.1.1 * (∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), (𝒜.prod ℬ).evalProb P y.1
      (f.1.2 y, c' ⟨⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1, hmem y⟩,
        (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩)) /
      (𝒜.prod ℬ).evalProb P x.1 (x.2, q')
  have hR : ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), (𝒜.prod ℬ).evalProb P y.1
      (f.1.2 y, c' ⟨⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1, hmem y⟩,
        (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩) =
      ∏ y : Σ S, Fin (G.mult x.1 f.1.1 S),
        ((𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P)
          ⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1, hmem y⟩
          (c' ⟨⟨some (ReplicatingDuplication.refEquiv G _ x f.1 y).1, hmem y⟩,
            (ReplicatingDuplication.refEquiv G _ x f.1 y).2⟩) *
        𝒜.evalProb P y.1 (f.1.2 y)) :=
    Finset.prod_congr rfl fun y _ =>
      (𝒜.evalProb_readOn_mul_evalProb ℬ s hs P hβ ⟨y.1, f.1.2 y⟩ (hmem y) _).symm
  rw [prod_constrainedGrammar_refs 𝒜 s hs x hx f, hR, Finset.prod_mul_distrib,
    ← 𝒜.evalProb_readOn_mul_evalProb ℬ s hs P hβ x hx q']
  change P x.1 f.1.1 * (∏ y : Σ S, Fin (G.mult x.1 f.1.1 S), 𝒜.evalProb P y.1 (f.1.2 y)) /
    𝒜.evalProb P x.1 x.2 * _ / _ = _
  ring

/-- **The first fresh layer of the iterated constraint**: for a proper, subcritical law `P` of `G`
whose evaluation probabilities under `𝒜` vanish at no copy that derives within the transitions, and
a nonzero acceptance probability `Σ_{q ∈ F_𝒜} P_𝒜(s, q)`, the conditional row of the fresh
production `q′` of the iterated constraint is `Σ_{q ∈ F_𝒜} P_{𝒜×ℬ}(s, (q, q′))` over the
`P`-probability of acceptance by both. Here `𝒜` and `ℬ` are tree automata of `G`, `F_𝒜` is the set
of accepting states of `𝒜`, `P_𝒜` and `P_{𝒜×ℬ}` are the evaluation probabilities of `P` under `𝒜`
and under the product `𝒜 × ℬ`, and neither the constraint by `𝒜` at the start `s` nor the iterated
constraint is refused. -/
theorem conditionalRows_readOn_none {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (hZ : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q ≠ 0)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (e₁ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs')) :
    (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs' (𝒜.conditionalRows s hs P)
        ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs') e₁ =
      (∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q, e₁.1)) /
        ∑ x ∈ (𝒜.prod ℬ).accepting, (𝒜.prod ℬ).evalProb P s x := by
  change (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) (𝒜.constrainedStart s hs) e₁.1 /
    ∑ q' ∈ ℬ.accepting, (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P)
      (𝒜.constrainedStart s hs) q' = _
  rw [𝒜.evalProb_readOn_none ℬ s hs hP hsub hβ e₁.1]
  simp only [𝒜.evalProb_readOn_none ℬ s hs hP hsub hβ]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ]
  change _ = _ / ∑ x ∈ 𝒜.accepting ×ˢ ℬ.accepting, (𝒜.prod ℬ).evalProb P s x
  rw [Finset.sum_product_right]

/-- **The second fresh layer of the iterated constraint**: for a proper, subcritical law `P` of `G`
whose evaluation probabilities under `𝒜` vanish at no copy that derives within the transitions, and
a nonzero acceptance probability `Σ_{q ∈ F_𝒜} P_𝒜(s, q)`, the conditional row at the copy
`(s_𝒜, q′)` of the production over the fresh production `q` of `G_𝒜` is
`P_{𝒜×ℬ}(s, (q, q′)) / Σ_{q₁ ∈ F_𝒜} P_{𝒜×ℬ}(s, (q₁, q′))`. Here `𝒜` and `ℬ` are tree automata of
`G`, `F_𝒜` is the set of accepting states of `𝒜`, `P_𝒜` and `P_{𝒜×ℬ}` are the evaluation
probabilities of `P` under `𝒜` and under the product `𝒜 × ℬ`, `G_𝒜` is the grammar constrained by
`𝒜` and `s_𝒜` its start, and neither the constraint by `𝒜` at the start `s` nor the iterated
constraint is refused. -/
theorem conditionalRows_readOn_none_copy {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (hZ : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q ≠ 0)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (q' : Q₂) (hq' : some ⟨𝒜.constrainedStart s hs, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e₂ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨𝒜.constrainedStart s hs, q'⟩, hq'⟩) :
    (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs' (𝒜.conditionalRows s hs P)
        ⟨some ⟨𝒜.constrainedStart s hs, q'⟩, hq'⟩ e₂ =
      (𝒜.prod ℬ).evalProb P s (e₂.1.1.1, q') /
        ∑ q₁ ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q₁, q') := by
  obtain ⟨⟨i, c'⟩, hk⟩ := e₂
  have hstep : (𝒜.readOn ℬ s hs).step (𝒜.constrainedStart s hs) i c' = q' :=
    (Finset.mem_filter.1 ((mem_keptProductiveMask _ _).1 hk).1).2
  have hprod : ∏ z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S),
      (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) z.1 (c' z) =
      (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P)
        ⟨some ⟨s, i.1⟩, 𝒜.constrainedGrammar_child_mem s hs _ i
          ⟨some ⟨s, i.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩ q' := by
    rw [Finset.prod_eq_single_of_mem _ (Finset.mem_univ _) fun z _ hz =>
      absurd (𝒜.constrainedStart_ref_eq s hs i z) hz]
    exact congrArg _ hstep
  change 𝒜.evalProb P s i.1 / (∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q) *
      (∏ z : Σ S, Fin ((𝒜.constrainedGrammar s hs).mult (𝒜.constrainedStart s hs) i S),
        (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) z.1 (c' z)) /
      (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs P) (𝒜.constrainedStart s hs) q' = _
  rw [hprod, 𝒜.evalProb_readOn_none ℬ s hs hP hsub hβ, div_mul_eq_mul_div, mul_comm,
    𝒜.evalProb_readOn_mul_evalProb ℬ s hs P hβ ⟨s, i.1⟩ _ q', div_div_div_cancel_right₀ hZ]

/-- **The two fresh layers of the iterated constraint carry the product's start row**: for a proper,
subcritical law `P` of `G` whose evaluation probabilities under `𝒜` vanish at no copy that derives
within the transitions, and a nonzero acceptance probability `Σ_{q ∈ F_𝒜} P_𝒜(s, q)`, the
conditional rows of a fresh production `q′` and of the production at `(s_𝒜, q′)` over the fresh
production `q` of `G_𝒜` multiply to the conditional row of the fresh production `(q, q′)` of the
grammar constrained by `𝒜 × ℬ`. Here `𝒜` and `ℬ` are tree automata of `G`, `F_𝒜` is the set of
accepting states of `𝒜`, `P_𝒜` is the evaluation probability of `P` under `𝒜`, `G_𝒜` is the grammar
constrained by `𝒜` and `s_𝒜` its start, and neither the constraint by `𝒜` at the start `s` nor the
iterated constraint is refused. -/
theorem conditionalRows_readOn_fresh_mul {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P)
    (hβ : ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q₁).IsMaskProductive
      𝒜.transitionMask x → 𝒜.evalProb P x.1 x.2 ≠ 0)
    (hZ : ∑ q ∈ 𝒜.accepting, 𝒜.evalProb P s q ≠ 0)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (e₁ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs'))
    (e₂ : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨𝒜.constrainedStart s hs, e₁.1⟩,
        (𝒜.readOn ℬ s hs).constrainedGrammar_child_mem (𝒜.constrainedStart s hs) hs' _ e₁
          ⟨some ⟨𝒜.constrainedStart s hs, e₁.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩)
    (e : ((𝒜.prod ℬ).constrainedGrammar s
      (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s hs hs')).Production
        ((𝒜.prod ℬ).constrainedStart s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s hs hs')))
    (he : e.1 = (e₂.1.1.1, e₁.1)) :
    (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs' (𝒜.conditionalRows s hs P)
          ((𝒜.readOn ℬ s hs).constrainedStart (𝒜.constrainedStart s hs) hs') e₁ *
        (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs'
          (𝒜.conditionalRows s hs P) _ e₂ =
      (𝒜.prod ℬ).conditionalRows s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s hs hs') P
        ((𝒜.prod ℬ).constrainedStart s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s hs hs'))
        e := by
  rw [𝒜.conditionalRows_readOn_none ℬ s hs hP hsub hβ hZ hs',
    𝒜.conditionalRows_readOn_none_copy ℬ s hs hP hsub hβ hZ hs' e₁.1 _ e₂]
  change _ = (𝒜.prod ℬ).evalProb P s e.1 /
    ∑ x ∈ (𝒜.prod ℬ).accepting, (𝒜.prod ℬ).evalProb P s x
  rw [he]
  by_cases hA : ∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb P s (q, e₁.1) = 0
  · have hq : e₂.1.1.1 ∈ 𝒜.accepting := ((mem_keptProductiveMask _ _).1 e₂.1.1.2).1
    have hx : (𝒜.prod ℬ).evalProb P s (e₂.1.1.1, e₁.1) = 0 :=
      le_antisymm (hA ▸ Finset.single_le_sum (f := fun q => (𝒜.prod ℬ).evalProb P s (q, e₁.1))
        (fun q _ => (𝒜.prod ℬ).zero_le_evalProb P _ _) hq) ((𝒜.prod ℬ).zero_le_evalProb P _ _)
    rw [hA]
    simp only [zero_div, zero_mul]
    exact (zero_div _).symm.trans (congrArg (· / _) hx.symm)
  · rw [div_mul_div_comm, mul_comm, mul_div_mul_right _ _ hA]
    rfl

/-! ### At the pricing output of an admissible grammar -/

omit [DecidableEq Q₁] in
/-- At the pricing output of an admissible grammar at a share vector, the evaluation probabilities
of a tree automaton vanish at no copy that derives within its transitions. -/
theorem chart_evalProb_ne_zero {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (𝒟 : G.TreeAutomaton Q) (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) :
    ∀ x, (ReplicatingDuplication.replicateGraph G fun _ => Q).IsMaskProductive 𝒟.transitionMask x →
      𝒟.evalProb (G.chart γ m) x.1 x.2 ≠ 0 := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact fun x hx => (𝒟.evalProb_pos_of_isMaskProductive hPr hPsub hPpos hx).ne'

omit [Nonempty Q₂] in
variable (G) in
/-- **The evaluation probabilities of the iterated constraint below the fresh start.** Let `P` be
the pricing output of an admissible `G` at a share vector and `Q_𝒜` its conditional rows given
acceptance by `𝒜`, read on `G_𝒜`. The probability under `Q_𝒜` that a derivation of `G_𝒜` from the
copy `(R, q)` evaluates under `ℬ` read on `G_𝒜` to the state `q′`, times `P_𝒜(R, q)`, is
`P_{𝒜×ℬ}(R, (q, q′))`. Here `𝒜` and `ℬ` are tree automata of `G`, `P_𝒜` and `P_{𝒜×ℬ}` are the
evaluation probabilities of `P` under `𝒜` and under the product `𝒜 × ℬ`, and `G_𝒜` is the grammar
constrained by `𝒜`, whose constraint is not refused at the start `s`. -/
theorem readOn_evalProb_mul_evalProb_chart (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (x : Σ _ : V, Q₁)
    (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂) :
    (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs (G.chart γ m)) ⟨some x, hx⟩ q' *
        𝒜.evalProb (G.chart γ m) x.1 x.2 =
      (𝒜.prod ℬ).evalProb (G.chart γ m) x.1 (x.2, q') :=
  haveI : Nonempty Q₂ := ⟨q'⟩
  𝒜.evalProb_readOn_mul_evalProb ℬ s hs _ (chart_evalProb_ne_zero s 𝒜 γ m hadm hm) x hx q'

omit [Nonempty Q₂] in
variable (G) in
/-- **The evaluation probabilities of the iterated constraint at the fresh start.** With `P` the
pricing output of an admissible `G` at a share vector, the probability under the conditional rows
`Q_𝒜` that a derivation of `G_𝒜` from its start evaluates under `ℬ` read on `G_𝒜` to the state `q′`
is `Σ_{q ∈ F_𝒜} P_{𝒜×ℬ}(s, (q, q′)) / Σ_{q ∈ F_𝒜} P_𝒜(s, q)`. Here `𝒜` and `ℬ` are tree automata of
`G`, `F_𝒜` is the set of accepting states of `𝒜`, `P_𝒜` and `P_{𝒜×ℬ}` are the evaluation
probabilities of `P` under `𝒜` and under the product `𝒜 × ℬ`, and `G_𝒜` is the grammar constrained
by `𝒜`, whose constraint is not refused at the start `s`. -/
theorem readOn_evalProb_none_chart (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (q' : Q₂) :
    (𝒜.readOn ℬ s hs).evalProb (𝒜.conditionalRows s hs (G.chart γ m)) (𝒜.constrainedStart s hs)
        q' =
      (∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s (q, q')) /
        ∑ q ∈ 𝒜.accepting, 𝒜.evalProb (G.chart γ m) s q := by
  have : Nonempty Q₂ := ⟨q'⟩
  obtain ⟨hPr, -, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact 𝒜.evalProb_readOn_none ℬ s hs hPr hPsub
    (chart_evalProb_ne_zero s 𝒜 γ m hadm hm) q'

omit [Nonempty Q₂] in
/-- At a copy `(R, q)` to which no derivation of `G` from `R` evaluates under the tree automaton
`𝒜`, the evaluation probabilities `P_𝒜(R, q)` and `P_{𝒜×ℬ}(R, (q, q′))` vanish, for every production
function `P`, every second tree automaton `ℬ` and every state `q′` of `ℬ`. -/
theorem evalProb_eq_zero_and_prod_evalProb_eq_zero (P : G.ProdFun) (x : Σ _ : V, Q₁) (q' : Q₂)
    (hn : ¬ ∃ τ : G.Derivation x.1, 𝒜.evalState τ = some x.2) :
    𝒜.evalProb P x.1 x.2 = 0 ∧ (𝒜.prod ℬ).evalProb P x.1 (x.2, q') = 0 :=
  haveI : Nonempty Q₂ := ⟨q'⟩
  ⟨𝒜.evalProb_eq_zero_of_not_isMaskProductive_productStart x.1 P
      fun h => hn ((𝒜.isMaskProductive_productStart_some_iff_exists x.1 x.1 x.2).1 h),
    (𝒜.prod ℬ).evalProb_eq_zero_of_not_isMaskProductive_productStart x.1 P
      fun h => hn (((𝒜.isMaskProductive_prod_productStart_some_iff ℬ x.1 x.1 x.2 q').1 h).imp
        fun _ h => h.1)⟩

variable (G) in
/-- **The conditional rows of the iterated constraint below the fresh roots.** With `P` the pricing
output of an admissible `G` at a share vector, the conditional rows of `ℬ` read on `G_𝒜`, given
acceptance, are the unrestricted conditional rows of `P` given acceptance by `𝒜 × ℬ` at the renamed
production. Here `𝒜` and `ℬ` are tree automata of `G`, `G_𝒜` is the grammar constrained by `𝒜`, and
neither the constraint by `𝒜` at the start `s` nor the iterated constraint is refused. -/
theorem readOn_conditionalRows_some_chart (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m)
    (hs' : ¬ (𝒜.readOn ℬ s hs).IsConstrainRefused (𝒜.constrainedStart s hs))
    (x : Σ _ : V, Q₁) (hx : some x ∈ (productStart G Q₁ s).keptReachSet (𝒜.constraintKept s) none
      (𝒜.isMaskProductive_of_not_isConstrainRefused hs)) (q' : Q₂)
    (hx' : some ⟨⟨some x, hx⟩, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s hs) Q₂ (𝒜.constrainedStart s hs)).keptReachSet
        ((𝒜.readOn ℬ s hs).constraintKept (𝒜.constrainedStart s hs)) none
        ((𝒜.readOn ℬ s hs).isMaskProductive_of_not_isConstrainRefused hs'))
    (e : ((𝒜.readOn ℬ s hs).constrainedGrammar (𝒜.constrainedStart s hs) hs').Production
      ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩) :
    (𝒜.readOn ℬ s hs).conditionalRows (𝒜.constrainedStart s hs) hs'
        (𝒜.conditionalRows s hs (G.chart γ m)) ⟨some ⟨⟨some x, hx⟩, q'⟩, hx'⟩ e =
      (𝒜.prod ℬ).conditionalRawRows s (G.chart γ m) (some ⟨x.1, (x.2, q')⟩)
        (𝒜.iterConstrainedProductionRaw ℬ s hs hs' x hx q' hx' e).1 :=
  𝒜.conditionalRows_readOn_some ℬ s hs _ (chart_evalProb_ne_zero s 𝒜 γ m hadm hm) hs' x hx q'
    hx' e

variable (G) in
/-- **The first fresh layer of the iterated constraint.** With `P` the pricing output of an
admissible `G` at a share vector and the constraint by the tree automaton `𝒜`, and then by the tree
automaton `ℬ` read on the constrained grammar, not refused, the first fresh layer has, at its
production `q′`, the row `Σ_{q ∈ F_𝒜} P_{𝒜×ℬ}(s, (q, q′))` over the `P`-probability of acceptance by
both. Here `s` is the start, `F_𝒜` is the set of accepting states of `𝒜`, and `P_{𝒜×ℬ}` is the
evaluation probability of `P` under the product `𝒜 × ℬ`. -/
theorem readOn_conditionalRows_none_chart (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (h𝒜 : ¬ 𝒜.IsConstrainRefused s)
    (hs' : ¬ (𝒜.readOn ℬ s h𝒜).IsConstrainRefused (𝒜.constrainedStart s h𝒜))
    (e₁ : ((𝒜.readOn ℬ s h𝒜).constrainedGrammar (𝒜.constrainedStart s h𝒜) hs').Production
      ((𝒜.readOn ℬ s h𝒜).constrainedStart (𝒜.constrainedStart s h𝒜) hs')) :
    (𝒜.readOn ℬ s h𝒜).conditionalRows (𝒜.constrainedStart s h𝒜) hs'
        (𝒜.conditionalRows s h𝒜 (G.chart γ m))
        ((𝒜.readOn ℬ s h𝒜).constrainedStart (𝒜.constrainedStart s h𝒜) hs') e₁ =
      (∑ q ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s (q, e₁.1)) /
        ∑ x ∈ (𝒜.prod ℬ).accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s x := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact 𝒜.conditionalRows_readOn_none ℬ s _ hPr hPsub
    (chart_evalProb_ne_zero s 𝒜 γ m hadm hm)
    (𝒜.sum_evalProb_accepting_pos hPr hPsub h𝒜 hPpos).ne' hs' e₁

variable (G) in
/-- **The second fresh layer of the iterated constraint.** With `P` the pricing output of an
admissible `G` at a share vector and the constraint by the tree automaton `𝒜`, and then by the tree
automaton `ℬ` read on the constrained grammar, not refused, the second fresh layer has, at the state
`q′` of `ℬ` and the fresh production `q` of the grammar constrained by `𝒜`, the row
`P_{𝒜×ℬ}(s, (q, q′)) / Σ_{q₁ ∈ F_𝒜} P_{𝒜×ℬ}(s, (q₁, q′))`. Here `s` is the start, `F_𝒜` is the set
of accepting states of `𝒜`, and `P_{𝒜×ℬ}` is the evaluation probability of `P` under the product
`𝒜 × ℬ`. -/
theorem readOn_conditionalRows_none_copy_chart (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (h𝒜 : ¬ 𝒜.IsConstrainRefused s)
    (hs' : ¬ (𝒜.readOn ℬ s h𝒜).IsConstrainRefused (𝒜.constrainedStart s h𝒜))
    (q' : Q₂) (hq' : some ⟨𝒜.constrainedStart s h𝒜, q'⟩ ∈
      (productStart (𝒜.constrainedGrammar s h𝒜) Q₂ (𝒜.constrainedStart s h𝒜)).keptReachSet
        ((𝒜.readOn ℬ s h𝒜).constraintKept (𝒜.constrainedStart s h𝒜)) none
        ((𝒜.readOn ℬ s h𝒜).isMaskProductive_of_not_isConstrainRefused hs'))
    (e₂ : ((𝒜.readOn ℬ s h𝒜).constrainedGrammar (𝒜.constrainedStart s h𝒜) hs').Production
      ⟨some ⟨𝒜.constrainedStart s h𝒜, q'⟩, hq'⟩) :
    (𝒜.readOn ℬ s h𝒜).conditionalRows (𝒜.constrainedStart s h𝒜) hs'
        (𝒜.conditionalRows s h𝒜 (G.chart γ m)) ⟨some ⟨𝒜.constrainedStart s h𝒜, q'⟩, hq'⟩ e₂ =
      (𝒜.prod ℬ).evalProb (G.chart γ m) s (e₂.1.1.1, q') /
        ∑ q₁ ∈ 𝒜.accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s (q₁, q') := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact 𝒜.conditionalRows_readOn_none_copy ℬ s _ hPr hPsub
    (chart_evalProb_ne_zero s 𝒜 γ m hadm hm)
    (𝒜.sum_evalProb_accepting_pos hPr hPsub h𝒜 hPpos).ne' hs' q' hq' e₂

variable (G) in
/-- **The two fresh layers multiply to the fresh row of the product constraint.** With `P` the
pricing output of an admissible `G` at a share vector and the constraint by the tree automaton `𝒜`,
and then by the tree automaton `ℬ` read on the constrained grammar, not refused, the conditional
rows of the two fresh layers, at a fresh production `q′` and, at the copy it references, at the
production over the fresh production `q` of the grammar constrained by `𝒜`, multiply to the row of
the fresh production `(q, q′)` of the grammar constrained by `𝒜 × ℬ`. -/
theorem readOn_conditionalRows_fresh_mul_chart (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m) (h𝒜 : ¬ 𝒜.IsConstrainRefused s)
    (hs' : ¬ (𝒜.readOn ℬ s h𝒜).IsConstrainRefused (𝒜.constrainedStart s h𝒜))
    (e₁ : ((𝒜.readOn ℬ s h𝒜).constrainedGrammar (𝒜.constrainedStart s h𝒜) hs').Production
      ((𝒜.readOn ℬ s h𝒜).constrainedStart (𝒜.constrainedStart s h𝒜) hs'))
    (e₂ : ((𝒜.readOn ℬ s h𝒜).constrainedGrammar (𝒜.constrainedStart s h𝒜) hs').Production
      ⟨some ⟨𝒜.constrainedStart s h𝒜, e₁.1⟩,
        (𝒜.readOn ℬ s h𝒜).constrainedGrammar_child_mem (𝒜.constrainedStart s h𝒜) hs' _ e₁
          ⟨some ⟨𝒜.constrainedStart s h𝒜, e₁.1⟩, Fin.cast (if_pos rfl).symm (0 : Fin 1)⟩⟩)
    (e : ((𝒜.prod ℬ).constrainedGrammar s
      (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s h𝒜 hs')).Production
        ((𝒜.prod ℬ).constrainedStart s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s h𝒜 hs')))
    (he : e.1 = (e₂.1.1.1, e₁.1)) :
    (𝒜.readOn ℬ s h𝒜).conditionalRows (𝒜.constrainedStart s h𝒜) hs'
          (𝒜.conditionalRows s h𝒜 (G.chart γ m))
          ((𝒜.readOn ℬ s h𝒜).constrainedStart (𝒜.constrainedStart s h𝒜) hs') e₁ *
        (𝒜.readOn ℬ s h𝒜).conditionalRows (𝒜.constrainedStart s h𝒜) hs'
          (𝒜.conditionalRows s h𝒜 (G.chart γ m)) _ e₂ =
      (𝒜.prod ℬ).conditionalRows s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s h𝒜 hs')
        (G.chart γ m)
        ((𝒜.prod ℬ).constrainedStart s (𝒜.not_isConstrainRefused_prod_of_readOn ℬ s h𝒜 hs'))
        e := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact 𝒜.conditionalRows_readOn_fresh_mul ℬ s _ hPr hPsub
    (chart_evalProb_ne_zero s 𝒜 γ m hadm hm)
    (𝒜.sum_evalProb_accepting_pos hPr hPsub h𝒜 hPpos).ne' hs' e₁ e₂ e he

/-- At the pricing output of an admissible grammar at a share vector, with the constraint by the
tree automaton `𝒜` not refused at the start, the evaluation probabilities of a tree automaton `ℬ`
read on the constrained grammar `G_𝒜` at the conditional rows vanish at no copy that derives within
its transitions. -/
theorem readOn_chart_evalProb_ne_zero (γ m : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (hm : G.IsShareVector m) (h𝒜 : ¬ 𝒜.IsConstrainRefused s) :
    ∀ y, (ReplicatingDuplication.replicateGraph (𝒜.constrainedGrammar s h𝒜) fun _ => Q₂)
        |>.IsMaskProductive (𝒜.readOn ℬ s h𝒜).transitionMask y →
      (𝒜.readOn ℬ s h𝒜).evalProb (𝒜.conditionalRows s h𝒜 (G.chart γ m)) y.1 y.2 ≠ 0 := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hβ := chart_evalProb_ne_zero s 𝒜 γ m hadm hm
  have hZ := (𝒜.sum_evalProb_accepting_pos hPr hPsub h𝒜 hPpos).ne'
  have hpos : ∀ (R : V) (q : Q₁) (q' : Q₂), (∃ τ : G.Derivation R,
      𝒜.evalState τ = some q ∧ ℬ.evalState τ = some q') →
      0 < (𝒜.prod ℬ).evalProb (G.chart γ m) R (q, q') := fun R q q' h =>
    (𝒜.prod ℬ).evalProb_pos_of_isMaskProductive hPr hPsub hPpos
      (((𝒜.prod ℬ).isMaskProductive_productStart_some_iff s).1
        ((𝒜.isMaskProductive_prod_productStart_some_iff ℬ s R q q').2 h))
  intro y hy
  have hy' := ((𝒜.readOn ℬ s h𝒜).isMaskProductive_productStart_some_iff
    (𝒜.constrainedStart s h𝒜)).2 hy
  obtain ⟨⟨_ | x, hx⟩, q''⟩ := y
  · obtain ⟨τ, ⟨q, hq, hτq⟩, hB⟩ := (𝒜.isMaskProductive_readOn_productStart_none_iff ℬ s h𝒜 q'').1
      hy'
    change (𝒜.readOn ℬ s h𝒜).evalProb (𝒜.conditionalRows s h𝒜 (G.chart γ m))
      (𝒜.constrainedStart s h𝒜) q'' ≠ 0
    rw [𝒜.evalProb_readOn_none ℬ s _ hPr hPsub hβ]
    refine div_ne_zero (Finset.sum_pos'
      (f := fun q₁ => (𝒜.prod ℬ).evalProb (G.chart γ m) s (q₁, q''))
      (fun q₁ _ => (𝒜.prod ℬ).zero_le_evalProb _ _ _)
      ⟨q, hq, hpos s q q'' ⟨τ, hτq, hB⟩⟩).ne' hZ
  · obtain ⟨τ, h₁, h₂⟩ := (𝒜.isMaskProductive_readOn_productStart_some_iff ℬ s h𝒜 x hx q'').1 hy'
    have h := 𝒜.evalProb_readOn_mul_evalProb ℬ s h𝒜 _ hβ x hx q''
    exact left_ne_zero_of_mul (h ▸ (hpos x.1 x.2 q'' ⟨τ, h₁, h₂⟩).ne')

variable (G) in
/-- **The law of the iterated constraint.** With `P` the pricing output of an admissible `G` at a
share vector, nonempty state sets, the constraint by the tree automaton `𝒜` not refused, and the
iterated constraint, by the tree automaton `ℬ` read on the constrained grammar, not refused (`hs'`):
a derivation of the iterated constraint whose states, forgotten twice, give `τ` has probability
under the iterated conditional rows `P(τ)` over the `P`-probability
`Σ_{(q, q′) ∈ F_𝒜 × F_ℬ} P_{𝒜×ℬ}(s, (q, q′))` of acceptance by both automata. Here `s` is the start,
`F_𝒜` and `F_ℬ` are the sets of accepting states of `𝒜` and `ℬ`, and `P_{𝒜×ℬ}` is the evaluation
probability of `P` under the product `𝒜 × ℬ`. -/
theorem prob_readOn_conditionalRows_chart (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (h𝒜 : ¬ 𝒜.IsConstrainRefused s)
    (hs' : ¬ (𝒜.readOn ℬ s h𝒜).IsConstrainRefused (𝒜.constrainedStart s h𝒜))
    (τ'' : ((𝒜.readOn ℬ s h𝒜).constrainedGrammar (𝒜.constrainedStart s h𝒜) hs').Derivation
      ((𝒜.readOn ℬ s h𝒜).constrainedStart (𝒜.constrainedStart s h𝒜) hs'))
    (τ : G.Derivation s)
    (h : ((𝒜.readOn ℬ s h𝒜).constrainedForget (𝒜.constrainedStart s h𝒜) hs' τ'').bind
      (𝒜.constrainedForget s h𝒜) = some τ) :
    τ''.prob ((𝒜.readOn ℬ s h𝒜).conditionalRows (𝒜.constrainedStart s h𝒜) hs'
        (𝒜.conditionalRows s h𝒜 (G.chart γ m))) =
      τ.prob (G.chart γ m) /
        ∑ x ∈ (𝒜.prod ℬ).accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s x := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  have hβ := chart_evalProb_ne_zero s 𝒜 γ m hadm hm
  have hZ := (𝒜.sum_evalProb_accepting_pos hPr hPsub h𝒜 hPpos).ne'
  obtain ⟨τ', h', hτ⟩ := Option.bind_eq_some_iff.1 h
  rw [prob_conditionalRows_of_constrainedForget_of_ne_zero (𝒜.readOn ℬ s h𝒜) _
      (𝒜.readOn_chart_evalProb_ne_zero ℬ s γ m hadm hm h𝒜) _ hs' h',
    𝒜.prob_conditionalRows_of_constrainedForget hPr hPsub hPpos s _ hτ]
  change _ / ∑ q' ∈ ℬ.accepting,
      (𝒜.readOn ℬ s h𝒜).evalProb _ (𝒜.constrainedStart s h𝒜) q' =
    _ / ∑ x ∈ 𝒜.accepting ×ˢ ℬ.accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s x
  simp only [𝒜.evalProb_readOn_none ℬ s _ hPr hPsub hβ]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hZ, Finset.sum_product_right]

variable (G) in
/-- **The law of the product constraint.** With `P` the pricing output of an admissible `G` at a
share vector, nonempty state sets and the product constraint not refused (`hs`), a derivation of
the grammar constrained by `𝒜 × ℬ` forgotten to `τ` has probability under the conditional rows
given acceptance by `𝒜 × ℬ` the quotient `P(τ)` over
`Σ_{(q, q′) ∈ F_𝒜 × F_ℬ} P_{𝒜×ℬ}(s, (q, q′))`. -/
theorem prob_prod_conditionalRows_chart (γ m : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (hm : G.IsShareVector m)
    (hs : ¬ (𝒜.prod ℬ).IsConstrainRefused s)
    (τ' : ((𝒜.prod ℬ).constrainedGrammar s hs).Derivation ((𝒜.prod ℬ).constrainedStart s hs))
    (τ : G.Derivation s) (h : (𝒜.prod ℬ).constrainedForget s hs τ' = some τ) :
    τ'.prob ((𝒜.prod ℬ).conditionalRows s hs (G.chart γ m)) =
      τ.prob (G.chart γ m) /
        ∑ x ∈ (𝒜.prod ℬ).accepting, (𝒜.prod ℬ).evalProb (G.chart γ m) s x := by
  obtain ⟨hPr, hPpos, hPsub⟩ :=
    ChargedChartBijection.chart_mem hadm.productive hadm.charge_pos hm
  exact (𝒜.prod ℬ).prob_conditionalRows_of_constrainedForget hPr hPsub hPpos s hs h

end TreeAutomaton

end Skeleton

end PricedGrammars
