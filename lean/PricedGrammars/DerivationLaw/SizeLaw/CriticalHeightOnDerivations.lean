/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.ConditionedSystem
public import PricedGrammars.DerivationLaw.SizeLaw.ResidueCopyHeight
public import PricedGrammars.Skeleton.NodeSubtree
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The critical height, read on the derivations of a grammar

Let `Q` be a proper law on a skeleton and `R` a rule with positive finishing probability. The sizes
of `R` in the conditioned system of `Q` are the sizes of its derivations of positive probability. A
context filled with such a derivation gives a derivation that contains it, and a size of `R` passes
through a set of rules exactly when a derivation of that size, of positive probability, has a node
in the set. So, at a residue that occurs at `R`, the critical height of `R` is the greatest number
of critical classes of the conditioned system that one downward path of a derivation of positive
probability, of a size on that residue, meets.

## Main definitions

* `PricedGrammars.DerivationNodes.Node.rulesOnPath` — the rules on the path from the root to a node.
* `PricedGrammars.Skeleton.conditionedCriticalClassesOnPath` — the critical classes of the
  conditioned system met there.

## Main results

All at a proper law `Q` and a rule `R` with `q_R > 0`.

* `PricedGrammars.Skeleton.mem_sizes_conditionedSystem_iff` — the sizes are the sizes of the
  derivations of positive probability.
* `PricedGrammars.Skeleton.passesThrough_conditionedSystem_iff` — passing through a set of rules, on
  derivations.
* `PricedGrammars.Skeleton.isGreatest_criticalHeightAt_conditionedSystem` — the critical height at a
  residue that occurs at `R`, modulo a common multiple `D ≥ 1` of the size periods, on derivations.

## Modeling decisions

* A downward path is the path from the root to a node; the rules on it are the rules of the nodes
  between them, both ends included.
* The rule `R` is read in the conditioned system as `(R, i)` with `i : ZMod 1`, and a set `C` of
  rules as `Prod.fst ⁻¹' C`. A class of that system is counted through the set of its rules.
* `q_R > 0` cannot be dropped as the statements are written: in the conditioned system a rule that
  never finishes has the size `1` of its constant monomial, and no derivation of positive
  probability.

## Scope

* Classes are counted along one downward path; those met on different branches of a derivation are
  not added up.
* The critical classes here are those of the conditioned system; they are the critical classes of
  `M_Q` that finish surely by `PricedGrammars.Skeleton.isCriticalClass_conditionedSystem_iff`.

## Tags

derivation, node, context, critical class, critical height
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail PricedGrammars.DerivationNodes

noncomputable section

namespace PricedGrammars

namespace DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **rules on the path to a node**: the rules of the nodes from the root down to it, both ends
included. -/
def Node.rulesOnPath {R : V} {τ : G.Derivation R} (ν : Node τ) : Set V :=
  {S | S = ν.rule ∨ ∃ s ∈ ν.path, s.1.1 = S}

/-- The path to the root meets the rule of the root only. -/
theorem Node.mem_rulesOnPath_root {R S : V} (τ : G.Derivation R) :
    S ∈ (Node.root τ).rulesOnPath ↔ S = R := by
  simp [rulesOnPath, Node.path, Node.rule]

/-- The path to a node below the root meets the rule of the root and the rules of the path inside
the child. -/
theorem Node.mem_rulesOnPath_child {R S : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (U : V) (j : Fin (G.mult R p U))
    (ν : Node (ch U j)) :
    S ∈ (Node.child (ch := ch) U j ν).rulesOnPath ↔ S = R ∨ S ∈ ν.rulesOnPath := by
  simp only [rulesOnPath, Node.path, Node.rule, Set.mem_ofPred_eq, List.exists_mem_cons_iff]
  rw [or_left_comm, eq_comm (a := R)]

/-- The rule of the root is on every path. -/
theorem Node.root_mem_rulesOnPath {R : V} {τ : G.Derivation R} (ν : Node τ) :
    R ∈ ν.rulesOnPath := by
  cases ν with
  | root => exact (mem_rulesOnPath_root τ).2 rfl
  | child U j ν => exact (mem_rulesOnPath_child U j ν).2 (Or.inl rfl)

/-- A rule on the path to a node is the rule of some node. -/
theorem Node.exists_rule_eq_of_mem_rulesOnPath {R S : V} {τ : G.Derivation R} (ν : Node τ)
    (hS : S ∈ ν.rulesOnPath) : ∃ μ : Node τ, μ.rule = S := by
  induction ν with
  | root τ => exact ⟨.root τ, ((mem_rulesOnPath_root τ).1 hS).symm⟩
  | @child R p ch U j ν ih =>
    rcases (mem_rulesOnPath_child U j ν).1 hS with rfl | h
    · exact ⟨.root _, rfl⟩
    · obtain ⟨μ, hμ⟩ := ih h
      exact ⟨.child U j μ, hμ⟩

/-- The path to a node of a sub-derivation is part of the path to it in the derivation. -/
theorem Node.rulesOnPath_subset_graft {R : V} {τ : G.Derivation R} (ν : Node τ)
    (μ : Node ν.subtree) : μ.rulesOnPath ⊆ (ν.graft μ).rulesOnPath := by
  induction ν with
  | root τ => exact subset_rfl
  | @child R p ch U j ν ih =>
    exact fun S hS => (mem_rulesOnPath_child U j _).2 (Or.inr (ih μ hS))

/-- A path inside a derivation that is the sub-derivation at a node extends to a path from the
root. -/
theorem Node.exists_rulesOnPath_subset {R T : V} {τ : G.Derivation R} (ν : Node τ)
    {σ : G.Derivation T} (hT : ν.rule = T) (hσ : HEq ν.subtree σ) (μ : Node σ) :
    ∃ ν' : Node τ, μ.rulesOnPath ⊆ ν'.rulesOnPath := by
  subst hT
  obtain rfl := eq_of_heq hσ
  exact ⟨ν.graft μ, ν.rulesOnPath_subset_graft μ⟩

end DerivationNodes

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)

/-- The **critical classes of the conditioned system met by the path to a node**, each read as its
set of rules. Here `Q` is a proper law. -/
def conditionedCriticalClassesOnPath [DecidableEq V] {R : V} {τ : G.Derivation R} (ν : Node τ) :
    Set (Set V) :=
  {C | IsCriticalClass (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C) ∧
    ∃ S ∈ C, S ∈ ν.rulesOnPath}

include hQ

/-! ### The sizes and the monomials of the conditioned system -/

/-- A rule with a derivation of positive probability has positive finishing probability. Here `Q` is
a proper law. -/
theorem extinctionVector_pos_of_prob_pos {R : V} (τ : G.Derivation R) (hτ : 0 < τ.prob Q) :
    0 < G.extinctionVector Q R := by
  have h : DerivationLaw.nodeCount τ ∈ G.sizeSupport Q R := mem_sizeSupport_iff.2 ⟨τ, rfl, hτ⟩
  have h1 : 0 < G.strataSum Q R (DerivationLaw.nodeCount τ) 1 := h
  rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R 0, ENNReal.ofReal_pos] at h1
  exact pos_of_mul_pos_left h1 ((G.conditionedSystem Q hQ).treeCoeff_nonneg _ _)

/-- **The sizes of the conditioned system are the sizes of the derivations of positive
probability**, at a rule with `q_R > 0`. Here `Q` is a proper law. -/
theorem mem_sizes_conditionedSystem_iff {R : V} (hR : 0 < G.extinctionVector Q R) (i : ZMod 1)
    {n : ℕ} :
    n ∈ (G.conditionedSystem Q hQ).sizes (R, i) ↔
      ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q := by
  rw [← mem_sizeSupport_iff, MonotonePolySystem.mem_sizes]
  change _ ↔ 0 < G.strataSum Q R n 1
  rw [strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem hQ R i, ENNReal.ofReal_pos,
    mul_pos_iff_of_pos_left hR]

/-- The mass of a rule at the modulus `1` is its finishing probability. Here `Q` is a proper law. -/
theorem residueMass_offspringSystem_one (R : V) (i : ZMod 1) :
    (G.offspringSystem Q hQ.1).residueMass 1 R i = G.extinctionVector Q R := by
  rw [MonotonePolySystem.residueMass_one (isProbabilistic_offspringSystem hQ),
    extinctionProb_offspringSystem hQ]

/-- The slots of the monomial of the conditioned system above a production `p` are the references of
`p`, with the same rules. Here `Q` is a proper law. -/
theorem exists_slot_equiv_ref_conditionedSystem {R : V} {i : ZMod 1} (p : G.Production R)
    (α : (G.offspringSystem Q hQ.1).Slot R p → ZMod 1) (h : 1 + ∑ z, α z = i) :
    ∃ e : (G.conditionedSystem Q hQ).Slot (R, i) (some ⟨⟨p, α⟩, h⟩) ≃ Σ S : V, Fin (G.mult R p S),
      ∀ z, (e z).1 = z.1.1 := by
  have hx : ∀ x : V × ZMod 1,
      (G.conditionedSystem Q hQ).exponent (R, i) (some ⟨⟨p, α⟩, h⟩) x = G.mult R p x.1 := fun x =>
    MonotonePolySystem.exponent_residueCopy_one (F := G.offspringSystem Q hQ.1) R p α i h x.1 x.2
  refine ⟨((Equiv.sigmaCongrRight fun x => finCongr (hx x)).trans
    (Equiv.sigmaCongrLeft' (β := fun x : V × ZMod 1 => Fin (G.mult R p x.1))
      (Equiv.prodUnique V (ZMod 1)))), fun z => rfl⟩

/-- A monomial of the conditioned system of positive coefficient, at a rule with `q > 0` or with a
slot, lies above a production of positive probability; its slots are the references of that
production, and their rules have `q > 0`. Here `Q` is a proper law. -/
theorem exists_production_of_coeff_conditionedSystem_pos {x : V × ZMod 1}
    {k : (G.conditionedSystem Q hQ).Monomial x}
    (hk : 0 < (G.conditionedSystem Q hQ).coeff x k)
    (h : 0 < G.extinctionVector Q x.1 ∨ Nonempty ((G.conditionedSystem Q hQ).Slot x k)) :
    ∃ p : G.Production x.1, 0 < Q x.1 p ∧
      (∃ e : (G.conditionedSystem Q hQ).Slot x k ≃ Σ S : V, Fin (G.mult x.1 p S),
        ∀ z, (e z).1 = z.1.1) ∧
        ∀ S, 0 < G.mult x.1 p S → 0 < G.extinctionVector Q S := by
  obtain ⟨R, i⟩ := x
  have hm : 0 < (G.offspringSystem Q hQ.1).residueMass 1 R i := by
    rcases h with h | ⟨⟨_, j⟩⟩
    · rwa [residueMass_offspringSystem_one hQ]
    · refine ((G.offspringSystem Q hQ.1).residueMass_nonneg 1 R i).lt_of_ne' fun h0 => ?_
      obtain rfl :=
        (MonotonePolySystem.coeff_residueCopy_pos_iff_of_residueMass_eq_zero 1 h0 k).1 hk
      exact Fin.elim0 j
  obtain ⟨p, α, hα, rfl, hp, hs⟩ :=
    (MonotonePolySystem.coeff_residueCopy_pos_iff_of_residueMass_pos 1 hm k).1 hk
  refine ⟨p, hp, exists_slot_equiv_ref_conditionedSystem hQ p α hα, fun S hS => ?_⟩
  have := hs ⟨S, ⟨0, hS⟩⟩
  rwa [residueMass_offspringSystem_one hQ] at this

/-- A production of positive probability whose references are all to rules with `q > 0` gives a
monomial of the conditioned system of positive coefficient. Here `Q` is a proper law. -/
theorem exists_coeff_conditionedSystem_pos {R : V} (i : ZMod 1)
    {p : G.Production R} (hp : 0 < Q R p)
    (hs : ∀ S, 0 < G.mult R p S → 0 < G.extinctionVector Q S) :
    ∃ k : (G.conditionedSystem Q hQ).Monomial (R, i),
      0 < (G.conditionedSystem Q hQ).coeff (R, i) k ∧
      ∃ e : (G.conditionedSystem Q hQ).Slot (R, i) k ≃ Σ S : V, Fin (G.mult R p S),
        ∀ z, (e z).1 = z.1.1 := by
  refine ⟨some ⟨⟨p, fun _ => 0⟩, Subsingleton.elim _ _⟩, ?_,
    exists_slot_equiv_ref_conditionedSystem hQ p _ _⟩
  have hterm : 0 < Q R p * ∏ S, G.extinctionVector Q S ^ G.mult R p S := by
    refine mul_pos hp (Finset.prod_pos fun S _ => ?_)
    rcases Nat.eq_zero_or_pos (G.mult R p S) with h | h
    · simp [h]
    · exact pow_pos (hs S h) _
  have hR : 0 < G.extinctionVector Q R := by
    rw [extinctionVector_eq_sum hQ R]
    exact hterm.trans_le (Finset.single_le_sum (f := fun p : G.Production R =>
      Q R p * ∏ S, G.extinctionVector Q S ^ G.mult R p S) (fun q _ => mul_nonneg (hQ.1 R q)
        (Finset.prod_nonneg fun S _ => pow_nonneg (extinctionVector_nonneg_of_isProperLaw hQ S) _))
      (Finset.mem_univ p))
  rw [coeff_conditionedSystem hQ]
  exact div_pos hterm hR

/-- A derivation has positive probability exactly when its root production and every child do. Here
`Q` is a proper law. -/
theorem prob_node_pos_iff {R : V} (p : G.Production R)
    (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) :
    0 < (Derivation.node p ch).prob Q ↔ 0 < Q R p ∧ ∀ S j, 0 < (ch S j).prob Q := by
  have h0 : ∀ {S : V} (σ : G.Derivation S), 0 ≤ σ.prob Q := fun σ => σ.prob_nonneg hQ.1
  rw [Derivation.prob_node]
  constructor
  · intro h
    have h1 := pos_of_mul_pos_left h (Finset.prod_nonneg fun c _ => h0 _)
    have h2 := pos_of_mul_pos_right h (hQ.1 _ p)
    exact ⟨h1, fun S j => (h0 _).lt_of_ne' (Finset.prod_ne_zero_iff.1 h2.ne' ⟨S, j⟩
      (Finset.mem_univ _))⟩
  · exact fun h => mul_pos h.1 (Finset.prod_pos fun c _ => h.2 c.1 c.2)

/-! ### Contexts -/

/-- A context of the conditioned system, of any size, leads from a rule with `q > 0` to such a rule.
Here `Q` is a proper law. -/
theorem extinctionVector_pos_of_isContextSize {x y : V × ZMod 1} {t : ℕ}
    (ht : (G.conditionedSystem Q hQ).IsContextSize x y t) (hx : 0 < G.extinctionVector Q x.1) :
    0 < G.extinctionVector Q y.1 := by
  induction ht with
  | refl x => exact hx
  | @step x y k hk z₀ m hm _ ih =>
    obtain ⟨p, -, ⟨e, he⟩, hs⟩ := exists_production_of_coeff_conditionedSystem_pos hQ hk (Or.inl hx)
    exact ih (hs _ (he z₀ ▸ (e z₀).2.pos))

/-- **Filling a context**, at the pairs of the conditioned system: a context of size `t` from `x` to
`y` and a derivation `σ` from the rule of `y` of positive probability give a derivation from the
rule of `x` of positive probability and of size `t + |σ|` with `σ` as the sub-derivation at a node.
Here `Q` is a proper law. -/
theorem exists_derivation_of_isContextSize_aux {x y : V × ZMod 1} {t : ℕ}
    (ht : (G.conditionedSystem Q hQ).IsContextSize x y t) (σ : G.Derivation y.1)
      (hσ : 0 < σ.prob Q) :
    ∃ τ : G.Derivation x.1, 0 < τ.prob Q ∧
      DerivationLaw.nodeCount τ = t + DerivationLaw.nodeCount σ ∧
        ∃ ν : Node τ, ν.rule = y.1 ∧ HEq ν.subtree σ := by
  classical
  induction ht with
  | refl x => exact ⟨σ, hσ, by simp, .root σ, rfl, HEq.rfl⟩
  | @step x y k hk z₀ m hm _ ih =>
    obtain ⟨p, hp, ⟨e, he⟩, hs⟩ :=
      exists_production_of_coeff_conditionedSystem_pos hQ hk (Or.inr ⟨z₀⟩)
    have key : ∀ z : (G.conditionedSystem Q hQ).Slot x k, ∃ τ : G.Derivation (e z).1, 0 < τ.prob Q ∧
        DerivationLaw.nodeCount τ =
          m z + (if z = z₀ then DerivationLaw.nodeCount σ else 0) ∧
        (z = z₀ → ∃ ν : Node τ, ν.rule = y.1 ∧ HEq ν.subtree σ) := by
      intro z
      have hz : 0 < G.extinctionVector Q z.1.1 := hs _ (he z ▸ (e z).2.pos)
      rw [he z]
      by_cases h : z = z₀
      · subst h
        obtain ⟨τ, h1, h2, h3⟩ := ih σ hσ
        exact ⟨τ, h1, by simpa using h2, fun _ => h3⟩
      · obtain ⟨τ, h1, h2⟩ := (mem_sizes_conditionedSystem_iff hQ hz z.1.2).1 (hm z h)
        exact ⟨τ, h2, by simpa [h] using h1, fun h' => absurd h' h⟩
    have key' : ∀ c : Σ S : V, Fin (G.mult x.1 p S), ∃ τ : G.Derivation c.1, 0 < τ.prob Q ∧
        DerivationLaw.nodeCount τ =
          m (e.symm c) + (if e.symm c = z₀ then DerivationLaw.nodeCount σ else 0) ∧
        (e.symm c = z₀ → ∃ ν : Node τ, ν.rule = y.1 ∧ HEq ν.subtree σ) := fun c => by
      obtain ⟨z, rfl⟩ := e.surjective c
      simpa only [Equiv.symm_apply_apply] using key z
    choose D h1 h2 h3 using key'
    obtain ⟨ν, hν, hν'⟩ := h3 (e z₀) (e.symm_apply_apply z₀)
    refine ⟨.node p fun S j => D ⟨S, j⟩, (prob_node_pos_iff hQ _ _).2 ⟨hp, fun S j => h1 _⟩, ?_,
      .child (ch := fun S j => D ⟨S, j⟩) (e z₀).1 (e z₀).2 ν, hν, hν'⟩
    rw [DerivationLaw.nodeCount_node, Finset.sum_congr rfl fun c _ => h2 c,
      Equiv.sum_comp e.symm fun z => m z + (if z = z₀ then DerivationLaw.nodeCount σ else 0),
      Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ z₀), add_assoc]

/-- **Filling a context.** If `t` is the size of a context of the conditioned system from `R` to `T`
and `σ` a derivation from `T` of positive probability, some derivation from `R` of positive
probability and of size `t + |σ|` contains `σ` as the sub-derivation at a node. Here `Q` is a proper
law. -/
theorem exists_derivation_of_isContextSize {R T : V} {i i' : ZMod 1} {t : ℕ}
    (ht : (G.conditionedSystem Q hQ).IsContextSize (R, i) (T, i') t) (σ : G.Derivation T)
    (hσ : 0 < σ.prob Q) :
    ∃ τ : G.Derivation R, 0 < τ.prob Q ∧
      DerivationLaw.nodeCount τ = t + DerivationLaw.nodeCount σ ∧
        ∃ ν : Node τ, ν.rule = T ∧ HEq ν.subtree σ :=
  exists_derivation_of_isContextSize_aux hQ ht σ hσ

/-- If the size of one child of a derivation of positive probability passes through a set of rules,
so does the size of the derivation. Here `Q` is a proper law. -/
theorem passesThrough_conditionedSystem_node {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (hτ : 0 < (Derivation.node p ch).prob Q)
    {E : Set (V × ZMod 1)} (i : ZMod 1) (U : V) (j : Fin (G.mult R p U))
    (h : ∀ i', (G.conditionedSystem Q hQ).PassesThrough E (U, i')
      (DerivationLaw.nodeCount (ch U j))) :
    (G.conditionedSystem Q hQ).PassesThrough E (R, i)
      (DerivationLaw.nodeCount (Derivation.node p ch)) := by
  classical
  obtain ⟨hp, hch⟩ := (prob_node_pos_iff hQ p ch).1 hτ
  obtain ⟨k, hk, e, he⟩ :=
    exists_coeff_conditionedSystem_pos hQ i
    hp fun S hS => extinctionVector_pos_of_prob_pos hQ _ (hch S ⟨0, hS⟩)
  set f : (Σ S : V, Fin (G.mult R p S)) → ℕ := fun c => DerivationLaw.nodeCount (ch c.1 c.2) with hf
  obtain ⟨z₀, hz₀⟩ := e.surjective ⟨U, j⟩
  have hU : z₀.1 = (U, z₀.1.2) := Prod.ext (by rw [← he z₀, hz₀]) rfl
  obtain ⟨T, hT, t, ht, n', hn', hn⟩ := h z₀.1.2
  rw [← hU] at ht
  have hfz : f (e z₀) = t + n' := by rw [hz₀]; exact hn
  refine ⟨T, hT, _, .step k hk z₀ (Function.update (fun z => f (e z)) z₀ t) (fun z hz => ?_)
    (by simpa using ht), n', hn', ?_⟩
  · have h1 : ∀ c : Σ S : V, Fin (G.mult R p S),
      f c ∈ (G.conditionedSystem Q hQ).sizes (c.1, z.1.2) :=
      fun c => (mem_sizes_conditionedSystem_iff hQ
        (extinctionVector_pos_of_prob_pos hQ _ (hch c.1 c.2)) _).2
        ⟨_, rfl, hch c.1 c.2⟩
    have h2 := h1 (e z)
    rw [he z] at h2
    simpa [hz] using h2
  · rw [DerivationLaw.nodeCount_node]
    have h1 : ∀ z, f (e z) =
        Function.update (fun z => f (e z)) z₀ t z + (if z = z₀ then n' else 0) := fun z => by
      by_cases hz : z = z₀
      · simp [hz, hfz]
      · simp [hz]
    change 1 + ∑ c, f c = _
    rw [← Equiv.sum_comp e f, Finset.sum_congr rfl fun z _ => h1 z, Finset.sum_add_distrib,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ z₀), add_assoc]

/-- **Passing through a set of rules, on derivations.** At a rule `R` with `q_R > 0` a size `n` of
the conditioned system passes through a set `C` of rules exactly when some derivation from `R` of
size `n` and of positive probability has a node whose rule is in `C`. Here `Q` is a proper law. -/
theorem passesThrough_conditionedSystem_iff {R : V} (hR : 0 < G.extinctionVector Q R) (i : ZMod 1)
    (C : Set V) {n : ℕ} :
    (G.conditionedSystem Q hQ).PassesThrough (Prod.fst ⁻¹' C) (R, i) n ↔
      ∃ τ : G.Derivation R, DerivationLaw.nodeCount τ = n ∧ 0 < τ.prob Q ∧
        ∃ ν : Node τ, ν.rule ∈ C := by
  constructor
  · rintro ⟨T, hT, t, ht, n', hn', rfl⟩
    obtain ⟨σ, rfl, hσ⟩ := (mem_sizes_conditionedSystem_iff hQ
      (extinctionVector_pos_of_isContextSize hQ ht hR) T.2).1 hn'
    obtain ⟨τ, h1, h2, ν, hν, -⟩ := exists_derivation_of_isContextSize hQ ht σ hσ
    exact ⟨τ, h2, h1, ν, hν ▸ hT⟩
  · rintro ⟨τ, rfl, hτ, ν, hν⟩
    clear hR
    induction ν generalizing i with
    | @root R τ =>
      exact ⟨(R, i), hν, 0, .refl _, _, (mem_sizes_conditionedSystem_iff hQ
        (extinctionVector_pos_of_prob_pos hQ τ hτ) i).2 ⟨τ, rfl, hτ⟩, (zero_add _).symm⟩
    | @child R p ch U j ν ih =>
      exact passesThrough_conditionedSystem_node hQ hτ i U j fun i' =>
        ih i' (((prob_node_pos_iff hQ p ch).1 hτ).2 U j) hν

/-! ### At most the height -/

/-- In a derivation of positive probability the rule of the root refers, in the conditioned system,
to the rule of every child. Here `Q` is a proper law. -/
theorem meanMatrix_conditionedSystem_pos_of_child {R : V} {p : G.Production R}
    {ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S} (hτ : 0 < (Derivation.node p ch).prob Q)
    (i i' : ZMod 1) (U : V) (j : Fin (G.mult R p U)) :
    0 < (G.conditionedSystem Q hQ).meanMatrix (R, i) (U, i') := by
  obtain ⟨hp, hch⟩ := (prob_node_pos_iff hQ p ch).1 hτ
  obtain ⟨k, hk, e, he⟩ :=
    exists_coeff_conditionedSystem_pos hQ i
    hp fun S hS => extinctionVector_pos_of_prob_pos hQ _ (hch S ⟨0, hS⟩)
  obtain ⟨z₀, hz₀⟩ := e.surjective ⟨U, j⟩
  have hU : z₀.1 = (U, i') := Prod.ext (by rw [← he z₀, hz₀]) (Subsingleton.elim _ _)
  exact hU ▸ ((G.conditionedSystem Q hQ).meanMatrix_pos_iff (R, i) z₀.1).2 ⟨k, hk, z₀.2.pos⟩

variable [DecidableEq V]

/-- In a derivation of positive probability the rule of the root is, or reaches in the conditioned
system, every rule on a path from the root. Here `Q` is a proper law. -/
theorem eq_or_reachable_of_mem_rulesOnPath (i : ZMod 1) {R S : V} {τ : G.Derivation R}
    (hτ : 0 < τ.prob Q) (ν : Node τ) (hS : S ∈ ν.rulesOnPath) :
    S = R ∨ Reachable (G.conditionedSystem Q hQ).meanMatrix (R, i) (S, i) := by
  induction ν with
  | root τ => exact Or.inl ((Node.mem_rulesOnPath_root τ).1 hS)
  | @child R p ch U j ν ih =>
    rcases (Node.mem_rulesOnPath_child U j ν).1 hS with h | h
    · exact Or.inl h
    · have h1 := reachable_of_apply_pos (meanMatrix_conditionedSystem_pos_of_child hQ hτ i i U j)
      rcases ih (((prob_node_pos_iff hQ p ch).1 hτ).2 U j) h with rfl | h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans (G.conditionedSystem Q hQ).meanMatrix_nonneg h2)

/-- Of two different rules on one downward path of a derivation of positive probability, one reaches
the other in the conditioned system. Here `Q` is a proper law. -/
theorem reachable_or_reachable_of_mem_rulesOnPath (i : ZMod 1) {R S S' : V} {τ : G.Derivation R}
    (hτ : 0 < τ.prob Q) (ν : Node τ) (hS : S ∈ ν.rulesOnPath) (hS' : S' ∈ ν.rulesOnPath)
    (hne : S ≠ S') : Reachable (G.conditionedSystem Q hQ).meanMatrix (S, i) (S', i) ∨
      Reachable (G.conditionedSystem Q hQ).meanMatrix (S', i) (S, i) := by
  induction ν with
  | root τ =>
    exact absurd (((Node.mem_rulesOnPath_root τ).1 hS).trans
      ((Node.mem_rulesOnPath_root τ).1 hS').symm) hne
  | @child R p ch U j ν ih =>
    have h1 := eq_or_reachable_of_mem_rulesOnPath hQ i hτ _ hS
    have h2 := eq_or_reachable_of_mem_rulesOnPath hQ i hτ _ hS'
    rcases (Node.mem_rulesOnPath_child U j ν).1 hS with rfl | h
    · exact Or.inl (h2.resolve_left hne.symm)
    rcases (Node.mem_rulesOnPath_child U j ν).1 hS' with rfl | h'
    · exact Or.inr (h1.resolve_left hne)
    · exact ih (((prob_node_pos_iff hQ p ch).1 hτ).2 U j) h h'

/-- Two different critical classes met by one downward path of a derivation of positive probability
have different heights. Here `Q` is a proper law. -/
theorem injOn_classHeight_conditionedCriticalClassesOnPath {R : V} {τ : G.Derivation R}
    (hτ : 0 < τ.prob Q)
    (ν : Node τ) :
    Set.InjOn (fun C : Set V => classHeight (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C))
      (conditionedCriticalClassesOnPath hQ ν) := by
  rintro C ⟨hC, S, hS, hSν⟩ C' ⟨hC', S', hS', hSν'⟩ hh
  by_contra hne
  have hM := (G.conditionedSystem Q hQ).meanMatrix_nonneg
  have hne' : (Prod.fst ⁻¹' C : Set (V × ZMod 1)) ≠ Prod.fst ⁻¹' C' := fun h =>
    hne (Prod.fst_surjective.preimage_injective h)
  have hSS : S ≠ S' := by
    rintro rfl
    exact hne' (IsClass.eq_of_mem hC.1 hC'.1 (show (S, (0 : ZMod 1)) ∈ _ from hS) hS')
  rcases reachable_or_reachable_of_mem_rulesOnPath hQ 0 hτ ν hSν hSν' hSS with h | h
  · exact (classHeight_lt_of_classAbove hM hC hC' ⟨hne', _, hS, _, hS', h⟩).ne' hh
  · exact (classHeight_lt_of_classAbove hM hC' hC ⟨hne'.symm, _, hS', _, hS, h⟩).ne hh

/-- Along a downward path of a derivation of positive probability from `R`, `q_R > 0`, at most as
many critical classes of the conditioned system are met as the critical height of `R` at the residue
of the size modulo `D`. Here `Q` is a proper law. -/
theorem ncard_conditionedCriticalClassesOnPath_le {R : V} (hR : 0 < G.extinctionVector Q R)
    (i : ZMod 1)
    (D : ℕ) (τ : G.Derivation R) (hτ : 0 < τ.prob Q) (ν : Node τ) :
    (conditionedCriticalClassesOnPath hQ ν).ncard ≤
      (G.conditionedSystem Q hQ).criticalHeightAt D (R, i)
        (DerivationLaw.nodeCount τ : ZMod D) := by
  classical
  set κ := (G.conditionedSystem Q hQ).criticalHeightAt D (R, i)
    (DerivationLaw.nodeCount τ : ZMod D) with hκ
  refine (Set.ncard_le_ncard_of_injOn (t := Set.Icc 1 κ) _ ?_
    (injOn_classHeight_conditionedCriticalClassesOnPath hQ hτ ν) (Set.finite_Icc _ _)).trans ?_
  · rintro C ⟨hC, S, hS, hSν⟩
    obtain ⟨μ, rfl⟩ := ν.exists_rule_eq_of_mem_rulesOnPath hSν
    refine ⟨one_le_classHeight (G.conditionedSystem Q hQ).meanMatrix_nonneg hC, ?_⟩
    exact Finset.le_sup (f := classHeight (G.conditionedSystem Q hQ).meanMatrix)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hC, _, rfl,
        (passesThrough_conditionedSystem_iff hQ hR i C).2 ⟨τ, rfl, hτ, μ, hS⟩⟩)
  · rw [Set.ncard_eq_toFinset_card']
    simp

/-! ### The height is attained -/

/-- In the conditioned system let `T` be a rule of a critical class whose size period divides
`D ≥ 1`, and `T'` a rule reached from `T`. For sizes `n` of `T` and `n'` of `T'` there is a context
from `T` to `T'` of a size `t` with `t + n' ≡ n (mod D)`. Here `Q` is a proper law. -/
theorem exists_isContextSize_natCast_eq {D : ℕ} [NeZero D] {C : Set (V × ZMod 1)}
    (hC : IsCriticalClass (G.conditionedSystem Q hQ).meanMatrix C)
    (hd : (G.conditionedSystem Q hQ).classSizePeriod C ∣ D) {T T' : V × ZMod 1} (hT : T ∈ C)
    (hTT' : Reachable (G.conditionedSystem Q hQ).meanMatrix T T') {n n' : ℕ}
    (hn : n ∈ (G.conditionedSystem Q hQ).sizes T) (hn' : n' ∈ (G.conditionedSystem Q hQ).sizes T') :
    ∃ t, (G.conditionedSystem Q hQ).IsContextSize T T' t ∧ ((t + n' : ℕ) : ZMod D) = n := by
  have hF := leastSolution_conditionedSystem hQ
  obtain ⟨s, hs⟩ := (MonotonePolySystem.reachable_iff_exists_isStrictContextSize hF).1 hTT'
  obtain ⟨N, -, hN⟩ := MonotonePolySystem.exists_forall_dvd_isStrictContextSize hF hC hT
  have h1 := MonotonePolySystem.modEq_classSizePeriod_of_mem_sizes hF hC.1
    (subset_amplified _ C hT) hn (hs.isContextSize.add_mem_sizes hn')
  have hD : 1 ≤ D := NeZero.pos D
  set a := N + (s + n') with ha
  have h2 : a ≤ D * a := Nat.le_mul_of_pos_left a hD
  have h3 : (G.conditionedSystem Q hQ).classSizePeriod C ∣ n + D * a - (s + n') := by
    refine (Nat.modEq_iff_dvd' (by omega)).1 (h1.symm.trans ?_)
    exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using hd.mul_right a)
  refine ⟨n + D * a - (s + n') + s, ((hN _ (by omega) h3).add hs.isContextSize).isContextSize, ?_⟩
  rw [show n + D * a - (s + n') + s + n' = n + D * a by omega]
  simp

/-- Let `D ≥ 1` be a common multiple of the size periods of the conditioned system, `T` a rule of
the first class of a chain of critical classes and `n` a size of `T`. Some derivation from `T` of
positive probability and of a size `≡ n (mod D)` has a downward path that meets every class of the
chain. Here `Q` is a proper law. -/
theorem exists_derivation_of_isClassChain {D : ℕ} [NeZero D]
    (hD : (G.conditionedSystem Q hQ).IsSizePeriodMultiple D) (ℓ : ℕ) :
    ∀ {C : Set (V × ZMod 1)} {c : ℕ → Set (V × ZMod 1)},
      IsClassChain (G.conditionedSystem Q hQ).meanMatrix C (ℓ + 1) c → ∀ {T : V × ZMod 1}, T ∈ C →
        ∀ {n : ℕ}, n ∈ (G.conditionedSystem Q hQ).sizes T →
          ∃ τ : G.Derivation T.1, 0 < τ.prob Q ∧ (DerivationLaw.nodeCount τ : ZMod D) = n ∧
            ∃ ν : Node τ, ∀ a ≤ ℓ, ∃ S ∈ c a, S.1 ∈ ν.rulesOnPath := by
  have hpos : ∀ {E : Set (V × ZMod 1)}, IsCriticalClass (G.conditionedSystem Q hQ).meanMatrix E →
      ∀ x ∈ E, 0 < G.extinctionVector Q x.1 := fun {E} hE x hx => by
    obtain ⟨C, rfl⟩ := Set.exists_eq_preimage_fst_zmod_one E
    exact (((isCriticalClass_conditionedSystem_iff hQ).1 hE).2 x.1 hx).symm ▸ one_pos
  induction ℓ with
  | zero =>
    rintro C c ⟨rfl, hc, -⟩ T hT n hn
    obtain ⟨τ, rfl, hτ⟩ := (mem_sizes_conditionedSystem_iff hQ (hpos (hc 0 one_pos) T hT) T.2).1 hn
    refine ⟨τ, hτ, rfl, .root τ, fun a ha => ?_⟩
    obtain rfl := Nat.le_zero.1 ha
    exact ⟨T, hT, Node.root_mem_rulesOnPath _⟩
  | succ ℓ ih =>
    rintro C c ⟨rfl, hc, hab⟩ T hT n hn
    have hc0 := hc 0 (by omega)
    have hc1 := hc 1 (by omega)
    obtain ⟨T', hT'⟩ := hc1.1.nonempty
    obtain ⟨n', hn'⟩ := MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) T'
    obtain ⟨t, ht, htn⟩ := exists_isContextSize_natCast_eq hQ hc0 (hD _ hc0) hT
      ((hab 0 (by omega)).reachable (G.conditionedSystem Q hQ).meanMatrix_nonneg hc0.1 hc1.1 hT hT')
        hn hn'
    obtain ⟨σ, hσ, hσn, μ, hμ⟩ := ih (C := c 1) (c := fun a => c (a + 1))
      ⟨rfl, fun a ha => hc _ (by omega), fun a ha => hab _ (by omega)⟩ hT' hn'
    obtain ⟨τ, hτ, hτn, ν, hν, hν'⟩ := exists_derivation_of_isContextSize hQ ht σ hσ
    obtain ⟨ν', hsub⟩ := ν.exists_rulesOnPath_subset hν hν' μ
    refine ⟨τ, hτ, ?_, ν', ?_⟩
    · rw [hτn, ← htn]
      push_cast
      rw [hσn]
    · rintro (_ | a) ha
      · exact ⟨T, hT, Node.root_mem_rulesOnPath _⟩
      · obtain ⟨S, hS, hSμ⟩ := hμ a (by omega)
        exact ⟨S, hS, hsub hSμ⟩

/-- A downward path that meets every class of a chain of `ℓ` critical classes of the conditioned
system meets at least `ℓ` critical classes. Here `Q` is a proper law. -/
theorem le_ncard_conditionedCriticalClassesOnPath {R : V} {τ : G.Derivation R} (ν : Node τ)
    {C : Set (V × ZMod 1)} {ℓ : ℕ} {c : ℕ → Set (V × ZMod 1)}
    (hc : IsClassChain (G.conditionedSystem Q hQ).meanMatrix C ℓ c)
    (h : ∀ a < ℓ, ∃ S ∈ c a, S.1 ∈ ν.rulesOnPath) :
    ℓ ≤ (conditionedCriticalClassesOnPath hQ ν).ncard := by
  have hM := (G.conditionedSystem Q hQ).meanMatrix_nonneg
  choose B hB using fun a => Set.exists_eq_preimage_fst_zmod_one (c a)
  have hlt : ∀ {a b : ℕ}, a < b → b < ℓ → classHeight (G.conditionedSystem Q hQ).meanMatrix (c b) <
      classHeight (G.conditionedSystem Q hQ).meanMatrix (c a) := fun {a b} hab hb => by
    induction b, hab using Nat.le_induction with
    | base =>
      exact classHeight_lt_of_classAbove hM (hc.2.1 a (by omega)) (hc.2.1 _ hb) (hc.2.2 a hb)
    | succ b _ ih =>
      exact (classHeight_lt_of_classAbove hM (hc.2.1 b (by omega)) (hc.2.1 _ hb)
        (hc.2.2 b hb)).trans (ih (by omega))
  have hne : ∀ {a b : ℕ}, a < b → b < ℓ → B a ≠ B b := fun hab hb h' =>
    (hlt hab hb).ne (by rw [hB, hB, h'])
  have hinj : Set.InjOn B (Set.Iio ℓ) := fun a ha b hb hab => by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (hne h1 hb)
    · exact h1
    · exact absurd hab.symm (hne h1 ha)
  have hsub : B '' Set.Iio ℓ ⊆ conditionedCriticalClassesOnPath hQ ν := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨S, hS, hSν⟩ := h a ha
    refine ⟨hB a ▸ hc.2.1 a ha, S.1, ?_, hSν⟩
    rw [hB a] at hS
    exact hS
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rwa [hinj.ncard_image, Set.ncard_eq_toFinset_card', Set.toFinset_Iio,
    Nat.card_Iio] at this

/-- Let `q_R > 0` and let `D ≥ 1` be a common multiple of the size periods of the conditioned
system. On a residue modulo `D` that occurs at `R` some derivation from `R` of positive probability
has a downward path that meets at least as many critical classes of the conditioned system as the
critical height of `R` at the residue. Here `Q` is a proper law. -/
theorem exists_criticalHeightAt_le_ncard {R : V} (hR : 0 < G.extinctionVector Q R) (i : ZMod 1)
    {D : ℕ} [NeZero D] (hD : (G.conditionedSystem Q hQ).IsSizePeriodMultiple D) {j : ZMod D}
    (hj : 0 < (G.conditionedSystem Q hQ).residueMass D (R, i) j) :
    ∃ τ : G.Derivation R, 0 < τ.prob Q ∧ (DerivationLaw.nodeCount τ : ZMod D) = j ∧
      ∃ ν : Node τ, (G.conditionedSystem Q hQ).criticalHeightAt D (R, i) j ≤
        (conditionedCriticalClassesOnPath hQ ν).ncard := by
  classical
  have hF := leastSolution_conditionedSystem hQ
  rcases Nat.eq_zero_or_pos ((G.conditionedSystem Q hQ).criticalHeightAt D (R, i) j) with h0 | h0
  · obtain ⟨n, hn, rfl⟩ := (MonotonePolySystem.residueMass_pos_iff
      (MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one _ hF)).1 hj
    obtain ⟨τ, rfl, hτ⟩ := (mem_sizes_conditionedSystem_iff hQ hR i).1 hn
    exact ⟨τ, hτ, rfl, .root τ, h0.le.trans (Nat.zero_le _)⟩
  have hne : (Finset.univ.filter fun C => IsCriticalClass (G.conditionedSystem Q hQ).meanMatrix C ∧
      ∃ n : ℕ, (n : ZMod D) = j ∧
        (G.conditionedSystem Q hQ).PassesThrough C (R, i) n).Nonempty := by
    refine Finset.nonempty_iff_ne_empty.2 fun h => ?_
    rw [MonotonePolySystem.criticalHeightAt, h] at h0
    exact absurd h0 (by simp)
  obtain ⟨C, hC, hκ⟩ :=
    Finset.exists_mem_eq_sup _ hne (classHeight (G.conditionedSystem Q hQ).meanMatrix)
  change (G.conditionedSystem Q hQ).criticalHeightAt D (R, i) j = _ at hκ
  obtain ⟨-, hC, n, hn, T, hT, t, ht, n', hn', rfl⟩ := Finset.mem_filter.1 hC
  obtain ⟨c, hc⟩ := exists_isClassChain (G.conditionedSystem Q hQ).meanMatrix_nonneg C
  rw [← hκ] at hc
  obtain ⟨ℓ, hℓ⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [hℓ] at hc ⊢
  obtain ⟨σ, hσ, hσn, μ, hμ⟩ := exists_derivation_of_isClassChain hQ hD ℓ hc hT hn'
  obtain ⟨τ, hτ, hτn, ν, hν, hν'⟩ := exists_derivation_of_isContextSize hQ ht σ hσ
  obtain ⟨ν', hsub⟩ := ν.exists_rulesOnPath_subset hν hν' μ
  refine ⟨τ, hτ, ?_, ν', le_ncard_conditionedCriticalClassesOnPath hQ ν' hc fun a ha => ?_⟩
  · rw [hτn, ← hn]
    push_cast
    rw [hσn]
  · obtain ⟨S, hS, hSμ⟩ := hμ a (Nat.lt_succ_iff.1 ha)
    exact ⟨S, hS, hsub hSμ⟩

/-- **The critical height at a residue, on derivations.** Let `q_R > 0`, let `D ≥ 1` be a common
multiple of the size periods of the conditioned system and `j` a residue modulo `D` that some size
of `R` has. Then the critical height of `R` at `j` is the greatest number of critical classes of the
conditioned system met by one downward path of one derivation from `R` of positive probability and
size `≡ j (mod D)`. Here `Q` is a proper law. -/
theorem isGreatest_criticalHeightAt_conditionedSystem {R : V} (hR : 0 < G.extinctionVector Q R)
    (i : ZMod 1)
    {D : ℕ} [NeZero D] (hD : (G.conditionedSystem Q hQ).IsSizePeriodMultiple D) {j : ZMod D}
    (hj : 0 < (G.conditionedSystem Q hQ).residueMass D (R, i) j) :
    IsGreatest {ℓ : ℕ | ∃ τ : G.Derivation R, 0 < τ.prob Q ∧
        (DerivationLaw.nodeCount τ : ZMod D) = j ∧
          ∃ ν : Node τ, (conditionedCriticalClassesOnPath hQ ν).ncard = ℓ}
      ((G.conditionedSystem Q hQ).criticalHeightAt D (R, i) j) := by
  constructor
  · obtain ⟨τ, hτ, rfl, ν, hν⟩ := exists_criticalHeightAt_le_ncard hQ hR i hD hj
    exact ⟨τ, hτ, rfl, ν, (ncard_conditionedCriticalClassesOnPath_le hQ hR i D τ hτ ν).antisymm hν⟩
  · rintro _ ⟨τ, hτ, rfl, ν, rfl⟩
    exact ncard_conditionedCriticalClassesOnPath_le hQ hR i D τ hτ ν

end Skeleton

end PricedGrammars
