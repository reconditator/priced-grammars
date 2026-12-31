/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Pricing.DoubleStayExitWitness
public import PricedGrammars.StructureChange.WindowAtOwnOdds
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.DownClosureSize

/-!
# Witness: a window at the caller's own odds on the binary component

On the binary component `A → ⟨A⟩⟨A⟩ | a` (`DiversityDivergence.doubleStayExitGraph`, a one-rule
branching cyclic component) take the caller's table `(1/2, 1/2)`, which is critical, and the
parameter `x = 4/5`. The size transform there is
`Z = 1/2`, so a derivation of `n` nodes has likelihood `2·(2/5)^n` under the size-tilt rows. These
rows (the recast table at `4/5`) are the pricing output of a share vector at the unit charge. On the
window `[1, 5]` of the node counter of cap `6`, the regular mixture of that pricing output at the
window factor `(5/4)^{k+1}` gives the derivations of sizes `1`, `3`, `5` — one, one and two binary
trees — the caller's odds: the masses `8/11`, `2/11` and `1/22` each, against the window mass
`W = 1/2 + 1/8 + 2/32 = 11/16`, and `0` elsewhere.

## Main definitions

* `WindowOwnOddsWitness.exitDeriv`, `WindowOwnOddsWitness.stayDeriv` — the exit derivation and the
  stay node over two subtrees.
* `WindowOwnOddsWitness.deriv3`, `WindowOwnOddsWitness.deriv5L`, `WindowOwnOddsWitness.deriv5R` —
  the derivations of three and five nodes.

## Main results

* `WindowOwnOddsWitness.sizeTransform_half` — the size transform of the half table at `4/5` is
  `1/2`.
* `WindowOwnOddsWitness.exists_chart_unitCharge_eq_sizeTiltRows_half` — a share vector prices, at
  the unit charge, to the size-tilt rows of the half table at `4/5`.
* `WindowOwnOddsWitness.eq_exitDeriv`, `WindowOwnOddsWitness.eq_deriv3`,
  `WindowOwnOddsWitness.eq_deriv5`, `WindowOwnOddsWitness.odd_nodeCount` — the derivations of at
  most five nodes, and every derivation has an odd number of nodes.
* `WindowOwnOddsWitness.windowTableSum_half` — the window mass `11/16`.
* `WindowOwnOddsWitness.window_own_odds_witness` — the masses of the window law and of the
  pricing output, at every admissible charge and share vector pricing to the size-tilt rows.

## Modeling decisions

* The grammar is the binary component `DiversityDivergence.doubleStayExitGraph` on rule type `Fin
  1`; production `0` is the stay with two occurrences of the rule, production `1` the exit. The
  caller's table is the constant `1/2`.
* The window objects are those of `PricedGrammars.StructureChange.WindowAtOwnOdds` at
  `J = 6`, `a = 1`, `b = 5`. Masses are exact values in `[0, ∞]`.

## Scope

This is one witness grammar at one table, one parameter `x` and one window; it illustrates the
general window law and proves nothing beyond these values. The unit charge is the only charge at
which the existence of the pricing is shown here.

## Tags

witness, branching component, size window, regular mixture
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace WindowOwnOddsWitness

open Skeleton BranchingGap DerivationLaw DiversityDivergence

/-- **The size transform of the half table at `4/5`** on the binary component `A → ⟨A⟩⟨A⟩ | a` is
`1/2`: the least root of `z = (2/5)(z² + 1)`. -/
theorem sizeTransform_half (R : Fin 1) :
    sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) R = ENNReal.ofReal (1 / 2) := by
  have hQ : ∀ (R : Fin 1) (p : doubleStayExitGraph.Production R), (0 : ℝ) ≤ 1 / 2 :=
    fun _ _ => by norm_num
  have hle : ∀ R, sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) R ≤
      ENNReal.ofReal (1 / 2) := by
    refine sizeTransform_le_of_supersolution _ hQ (by norm_num) fun R => ?_
    change ∑ p : Fin 2, _ ≤ _
    simp only [Fin.sum_univ_two, Fin.prod_univ_one]
    norm_num
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  obtain rfl : R = 0 := Subsingleton.elim _ _
  have hnode := sizeTransform_node hQ (4 / 5) 0
  change _ = ∑ p : Fin 2, _ at hnode
  simp only [Fin.sum_univ_two, Fin.prod_univ_one] at hnode
  norm_num at hnode
  have hfin : sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 0)
  set t := (sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) 0).toReal with ht
  have hZt : sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) 0 = ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal hfin).symm
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hle0 := hle 0
  rw [hZt] at hnode hle0 ⊢
  rw [← ENNReal.ofReal_pow ht0, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_eq_ofReal_iff ht0 (by positivity)] at hnode
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle0
  congr 1
  nlinarith

/-- **The binary component is preconditioned at its one rule.** -/
theorem doubleStayExitGraph_isPreconditioned : doubleStayExitGraph.IsPreconditioned 0 := by
  intro R
  obtain rfl : R = 0 := Subsingleton.elim _ _
  exact CountFlow.UsedReaches.refl

/-- **The counting series of the binary component is finite at `1/2`**, so its radius of convergence
(`sizeWall` at the unit charge) is at least `1/2`. -/
theorem half_le_sizeWall_unitCharge :
    ENNReal.ofReal (1 / 2) ≤ doubleStayExitGraph.sizeWall doubleStayExitGraph.unitCharge 0 := by
  refine ofReal_le_sizeWall (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
  refine sizeTransform_le_of_supersolution _ (fun _ _ => zero_le_one) (by norm_num)
    (y := fun _ => 1) (fun R => ?_) 0
  change ∑ p : Fin 2, _ ≤ _
  simp only [Fin.sum_univ_two, one_pow, Finset.prod_const_one, mul_one,
    ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **The half table at `4/5` is the flat table at `2/5`** on the binary component: the size-tilt
rows of the constant table `1/2` at `4/5` are the named rows of the constant table `2/5`. -/
theorem sizeTiltRows_half_eq :
    doubleStayExitGraph.sizeTiltRows (fun _ _ => 1 / 2) (4 / 5) =
      doubleStayExitGraph.namedRows fun _ _ => 2 / 5 := by
  rw [sizeTiltRows_eq_namedRows _ (by norm_num)]
  congr 1
  funext R p
  norm_num

/-- **The recast table of the half table at `4/5` is a pricing output at the unit charge**: some
share vector prices, at the unit charge, to the size-tilt rows of `1/2` at `4/5` on the binary
component. -/
theorem exists_chart_unitCharge_eq_sizeTiltRows_half :
    ∃ m : doubleStayExitGraph.ProdFun, doubleStayExitGraph.IsShareVector m ∧
      doubleStayExitGraph.chart doubleStayExitGraph.unitCharge m =
        doubleStayExitGraph.sizeTiltRows (fun _ _ => 1 / 2) (4 / 5) := by
  obtain ⟨hm, hchart, -⟩ := chartInv_namedRows_const
    doubleStayExitGraph_productive doubleStayExitGraph_isPreconditioned (x := 2 / 5)
    (by norm_num) (lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by norm_num, by norm_num⟩)
      half_le_sizeWall_unitCharge) (γ := doubleStayExitGraph.unitCharge) fun _ _ => one_pos
  exact ⟨_, hm, hchart.trans sizeTiltRows_half_eq.symm⟩

/-! ### The derivations of at most five nodes -/

/-- **The exit derivation** `⟨⟩` of the binary component (one node, applying `S → ε`). -/
def exitDeriv (R : Fin 1) : doubleStayExitGraph.Derivation R :=
  childlessDeriv (1 : Fin 2) fun _ => rfl

/-- **The stay node over two subtrees**: the derivation `⟨l⟩⟨r⟩` of the binary component. -/
def stayDeriv (l r : ∀ S : Fin 1, doubleStayExitGraph.Derivation S) (R : Fin 1) :
    doubleStayExitGraph.Derivation R :=
  .node (0 : Fin 2) fun S i => if (i : ℕ) = 0 then l S else r S

/-- The node count of a stay node is one plus those of its two subtrees, on the binary component. -/
theorem nodeCount_node_stay {R : Fin 1}
    (ch : ∀ S : Fin 1, Fin (doubleStayExitGraph.mult R (0 : Fin 2) S) →
      doubleStayExitGraph.Derivation S) :
    nodeCount (Derivation.node (G := doubleStayExitGraph) (0 : Fin 2) ch) =
      1 + nodeCount (ch 0 ⟨0, by simp⟩) + nodeCount (ch 0 ⟨1, by simp⟩) := by
  rw [nodeCount_node, Fintype.sum_sigma, Fin.sum_univ_one]
  change 1 + ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two, add_assoc]
  rfl

/-- Every production of the binary component is the stay `0` or the exit `1`. -/
theorem production_cases {R : Fin 1} (p : doubleStayExitGraph.Production R) : p = 0 ∨ p = 1 := by
  change Fin 2 at p
  fin_cases p <;> simp

/-- A stay node of the binary component is the stay node over its two subtrees. -/
theorem node_stay_eq {R : Fin 1}
    (ch : ∀ S : Fin 1, Fin (doubleStayExitGraph.mult R (0 : Fin 2) S) →
      doubleStayExitGraph.Derivation S) :
    Derivation.node (G := doubleStayExitGraph) (0 : Fin 2) ch =
      stayDeriv (fun S => ch S ⟨0, by simp⟩) (fun S => ch S ⟨1, by simp⟩) R := by
  unfold stayDeriv
  congr 1
  funext S i
  have hi : (i : ℕ) < 2 := by simpa using i.2
  split_ifs with h
  · exact congrArg (ch S) (Fin.ext h)
  · exact congrArg (ch S) (Fin.ext (by simp; omega))

/-- **Every derivation of the binary component has an odd number of nodes.** -/
theorem odd_nodeCount {R : Fin 1} (τ : doubleStayExitGraph.Derivation R) :
    Odd (nodeCount τ) := by
  induction τ with
  | node p ch ih =>
    rcases production_cases p with rfl | rfl
    · rw [nodeCount_node_stay]
      have h0 := Nat.odd_iff.1 (ih 0 ⟨0, by simp⟩)
      have h1 := Nat.odd_iff.1 (ih 0 ⟨1, by simp⟩)
      exact Nat.odd_iff.2 (by omega)
    · rw [nodeCount_node_of_forall_mult_eq_zero doubleStayExitGraph 1 ch fun _ => rfl]
      exact odd_one

/-- **The one derivation of one node** of the binary component is the exit. -/
theorem eq_exitDeriv {R : Fin 1} (τ : doubleStayExitGraph.Derivation R)
    (h : nodeCount τ = 1) : τ = exitDeriv R := by
  cases τ with
  | node p ch =>
    rcases production_cases p with rfl | rfl
    · rw [nodeCount_node_stay] at h
      have := one_le_nodeCount (ch 0 ⟨0, by simp⟩)
      omega
    · exact node_eq_childlessDeriv _ _ ch

/-- **The three-node derivation** `⟨⟨⟩⟩⟨⟨⟩⟩` of the binary component. -/
def deriv3 (R : Fin 1) : doubleStayExitGraph.Derivation R := stayDeriv exitDeriv exitDeriv R

/-- **The five-node derivation of the binary component with the three-node subtree on the left.** -/
def deriv5L (R : Fin 1) : doubleStayExitGraph.Derivation R := stayDeriv deriv3 exitDeriv R

/-- **The five-node derivation of the binary component with the three-node subtree on the right.**
-/
def deriv5R (R : Fin 1) : doubleStayExitGraph.Derivation R := stayDeriv exitDeriv deriv3 R

/-- **The one derivation of three nodes** of the binary component. -/
theorem eq_deriv3 {R : Fin 1} (τ : doubleStayExitGraph.Derivation R)
    (h : nodeCount τ = 3) : τ = deriv3 R := by
  cases τ with
  | node p ch =>
    rcases production_cases p with rfl | rfl
    · have h0 := one_le_nodeCount (ch 0 ⟨0, by simp⟩)
      have h1 := one_le_nodeCount (ch 0 ⟨1, by simp⟩)
      rw [nodeCount_node_stay] at h
      rw [node_stay_eq, deriv3]
      congr 1 <;> funext S <;> obtain rfl : S = 0 := Subsingleton.elim _ _ <;>
        exact eq_exitDeriv _ (by omega)
    · rw [nodeCount_node_of_forall_mult_eq_zero doubleStayExitGraph 1 ch fun _ => rfl] at h
      omega

/-- **The two derivations of five nodes** of the binary component. -/
theorem eq_deriv5 {R : Fin 1} (τ : doubleStayExitGraph.Derivation R)
    (h : nodeCount τ = 5) : τ = deriv5L R ∨ τ = deriv5R R := by
  cases τ with
  | node p ch =>
    rcases production_cases p with rfl | rfl
    · have h0 := odd_nodeCount (ch 0 ⟨0, by simp⟩)
      have h1 := odd_nodeCount (ch 0 ⟨1, by simp⟩)
      rw [Nat.odd_iff] at h0 h1
      rw [nodeCount_node_stay] at h
      rw [node_stay_eq, deriv5L, deriv5R]
      generalize hn0 : nodeCount (ch 0 ⟨0, by simp⟩) = n0 at h h0
      generalize hn1 : nodeCount (ch 0 ⟨1, by simp⟩) = n1 at h h1
      rcases (by omega : n0 = 3 ∧ n1 = 1 ∨ n0 = 1 ∧ n1 = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left
        congr 1 <;> funext S <;> obtain rfl : S = 0 := Subsingleton.elim _ _
        exacts [eq_deriv3 _ hn0, eq_exitDeriv _ hn1]
      · right
        congr 1 <;> funext S <;> obtain rfl : S = 0 := Subsingleton.elim _ _
        exacts [eq_exitDeriv _ hn0, eq_deriv3 _ hn1]
    · rw [nodeCount_node_of_forall_mult_eq_zero doubleStayExitGraph 1 ch fun _ => rfl] at h
      omega

/-- The exit derivation of the binary component has one node. -/
theorem nodeCount_exitDeriv (R : Fin 1) : nodeCount (exitDeriv R) = 1 :=
  nodeCount_childlessDeriv _ _

/-- The node count of `⟨l⟩⟨r⟩` is one plus those of `l` and `r`, on the binary component. -/
theorem nodeCount_stayDeriv (l r : ∀ S : Fin 1, doubleStayExitGraph.Derivation S) (R : Fin 1) :
    nodeCount (stayDeriv l r R) = 1 + nodeCount (l 0) + nodeCount (r 0) := by
  rw [stayDeriv, nodeCount_node_stay]
  simp

/-- `deriv3` of the binary component has three nodes. -/
theorem nodeCount_deriv3 (R : Fin 1) : nodeCount (deriv3 R) = 3 := by
  rw [deriv3, nodeCount_stayDeriv, nodeCount_exitDeriv]

/-- `deriv5L` of the binary component has five nodes. -/
theorem nodeCount_deriv5L (R : Fin 1) : nodeCount (deriv5L R) = 5 := by
  rw [deriv5L, nodeCount_stayDeriv, nodeCount_exitDeriv, nodeCount_deriv3]

/-- `deriv5R` of the binary component has five nodes. -/
theorem nodeCount_deriv5R (R : Fin 1) : nodeCount (deriv5R R) = 5 := by
  rw [deriv5R, nodeCount_stayDeriv, nodeCount_exitDeriv, nodeCount_deriv3]

/-- The two derivations of five nodes of the binary component are distinct. -/
theorem deriv5L_ne_deriv5R : deriv5L 0 ≠ deriv5R 0 := by
  intro h
  simp only [deriv5L, deriv5R, stayDeriv, Derivation.node.injEq, heq_eq_eq, true_and] at h
  have h0 := congrArg nodeCount (congrFun (congrFun h 0) ⟨0, by simp⟩)
  simp only [if_true, nodeCount_deriv3, nodeCount_exitDeriv] at h0
  omega

/-- **The half table gives a derivation of `n` nodes of the binary component the likelihood
`2^{−n}`.** -/
theorem prob_half {R : Fin 1} (τ : doubleStayExitGraph.Derivation R) :
    τ.prob (fun _ _ => (1 / 2 : ℝ)) = (1 / 2) ^ nodeCount τ := by
  have h : (fun _ _ => (1 / 2 : ℝ)) =
      fun T q => (1 / 2 : ℝ) * doubleStayExitGraph.unitCharge T q := by
    funext T q
    simp [unitCharge]
  rw [h, Derivation.prob_const_mul, Derivation.prob_unitCharge, mul_one]

/-- **The caller's mass of the window `[1, 5]`** under the half table is `11/16`: the one
derivation of size `1`, the one of size `3` and the two of size `5`. -/
theorem windowTableSum_half :
    doubleStayExitGraph.windowTableSum 0 (fun _ _ => 1 / 2) Set.univ 1 5 =
      ENNReal.ofReal (11 / 16) := by
  classical
  rw [windowTableSum, tsum_eq_sum (s := {exitDeriv 0, deriv3 0, deriv5L 0, deriv5R 0})]
  · rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          have := congrArg nodeCount h <;>
          simp [nodeCount_exitDeriv, nodeCount_deriv3, nodeCount_deriv5L,
            nodeCount_deriv5R] at this),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩ <;>
          have := congrArg nodeCount h <;>
          simp [nodeCount_deriv3, nodeCount_deriv5L, nodeCount_deriv5R] at this),
      Finset.sum_pair deriv5L_ne_deriv5R]
    simp only [Set.mem_univ, true_and, prob_half, nodeCount_exitDeriv, nodeCount_deriv3,
      nodeCount_deriv5L, nodeCount_deriv5R]
    norm_num
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  · intro τ hτ
    refine if_neg fun h => hτ ?_
    have hodd := Nat.odd_iff.1 (odd_nodeCount τ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases (by omega : nodeCount τ = 1 ∨ nodeCount τ = 3 ∨ nodeCount τ = 5) with h1 | h3 | h5
    · exact Or.inl (eq_exitDeriv τ h1)
    · exact Or.inr (Or.inl (eq_deriv3 τ h3))
    · exact Or.inr (Or.inr (eq_deriv5 τ h5))

/-- **The window `[1, 5]` at the caller's own odds on the binary component.** At any admissible
charge `γ` and share vector `m` pricing to the size-tilt rows of the half table at `4/5`, the
regular mixture of the pricing output by the node counter of cap `6` cut to `[1, 5]`, at the factor
`(5/4)^{k+1}` (every copy its table reaches through productions of positive weight has a nonzero
tree total), gives every derivation of size `1`, `3`, `5` the mass `8/11`, `2/11`, `1/22` and
every other one `0`, while the pricing output itself gives a derivation of size `n` the mass
`2·(2/5)^n`. -/
theorem window_own_odds_witness (γ m : doubleStayExitGraph.ProdFun)
    (hadm : doubleStayExitGraph.IsAdmissibleGrammar 0 γ)
    (hm : doubleStayExitGraph.IsShareVector m)
    (hchart : doubleStayExitGraph.chart γ m =
      doubleStayExitGraph.sizeTiltRows (fun _ _ => 1 / 2) (4 / 5)) :
    ∃ hP : doubleStayExitGraph.IsProperLaw
        (doubleStayExitGraph.chart γ m),
    (∀ y, CountFlow.UsedReaches (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Fin 6) 0)
        (fun T e => e ∈ (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Fin 6) 0).supportMask
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Fin 6) 0
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).startLaw 0
              (doubleStayExitGraph.chart γ m) (windowSizeFactor 6 1 5 (4 / 5)))
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).conditionalTable
              (doubleStayExitGraph.chart γ m))) T) none y →
      NamedLaw.treeTotal (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Fin 6) 0
          ((doubleStayExitGraph.windowedNodeCounter 6 1 5).startLaw 0
            (doubleStayExitGraph.chart γ m) (windowSizeFactor 6 1 5 (4 / 5)))
          ((doubleStayExitGraph.windowedNodeCounter 6 1 5).conditionalTable
            (doubleStayExitGraph.chart γ m))) y ≠ 0) ∧
    ∃ (hr : (LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Fin 6) 0).IsMaskProductive
          ((LabeledCopy.rootedCopy doubleStayExitGraph (fun _ => Fin 6) 0).supportMask
            (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Fin 6) 0
              ((doubleStayExitGraph.windowedNodeCounter 6 1 5).startLaw 0
                (doubleStayExitGraph.chart γ m) (windowSizeFactor 6 1 5 (4 / 5)))
              ((doubleStayExitGraph.windowedNodeCounter 6 1 5).conditionalTable
                (doubleStayExitGraph.chart γ m)))) none)
      (hQ : (LabeledCopy.livePart doubleStayExitGraph (fun _ => Fin 6) 0
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Fin 6) 0
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).startLaw 0
              (doubleStayExitGraph.chart γ m) (windowSizeFactor 6 1 5 (4 / 5)))
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).conditionalTable
              (doubleStayExitGraph.chart γ m))) hr).IsProperLaw
        (LabeledCopy.liveRows doubleStayExitGraph (fun _ => Fin 6) 0
          (LabeledCopy.rootTable doubleStayExitGraph (fun _ => Fin 6) 0
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).startLaw 0
              (doubleStayExitGraph.chart γ m) (windowSizeFactor 6 1 5 (4 / 5)))
            ((doubleStayExitGraph.windowedNodeCounter 6 1 5).conditionalTable
              (doubleStayExitGraph.chart γ m))) hr)),
      (∀ τ : doubleStayExitGraph.Derivation 0,
        (doubleStayExitGraph.windowedNodeCounter 6 1 5).regularMixture
            (windowSizeFactor 6 1 5 (4 / 5)) (doubleStayExitGraph.chart γ m) 0
            hr hQ {τ} =
          if DerivationLaw.nodeCount τ = 1 then 8 / 11
          else if DerivationLaw.nodeCount τ = 3 then 2 / 11
          else if DerivationLaw.nodeCount τ = 5 then 1 / 22
          else 0) ∧
      ∀ τ : doubleStayExitGraph.Derivation 0,
        doubleStayExitGraph.derivationMeasure
            (doubleStayExitGraph.chart γ m) hP 0 {τ} =
          ENNReal.ofReal (2 * (2 / 5) ^ DerivationLaw.nodeCount τ) := by
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  obtain ⟨⟨-, hlive, -⟩, hr, hQ, -, hmass, -⟩ := regularMixture_windowedNodeCounter_theory
    doubleStayExitGraph 0 γ m hadm hm (fun _ _ => 1 / 2) (4 / 5) hchart 6 1 5 (by norm_num)
    ⟨exitDeriv 0, by rw [nodeCount_exitDeriv], by rw [nodeCount_exitDeriv]; norm_num,
      by rw [prob_half, nodeCount_exitDeriv]; norm_num⟩
  refine ⟨hP, hlive, hr, hQ, fun τ => ?_, fun τ => ?_⟩
  · rw [hmass τ, windowTableSum_half, prob_half]
    have hodd := Nat.odd_iff.1 (odd_nodeCount τ)
    by_cases h : 1 ≤ nodeCount τ ∧ nodeCount τ ≤ 5
    · rw [if_pos h, ← ENNReal.ofReal_div_of_pos (by norm_num)]
      rcases (by omega : nodeCount τ = 1 ∨ nodeCount τ = 3 ∨ nodeCount τ = 5) with h1 | h3 | h5
      · rw [h1, if_pos rfl, show ((1 : ℝ) / 2) ^ 1 / (11 / 16) = 8 / 11 by norm_num,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      · rw [h3, if_neg (by norm_num), if_pos rfl,
          show ((1 : ℝ) / 2) ^ 3 / (11 / 16) = 2 / 11 by norm_num,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
      · rw [h5, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl,
          show ((1 : ℝ) / 2) ^ 5 / (11 / 16) = 1 / 22 by norm_num,
          ENNReal.ofReal_div_of_pos (by norm_num)]
        simp
    · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have hfin : ∀ S, sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) S ≠ ⊤ :=
      fun S => by rw [sizeTransform_half]; exact ENNReal.ofReal_ne_top
    have hne : ∀ S, sizeTransform doubleStayExitGraph (fun _ _ => 1 / 2) (4 / 5) S ≠ 0 :=
      fun S => by rw [sizeTransform_half]; norm_num
    rw [RootConditioning.derivationMeasure_singleton _ hP hsub τ, hchart,
      prob_sizeTiltRows hfin hne τ, prob_half, sizeTransform_half, ENNReal.toReal_ofReal
        (by norm_num)]
    congr 1
    rw [← mul_pow]
    field_simp
    norm_num

end WindowOwnOddsWitness

end PricedGrammars
