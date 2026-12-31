/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
import PricedGrammars.Countable.Finishing

/-!
# On a tree of references the pooled estimate is the plug-in estimate

When every rule is referenced from at most one rule and the start from none (a chain, for
instance), every node of a corpus derivation other than the root hangs from a node of the unique
rule that references its rule. Then the accumulated subtree charge at `R` is the counted charge of
`R`'s productions plus the accumulated subtree charges at the rules `R` references, which says
that the pooled subtree charge solves the count system of the corpus counts; a corpus has one
finite count-system solution on its visited rules, so the pooled subtree charge is the plug-in
charge there and the two estimates coincide.

## Main definitions

* `CountableSkeleton.IsReferenceTree` — every rule referenced from at most one rule, the start
  from none.

## Main results

* `CountableSkeleton.Derivation.subtreeCharge_add_ite` — the subtree identity for one derivation
  from any rule, under the first half of the tree condition.
* `CountableSkeleton.Corpus.subtreeCharge_eq_of_isReferenceTree` — the corpus subtree identity.
* `CountableSkeleton.Corpus.isCountSystemSolution_pooledCharge`,
  `CountableSkeleton.Corpus.pooledCharge_eq_countSystemSolution` — the pooled subtree charge solves
  the count system, and is its least solution at every visited rule.
* `CountableSkeleton.Corpus.pooledEstimate_eq_plugInEstimate` — the two estimates are equal, at
  every charge and base.

## Modeling decisions

* The tree condition is on the skeleton (all productions), not on the corpus: it is what makes the
  identity hold for every corpus.

## Scope

* Off a tree of references nothing is stated here on how the two estimates compare.

## Tags

pooled estimate, plug-in estimate, count system, chain, tree of references
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- The **references form a tree** below the start `s`: every rule is referenced from at most one
rule, and the start from none. -/
def IsReferenceTree (G : CountableSkeleton V) (s : V) : Prop :=
  (∀ S T T' (p : G.Production T) (p' : G.Production T'), G.mult T p S ≠ 0 →
    G.mult T' p' S ≠ 0 → T = T') ∧ ∀ T (p : G.Production T), G.mult T p s = 0

namespace Derivation

/-- The node sum is monotone in the statistic. -/
theorem nodeSum_mono {r r' : ∀ R, G.Derivation R → ℝ≥0∞} (h : ∀ R σ, r R σ ≤ r' R σ) {R : V}
    (τ : G.Derivation R) : τ.nodeSum r ≤ τ.nodeSum r' := by
  induction τ with
  | node p ch ih =>
    rw [nodeSum_node', nodeSum_node']
    exact add_le_add (h _ _) (Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun i _ => ih S i)

open Classical in
/-- **The subtree identity on a tree of references**: for a derivation from `U` and a rule `R`,
the accumulated subtree charge at `R` plus, when `U` is a child rule of `R`, the whole derivation's
charge, is the charge of the `R`-nodes plus the accumulated subtree charge at the child rules
of `R`. -/
theorem subtreeCharge_add_ite (γ : ∀ R, G.Production R → ℝ≥0)
    (hT : ∀ S T T' (p : G.Production T) (p' : G.Production T'), G.mult T p S ≠ 0 →
      G.mult T' p' S ≠ 0 → T = T') (R : V) {U : V} (τ : G.Derivation U) :
    τ.nodeSum (fun T σ => if T = R then σ.accumulatedCharge γ else 0) +
        (if ∃ q : G.Production R, G.mult R q U ≠ 0 then τ.accumulatedCharge γ else 0) =
      τ.nodeSum (fun T σ => if T = R then (γ T σ.root : ℝ≥0∞) else 0) +
        τ.nodeSum (fun T σ => if ∃ q : G.Production R, G.mult R q T ≠ 0 then
          σ.accumulatedCharge γ else 0) := by
  induction τ with
  | @node U p ch ih =>
    rw [nodeSum_node', nodeSum_node', nodeSum_node', Derivation.accumulatedCharge_node]
    simp only [root_node]
    have hchild : (if U = R then ∑ S ∈ (G.mult U p).support, ∑ i, (ch S i).accumulatedCharge γ
        else 0) = ∑ S ∈ (G.mult U p).support, ∑ i,
          (if ∃ q : G.Production R, G.mult R q S ≠ 0 then (ch S i).accumulatedCharge γ
            else 0) := by
      by_cases hU : U = R
      · subst hU
        rw [if_pos rfl]
        exact Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun i _ =>
          (if_pos ⟨p, Finsupp.mem_support_iff.mp hS⟩).symm
      · rw [if_neg hU]
        refine (Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ => if_neg ?_).symm
        rintro ⟨q, hq⟩
        exact hU (hT S U R p q (Finsupp.mem_support_iff.mp hS) hq)
    have hA : (if U = R then (γ U p : ℝ≥0∞) + ∑ S ∈ (G.mult U p).support, ∑ i,
        (ch S i).accumulatedCharge γ else 0) = (if U = R then (γ U p : ℝ≥0∞) else 0) +
          (if U = R then ∑ S ∈ (G.mult U p).support, ∑ i, (ch S i).accumulatedCharge γ
            else 0) := by
      split_ifs <;> simp
    rw [hA, hchild]
    have hsum := Finset.sum_congr rfl fun S (_ : S ∈ (G.mult U p).support) =>
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => ih S i
    simp only [Finset.sum_add_distrib] at hsum
    calc _ = (if U = R then (γ U p : ℝ≥0∞) else 0) +
          (if ∃ q : G.Production R, G.mult R q U ≠ 0 then
            (γ U p : ℝ≥0∞) + ∑ S ∈ (G.mult U p).support, ∑ i, (ch S i).accumulatedCharge γ
            else 0) +
          ((∑ S ∈ (G.mult U p).support, ∑ i, (ch S i).nodeSum
              (fun T σ => if T = R then σ.accumulatedCharge γ else 0)) +
            ∑ S ∈ (G.mult U p).support, ∑ i,
              (if ∃ q : G.Production R, G.mult R q S ≠ 0 then (ch S i).accumulatedCharge γ
                else 0)) := by ring
      _ = _ := by rw [hsum]; ring

open Classical in
/-- The node sum of the charge at the `R`-nodes is the uses of the productions of `R` weighted by
their charges. -/
theorem nodeSum_ite_charge_eq (γ : ∀ R, G.Production R → ℝ≥0) (R : V) {s : V}
    (τ : G.Derivation s) :
    τ.nodeSum (fun T σ => if T = R then (γ T σ.root : ℝ≥0∞) else 0) =
      ∑' p : G.Production R, τ.useCount p * γ R p := by
  simp_rw [useCount_eq_nodeSum, ← nodeSum_mul_const, ← nodeSum_tsum]
  congr 1
  funext T σ
  by_cases h : T = R
  · subst h
    rw [if_pos rfl, tsum_eq_single σ.root fun b hb => by
      rw [if_neg (by simpa [eq_comm] using hb), zero_mul]]
    simp
  · rw [if_neg h]
    exact (ENNReal.tsum_eq_zero.mpr fun p => by
      rw [if_neg fun he => h (Sigma.mk.inj_iff.mp he).1, zero_mul]).symm

/-- The node sum of the zero statistic is zero. -/
theorem nodeSum_zero {R : V} (τ : G.Derivation R) : τ.nodeSum (fun _ _ => 0) = 0 := by
  induction τ with
  | node q ch ih => rw [nodeSum_node']; simp [ih]

open Classical in
/-- The node sum of the accumulated charge at the nodes of a set of rules is the series over those
rules of their accumulated subtree charges. -/
theorem nodeSum_ite_mem_eq (γ : ∀ R, G.Production R → ℝ≥0) (C : Set V) {s : V}
    (τ : G.Derivation s) :
    τ.nodeSum (fun T σ => if T ∈ C then σ.accumulatedCharge γ else 0) =
      ∑' S, if S ∈ C then subtreeCharge γ S τ else 0 := by
  simp only [subtreeCharge]
  have : ∀ S, (if S ∈ C then τ.nodeSum (fun T σ => if T = S then σ.accumulatedCharge γ else 0)
      else 0) = τ.nodeSum (fun T σ => if S ∈ C then (if T = S then σ.accumulatedCharge γ else 0)
        else 0) := fun S => by
    split_ifs with hS
    · rfl
    · exact (nodeSum_zero τ).symm
  simp_rw [this, ← nodeSum_tsum]
  congr 1
  funext T σ
  rw [tsum_eq_single T fun S hS => by rw [if_neg (Ne.symm hS)]; split_ifs <;> rfl]
  simp

/-- A derivation with no `S`-node has zero accumulated subtree charge at `S`. -/
theorem subtreeCharge_eq_zero (γ : ∀ R, G.Production R → ℝ≥0) {S s : V} {τ : G.Derivation s}
    (h : τ.visitCount S = 0) : subtreeCharge γ S τ = 0 := by
  classical
  refine le_antisymm ?_ bot_le
  calc subtreeCharge γ S τ ≤ τ.nodeSum (fun T _ => (if T = S then (1 : ℝ≥0∞) else 0) * ⊤) :=
        nodeSum_mono (fun T σ => by split_ifs <;> simp) τ
    _ = 0 := by rw [nodeSum_mul_const, ← visitCount_eq_nodeSum, h, zero_mul]

end Derivation

namespace Corpus

variable {s : V} (c : G.Corpus s) (γ : ∀ R, G.Production R → ℝ≥0)

/-- A corpus with no `S`-node has zero accumulated subtree charge at `S`. -/
theorem subtreeCharge_eq_zero {S : V} (h : c.ruleCount S = 0) : c.subtreeCharge γ S = 0 := by
  rw [ruleCount_eq] at h
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ i)
  rw [Derivation.subtreeCharge_eq_zero γ ((mul_eq_zero.mp hi).resolve_left
    (ENNReal.coe_ne_zero.mpr (c.weight_pos i).ne')), mul_zero]

/-- The accumulated subtree charges of a corpus are finite. -/
theorem subtreeCharge_ne_top (S : V) : c.subtreeCharge γ S ≠ ⊤ := by
  classical
  refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
  exact Derivation.nodeSum_ne_top (fun T σ => by
    split_ifs
    · exact Derivation.accumulatedCharge_ne_top γ σ
    · exact ENNReal.zero_ne_top) _

open Classical in
/-- **The corpus subtree identity on a tree of references**: the accumulated subtree charge at `R`
is the counted charge of `R`'s productions plus the accumulated subtree charges at the rules `R`
references. -/
theorem subtreeCharge_eq_of_isReferenceTree (hT : G.IsReferenceTree s) (R : V) :
    c.subtreeCharge γ R = ∑' p : G.Production R, c.count R p * γ R p +
      ∑' S, if ∃ q : G.Production R, G.mult R q S ≠ 0 then c.subtreeCharge γ S else 0 := by
  have hone : ∀ i, Derivation.subtreeCharge γ R (c.tree i) =
      ∑' p : G.Production R, (c.tree i).useCount p * γ R p +
        ∑' S, if ∃ q : G.Production R, G.mult R q S ≠ 0 then
          Derivation.subtreeCharge γ S (c.tree i) else 0 := by
    intro i
    have h := Derivation.subtreeCharge_add_ite γ hT.1 R (c.tree i)
    rw [if_neg (by rintro ⟨q, hq⟩; exact hq (hT.2 R q)), add_zero] at h
    rw [Derivation.subtreeCharge, h, Derivation.nodeSum_ite_charge_eq]
    congr 1
    exact Derivation.nodeSum_ite_mem_eq γ {S | ∃ q : G.Production R, G.mult R q S ≠ 0} _
  simp only [subtreeCharge, hone, mul_add, Finset.sum_add_distrib, count_apply]
  congr 1
  · symm
    simp_rw [Finset.sum_mul]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by ring
  · symm
    have hpt : ∀ S, (if ∃ q : G.Production R, G.mult R q S ≠ 0 then
        ∑ i, (c.weight i : ℝ≥0∞) * Derivation.subtreeCharge γ S (c.tree i) else 0) =
        ∑ i, (c.weight i : ℝ≥0∞) * (if ∃ q : G.Production R, G.mult R q S ≠ 0 then
          Derivation.subtreeCharge γ S (c.tree i) else 0) := fun S => by
      split_ifs <;> simp
    simp_rw [hpt]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.tsum_mul_left

/-- On a tree of references, the counted references from `R` to a rule `S` it references are the
rule count of `S`. -/
theorem meanMatrix_count_eq_ruleCount (hT : G.IsReferenceTree s) {R S : V}
    (hS : ∃ q : G.Production R, G.mult R q S ≠ 0) :
    G.meanMatrix c.count R S = c.ruleCount S := by
  classical
  obtain ⟨q, hq⟩ := hS
  have hroot : c.rootMass S = 0 := by
    rw [rootMass, if_neg]
    rintro rfl
    exact hq (hT.2 R q)
  have hin := c.conservesFlow S
  rw [hroot, zero_add, countInflow, tsum_eq_single R fun T hTR => ?_] at hin
  · exact hin.symm
  · rw [meanMatrix_apply]
    refine ENNReal.tsum_eq_zero.mpr fun q' => ?_
    by_cases hb : G.mult T q' S = 0
    · rw [hb, Nat.cast_zero, mul_zero]
    · exact absurd (hT.1 S T R q' q hb hq) hTR

/-- **On a tree of references the pooled subtree charge solves the count system**. -/
theorem isCountSystemSolution_pooledCharge (hT : G.IsReferenceTree s) :
    G.IsCountSystemSolution γ c.count (c.pooledCharge γ) := by
  classical
  intro R h0 htop
  have hlhs : G.ruleMass c.count R * c.pooledCharge γ R = c.subtreeCharge γ R :=
    ENNReal.mul_div_cancel h0 htop
  rw [hlhs, subtreeCharge_eq_of_isReferenceTree c γ hT R]
  have hsplit : ∑' p, c.count R p * G.prodCharge γ (c.pooledCharge γ) p =
      ∑' p : G.Production R, c.count R p * γ R p +
        (G.meanMatrix c.count • c.pooledCharge γ) R := by
    rw [meanMatrix_smul_apply, ← ENNReal.tsum_add]
    exact tsum_congr fun p => by rw [prodCharge, mul_add]
  rw [hsplit, NonnegKernel.smul_apply]
  congr 1
  refine tsum_congr fun S => ?_
  split_ifs with hS
  · rw [meanMatrix_count_eq_ruleCount c hT hS]
    by_cases hS0 : c.ruleCount S = 0
    · rw [hS0, zero_mul, subtreeCharge_eq_zero c γ hS0]
    · exact (ENNReal.mul_div_cancel hS0 (c.ruleCount_ne_top S)).symm
  · rw [meanMatrix_apply]
    push Not at hS
    simp [hS]

/-- **On a tree of references the pooled subtree charge is the plug-in solution** at every visited
rule. -/
theorem pooledCharge_eq_countSystemSolution (hT : G.IsReferenceTree s) {R : V}
    (hR : c.ruleCount R ≠ 0) : c.pooledCharge γ R = G.countSystemSolution γ c.count R :=
  c.eq_countSystemSolution (c.isCountSystemSolution_pooledCharge γ hT)
    (fun S hS => ENNReal.div_ne_top (c.subtreeCharge_ne_top γ S) hS) hR

/-- A rule referenced by a production of nonzero count is visited. -/
theorem ruleCount_ne_zero_of_count_ne_zero {T : V} {q : G.Production T} (hq : c.count T q ≠ 0)
    {S : V} (hS : G.mult T q S ≠ 0) : c.ruleCount S ≠ 0 := by
  intro h0
  have hin := c.conservesFlow S
  rw [← ruleCount, h0] at hin
  have hle : c.count T q * (G.mult T q S : ℝ≥0∞) ≤ G.countInflow c.count S := by
    rw [countInflow]
    refine le_trans ?_ (ENNReal.le_tsum T)
    rw [meanMatrix_apply]
    exact ENNReal.le_tsum (f := fun q' => c.count T q' * (G.mult T q' S : ℝ≥0∞)) q
  rw [(add_eq_zero.mp hin.symm).2, nonpos_iff_eq_zero] at hle
  exact mul_ne_zero hq (by exact_mod_cast hS) hle

/-- **On a tree of references the pooled estimate is the plug-in estimate**, at every charge and
base. -/
theorem pooledEstimate_eq_plugInEstimate (hT : G.IsReferenceTree s)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) : c.pooledEstimate γ m0 = c.plugInEstimate γ m0 := by
  funext R p
  simp only [pooledEstimate, plugInEstimate, countSystemShares, shareAtCounts]
  split_ifs with hR
  · rfl
  have hterm : ∀ q : G.Production R, c.count R q * G.prodCharge γ (c.pooledCharge γ) q =
      c.count R q * G.prodCharge γ (G.countSystemSolution γ c.count) q := fun q => by
    by_cases hq : c.count R q = 0
    · rw [hq, zero_mul, zero_mul]
    congr 1
    rw [prodCharge, prodCharge]
    congr 1
    exact Finset.sum_congr rfl fun S hS => by
      rw [c.pooledCharge_eq_countSystemSolution γ hT
        (c.ruleCount_ne_zero_of_count_ne_zero hq (Finsupp.mem_support_iff.mp hS))]
  rw [hterm p, tsum_congr hterm]

end Corpus

end CountableSkeleton

end PricedGrammars
