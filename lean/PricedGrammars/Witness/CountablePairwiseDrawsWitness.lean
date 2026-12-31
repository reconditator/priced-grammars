/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.DerivationMeasurable
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.Countable.PooledConsistency

/-!
# Witness: the maximal inequality needs joint independence

One rule with two terminal productions, `s → a | b` at `(1/2, 1/2)`, of charges `1` and `1/256`.
The draws follow fair bits, the third draw being `a` exactly when one of the first two is `a` and
the other `b`. They are pairwise independent, each with the law; the average charge of the first
`n` draws reaches `2/3` at some `n` with a probability of more than `3/2` times the expected
charge of `s`.

## Main results

* `CountableSkeleton.PairwiseDrawsWitness.le_measure_exists_ge` — the level is reached with
  probability at least `193/256`.
* `CountableSkeleton.PairwiseDrawsWitness.expectedCharge_lt_mul_measure_exists_ge` — draws that are
  measurable, have the law and are pairwise independent, and fail the maximal inequality of the
  pooled subtree charge.

## Modeling decisions

* The bits are the coordinates of the product of fair measures on `ℕ → Bool`; `true` is `a`.

## Scope

* One grammar, one charge and one level. The draws are not jointly independent.

## Tags

witness, pairwise independence, maximal inequality, average charge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PairwiseDrawsWitness

/-- One rule with two terminal productions. -/
def twoLeaves : CountableSkeleton Unit where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult _ _ := 0

theorem tsum_bool_half : ∑' _ : Bool, (2⁻¹ : ℝ≥0∞) = 1 := by
  rw [tsum_bool, ENNReal.inv_two_add_inv_two]

/-- The law `(1/2, 1/2)`. -/
def fairLaw : twoLeaves.ProperLaw where
  productionLaw _ := ⟨fun _ : Bool => 2⁻¹, by
    have h := (ENNReal.summable (f := fun _ : Bool => (2⁻¹ : ℝ≥0∞))).hasSum
    rwa [tsum_bool_half] at h⟩

theorem fairLaw_rows (p : Bool) : fairLaw.rows () p = 2⁻¹ := rfl

/-- The charge: `1` at the production `true`, `1/256` at the other. -/
def leafCharge (R : Unit) (p : twoLeaves.Production R) : ℝ≥0 :=
  if (show Bool from p) = true then 1 else 1 / 256

/-- The derivation that applies the production `b`. -/
def leaf (b : Bool) : twoLeaves.Derivation () :=
  .node (show twoLeaves.Production () from b) fun _ i => i.elim0

theorem leaf_injective : Function.Injective leaf := fun _ _ h => (Derivation.node.inj h).1

theorem exists_eq_leaf (τ : twoLeaves.Derivation ()) : ∃ b, τ = leaf b := by
  cases τ with
  | node p ch => exact ⟨p, congrArg _ (funext fun _ => funext fun i => i.elim0)⟩

theorem finishes : twoLeaves.extinctionVector fairLaw.rows () = 1 := by
  rw [← congrFun (generatingMap_extinctionVector fairLaw.rows) (), generatingMap_apply]
  refine (tsum_congr fun p => ?_).trans tsum_bool_half
  change fairLaw.rows () p * (0 : Unit →₀ ℕ).prod _ = _
  rw [Finsupp.prod_zero_index, mul_one]
  exact fairLaw_rows p

theorem derivMass_leaf (b : Bool) : twoLeaves.derivMass fairLaw.rows (leaf b) = 2⁻¹ := by
  rw [leaf, derivMass_node]
  exact (congrArg _ (Finset.prod_empty)).trans (mul_one _)

theorem nodeSum_leaf (r : ∀ R, twoLeaves.Derivation R → ℝ≥0∞) (b : Bool) :
    (leaf b).nodeSum r = r () (leaf b) := by
  rw [leaf, Derivation.nodeSum_node']
  change _ + ∑ S ∈ (0 : Unit →₀ ℕ).support, _ = _
  rw [Finsupp.support_zero, Finset.sum_empty, add_zero]

theorem accumulatedCharge_leaf (b : Bool) :
    (leaf b).accumulatedCharge leafCharge = leafCharge () b := by
  rw [leaf, Derivation.accumulatedCharge_node]
  change _ + ∑ S ∈ (0 : Unit →₀ ℕ).support, _ = _
  rw [Finsupp.support_zero, Finset.sum_empty, add_zero]

theorem expectedCharge_start :
    twoLeaves.expectedCharge leafCharge fairLaw.rows () = ((257 / 512 : ℝ≥0) : ℝ≥0∞) := by
  have h : ∀ S, twoLeaves.meanMatrix fairLaw.rows () S = 0 := fun S => by
    rw [meanMatrix_apply]
    exact ENNReal.tsum_eq_zero.2 fun p => by
      change _ * (((0 : Unit →₀ ℕ) S : ℕ) : ℝ≥0∞) = 0
      simp
  rw [expectedCharge_eq, Pi.add_apply, NonnegKernel.smul_apply, chargePerNode_apply]
  simp only [h, zero_mul, tsum_zero, add_zero]
  change ∑' p : Bool, (2⁻¹ : ℝ≥0∞) * (leafCharge () p : ℝ≥0∞) = _
  rw [tsum_bool, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_add]
  refine congrArg _ (NNReal.eq ?_)
  simp only [leafCharge]
  norm_num

/-- The fair measure on two outcomes. -/
def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- The fair measure on two outcomes is a probability measure. -/
instance : IsProbabilityMeasure coin := inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

theorem coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp

/-- Infinitely many independent fair bits. -/
def bits : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

/-- The law of infinitely many independent fair bits is a probability measure. -/
instance : IsProbabilityMeasure bits :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem bits_cylinder (F : Finset ℕ) (x : ℕ → Bool) :
    bits {ω | ∀ i ∈ F, ω i = x i} = 2⁻¹ ^ F.card := by
  have h : {ω : ℕ → Bool | ∀ i ∈ F, ω i = x i} = Set.pi F fun i => {x i} := by
    ext ω; simp
  rw [h, bits, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _]
  simp [coin_singleton]

/-- The production of the `i`-th draw: the bits in turn, but for the third draw, which is `true`
exactly when the first two differ. -/
def drawnBit (i : ℕ) (ω : ℕ → Bool) : Bool := if i = 2 then xor (ω 0) (ω 1) else ω i

theorem measurable_drawnBit (i : ℕ) : Measurable (drawnBit i) := by
  unfold drawnBit
  split_ifs
  · have h : Measurable fun ω : ℕ → Bool => (ω 0, ω 1) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact (measurable_of_countable fun x : Bool × Bool => xor x.1 x.2).comp h
  · exact measurable_pi_apply i

theorem bits_two (i j : ℕ) (h : i ≠ j) (x y : Bool) :
    bits {ω | ω i = x ∧ ω j = y} = 4⁻¹ := by
  have h1 := bits_cylinder {i, j} fun k => if k = i then x else y
  rw [Finset.card_pair h] at h1
  have h2 : {ω : ℕ → Bool | ω i = x ∧ ω j = y} =
      {ω | ∀ k ∈ ({i, j} : Finset ℕ), ω k = if k = i then x else y} := by
    ext ω; simp [h.symm]
  rw [h2, h1, ← ENNReal.inv_pow]
  norm_num

theorem bits_xor_and (j : ℕ) (hj : j ≠ 2) (x y : Bool) :
    bits {ω | xor (ω 0) (ω 1) = x ∧ ω j = y} = 4⁻¹ := by
  by_cases h0 : j = 0
  · subst h0
    rw [← bits_two 1 0 one_ne_zero (xor x y) y]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    cases ω 0 <;> cases ω 1 <;> cases x <;> cases y <;> simp
  by_cases h1 : j = 1
  · subst h1
    rw [← bits_two 0 1 zero_ne_one (xor x y) y]
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq]
    cases ω 0 <;> cases ω 1 <;> cases x <;> cases y <;> simp
  have hc : ∀ z, bits {ω | ∀ k ∈ ({0, 1, j} : Finset ℕ), ω k =
      if k = 0 then z else if k = 1 then xor x z else y} = 8⁻¹ := fun z => by
    rw [bits_cylinder, Finset.card_eq_three.2 ⟨0, 1, j, zero_ne_one, Ne.symm h0, Ne.symm h1, rfl⟩,
      ← ENNReal.inv_pow]
    norm_num
  have hs : {ω : ℕ → Bool | xor (ω 0) (ω 1) = x ∧ ω j = y} =
      {ω | ∀ k ∈ ({0, 1, j} : Finset ℕ), ω k =
        if k = 0 then true else if k = 1 then xor x true else y} ∪
      {ω | ∀ k ∈ ({0, 1, j} : Finset ℕ), ω k =
        if k = 0 then false else if k = 1 then xor x false else y} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, if_true, one_ne_zero, if_false, h0, h1]
    cases ω 0 <;> cases ω 1 <;> cases x <;> simp
  rw [hs, measure_union _ _, hc, hc]
  · rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  · refine Set.disjoint_left.2 fun ω h h' => ?_
    have a := h 0 (by simp)
    have b := h' 0 (by simp)
    simp [a] at b
  · have : {ω : ℕ → Bool | ∀ k ∈ ({0, 1, j} : Finset ℕ), ω k =
        if k = 0 then false else if k = 1 then xor x false else y} =
        Set.pi ({0, 1, j} : Finset ℕ) fun k =>
          {if k = 0 then false else if k = 1 then xor x false else y} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _

theorem bits_drawnBit_and {i j : ℕ} (h : i ≠ j) (x y : Bool) :
    bits {ω | drawnBit i ω = x ∧ drawnBit j ω = y} = 4⁻¹ := by
  by_cases hi : i = 2
  · subst hi
    simpa [drawnBit, h.symm] using bits_xor_and j h.symm x y
  by_cases hj : j = 2
  · subst hj
    simpa [drawnBit, h, and_comm] using bits_xor_and i h y x
  simpa [drawnBit, hi, hj] using bits_two i j h x y

theorem bits_drawnBit (i : ℕ) (x : Bool) : bits {ω | drawnBit i ω = x} = 2⁻¹ := by
  have hm : ∀ y, MeasurableSet {ω : ℕ → Bool | drawnBit i ω = x ∧ drawnBit (i + 1) ω = y} :=
    fun y => ((measurable_drawnBit i) (measurableSet_singleton x)).inter
      ((measurable_drawnBit (i + 1)) (measurableSet_singleton y))
  have hs : {ω : ℕ → Bool | drawnBit i ω = x} = {ω | drawnBit i ω = x ∧ drawnBit (i + 1) ω = true} ∪
      {ω | drawnBit i ω = x ∧ drawnBit (i + 1) ω = false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    cases drawnBit (i + 1) ω <;> simp
  rw [hs, measure_union _ (hm false), bits_drawnBit_and (by simp), bits_drawnBit_and (by simp)]
  · rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]
  · refine Set.disjoint_left.2 fun ω h h' => ?_
    have := h.2.symm.trans h'.2
    simp at this

/-- The draws: the `i`-th is the derivation that applies the production given by the `i`-th drawn
bit. -/
def draw (i : ℕ) (ω : ℕ → Bool) : twoLeaves.Derivation () := leaf (drawnBit i ω)

theorem measurable_draw (i : ℕ) : Measurable (draw i) :=
  (measurable_of_countable leaf).comp (measurable_drawnBit i)

theorem hasLaw_draw (i : ℕ) :
    HasLaw (draw i) (twoLeaves.derivPMF fairLaw.rows finishes).toMeasure bits := by
  refine ⟨(measurable_draw i).aemeasurable, Measure.ext_of_singleton fun τ => ?_⟩
  obtain ⟨b, rfl⟩ := exists_eq_leaf τ
  rw [Measure.map_apply (measurable_draw i) (Derivation.measurableSet _),
    PMF.toMeasure_apply_singleton _ _ (Derivation.measurableSet _), derivPMF_apply,
    derivMass_leaf, ← bits_drawnBit i b]
  congr 1; ext ω
  exact leaf_injective.eq_iff

theorem pairwise_indepFun_draw : Pairwise fun i j => draw i ⟂ᵢ[bits] draw j := fun i j h => by
  refine IndepFun.comp (φ := leaf) (ψ := leaf) ?_ (measurable_of_countable _)
    (measurable_of_countable _)
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_drawnBit i).aemeasurable
    (measurable_drawnBit j).aemeasurable]
  refine Measure.ext_of_singleton fun x => ?_
  obtain ⟨x, y⟩ := x
  rw [Measure.map_apply ((measurable_drawnBit i).prodMk (measurable_drawnBit j))
    (measurableSet_singleton _), ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply (measurable_drawnBit i) (measurableSet_singleton _),
    Measure.map_apply (measurable_drawnBit j) (measurableSet_singleton _)]
  change bits {ω | drawnBit i ω ∈ ({x} : Set Bool) ∧ drawnBit j ω ∈ ({y} : Set Bool)} =
    bits {ω | drawnBit i ω = x} * bits {ω | drawnBit j ω = y}
  simp only [Set.mem_singleton_iff]
  rw [bits_drawnBit_and h, bits_drawnBit, bits_drawnBit,
    ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

theorem pooledCharge_draws (ω : ℕ → Bool) (n : ℕ) :
    (Corpus.ofSeq (fun i => draw i ω) n).pooledCharge leafCharge () =
      (∑ i ∈ Finset.range n, (leafCharge () (drawnBit i ω) : ℝ≥0∞)) / n := by
  classical
  rw [Corpus.pooledCharge, Corpus.ofSeq_subtreeCharge, Corpus.ofSeq_ruleCount]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.subtreeCharge, draw, nodeSum_leaf, if_pos rfl, accumulatedCharge_leaf]
  · simp only [draw, Derivation.visitCount_eq_nodeSum, nodeSum_leaf]
    simp

/-- The pooled charge of the first `n ≠ 0` draws is at least `2/3` when their charges add up to at
least `(2/3)·n`. -/
theorem le_pooledCharge_draws {ω : ℕ → Bool} {n : ℕ} (hn : n ≠ 0)
    (h : 2 / 3 * (n : ℝ≥0) ≤ ∑ i ∈ Finset.range n, leafCharge () (drawnBit i ω)) :
    ((2 / 3 : ℝ≥0) : ℝ≥0∞) ≤ (Corpus.ofSeq (fun i => draw i ω) n).pooledCharge leafCharge () := by
  rw [pooledCharge_draws, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hn)) (Or.inl (by simp))]
  exact_mod_cast h

/-- The average charge of the first `n` draws reaches `2/3` at some `n` with probability at least
`193/256`. -/
theorem le_measure_exists_ge : ((193 / 256 : ℝ≥0) : ℝ≥0∞) ≤ bits
    {ω | ∃ n, ((2 / 3 : ℝ≥0) : ℝ≥0∞) ≤
      (Corpus.ofSeq (fun i => draw i ω) n).pooledCharge leafCharge ()} := by
  set E := {ω | ∃ n, ((2 / 3 : ℝ≥0) : ℝ≥0∞) ≤
    (Corpus.ofSeq (fun i => draw i ω) n).pooledCharge leafCharge ()}
  let A : Set (ℕ → Bool) := {ω | ∀ i ∈ ({0} : Finset ℕ), ω i = true}
  let B : Set (ℕ → Bool) := {ω | ∀ i ∈ ({0, 1} : Finset ℕ), ω i = decide (1 ≤ i)}
  let C : Set (ℕ → Bool) := {ω | ∀ i ∈ ({0, 1, 3, 4, 5, 6, 7, 8} : Finset ℕ), ω i = decide (3 ≤ i)}
  have hA : A ⊆ E := fun ω h => ⟨1, le_pooledCharge_draws one_ne_zero (by
    have h0 := h 0 (by simp)
    rw [← NNReal.coe_le_coe]
    simp [leafCharge, drawnBit, h0]; norm_num)⟩
  have hB : B ⊆ E := fun ω h => ⟨3, le_pooledCharge_draws three_ne_zero (by
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    rw [← NNReal.coe_le_coe]
    simp [leafCharge, drawnBit, h0, h1, Finset.sum_range_succ]; norm_num)⟩
  have hC : C ⊆ E := fun ω h => ⟨9, le_pooledCharge_draws (by norm_num) (by
    have h0 := h 0 (by simp)
    have h1 := h 1 (by simp)
    have h3 := h 3 (by simp)
    have h4 := h 4 (by simp)
    have h5 := h 5 (by simp)
    have h6 := h 6 (by simp)
    have h7 := h 7 (by simp)
    have h8 := h 8 (by simp)
    rw [← NNReal.coe_le_coe]
    simp [leafCharge, drawnBit, h0, h1, h3, h4, h5, h6, h7, h8, Finset.sum_range_succ]
    norm_num)⟩
  have hAB : Disjoint A B := Set.disjoint_left.2 fun ω h h' => by
    have a := h 0 (by simp)
    have b := h' 0 (by simp)
    simp [a] at b
  have hABC : Disjoint (A ∪ B) C := Set.disjoint_left.2 fun ω h h' => by
    have c0 := h' 0 (by simp)
    have c1 := h' 1 (by simp)
    rcases h with h | h
    · have a := h 0 (by simp)
      simp [a] at c0
    · have b := h 1 (by simp)
      simp [b] at c1
  have hmeas : ∀ (F : Finset ℕ) (x : ℕ → Bool), MeasurableSet {ω : ℕ → Bool | ∀ i ∈ F, ω i = x i} :=
    fun F x => by
      have : {ω : ℕ → Bool | ∀ i ∈ F, ω i = x i} = Set.pi F fun i => {x i} := by ext ω; simp
      rw [this]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => measurableSet_singleton _
  refine le_trans (le_of_eq ?_) (measure_mono (Set.union_subset (Set.union_subset hA hB) hC))
  rw [measure_union hABC (hmeas _ _), measure_union hAB (hmeas _ _), bits_cylinder,
    bits_cylinder, bits_cylinder, show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
  norm_cast
  refine NNReal.eq ?_
  simp only [Finset.card_singleton]
  norm_num

/-- **The maximal inequality needs joint independence**: the draws are measurable, have the law and
are pairwise independent, and the level `2/3` times the probability that the average charge of the
first `n` draws reaches it at some `n` is more than the expected charge. -/
theorem expectedCharge_lt_mul_measure_exists_ge :
    (∀ i, Measurable (draw i)) ∧
      (∀ i, HasLaw (draw i) (twoLeaves.derivPMF fairLaw.rows finishes).toMeasure bits) ∧
      (Pairwise fun i j => draw i ⟂ᵢ[bits] draw j) ∧
      twoLeaves.expectedCharge leafCharge fairLaw.rows () < ((2 / 3 : ℝ≥0) : ℝ≥0∞) *
        bits {ω | ∃ n, ((2 / 3 : ℝ≥0) : ℝ≥0∞) ≤
          (Corpus.ofSeq (fun i => draw i ω) n).pooledCharge leafCharge ()} := by
  refine ⟨measurable_draw, hasLaw_draw, pairwise_indepFun_draw, ?_⟩
  refine lt_of_lt_of_le ?_ (mul_le_mul_right le_measure_exists_ge _)
  rw [expectedCharge_start, ← ENNReal.coe_mul, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
  norm_num

end PairwiseDrawsWitness

end CountableSkeleton

end PricedGrammars
