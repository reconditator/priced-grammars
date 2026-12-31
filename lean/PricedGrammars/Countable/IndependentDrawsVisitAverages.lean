/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.DerivationMeasurable
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Countable.WholeSubtreeSkeleton

/-!
# Averages over the visits of independent draws, at any expected charge from the start

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`. Let
`T` be a visited rule for which the expected number of visits to `T` in a derivation from `T` is
finite. This module proves that the averages of a finite statistic over all visits to `T` in the
first `n` draws converge almost surely, whatever the expected visits to `T` from `s`. At a charge
positive on every production the pooled subtree charge does so at every visited rule of finite
expected charge, whatever the expected charge from `s`.

## Main results

* `CountableSkeleton.ae_tendsto_nodeSum_div_ruleCount` — the average of a finite statistic of the
  subtree over the visits to such a rule tends to its mean over the derivations from the rule.
* `CountableSkeleton.ae_tendsto_pooledCharge_of_iIndepFun` — the pooled subtree charge at a visited
  rule of finite expected charge tends to the expected charge.
* `CountableSkeleton.ae_tendsto_tsum_countFreq_mul` — the average of a finite statistic of the
  productions over the visits to such a rule tends to its mean under the row of the law.

## Modeling decisions

* **The data model**: random derivations `Y i` from `s`, jointly independent, each with the law
  `CountableSkeleton.derivPMF` of `Q`; the corpora are the unweighted
  `CountableSkeleton.Corpus.ofSeq` of the first `n`.
* **The averages** are read as quotients of two solutions of count systems of the draws folded at
  the rule (`CountableSkeleton.Derivation.fold`: the subtree at each topmost visit, one with no
  visit to the rule above it, becomes one production). One solution is for the statistic, one for
  the visits, each an average over the topmost visits.

## Scope

* Joint independence of the draws is assumed.
* The limits hold outside a null set that depends on the rule.

## Tags

average over visits, strong consistency, ratio of sums, infinite mean, subtree charge
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

section Draws

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → G.Derivation s} (hm : ∀ i, Measurable (Y i))

omit [IsProbabilityMeasure P] in
include hm in
/-- A function of the corpus of the first `n` draws is measurable. -/
theorem measurable_ofSeq (n : ℕ) (F : G.Corpus s → ℝ≥0∞) :
    Measurable fun ω => F (Corpus.ofSeq (fun i => Y i ω) n) :=
  (measurable_of_countable (fun x : Fin n → G.Derivation s =>
    F ⟨n, x, fun _ => 1, fun _ => one_pos⟩)).comp (measurable_pi_iff.2 fun i : Fin n => hm i)

variable (hlaw : ∀ i, HasLaw (Y i) (G.derivPMF Q.rows hs).toMeasure P) (hind : iIndepFun Y P)
include hm hlaw hind

/-- **The average over the visits of independent draws to a rule** `T` of a finite statistic `r` of
the subtree, `0` at the other rules, tends almost surely to its mean `𝔼_T[r]` over the derivations
from `T`, at a visited rule `T` that is expected to be visited finitely often in a derivation from
`T`. Here the draws are of a law that finishes from the start. -/
theorem ae_tendsto_nodeSum_div_ruleCount {T : V} (hv : G.treeLawVisitation Q.rows s T ≠ 0)
    (hvt : G.treeLawVisitation Q.rows T T ≠ ⊤) {r : ∀ R, G.Derivation R → ℝ≥0∞}
    (hr : ∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0) (hrt : ∀ R σ, r R σ ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ range n, (Y i ω).nodeSum r) /
      (Corpus.ofSeq (fun i => Y i ω) n).ruleCount T) atTop
      (𝓝 (∑' σ : G.Derivation T, G.derivMass Q.rows σ * r T σ)) := by
  classical
  have hT := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hU : ∀ S ∈ ({T} : Set V), G.extinctionVector Q.rows S = 1 := fun S hS => by
    rw [Set.mem_singleton_iff.1 hS]; exact hT
  have hmean : ∀ r : ∀ R, G.Derivation R → ℝ≥0∞,
      (∀ R, R ≠ T → ∀ σ : G.Derivation R, r R σ = 0) →
      ∑' σ : G.Derivation T, G.derivMass Q.rows σ * σ.nodeSum r =
        G.treeLawVisitation Q.rows T T * ∑' σ : G.Derivation T, G.derivMass Q.rows σ * r T σ := by
    intro r hr
    rw [tsum_derivMass_mul_nodeSum_eq Q r hT, potential_eq_tsum_treeLawVisitation_mul,
      tsum_eq_single T fun R hR => ?_]
    rw [ENNReal.tsum_eq_zero.2 fun σ => by rw [hr R hR σ, mul_zero], mul_zero]
  have hTT : G.treeLawVisitation Q.rows T T ≠ 0 := by
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same]
    exact (zero_lt_one.trans_le le_self_add).ne'
  have hA := ae_tendsto_nodeSum_div_ruleCount_fold Q hs hU hm hlaw hind (Set.mem_singleton T) hv
    (fun S hS h => absurd hS h) hr hrt
  have hB := ae_tendsto_nodeSum_div_ruleCount_fold Q hs hU hm hlaw hind (Set.mem_singleton T) hv
    (fun S hS h => absurd hS h) (r := fun R _ => if R = T then 1 else 0)
    (fun R hR _ => if_neg hR) (fun R _ => by split_ifs <;> simp)
  rw [hmean r hr] at hA
  rw [hmean _ fun R hR _ => if_neg hR] at hB
  simp only [if_true, mul_one] at hB
  rw [tsum_derivMass, hT, mul_one] at hB
  filter_upwards [hA, hB] with ω hA hB
  have h := ENNReal.Tendsto.div hA (Or.inr hTT) hB (Or.inl hvt)
  rw [mul_comm, ENNReal.mul_div_cancel_right hTT hvt] at h
  refine h.congr' ?_
  filter_upwards [hB.eventually_ne hTT, hB.eventually_ne hvt] with n h0 ht
  have hKt := (Corpus.ofSeq (fun i => (Y i ω).fold {T}) n).ruleCount_ne_top T
  have hK0 : (Corpus.ofSeq (fun i => (Y i ω).fold {T}) n).ruleCount T ≠ 0 := by
    intro hK
    rw [hK] at h0 ht
    by_cases hz : ∑ i ∈ range n, (Y i ω).nodeSum (fun R _ => if R = T then 1 else 0) = 0
    · exact h0 (by rw [hz, ENNReal.zero_div])
    · exact ht (ENNReal.div_zero hz)
  have key : ∀ a b : ℝ≥0∞, a / (Corpus.ofSeq (fun i => (Y i ω).fold {T}) n).ruleCount T /
      (b / (Corpus.ofSeq (fun i => (Y i ω).fold {T}) n).ruleCount T) = a / b := fun a b => by
    rw [div_eq_mul_inv a, div_eq_mul_inv b]
    exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 hKt) (ENNReal.inv_ne_top.2 hK0)
  rw [key, Corpus.ofSeq_ruleCount]
  simp_rw [Derivation.visitCount_eq_nodeSum]

/-- **The pooled subtree charge of independent draws at a visited rule tends to its expected
charge** almost surely, where that is finite and the charge is positive on every production, with no
hypothesis on the expected charge from the start. Here the draws are of a law that finishes from the
start. -/
theorem ae_tendsto_pooledCharge_of_iIndepFun {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {T : V} (hv : G.treeLawVisitation Q.rows s T ≠ 0)
    (hfin : G.expectedCharge γ Q.rows T ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => Y i ω) n).pooledCharge γ T) atTop
      (𝓝 (G.expectedCharge γ Q.rows T)) := by
  classical
  have h := ae_tendsto_nodeSum_div_ruleCount Q hs hm hlaw hind hv
    (treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hfin T)
    (r := fun R σ => if R = T then σ.accumulatedCharge γ else 0) (fun R hR _ => if_neg hR)
    (fun R σ => by
      split_ifs
      · exact σ.accumulatedCharge_ne_top γ
      · exact ENNReal.zero_ne_top)
  simp only [if_true] at h
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q
    (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv)] at h
  filter_upwards [h] with ω hω
  exact hω.congr fun n => by rw [Corpus.pooledCharge, Corpus.ofSeq_subtreeCharge]; rfl

/-- **The average of a finite statistic of the productions over the visits of independent draws to a
rule** tends almost surely to its mean under the row of the law, at a visited rule that is expected
to be visited finitely often in a derivation from itself. Here the draws are of a law that finishes
from the start. -/
theorem ae_tendsto_tsum_countFreq_mul {R : V} (hv : G.treeLawVisitation Q.rows s R ≠ 0)
    (hvt : G.treeLawVisitation Q.rows R R ≠ ⊤) (f : G.Production R → ℝ≥0∞) (hf : ∀ q, f q ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      ∑' q, G.countFreq (Corpus.ofSeq (fun i => Y i ω) n).count R q * f q) atTop
      (𝓝 (∑' q, Q.rows R q * f q)) := by
  classical
  have hR := extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hv
  have hRR : G.treeLawVisitation Q.rows R R ≠ 0 := by
    rw [treeLawVisitation_eq_single_add, Pi.add_apply, Pi.single_eq_same]
    exact (zero_lt_one.trans_le le_self_add).ne'
  have hr : ∀ T, T ≠ R → ∀ σ : G.Derivation T, statisticAt f T σ = 0 := fun T hT σ =>
    statisticAt_of_ne hT f σ
  have h := ae_tendsto_nodeSum_div_ruleCount Q hs hm hlaw hind hv hvt hr fun T σ => by
    by_cases hT : T = R
    · subst hT
      rw [statisticAt_self]
      exact hf _
    · rw [hr T hT]
      exact ENNReal.zero_ne_top
  have hmean : ∑' σ : G.Derivation R, G.derivMass Q.rows σ * statisticAt f R σ =
      ∑' q, Q.rows R q * f q := by
    refine (ENNReal.mul_right_inj hRR hvt).1 ?_
    rw [← tsum_derivMass_mul_statisticSumAt Q hR f]
    simp_rw [Derivation.statisticSumAt_eq_nodeSum]
    rw [tsum_derivMass_mul_nodeSum_eq Q _ hR, potential_eq_tsum_treeLawVisitation_mul,
      tsum_eq_single R fun T hT => ?_]
    rw [ENNReal.tsum_eq_zero.2 fun σ => by rw [hr T hT σ, mul_zero], mul_zero]
  rw [hmean] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  simp_rw [countFreq_apply, div_eq_mul_inv, mul_right_comm _ (G.ruleMass _ _)⁻¹]
  rw [ENNReal.tsum_mul_right, tsum_ofSeq_count_mul]
  simp_rw [Derivation.statisticSumAt_eq_nodeSum]
  rfl

end Draws

end CountableSkeleton

end PricedGrammars
