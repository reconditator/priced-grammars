/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.CorpusCountSystemFinite
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PlugInConsistency
import PricedGrammars.Countable.PooledConsistency

/-!
# The plug-in estimate from independent derivations on a countable skeleton

Draw finished derivations from a start `s` independently from a law `Q` that finishes from `s`, at a
charge positive on every production with `Γ̄^γ_Q(s) < ∞`. This module proves that almost surely, at
once at every rule the law visits from `s`, the solution of the count system of the first `n` draws
tends to the law's expected charge, and the plug-in estimate tends to the exact read-off of the law
at every production of the rule, a rule with infinitely many productions included. No charge floor
is assumed.

## Main results

* `CountableSkeleton.ae_tendsto_plugIn` — the almost sure limits of the solved charges and of the
  shares of the plug-in.
* `CountableSkeleton.ae_tendsto_charge_div` — the strong law for the charge per draw.
* `CountableSkeleton.ae_forall_tendsto_count_div_and_ruleCount_div` — the strong laws of the counts
  and of the visits, at once at every visited rule.

## Modeling decisions

* **The data model** is that of `CountableSkeleton.ae_tendsto_pooledEstimate`: random derivations
  `τ i` from `s`, pairwise independent, each with the law `CountableSkeleton.derivPMF` of `Q`; the
  corpora are the unweighted `CountableSkeleton.Corpus.ofSeq` of the first `n` draws.
* **One exceptional set.** The limits hold outside one null set for all visited rules and all their
  productions together; the rule type is not assumed countable.
* **The limit is the exact read-off of the law** (`CountableSkeleton.chartInv`).

## Scope

* The law is assumed to finish from the start, so that its draws are finished derivations.
* Weighted corpora are not treated, and no rate of convergence is given.

## Tags

strong law of large numbers, plug-in estimate, strong consistency, exact read-off, corpus
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The charge of the first `n` draws** is the sum of their total charges. -/
theorem Corpus.tsum_ofSeq_count_mul_charge (γ : ∀ R, G.Production R → ℝ≥0) {s : V}
    (σ : ℕ → G.Derivation s) (n : ℕ) :
    ∑' R, ∑' p, (Corpus.ofSeq σ n).count R p * (γ R p : ℝ≥0∞) =
      ∑ i ∈ range n, (σ i).accumulatedCharge γ := by
  simp_rw [Corpus.ofSeq_count, Finset.sum_mul]
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.tsum_tsum_useCount_mul, Derivation.statisticSum_charge]

/-- The total weight of the corpus of the first `n` draws is `n`. -/
theorem Corpus.ofSeq_totalWeight {s : V} (σ : ℕ → G.Derivation s) (n : ℕ) :
    (Corpus.ofSeq σ n).totalWeight = n := by
  change ∑ _i : Fin n, ((1 : ℝ≥0) : ℝ≥0∞) = n
  simp

section StrongLaw

variable (Q : G.ProperLaw) {s : V} (hs : G.extinctionVector Q.rows s = 1)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τ : ℕ → Ω → G.Derivation s}
  (hlaw : ∀ i, HasLaw (τ i) (G.derivPMF Q.rows hs).toMeasure P)
  (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j)
include hlaw hindep

/-- **The charge per draw converges** almost surely to the law's expected charge at the start, where
that is finite. Here the draws are pairwise independent derivations from `s`, each with the law of
`Q`, which finishes from `s`. -/
theorem ae_tendsto_charge_div (γ : ∀ R, G.Production R → ℝ≥0)
    (hy : G.expectedCharge γ Q.rows s ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (∑' R, ∑' p, (Corpus.ofSeq (fun i => τ i ω) n).count R p * (γ R p : ℝ≥0∞)) / n) atTop
      (𝓝 (G.expectedCharge γ Q.rows s)) := by
  have h := ae_tendsto_sum_div_tsum_derivMass Q hs hlaw hindep (fun σ => σ.accumulatedCharge γ)
    (fun σ => σ.accumulatedCharge_ne_top γ)
    (by rwa [tsum_derivMass_mul_accumulatedCharge_eq γ Q hs])
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q hs] at h
  simpa only [Corpus.tsum_ofSeq_count_mul_charge] using h

/-- **The strong laws of the counts and of the visits**: at a positive charge with finite expected
charge at `s`, almost surely and at once at every rule the law visits, the counts per draw of its
productions converge to their expected uses and the visits per draw to the expected visits. Here the
draws are pairwise independent derivations from `s`, each with the law of `Q`, which finishes from
`s`. -/
theorem ae_forall_tendsto_count_div_and_ruleCount_div {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (hy : G.expectedCharge γ Q.rows s ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      (∀ p, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).count R p / n) atTop
        (𝓝 (G.treeLawExpectedUses Q.rows s R p))) ∧
      Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).ruleCount R / n) atTop
        (𝓝 (G.treeLawVisitation Q.rows s R)) := by
  have hvt := treeLawVisitation_ne_top_of_expectedCharge_ne_top hγ Q hy
  refine (ae_ball_iff (countable_treeLawVisitation_ne_zero Q hs)).2 fun R _ => ?_
  refine (ae_all_iff.2 fun p => ae_tendsto_count_div Q hs hlaw hindep p ?_).and
    (ae_tendsto_ruleCount_div Q hs hlaw hindep (hvt R))
  exact ENNReal.mul_ne_top (hvt R)
    (ne_top_of_le_ne_top ENNReal.one_ne_top ((Q.productionLaw R).coe_le_one p))

/-- **The plug-in is strongly consistent on a countable skeleton**: for a law finishing from `s`
with finite expected charge at `s`, under a charge positive on every production, almost surely, at
every rule `R` the law visits from `s`, the solution of the count system of the first `n` pairwise
independent draws tends to `Γ̄^γ_Q(R)`, and the plug-in estimate tends to the exact read-off
`Q(p|R)·Γ̄^γ_Q(p)/Γ̄^γ_Q(R)` at every production of `R`, at any base shares. -/
theorem ae_tendsto_plugIn {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    (hy : G.expectedCharge γ Q.rows s ≠ ⊤) (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    ∀ᵐ ω ∂P, ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 →
      Tendsto (fun n : ℕ =>
        G.countSystemSolution γ (Corpus.ofSeq (fun i => τ i ω) n).count R) atTop
        (𝓝 (G.expectedCharge γ Q.rows R)) ∧
      ∀ p, Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).plugInEstimate γ m0 R p) atTop
        (𝓝 (G.chartInv γ Q R p)) := by
  filter_upwards [ae_forall_tendsto_count_div_and_ruleCount_div Q hs hlaw hindep hγ hy,
    ae_tendsto_charge_div Q hs hlaw hindep γ hy] with ω hω hC R hR
  have hroot : ∀ n : ℕ, (Corpus.ofSeq (fun i => τ i ω) n).rootMass s = n := fun n => by
    rw [Corpus.rootMass, if_pos rfl, Corpus.ofSeq_totalWeight]
  have ha0 : ∀ᶠ n : ℕ in atTop, (Corpus.ofSeq (fun i => τ i ω) n).rootMass s ≠ 0 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [hroot]
    exact Nat.cast_ne_zero.2 hn
  have hat : ∀ᶠ n : ℕ in atTop, (Corpus.ofSeq (fun i => τ i ω) n).rootMass s ≠ ⊤ :=
    Eventually.of_forall fun n => by
      rw [hroot]
      exact ENNReal.natCast_ne_top n
  have hflow : ∀ᶠ n : ℕ in atTop, G.ConservesFlow (Corpus.ofSeq (fun i => τ i ω) n).count
      (Corpus.ofSeq (fun i => τ i ω) n).rootMass :=
    Eventually.of_forall fun n => (Corpus.ofSeq (fun i => τ i ω) n).conservesFlow
  have hlim : ∀ R (p : G.Production R), G.treeLawExpectedUses Q.rows s R p ≠ 0 →
      Tendsto (fun n : ℕ => (Corpus.ofSeq (fun i => τ i ω) n).count R p /
        (Corpus.ofSeq (fun i => τ i ω) n).rootMass s) atTop
        (𝓝 (G.treeLawExpectedUses Q.rows s R p)) := fun R p hp => by
    simp_rw [hroot]
    exact (hω R (left_ne_zero_of_mul hp)).1 p
  have hvis : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → (∃ c : ℝ≥0, 0 < c ∧ ∀ p, c ≤ γ R p) ∨
      Tendsto (fun n : ℕ => G.ruleMass (Corpus.ofSeq (fun i => τ i ω) n).count R /
        (Corpus.ofSeq (fun i => τ i ω) n).rootMass s) atTop
        (𝓝 (G.treeLawVisitation Q.rows s R)) := fun R hR => Or.inr <| by
    simp_rw [hroot]
    exact (hω R hR).2
  have hC' : Tendsto (fun n : ℕ =>
      (∑' R, ∑' p, (Corpus.ofSeq (fun i => τ i ω) n).count R p * (γ R p : ℝ≥0∞)) /
        (Corpus.ofSeq (fun i => τ i ω) n).rootMass s) atTop
      (𝓝 (G.expectedCharge γ Q.rows s)) := by
    simp_rw [hroot]
    exact hC
  exact ⟨tendsto_countSystemSolution_of_tendsto_charge hγ hy ha0 hat hlim hflow hvis hC' hR,
    fun p => tendsto_countSystemShares_of_tendsto_charge hγ hy ha0 hat hlim hflow hvis hC' m0 hR p⟩

end StrongLaw

end CountableSkeleton

end PricedGrammars
