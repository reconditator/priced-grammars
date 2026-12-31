/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Countable.PooledEqPlugIn
public import PricedGrammars.Witness.CountableInexactChainReadingsWitness
import PricedGrammars.Countable.DerivationLawIdentification
import PricedGrammars.Countable.PooledConsistency
import PricedGrammars.Witness.CountableInexactChainSpineWitness

/-!
# Witness: on the inexact chain the pooled estimate lands on the read-off of the priced law

The chain `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 0`) at the unit charge, with the share profile
`InexactChainWitness.shares` (`sp(a at R_n) = 1/(2(2 + 2^n))`), prices the law `(1/2, 1/2)` at
every rule (`InexactChainWitness.pricingOutput_solvedCharge`), whose expected size is `2` from
every rule. Draw derivations from `R_0` independently from that law: almost surely, at every rule
`R_k`, the pooled subtree charge tends to `2` (the law's expected charge, not the solved charge
`2 + 2^k`), and the pooled estimate tends to `(1/4, 3/4)`, the exact read-off of the law, not the
profile `sp` that priced it. The chain is a tree of references, so the plug-in estimate equals the
pooled one for every corpus and has the same limit.

## Main results

* `InexactChainWitness.expectedSize_halfLaw` — the law `(1/2, 1/2)` has expected size `2` from
  every rule (that it finishes from every rule is `InexactChainWitness.extinctionVector_halfLaw`
  of the readings witness on the same chain).
* `InexactChainWitness.treeLawVisitation_halfLaw_ne_zero` — it visits every rule from `R_0`.
* `InexactChainWitness.ae_tendsto_pooledCharge_halfLaw`,
  `InexactChainWitness.ae_tendsto_pooledEstimate_halfLaw` — the two almost-sure limits, at every
  rule `R_k`, for independent draws from `R_0` with the law of the derivation of `(1/2, 1/2)`.
* `InexactChainWitness.isReferenceTree_passStop`,
  `InexactChainWitness.pooledEstimate_eq_plugInEstimate_passStop` — on the chain the pooled and
  plug-in estimates are equal for every corpus;
  `InexactChainWitness.ae_tendsto_plugInEstimate_halfLaw` — the plug-in limit `(1/4, 3/4)`.

## Modeling decisions

* The draws are any pairwise independent random derivations from `R_0`, on any measurable space
  `Ω`, each with the law `derivPMF` of `(1/2, 1/2)`; the derivations carry the discrete
  σ-algebra (`CountableSkeleton.Derivation.instMeasurableSpace`).
* The base shares at unvisited rules are arbitrary; every rule is visited, so they never enter a
  limit.

## Scope

* A witness: one skeleton, one charge, one law. The general statement is
  `CountableSkeleton.ae_tendsto_pooledEstimate`.
* The telescoped form `Γ̂^pl(R_k) = Σ_{j≥k} cnt(R_j)/cnt(R_k)` of the plug-in charge is not
  stated; the equality of the two estimates is.

## Tags

witness, inexact chain, pooled estimate, strong consistency, exact read-off
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace InexactChainWitness

/-- The law `(1/2, 1/2)` has expected size `2` from every rule. -/
theorem expectedSize_halfLaw (n : ℕ) : passStop.expectedSize halfLaw.rows n = 2 := by
  rw [← expectedCharge_unitCharge, expectedCharge_halfLaw]

/-- **The law `(1/2, 1/2)` visits every rule from `R_0`.** -/
theorem treeLawVisitation_halfLaw_ne_zero (k : ℕ) : passStop.treeLawVisitation halfLaw.rows 0 k ≠ 0
    := by
  induction k with
  | zero => exact treeLawVisitation_self_ne_zero _ 0
  | succ k ih =>
    refine treeLawVisitation_ne_zero_of_mem_support ih (p := true) ?_ ?_
    · rw [halfLaw_rows]; exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
    · simp

/-- **The chain is a tree of references below `R_0`**: `R_{n+1}` is referenced from `R_n` only,
and `R_0` from no rule. -/
theorem isReferenceTree_passStop : passStop.IsReferenceTree 0 := by
  refine ⟨fun S T T' p p' h h' => ?_, fun T p => ?_⟩
  · have h1 := (Finsupp.single_apply_ne_zero.mp h).1
    have h2 := (Finsupp.single_apply_ne_zero.mp h').1
    omega
  · simp

/-- **On the chain the pooled estimate is the plug-in estimate**, for every corpus from `R_0`, at
every charge and base. -/
theorem pooledEstimate_eq_plugInEstimate_passStop (c : passStop.Corpus 0)
    (γ : ∀ n, passStop.Production n → ℝ≥0) (m0 : ∀ n, passStop.Production n → ℝ≥0∞) :
    c.pooledEstimate γ m0 = c.plugInEstimate γ m0 :=
  c.pooledEstimate_eq_plugInEstimate γ isReferenceTree_passStop m0

variable {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {τ : ℕ → Ω → passStop.Derivation 0}

/-- **The pooled subtree charge tends to the law's expected charge `2`** at every rule `R_k`, for
independent draws from `R_0` with the law of the derivation of `(1/2, 1/2)`. Here the charge is the
unit charge. -/
theorem ae_tendsto_pooledCharge_halfLaw
    (hlaw : ∀ i, HasLaw (τ i)
      (passStop.derivPMF halfLaw.rows (extinctionVector_halfLaw 0)).toMeasure P)
    (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j) (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (Corpus.ofSeq (fun i => τ i ω) n).pooledCharge passStop.unitCharge k) atTop (𝓝 2) := by
  have h := ae_tendsto_pooledCharge halfLaw (extinctionVector_halfLaw 0) hlaw hindep
    passStop.unitCharge (treeLawVisitation_halfLaw_ne_zero k)
    (treeLawVisitation_ne_top_of_expectedCharge_ne_top passStop.isPositiveCharge_unitCharge
      halfLaw
      (by rw [expectedCharge_halfLaw]; exact ENNReal.ofNat_ne_top) k)
    (by rw [expectedCharge_halfLaw]; exact ENNReal.ofNat_ne_top)
  simpa only [expectedCharge_halfLaw] using h

/-- **The pooled estimate tends to the exact read-off `(1/4, 3/4)`** at every rule `R_k`, for
independent draws from `R_0` with the law of the derivation of `(1/2, 1/2)`, and any base shares.
Here the charge is the unit charge. -/
theorem ae_tendsto_pooledEstimate_halfLaw
    (hlaw : ∀ i, HasLaw (τ i)
      (passStop.derivPMF halfLaw.rows (extinctionVector_halfLaw 0)).toMeasure P)
    (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j) (m0 : ∀ n, passStop.Production n → ℝ≥0∞)
    (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate passStop.unitCharge m0 k false) atTop
        (𝓝 4⁻¹) ∧
      Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).pooledEstimate passStop.unitCharge m0 k true) atTop
        (𝓝 (3 / 4)) := by
  have : Finite (passStop.Production k) := inferInstanceAs (Finite Bool)
  have h := ae_tendsto_pooledEstimate halfLaw (extinctionVector_halfLaw 0) hlaw hindep
    passStop.isPositiveCharge_unitCharge
    (by rw [expectedCharge_halfLaw]; exact ENNReal.ofNat_ne_top)
    m0 (treeLawVisitation_halfLaw_ne_zero k)
  filter_upwards [h] with ω hω
  obtain ⟨h1, h2⟩ := InexactChainSpineWitness.chartInv_halfLaw k
  exact ⟨h1 ▸ hω false, h2 ▸ hω true⟩

/-- **The plug-in estimate also tends to the exact read-off `(1/4, 3/4)`** at every rule `R_k`, for
independent draws from `R_0` with the law of the derivation of `(1/2, 1/2)`, and any base shares.
Here the charge is the unit charge. -/
theorem ae_tendsto_plugInEstimate_halfLaw
    (hlaw : ∀ i, HasLaw (τ i)
      (passStop.derivPMF halfLaw.rows (extinctionVector_halfLaw 0)).toMeasure P)
    (hindep : Pairwise fun i j => τ i ⟂ᵢ[P] τ j) (m0 : ∀ n, passStop.Production n → ℝ≥0∞)
    (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).plugInEstimate passStop.unitCharge m0 k false) atTop
        (𝓝 4⁻¹) ∧
      Tendsto (fun n : ℕ =>
        (Corpus.ofSeq (fun i => τ i ω) n).plugInEstimate passStop.unitCharge m0 k true) atTop
        (𝓝 (3 / 4)) := by
  filter_upwards [ae_tendsto_pooledEstimate_halfLaw hlaw hindep m0 k] with ω hω
  simp_rw [← pooledEstimate_eq_plugInEstimate_passStop]
  exact hω

end InexactChainWitness

end CountableSkeleton

end PricedGrammars
