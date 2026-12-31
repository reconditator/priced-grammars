/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment
import Mathlib.Algebra.CharP.Defs

/-!
# The first-moment layer under consistency

The first-moment layer of a skeleton — census moments as powers of the mean matrix, the
expected total census and the expected derivation size — holds for every offspring law whose
complete derivations have total mass one (a *consistent* law, in Booth and Thompson's sense; *tight*
in Chi and Geman's), not only for subcritical ones. This
file states that layer under consistency alone.

## Main definitions

* `derivPMFOfConsistent` — the derivation law of a consistent offspring law (complete derivations
  of total mass one), as a `PMF`.

## Main results

* `derivMoment_eq_of_consistent`, `expect_derivTotalCensus_of_consistent`,
  `expect_derivSize_of_consistent` — the first-moment layer for every offspring law `L`
  with `∀ T, mass L T = 1`: the `k`-th census moment is the `k`-th power of the mean
  matrix, and the expected size is `∑' k, (Mᵏ *ᵥ 𝟙) R`.

## Modeling decisions

* **Consistency in place of subcriticality.**
  `PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment`
  states the first-moment layer under `IsSubcritical L`; the statements here take instead
  `hcons : ∀ T, mass L T = 1`. Subcriticality gives consistency
  (`DerivationLaw.mass_eq_one`), so these statements apply to every subcritical law
  and also to every consistent law that is not subcritical.
* **Values in `ℝ≥0∞`.** Masses, moments and expectations are `ℝ≥0∞`-valued, so an infinite
  expectation is the value `⊤`.

## Scope

* The first-moment statements assume consistency `∀ T, mass L T = 1`; the module does not
  prove that any given law is consistent.
* No rate or tail of the size distribution is given; only the first moment is computed.

## Tags

derivation size, skeleton, offspring law, consistency, first moment
-/

@[expose] public section

open scoped ENNReal Matrix BigOperators

open PricedGrammars

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace CriticalSize

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The first-moment layer, under consistency alone

The statements of `PricedGrammars.DerivationLaw.BranchingProcess.DerivationMoment`, with
the hypothesis
`IsSubcritical L` replaced by consistency `∀ T, mass L T = 1`. The hypothesis-free helpers
of that module (`tsum_finsetSum`, `sum_productionLaw_mul_sum`, `derivCensus_node_succ_cast`,
`derivTotalCensus`, `derivSize`) are used as they stand. -/

omit [DecidableEq V] in
/-- **The step, under consistency.** For depth-adjacent functionals, the
weighted sum over trees at a rule resolves into the production distribution and
the offspring. This is `tsum_weight_step` with `IsSubcritical` replaced by
`mass = 1`. -/
lemma tsum_weight_step_of_consistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (φ ψ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (hnode : ∀ (T : V) (p : G.Production T)
        (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U),
      ψ T (.node p ch)
        = ∑ c : Σ U : V, Fin (G.mult T p U), φ c.1 (ch c.1 c.2))
    {R : V} :
    (∑' w : G.Derivation R, derivMass L w * ψ R w)
      = ∑ p : G.Production R, L.productionLaw R p *
          ∑ T : V, (G.mult R p T : ℝ≥0∞)
            * (∑' w : G.Derivation T, derivMass L w * φ T w) :=
  LawVisitation.tsum_weight_step_of_mass_eq_one L φ ψ hnode (hcons R)

omit [DecidableEq V] in
/-- The step, in mean-matrix form, under consistency. -/
lemma tsum_weight_step_mulVec_of_consistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (φ ψ : ∀ T : V, G.Derivation T → ℝ≥0∞)
    (hnode : ∀ (T : V) (p : G.Production T)
        (ch : ∀ U, Fin (G.mult T p U) → G.Derivation U),
      ψ T (.node p ch)
        = ∑ c : Σ U : V, Fin (G.mult T p U), φ c.1 (ch c.1 c.2))
    {R : V} :
    (∑' w : G.Derivation R, derivMass L w * ψ R w)
      = ∑ T : V, lawMeanMatrix L R T
          * (∑' w : G.Derivation T, derivMass L w * φ T w) :=
  (tsum_weight_step_of_consistent L hcons φ ψ hnode).trans (sum_productionLaw_mul_sum L _)

/-- **First moment of the random tree, under consistency**: for a law of total mass one at every
rule, the `k`-th census moment is the `k`-th power of the mean matrix. -/
theorem derivMoment_eq_of_consistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (k : ℕ) (R S : V) : derivMoment L k R S = (lawMeanMatrix L ^ k) R S := by
  classical
  induction k generalizing R with
  | zero =>
      rw [pow_zero, Matrix.one_apply, derivMoment]
      have hw : ∀ w : G.Derivation R,
          derivMass L w * (derivCensus w 0 S : ℝ≥0∞)
            = derivMass L w * (if R = S then 1 else 0) := by
        intro w
        rw [derivCensus_zero]
        by_cases hRS : R = S
        · subst hRS; simp [single]
        · simp [single, hRS, Ne.symm hRS]
      rw [tsum_congr hw, ENNReal.tsum_mul_right, ← mass, hcons R, one_mul]
  | succ k ih =>
      rw [derivMoment,
        tsum_weight_step_mulVec_of_consistent L hcons (fun T w => (derivCensus w k S : ℝ≥0∞))
          (fun T w => (derivCensus w (k + 1) S : ℝ≥0∞))
          (fun T p ch => derivCensus_node_succ_cast p ch k S)]
      have hI : ∀ T,
          (∑' w : G.Derivation T, derivMass L w * (derivCensus w k S : ℝ≥0∞))
            = (lawMeanMatrix L ^ k) T S := fun T => ih T
      simp only [hI]
      rw [pow_succ' (lawMeanMatrix L) k, Matrix.mul_apply]

omit [DecidableEq V] in
/-- **The law of a complete derivation, under consistency.** `derivPMF`, with
`IsSubcritical` replaced by the conclusion it is used for. -/
noncomputable def derivPMFOfConsistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (R : V) : PMF (G.Derivation R) :=
  ⟨fun w => derivMass L w, by
    have h : HasSum (fun w : G.Derivation R => derivMass L w) (mass L R) :=
      ENNReal.summable.hasSum
    rwa [hcons R] at h⟩

omit [DecidableEq V] in
/-- The derivation law of a consistent offspring law evaluates to the probability of
the derivation. -/
@[simp] lemma derivPMFOfConsistent_apply (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    {R : V} (w : G.Derivation R) : derivPMFOfConsistent L hcons R w = derivMass L w := rfl

/-- **Expected total census, under consistency.** -/
theorem expect_derivTotalCensus_of_consistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (y : V → ℝ≥0∞) (R : V) :
    PMF.expect (derivPMFOfConsistent L hcons R) (fun w => derivTotalCensus G w y)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ y) R := by
  classical
  rw [PMF.expect_def]
  have h1 : ∀ w : G.Derivation R,
      derivPMFOfConsistent L hcons R w * derivTotalCensus G w y
        = ∑' k, ∑ S, derivMass L w * ((derivCensus w k S : ℝ≥0∞) * y S) := by
    intro w
    rw [derivPMFOfConsistent_apply, derivTotalCensus, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun k => Finset.mul_sum _ _ _
  rw [tsum_congr h1, ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [tsum_finsetSum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h2 : ∀ w : G.Derivation R,
      derivMass L w * ((derivCensus w k S : ℝ≥0∞) * y S)
        = (derivMass L w * (derivCensus w k S : ℝ≥0∞)) * y S :=
    fun w => (mul_assoc _ _ _).symm
  rw [tsum_congr h2, ENNReal.tsum_mul_right, ← derivMoment, derivMoment_eq_of_consistent L hcons]

/-- **Expected derivation size, under consistency.** The expected number of
individuals in the whole random tree. -/
theorem expect_derivSize_of_consistent (L : ProperLaw G) (hcons : ∀ T, mass L T = 1)
    (R : V) :
    PMF.expect (derivPMFOfConsistent L hcons R) (fun w => derivSize G w)
      = ∑' k, ((lawMeanMatrix L ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R :=
  expect_derivTotalCensus_of_consistent L hcons _ R

end CriticalSize

end PricedGrammars
