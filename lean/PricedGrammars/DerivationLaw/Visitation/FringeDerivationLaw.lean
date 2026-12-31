/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Fringe
public import PricedGrammars.StructureChange.LiftKeepsStructure
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.Classical.Probability.PMFIntegral
import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticMean
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.StructureChange.LiftBaseLawWitness

/-!
# The fringe decomposition under the derivation law

Pick a rule `S` and a nonnegative statistic `χ` of derivations from `S`. Every node of a
derivation labelled `S` roots a subtree, and the fringe total adds `χ` of those subtrees over all
the `S`-nodes. Under proper rows with a subcritical mean matrix, the expected fringe total from a
start `s` is the expected number of `S`-nodes times the mean of `χ` over derivations from `S`.
Both sides are lower integrals in `[0, ∞]`, so no finiteness or measurability is assumed of `χ`.

A witness shows that the `S`-nodes must be chosen by their ancestry: on `S → a⟨S⟩ | ε`, priced
at the unit charge and shares `(3/2, 1/2)`, summing the subtree size over the nodes whose own
subtree has at least two applications gives `3`, while the expected count of those nodes (`1`)
times the expected derivation size (`2`) gives `2`.

## Main results

* `Skeleton.lintegral_derivFringeTotal_eq_mul` — under proper rows `Q` with
  `ρ(M_Q) < 1`: `𝔼_s[Σ_{S-nodes} χ(subtree)] = 𝔼_s[#S-nodes] · 𝔼_S[χ]`, as lower integrals
  against the derivation measure, for every nonnegative `χ`.
* `Skeleton.lintegral_derivFringeTotal_eq_ofReal_mul` — the same with the first factor read
  as the expected visits `v_s(S)` (a real number, finite under subcriticality).
* `BlockLift.fringeAncestry_witness` — on the one-rule skeleton `BlockLift.stayWitness`
  (`S → a⟨S⟩ | ε`): a priced grammar with the unit charge and shares `(3/2, 1/2)` exists, and every
  such priced grammar has output `(1/2, 1/2)`, solved charge `2`, restricted fringe size total
  `3`, restricted fringe count `1` and expected size `2`.

## Modeling decisions

* The derivation law is `Skeleton.derivationMeasure` of the rows; under subcriticality it is
  the derivation law of the offspring law built from the rows, and the identity is the PMF form of
  the fringe decomposition (`DerivationLaw.expect_derivFringeTotal`) read through that bridge.
* The count of `S`-nodes is `Derivation.visitCount S`; its mean is `expectedVisits` after the
  real value is taken, which loses nothing because the mean is finite at subcritical rows.
* The witness skeleton is `BlockLift.stayWitness`: productions `true` (the stay `a⟨S⟩`) and
  `false` (the exit `ε`), at zero cost. Its derivations are enumerated by `BlockLift.chainDeriv`;
  the one with no stay is the only derivation with fewer than two applications
  (`BlockLift.two_le_nodeCount_iff_ne_chainDeriv`, in `LiftBaseLawWitness`). The restriction
  "subtree has at least two applications" is `2 ≤ nodeCount` of the subtree, folded into the
  statistic.

## Scope

* The identity needs proper rows with `ρ(M_Q) < 1`; off subcriticality the derivation measure is
  the zero measure and nothing is claimed.
* Only the first moment of a fringe total is treated; no variance or higher moment is here.
* The witness is one concrete grammar at one charge and one share vector. It exhibits a
  progeny-chosen node set for which the product formula fails; it proves no general statement
  about restricted node sets.

## Tags

witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The fringe decomposition under the derivation law.** Under proper rows with a subcritical
mean matrix, the expected total of `χ` over the subtrees rooted at the `S`-nodes of a derivation
from `s` is the expected number of `S`-nodes times the mean of `χ` over derivations from `S`. -/
theorem lintegral_derivFringeTotal_eq_mul {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (s S : V) :
    ∫⁻ τ, DerivationLaw.derivFringeTotal χ S τ ∂G.derivationMeasure Q hQ s =
      (∫⁻ τ, (τ.visitCount S : ℝ≥0∞) ∂G.derivationMeasure Q hQ s) *
        ∫⁻ σ, χ S σ ∂G.derivationMeasure Q hQ S := by
  simp only [G.derivationMeasure_eq_toMeasure_derivPMF hQ hsub, PMF.lintegral_toMeasure,
    VisitationNeumann.visitCount_cast, DerivationLaw.expect_derivFringeTotal,
    DerivationLaw.expect_derivVisits]

/-- **The fringe decomposition with the expected visits.** Under proper rows with a subcritical
mean matrix: `𝔼_s[Σ_{S-nodes} χ(subtree)] = v_s(S) · 𝔼_S[χ]` in `[0, ∞]`. -/
theorem lintegral_derivFringeTotal_eq_ofReal_mul {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (χ : ∀ T : V, G.Derivation T → ℝ≥0∞) (s S : V) :
    ∫⁻ τ, DerivationLaw.derivFringeTotal χ S τ ∂G.derivationMeasure Q hQ s =
      ENNReal.ofReal (G.expectedVisits Q hQ s S) *
        ∫⁻ σ, χ S σ ∂G.derivationMeasure Q hQ S := by
  rw [lintegral_derivFringeTotal_eq_mul hQ hsub, expectedVisits_eq, ENNReal.ofReal_toReal
    (VisitationNeumann.lintegral_visitCount_ne_top G hQ hsub s S)]

end Skeleton

namespace BlockLift

open Skeleton DerivationLaw

/-- On `S → a⟨S⟩ | ε`, at the unit charge and shares `(3/2, 1/2)` the value `2` is a fixed point of
the charged operator. -/
theorem isNonnegFixedPoint_threeHalves :
    stayWitness.IsNonnegFixedPoint stayWitness.unitCharge
      (fun (_ : Unit) (p : Bool) => if p then (3 / 2 : ℝ) else 1 / 2) (fun _ => 2) := by
  refine ⟨fun _ => by norm_num, fun R => ?_⟩
  erw [chargedPhiAtShares_apply, sum_production_stayWitness]
  change ((Fintype.card Bool : ℕ) : ℝ) / _ = _
  simp [prodCharge, unitCharge, stayWitness]
  norm_num

/-- **The node set of a fringe decomposition must be chosen by ancestry.** On `S → a⟨S⟩ | ε` a
priced grammar with the unit charge and shares `(3/2, 1/2)` exists; at every such priced grammar the
output is `(1/2, 1/2)` and the solved charge `2`; over the nodes whose own subtree has at least
two applications the expected total subtree size is `3` and the expected count is `1`, while the
expected size is `2`, so the count times the size gives `2 ≠ 3`. -/
theorem fringeAncestry_witness :
    (∃ P : stayWitness.PricedGrammar, P.charge = stayWitness.unitCharge ∧
      P.shares = fun (_ : Unit) (p : Bool) => if p then (3 / 2 : ℝ) else 1 / 2) ∧
    ∀ P : stayWitness.PricedGrammar, P.charge = stayWitness.unitCharge →
      P.shares = (fun (_ : Unit) (p : Bool) => if p then (3 / 2 : ℝ) else 1 / 2) →
      (∀ p : Bool, P.output () p = 1 / 2) ∧ P.solvedCharge () = 2 ∧
      ∫⁻ τ : stayWitness.Derivation (),
          derivFringeTotal
            (fun _ σ => if 2 ≤ nodeCount σ then (nodeCount σ : ℝ≥0∞) else 0) () τ
          ∂P.derivationMeasure () = 3 ∧
      ∫⁻ τ : stayWitness.Derivation (),
          derivFringeTotal (fun _ σ => if 2 ≤ nodeCount σ then 1 else 0) () τ
          ∂P.derivationMeasure () = 1 ∧
      ∫⁻ τ : stayWitness.Derivation (), (nodeCount τ : ℝ≥0∞) ∂P.derivationMeasure () = 2 := by
  refine ⟨⟨{ charge := stayWitness.unitCharge
             shares := fun (_ : Unit) (p : Bool) => if p then (3 / 2 : ℝ) else 1 / 2
             solvedCharge := fun _ => 2
             charge_pos := fun _ _ => one_pos
             isShareVector := ⟨fun _ p => ?_, fun R => ?_⟩
             isFixedPoint := isNonnegFixedPoint_threeHalves }, rfl, rfl⟩, ?_⟩
  · cases p <;> norm_num
  · rw [sum_production_stayWitness]
    change _ = ((Fintype.card Bool : ℕ) : ℝ)
    norm_num
  intro P hc hm
  have hW : P.solvedCharge = fun _ => 2 := by
    have h := P.isFixedPoint
    rw [hc, hm] at h
    exact ChargedSolveDynamics.isNonnegFixedPoint_unique (fun _ _ => one_pos)
      (hm ▸ P.isShareVector.1) h isNonnegFixedPoint_threeHalves
  have hout : ∀ p : Bool, P.output () p = 1 / 2 := by
    intro p
    erw [PricedGrammar.output, pricingOutput_apply, hc, hm, hW]
    change _ / (((Fintype.card Bool : ℕ) : ℝ) * _) = _
    cases p <;> simp [prodCharge, unitCharge, stayWitness]; norm_num
  have hT := P.terminates_and_solvedCharge_eq_expectedAccumulatedCharge
  have hsub := P.isSubcriticalLaw_output
  set μ := P.derivationMeasure () with hμ
  have hsz : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = 2 := by
    have h := hT.2.1 ()
    rw [hc] at h
    simp_rw [accumulatedCharge_unitCharge] at h
    rw [h, hW]
    simp
  have hvis : ∫⁻ τ, (τ.visitCount () : ℝ≥0∞) ∂μ = 2 := by
    simp_rw [visitCount_chainDeriv_eq_nodeCount]
    exact hsz
  have hmass : μ {chainDeriv 0} = ENNReal.ofReal (1 / 2) := by
    rw [hμ, PricedGrammar.derivationMeasure_eq,
      derivationMeasure_chainDeriv (P₀ := P.output) hout P.output_isProperLaw 0, pow_one]
  have hsplit : ∀ f : stayWitness.Derivation () → ℝ≥0∞, f (chainDeriv 0) = 1 →
      ∫⁻ τ, f τ ∂μ =
        ∫⁻ τ, (if 2 ≤ nodeCount τ then f τ else 0) ∂μ + ENNReal.ofReal (1 / 2) := by
    intro f hf
    rw [← hmass, ← lintegral_indicator_one (measurableSet_singleton _),
      ← lintegral_add_right _ (measurable_one.indicator (measurableSet_singleton _))]
    refine lintegral_congr fun τ => ?_
    by_cases h : τ = chainDeriv 0
    · subst h
      simp [nodeCount_chainDeriv, hf]
    · simp [h, (two_le_nodeCount_iff_ne_chainDeriv τ).2 h]
  have hhalf : ∀ a : ℝ, 0 ≤ a →
      ENNReal.ofReal (a + 1 / 2) = ENNReal.ofReal a + ENNReal.ofReal (1 / 2) :=
    fun a ha => ENNReal.ofReal_add ha (by norm_num)
  have hA : ∫⁻ τ, (if 2 ≤ nodeCount τ then (nodeCount τ : ℝ≥0∞) else 0) ∂μ =
      ENNReal.ofReal (3 / 2) := by
    have h := hsplit (fun τ => (nodeCount τ : ℝ≥0∞)) (by simp [nodeCount_chainDeriv])
    rw [hsz, show (2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2 + 1 / 2) by norm_num,
      hhalf _ (by norm_num)] at h
    exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h).symm
  have hB : ∫⁻ τ, (if 2 ≤ nodeCount τ then (1 : ℝ≥0∞) else 0) ∂μ =
      ENNReal.ofReal (1 / 2) := by
    have h := hsplit (fun _ => 1) rfl
    rw [lintegral_const, hT.1 (), show (1 : ℝ≥0∞) * 1 = ENNReal.ofReal (1 / 2 + 1 / 2) by
      norm_num, hhalf _ (by norm_num)] at h
    exact ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h).symm
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  refine ⟨hout, congrFun hW (), ?_, ?_, hsz⟩
  · rw [hμ, PricedGrammar.derivationMeasure_eq, lintegral_derivFringeTotal_eq_mul _ hsub,
      ← PricedGrammar.derivationMeasure_eq, ← hμ, hvis, hA, htwo,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [hμ, PricedGrammar.derivationMeasure_eq, lintegral_derivFringeTotal_eq_mul _ hsub,
      ← PricedGrammar.derivationMeasure_eq, ← hμ, hvis, hB, htwo,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

end BlockLift

end PricedGrammars
