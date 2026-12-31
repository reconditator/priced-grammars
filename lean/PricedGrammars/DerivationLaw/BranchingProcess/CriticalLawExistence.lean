/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.BranchingComponentSupercritical
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Critical and supercritical strictly positive laws on a skeleton with a branching component

On a productive skeleton with a branching component (a component one of whose rules
has a production keeping two or more reference occurrences inside it), some proper, strictly
positive law has mean matrix of spectral radius exactly one, and some has spectral radius above
one. Together with the safety of every such law on a productive skeleton without a
branching component (`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent`), this
says that, on productive skeletons, a branching component is exactly what allows a
strictly positive proper law to be critical or supercritical.

## Main results

* `Skeleton.exists_critical_and_supercritical_of_isBranchingComponent` — productive,
  with a branching component: a proper, strictly positive law of radius one and one of radius
  above one exist.

## Modeling decisions

* The spectral radius is the real number `Matrix.realRadius` of the mean matrix.
* The laws found are existence witnesses, read as external laws on the skeleton.

## Scope

* Existence only: the laws are not identified, and nothing is said about how many there are.
* The branching component need not be reachable from any particular start; a statement at a
  start `s` follows by forgetting the reach.

## Implementation notes

The proof runs along the segment of rows between two laws: the pricing output at the unit
charge and equal shares (`ChargedChartBijection.chart_mem`: proper, strictly positive,
subcritical) and a proper law whose block on the branching component has radius above one
(`DiversityDivergence.exists_isProperLaw_one_lt_componentRadius`). Every row of the segment
short of its far end is proper and strictly positive, the radius is continuous along it
(`Matrix.continuous_toReal_spectralRadius_real`), and the intermediate value theorem gives
radius one.
-/

@[expose] public section

open scoped BigOperators Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **A branching component carries critical and supercritical strictly positive laws.** On a
productive skeleton with a branching component, some strictly positive proper law has
mean matrix of spectral radius exactly one, and some has spectral radius above one. -/
theorem exists_critical_and_supercritical_of_isBranchingComponent
    (hG : G.Productive) (hb : ∃ R, Condensation.IsBranchingComponent G R) :
    (∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1) ∧
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ 1 < (G.meanMatrix Q).realRadius := by
  obtain ⟨R, hbr⟩ := hb
  have : Nonempty V := ⟨R⟩
  obtain ⟨hQ₀, hQ₀pos, hQ₀sub⟩ := ChargedChartBijection.chart_mem hG
    (γ := G.unitCharge) (fun _ _ => one_pos) G.isShareVector_equalShares
  set Q₀ := G.chart G.unitCharge G.equalShares
  have hnac : ¬ Condensation.IsAcyclicComponent G R := by
    obtain ⟨S, hSmem, p, hp2⟩ := hbr
    intro hac
    rw [hac.1, Finset.mem_singleton] at hSmem
    subst hSmem
    have hsm : Condensation.stayMult G S p =
        ∑ U ∈ Condensation.component G S, G.mult S p U := rfl
    rw [hac.1, Finset.sum_singleton] at hsm
    exact hac.2 ⟨p, by omega⟩
  have hC : Condensation.component G R ∈ Condensation.cycComponents G :=
    (Condensation.mem_cycComponents G _).mpr ⟨R, hnac, rfl⟩
  obtain ⟨Q₁, hQ₁, -, hQ₁C⟩ := DiversityDivergence.exists_isProperLaw_one_lt_componentRadius G
    hC ⟨R, Condensation.mem_component_self G R, hbr⟩ hQ₀
  let Qt : ℝ → G.ProdFun := fun t T p => (1 - t) * Q₀ T p + t * Q₁ T p
  let f : ℝ → ℝ := fun t => (G.meanMatrix (Qt t)).realRadius
  have hQt : ∀ t, 0 ≤ t → t < 1 → G.IsProperLaw (Qt t) ∧ G.IsPositiveLaw (Qt t) := by
    intro t ht0 ht1
    refine ⟨⟨fun T p => ?_, fun T => ?_⟩, fun T p => ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (hQ₀.1 T p)) (mul_nonneg ht0 (hQ₁.1 T p))
    · simp only [Qt, Finset.sum_add_distrib, ← Finset.mul_sum, hQ₀.2 T, hQ₁.2 T]
      ring
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hQ₀pos T p))
        (mul_nonneg ht0 (hQ₁.1 T p))
  have hcont : Continuous f := by
    have hpath : Continuous Qt := by
      refine continuous_pi fun T => continuous_pi fun p => ?_
      fun_prop
    exact Matrix.continuous_toReal_spectralRadius_real.comp
      (Skeleton.continuous_meanMatrix.comp hpath)
  have hf0 : f 0 < 1 := by
    have h0 : Qt 0 = Q₀ := by
      funext T p
      simp [Qt]
    simp only [f, h0]
    exact (Matrix.realRadius_lt_one_iff _).2 hQ₀sub
  have hf1 : 1 < f 1 := by
    have h1 : Qt 1 = Q₁ := by
      funext T p
      simp [Qt]
    simp only [f, h1]
    exact hQ₁C.trans_le (Matrix.componentRadius_le_realRadius (G.meanMatrix_nonneg hQ₁.1) _)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 < f t ∧ 0 < t ∧ t < 1 := by
    refine ((continuousAt_const.eventually_lt hcont.continuousAt hf1).filter_mono
      nhdsWithin_le_nhds).and (Filter.Eventually.and ?_ self_mem_nhdsWithin)
    exact (lt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨t₁, hft₁, ht₁0, ht₁1⟩ := hev.exists
  obtain ⟨t, ⟨ht0, htt₁⟩, hft⟩ :=
    intermediate_value_Icc ht₁0.le hcont.continuousOn ⟨hf0.le, hft₁.le⟩
  exact ⟨⟨Qt t, (hQt t ht0 (htt₁.trans_lt ht₁1)).1, (hQt t ht0 (htt₁.trans_lt ht₁1)).2, hft⟩,
    Qt t₁, (hQt t₁ ht₁0.le ht₁1).1, (hQt t₁ ht₁0.le ht₁1).2, hft₁⟩

end Skeleton

end PricedGrammars
