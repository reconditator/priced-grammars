/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeTiltLimitPerronData
public import PricedGrammars.Pricing.SizeTiltLimitValue

/-!
# The generic tilt limit, with the solved-charge amplitudes and second moments positive

The generic limit of the read-off shares of the size tilt at a critical law divides by the
solved-charge amplitude
`β R` and by square roots of second moments. This module states the value theorem with the data
and adds that `β R > 0` at every rule reaching a critical component and that the second moment of
every critical component is positive, so no division in the limit is a junk division.

## Main results

* `Skeleton.tendsto_chartInv_sizeTiltRows_generic_value_pos` — the hypotheses of
  `exists_tendsto_chartInv_sizeTiltRows_generic_value`; its conclusion plus `0 < β R` at every rule
  reaching a critical component and `0 < secondMoment Q C ℓ v` on every critical component.

## Modeling decisions

* The data `ℓ, v, β` are existentially quantified exactly as in
  `exists_tendsto_chartInv_sizeTiltRows_generic_value`.

## Scope

Finite skeletons; the non-generic case (a critical component above another) is not stated.
The hypotheses are those of `exists_tendsto_chartInv_sizeTiltRows_generic_value`.
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The generic limit with positive solved-charge amplitudes.** On an admissible grammar, at a
proper strictly positive law `Q` whose mean matrix has radius one, when no critical component
reaches another, the data `ℓ, v, β` of the limit can be taken with `β R > 0` at every rule reaching
a critical component and `0 < secondMoment` on every critical component, so the limit divides by a
positive solved-charge amplitude. -/
theorem tendsto_chartInv_sizeTiltRows_generic_value_pos {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ ℓ v β : V → ℝ, IsPerronData G Q ℓ v ∧ IsTiltSolvedChargeAmplitude G γ Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude G γ Q ℓ v β' → β' = β) ∧
      (∀ C, IsCriticalComponent G Q C → 0 < G.secondMoment Q C ℓ v) ∧
      ∀ {R : V}, G.ReachesCritical Q R → 0 < β R ∧ ∀ p : G.Production R,
          Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 ((G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * β S) / β R)) := by
  obtain ⟨ℓ, v, β, hperron, hβ, huniq, hlim⟩ :=
    exists_tendsto_chartInv_sizeTiltRows_generic_value hadm hQp hQ hcrit hgen
  exact ⟨ℓ, v, β, hperron, hβ, huniq,
    fun C hC => secondMoment_pos_of_isCriticalComponent hadm.productive hQp hQ hC
      (fun R hR => hperron C hC R hR),
    fun {R} hR => ⟨beta_pos_of_reachesCritical hadm hQp hQ hcrit hgen ℓ v β hperron hβ.1 hβ.2.1
      hβ.2.2 hR, hlim hR⟩⟩

end Skeleton

end PricedGrammars

end
