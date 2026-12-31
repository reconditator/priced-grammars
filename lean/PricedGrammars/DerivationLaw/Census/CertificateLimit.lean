/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CertificateFloor
import PricedGrammars.DerivationLaw.Census.CountingExponentFromDrawnRows
import PricedGrammars.DerivationLaw.Census.FlooredCertificateFromDrawnRows
import PricedGrammars.DerivationLaw.Census.PressureWeightForm

/-!
# The widening certificate has a limit

The floored certificate of a widening grid (`WideningGrid.flooredCertExponent`) reads finitely many
strata of the powered sums and returns an exponent that the counting function of the derivations is
sure to reach. On the rows of a priced grammar on a productive skeleton two bounds are in the
library: the certificate never exceeds the counting exponent at its own horizon
(`CertificateFloor`), and it eventually exceeds every number below the discovery exponent `β*`
(`Skeleton.eventually_le_flooredCertExponent_of_isDrawnRows`). The counting exponent itself tends to
`β*` (`Skeleton.tendsto_log_countingFunction_div_log_of_isDrawnRows`), so the certificate is
squeezed to `β*`.

## Main results

* `Skeleton.tendsto_flooredCertExponent_of_isDrawnRows` — on a productive skeleton, at the pricing
  output of a priced grammar or the rows a cut pricing draws, from any start and on any widening
  grid, the certificate tends to the discovery exponent as the horizon tends to infinity.

## Modeling decisions

* The rows are `Skeleton.IsDrawnRows`; the strata are `G.strataSum Q s`; the certificate reads
  `0` at a horizon where no tuple of the grid qualifies.

## Scope

The limit only: how fast the certificate approaches the discovery exponent is not stated.

## Tags

certificate, discovery exponent, counting function, census, limit
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

/-- **The widening certificate tends to the discovery exponent.** At the pricing output of a priced
grammar, or the rows a cut pricing draws, on a productive skeleton and from any start, the floored
certificate on any widening grid tends to the discovery exponent as the horizon grows: it stays at
or below the counting exponent `ln ν(x)/ln x`, whose limit is `β*`, and it eventually exceeds every
`c < β*`. -/
theorem tendsto_flooredCertExponent_of_isDrawnRows {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (hprod : G.Productive) {Q : G.ProdFun} (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (g : WideningGrid) :
    Tendsto (fun x : ℝ => g.flooredCertExponent (G.strataSum Q s) x) atTop
      (𝓝 (G.discoveryExponent Q s)) := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hν := Skeleton.tendsto_log_countingFunction_div_log_of_isDrawnRows hprod hQ s
  have h0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hbc, hc⟩ := exists_between hb
    filter_upwards [Skeleton.eventually_le_flooredCertExponent_of_isDrawnRows hprod hQ s g c hc]
      with x hx using hbc.trans_le hx
  · filter_upwards [(tendsto_order.1 hν).2 b hb, eventually_gt_atTop (1 : ℝ)] with x hx h1
    by_cases h : ∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p
    · have h2 := CertificateFloor.rpow_flooredCertExponent_le_countingFunction hQ s g h1 h
      have hx0 : 0 < x := by linarith
      have hl := Real.log_pos h1
      have h3 := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) h2
      rw [Real.log_rpow hx0] at h3
      exact ((le_div_iff₀ hl).2 h3).trans_lt hx
    · push Not at h
      rw [WideningGrid.flooredCertExponent_eq_zero_of_forall_not_qualifies h]
      exact h0.trans_lt hb

end Skeleton

end PricedGrammars
