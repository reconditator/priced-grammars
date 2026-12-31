/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Pricing.ComponentPassSolve
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Collision.PoweredDivergenceRoot
import PricedGrammars.DerivationLaw.Divergence.TwoLawComponentOrder
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# The discovery exponent from a stay bound

Take the rows `Q` of a priced grammar, or the drawn rows of a cut pricing, on a skeleton, and a
cyclic component `C` reachable from the start `s`. If every stay of every rule of `C` has output at
most `q < 1`, the discovery exponent read from `s` is at least `1 − ln(1/ρ_C)/ln(1/q)`, where `ρ_C`
is the radius of the mean matrix of `Q` on `C`.

## Main results

* `Skeleton.le_discoveryExponent_of_stay_bound` — on a skeleton, for the rows of a priced grammar or
  of a cut pricing, a cyclic component reachable from `s` and a bound `q < 1` on the outputs of the
  component's stays, `1 − ln(1/ρ_C)/ln(1/q) ≤ β*(s)`.

## Modeling decisions

* The rows are `Skeleton.IsDrawnRows G Q`: the output of a priced grammar of `G`, or the
  drawn rows on `G` of a cut pricing; so the law is always the output of a pricing, and it is
  proper, strictly positive and subcritical without being asked to be.
* A stay of a rule `R` is a production referencing a rule of `R`'s own component
  (`Condensation.stayFace`); the bound is asked on every stay of every rule of `C`.
* `ρ_C` is `componentRadius (G.meanMatrix Q) C`, the radius of the mean matrix restricted to
  the component. That `0 < q` and `0 < ρ_C < 1` is read off from the rows: the component has a stay,
  its output is positive, and the law is subcritical.

## Scope

* The bound is one-sided: it is a lower bound on the discovery exponent, not its value.
* Nothing is claimed for rows that are not the output of a pricing.
* The bound concerns one reachable cyclic component at a time; no statement is made when the
  skeleton has no cyclic component reachable from the start.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open Matrix

/-- **A stay bound bounds the discovery exponent from below.** For the rows `Q` of a priced grammar
or of a cut pricing on a skeleton, a cyclic component `C` reachable from `s` whose stays all have
output at most `q < 1` gives `β*(s) ≥ 1 − ln(1/ρ_C)/ln(1/q)`, `ρ_C` the component radius of the mean
matrix of `Q` on `C`: at `β = 1 − ln(1/ρ_C)/ln(1/q)` the powered matrix dominates `q^{β−1}` times
the mean matrix on `C`, so its radius on `C` is at least `q^{β−1}ρ_C = 1`. -/
theorem le_discoveryExponent_of_stay_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsDrawnRows Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {s : V}
    (hreach : ∃ R ∈ C, R ∈ Condensation.downClosure G s) {q : ℝ} (hq1 : q < 1)
    (hstay : ∀ R ∈ C, ∀ p ∈ Condensation.stayFace G R, Q R p ≤ q) :
    1 - Real.log (1 / componentRadius (G.meanMatrix Q) C) / Real.log (1 / q) ≤
      G.discoveryExponent Q s := by
  have hproper := Skeleton.isProperLaw_of_isDrawnRows hQ
  have hpos := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hq0 : 0 < q := by
    obtain ⟨R, hR, -⟩ := id hreach
    obtain ⟨p, j, hj, hm⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hR
    refine (hpos R p).trans_le (hstay R hR p ?_)
    rw [Condensation.mem_stayFace]
    exact ⟨j, (CensusShape.component_eq_of_mem_cycComponents hC hR).symm ▸ hj, hm⟩
  have hρ0 : 0 < componentRadius (G.meanMatrix Q) C := by
    simpa [Real.rpow_one, Real.rpow_zero] using
      componentRadius_meanMatrix_rpow_pos hpos hpos 1 hC
  have hρ1 : componentRadius (G.meanMatrix Q) C < 1 :=
    Matrix.componentRadius_lt_one_of_spectralRadius_lt_one
      (G.meanMatrix_nonneg fun R p => (hpos R p).le)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) C
  set ρ := componentRadius (G.meanMatrix Q) C with hρ_def
  set β := 1 - Real.log (1 / ρ) / Real.log (1 / q) with hβ_def
  have hLρ : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have hLq : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  by_cases hβ0 : β < 0
  · exact hβ0.le.trans (PricedDiscoveryLaw.discoveryExponent_nonneg hQ s)
  push Not at hβ0
  have hβ1 : β < 1 := by
    rw [hβ_def]
    have : 0 < Real.log (1 / ρ) / Real.log (1 / q) := div_pos hLρ hLq
    linarith
  obtain ⟨R₀, hR₀, hR₀s⟩ := hreach
  have : Nonempty V := ⟨R₀⟩
  set c := q ^ (1 - β) with hc_def
  -- `q^{1−β} = ρ`
  have hc : c = ρ := by
    rw [hc_def, Real.rpow_def_of_pos hq0]
    have e1 : 1 - β = Real.log (1 / ρ) / Real.log (1 / q) := by rw [hβ_def]; ring
    have e2 : Real.log (1 / q) = -Real.log q := by rw [one_div, Real.log_inv]
    have e3 : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
    have hlq : Real.log q ≠ 0 := by rw [e2] at hLq; linarith
    rw [e1, e2, e3, neg_div_neg_eq, mul_div_cancel₀ _ hlq, Real.exp_log hρ0]
  have hQ0 : ∀ R (p : G.Production R), 0 ≤ Q R p := hproper.1
  have hA0 : ∀ i j, 0 ≤ (G.meanMatrix Q).blockOn (C : Set V) i j :=
    Matrix.blockOn_nonneg (fun i j => by
      rw [meanMatrix_apply]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ0 i p) (Nat.cast_nonneg _)) _
  have hB0 : ∀ i j, 0 ≤ (G.poweredMatrix Q β).blockOn (C : Set V) i j :=
    Matrix.blockOn_nonneg (fun i j => by
      rw [poweredMatrix_apply]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (Real.rpow_nonneg (hQ0 i p) _) (Nat.cast_nonneg _)) _
  have hAB : ∀ i j, (G.meanMatrix Q).blockOn (C : Set V) i j ≤
      c * (G.poweredMatrix Q β).blockOn (C : Set V) i j := by
    intro i j
    by_cases hij : i ∈ (C : Set V) ∧ j ∈ (C : Set V)
    · rw [Matrix.blockOn_of_mem hij.1 hij.2, Matrix.blockOn_of_mem hij.1 hij.2,
        meanMatrix_apply, poweredMatrix_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hm : G.mult i p j = 0
      · simp [hm]
      · have hpstay : p ∈ Condensation.stayFace G i := by
          rw [Condensation.mem_stayFace, Condensation.IsStay,
            CensusShape.component_eq_of_mem_cycComponents hC hij.1]
          exact ⟨j, hij.2, hm⟩
        have hQq := hstay i hij.1 p hpstay
        have hQpos := hpos i p
        have h1 : Q i p = Q i p ^ β * Q i p ^ (1 - β) := by
          rw [← Real.rpow_add hQpos, add_sub_cancel, Real.rpow_one]
        have h2 : Q i p ^ (1 - β) ≤ c :=
          Real.rpow_le_rpow hQpos.le hQq (by linarith)
        have h3 : Q i p ≤ c * Q i p ^ β := by
          rw [mul_comm c]
          calc Q i p = Q i p ^ β * Q i p ^ (1 - β) := h1
            _ ≤ Q i p ^ β * c := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hQpos.le _)
        calc Q i p * (G.mult i p j : ℝ) ≤ c * Q i p ^ β * (G.mult i p j : ℝ) :=
              mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
          _ = c * (Q i p ^ β * (G.mult i p j : ℝ)) := by ring
    · rw [not_and_or] at hij
      rcases hij with hi | hj
      · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi, mul_zero]
      · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj, mul_zero]
  have hle := realRadius_le_mul_of_entrywise_le hA0 hB0 hAB
  rw [← componentRadius_eq, ← componentRadius_eq, hc] at hle
  have hX : 1 ≤ componentRadius (G.poweredMatrix Q β) C := by
    have h2 : ρ * 1 ≤ ρ * componentRadius (G.poweredMatrix Q β) C := by rw [mul_one]; exact hle
    exact le_of_mul_le_mul_left h2 hρ0
  exact PoweredDivergence.le_discoveryExponent_of_one_le_componentRadius hQ hC
    ⟨R₀, hR₀, hR₀s⟩ hβ0 hβ1 hX

end Skeleton

end PricedGrammars
