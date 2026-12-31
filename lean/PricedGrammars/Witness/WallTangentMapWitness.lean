/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CriticalPairWitness
import PricedGrammars.Pricing.LawFamilyShares
import PricedGrammars.Solver.SolverJacobianPricingOutput
import PricedGrammars.Witness.LawFamilySharesWitness
import PricedGrammars.Witness.ShareScalePathWitness

/-!
# The wall is not a singularity of the pricing equation in shares

On the one-rule skeleton `S → ⟨S⟩⟨S⟩ | ε` (`CriticalPair.branchOrHalt`) at the unit charge, along
the share vectors `(2 − (N+1)/N², (N+1)/N²)` as `N → ∞`: the share vectors tend to the closed share
vector `(2, 0)`, whose support is not productive; the solved charge is exactly `N` and leaves every
bound; the pricing output is `((N−1)/(2N), (N+1)/(2N))` and the radius of its mean matrix,
`(N−1)/N`, tends to one; but the tangent map of the pricing equation at the solved charge
(`Skeleton.solverJacobian`) is `(N−1)/(2N+1)` and tends to `1/2`. So the wall is reached through
the mean matrix of the pricing output, while the linearisation of the pricing equation in shares
stays away from radius one.

## Main definitions

* `WallTangentMapWitness.wallShares`: the share vector `(2 − (N+1)/N², (N+1)/N²)`.
* `WallTangentMapWitness.wallLaw`: the law `((N−1)/(2N), (N+1)/(2N))`.

## Main results

* `WallTangentMapWitness.wallShares_prices`: for `N > 1`, the share vector, its solved charge `N`,
  its pricing output `wallLaw N`, the radius `(N−1)/N` and the tangent map `(N−1)/(2N+1)`.
* `WallTangentMapWitness.wall_limits`: as `N → ∞`, the shares tend to `(2, 0)`, the solved charge
  tends to infinity, the radius to `1` and the tangent map to `1/2`.

## Modeling decisions

The solved charge and the pricing output are obtained from the law and the constant point `N` by
`Skeleton.lawFamily_prices`; the tangent map is read through `Skeleton.solverJacobian_apply_chart`.
The approach is indexed by a real `N → ∞`.

## Scope

One skeleton, the unit charge and one approach: the module shows that the tangent map need not
reach radius one at the wall; it does not characterise the approaches along which it does.

## Tags

witness, wall, pricing equation, shares
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace PricedGrammars

namespace WallTangentMapWitness

open Skeleton CriticalPair

/-- The share vector `(2 − (N+1)/N², (N+1)/N²)` on `S → ⟨S⟩⟨S⟩ | ε`: production `0` the branch,
production `1` the exit. -/
def wallShares (N : ℝ) : branchOrHalt.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then 2 - (N + 1) / N ^ 2 else (N + 1) / N ^ 2

/-- The law `((N−1)/(2N), (N+1)/(2N))` on `S → ⟨S⟩⟨S⟩ | ε`, the pricing output of `wallShares N` at
the unit charge for `N > 1` (`wallShares_prices`). -/
def wallLaw (N : ℝ) : branchOrHalt.ProdFun :=
  fun _ p => if (p : ℕ) = 0 then (N - 1) / (2 * N) else (N + 1) / (2 * N)

/-- **The witness at one share vector**: for `N > 1`, on `S → ⟨S⟩⟨S⟩ | ε`, `wallShares N` is a share
vector, its solved charge at the unit charge is `N`, its pricing output is `wallLaw N`, the radius
of the output's mean matrix is `(N−1)/N`, and the tangent map of the pricing equation at the solved
charge (`Skeleton.solverJacobian`) is `(N−1)/(2N+1)`. -/
theorem wallShares_prices {N : ℝ} (hN : 1 < N) :
    branchOrHalt.IsShareVector (wallShares N) ∧
    branchOrHalt.chargedLfp branchOrHalt.unitCharge (wallShares N) = (fun _ => N) ∧
    branchOrHalt.chart branchOrHalt.unitCharge (wallShares N) = wallLaw N ∧
    (branchOrHalt.meanMatrix (wallLaw N)).realRadius = (N - 1) / N ∧
    branchOrHalt.solverJacobian branchOrHalt.unitCharge (wallShares N) () () =
      (N - 1) / (2 * N + 1) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ0 : ∀ R p, 0 ≤ wallLaw N R p := fun R p => by
    unfold wallLaw
    split
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
  have hQpos : branchOrHalt.IsPositiveLaw (wallLaw N) := fun R p => by
    unfold wallLaw
    split
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hQ : branchOrHalt.IsProperLaw (wallLaw N) := by
    refine ⟨hQ0, fun R => ?_⟩
    change ∑ p : Fin 2, wallLaw N () p = 1
    rw [Fin.sum_univ_two]
    simp only [wallLaw, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false]
    field_simp
    ring
  have hfam : (fun R p => (branchOrHalt.n R : ℝ) * wallLaw N R p *
      branchOrHalt.prodChargeFun branchOrHalt.unitCharge (fun _ => N) R p / N) =
      wallShares N := by
    funext R p
    fin_cases R
    fin_cases p
    · refine (LawFamilyWitness.branchOrHalt_family_zero (wallLaw N) N).trans ?_
      simp only [wallLaw, wallShares, Fin.val_zero, if_true]
      field_simp
      ring
    · refine (LawFamilyWitness.branchOrHalt_family_one (wallLaw N) N).trans ?_
      simp only [wallLaw, wallShares, Fin.val_one, one_ne_zero, if_false]
      field_simp
  obtain ⟨hU, -, hsolve, -, hchart⟩ := lawFamily_prices branchOrHalt
    branchOrHalt.unitCharge LawFamilyWitness.isPositiveCharge_unitCharge _ hQ hQpos
    (fun _ => N) fun _ => hN0
  rw [hfam] at hU hsolve hchart
  have hshare : branchOrHalt.IsShareVector (wallShares N) := by
    refine ⟨hU, fun R => ?_⟩
    change ∑ p : Fin 2, wallShares N () p = (branchOrHalt.n () : ℝ)
    rw [Fin.sum_univ_two, show branchOrHalt.n () = 2 from Fintype.card_fin 2]
    simp only [wallShares, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false]
    push_cast
    ring
  refine ⟨hshare, hsolve, hchart, ?_, ?_⟩
  · rw [ShareScalePathWitness.branchOrHalt_realRadius hQ0]
    simp only [wallLaw, Fin.val_zero, if_true]
    field_simp
  · rw [solverJacobian_apply_chart branchOrHalt branchOrHalt_productive _ _
      LawFamilyWitness.isPositiveCharge_unitCharge hshare, hchart, hsolve, Fin.sum_univ_two]
    simp [wallLaw, prodChargeFun, prodCharge, Skeleton.unitCharge]
    field_simp
    ring

/-- `(N + 1)/N² → 0` as `N → ∞`. -/
theorem tendsto_exitShare : Tendsto (fun N : ℝ => (N + 1) / N ^ 2) atTop (𝓝 0) := by
  have h : (fun N : ℝ => (N + 1) / N ^ 2) =ᶠ[atTop] fun N => N⁻¹ + N⁻¹ ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    field_simp
  rw [tendsto_congr' h]
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)

/-- **Along the approach, the solved charge leaves every bound, the radius tends to one, the tangent
map tends to one half**: as `N → ∞`, the share vectors `wallShares N` on `S → ⟨S⟩⟨S⟩ | ε` tend to
`(2, 0)`; the solved charge at the unit charge tends to infinity; the radius of the pricing output's
mean matrix tends to `1`; and the tangent map of the pricing equation at the solved charge
(`Skeleton.solverJacobian`) tends to `1/2`, not to `1`. -/
theorem wall_limits :
    Tendsto wallShares atTop (𝓝 fun _ p => if (p : ℕ) = 0 then 2 else 0) ∧
    Tendsto (fun N => branchOrHalt.chargedLfp branchOrHalt.unitCharge (wallShares N) ())
      atTop atTop ∧
    Tendsto (fun N => (branchOrHalt.meanMatrix
      (branchOrHalt.chart branchOrHalt.unitCharge (wallShares N))).realRadius) atTop (𝓝 1) ∧
    Tendsto (fun N => branchOrHalt.solverJacobian branchOrHalt.unitCharge (wallShares N) () ())
      atTop (𝓝 (1 / 2)) := by
  have hev := eventually_gt_atTop (1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
    fin_cases p
    · simpa [wallShares] using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_exitShare
    · simpa [wallShares] using tendsto_exitShare
  · refine tendsto_id.congr' ?_
    filter_upwards [hev] with N hN
    rw [(wallShares_prices hN).2.1]
    rfl
  · have h : (fun N : ℝ => 1 - N⁻¹) =ᶠ[atTop] fun N => (branchOrHalt.meanMatrix
        (branchOrHalt.chart branchOrHalt.unitCharge (wallShares N))).realRadius := by
      filter_upwards [hev] with N hN
      obtain ⟨-, -, hc, hr, -⟩ := wallShares_prices hN
      rw [hc, hr]
      field_simp
    refine Tendsto.congr' h ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  · have h : (fun N : ℝ => 1 / 2 - 3 / 2 * (2 * N + 1)⁻¹) =ᶠ[atTop]
        fun N => branchOrHalt.solverJacobian branchOrHalt.unitCharge (wallShares N) () () := by
      filter_upwards [hev] with N hN
      rw [(wallShares_prices hN).2.2.2.2]
      have : 2 * N + 1 ≠ 0 := by positivity
      field_simp
      ring
    refine Tendsto.congr' h ?_
    have h2 : Tendsto (fun N : ℝ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (h2.inv_tendsto_atTop.const_mul (3 / 2))

end WallTangentMapWitness

end PricedGrammars
