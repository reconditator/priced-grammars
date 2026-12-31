/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.EqualBill
public import PricedGrammars.Pricing.StoppedPaths
public import PricedGrammars.Pricing.ThomsonEnergy
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.InformationTheory.ChiSquareSum
import PricedGrammars.Pricing.EnergyGap
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The solved charge read along one stopped path

Walk down from a rule `s` and stop somewhere. Take the charge where the walk stops, multiply it by
the use ratios of the productions applied, and divide by the chance of the walk under the policy
that chose it: the result is the *price* of the stopped path. Under the pricing output and the
solved policy this price is the solved charge of `s`, on every stopped path. The energy of a law and
the conductance of a policy are sums over the stopped paths. The energy over the solved charge, and
the conductance times the solved charge, are one plus a chi-squared divergence between two laws on
the stopped paths.

## Main definitions

* `Skeleton.pathPrice` — the price of a stopped path: the use ratios along it times the charge where
  it stops, over its chance under the policy.

## Main results

At a positive charge, positive unnormalised shares and a nonnegative fixed point `Γ` of the pricing
map (the solved charge, on a productive skeleton), with `P` the pricing output, `θ*` the solved
policy and `L(Q, θ)` the law of stopped paths:

* `Skeleton.solved_mul_prodAlong_mul_chance` — `Γ(s)·Π(m_p/n_R)·Πθ* = γ(stop)·ΠP` on every stopped
  path from `s`; `Skeleton.pathPrice_solved` — so the price at `(P, θ*)` of every one is `Γ(s)`.
* `Skeleton.energy_eq_tsum_stoppedPath`, `Skeleton.conductance_eq_tsum_stoppedPath` — the energy and
  the conductance as sums over the stopped paths.
* `Skeleton.energy_eq_mul_one_add_tsum_chiSq`, `Skeleton.conductance_eq_mul_one_add_tsum_chiSq` —
  `E_Q(s) = Γ(s)·(1 + χ²(L(Q,θ*)‖L(P,θ*)))` for every proper law, and
  `C_θ(s) = Γ(s)⁻¹·(1 + χ²(L(P,θ)‖L(P,θ*)))` for every policy on a productive skeleton.
* `Skeleton.tsum_planChance_mul_eq_inv` — on a productive skeleton, for every plan of descent, the
  chances of the stopped paths under the plan times `Π(m_p/n_R)·Πθ*/γ(stop)` add up to `1/Γ(s)`.

## Modeling decisions

* The energy, the conductance and the chi-squared sums are in `[0, ∞]`.
* The fixed point `Γ` is an argument; productivity is asked for only where it is used.
* JUNK VALUE: the price of a stopped path with chance `0` under the policy is `0`; such a stopped
  path has probability `0`.

## Scope

* The law of stopped paths is given by the probabilities of the single stopped paths; it is not
  packaged as a measure, and the divergences are written out as sums.

## Tags

stopped path, solved charge, policy, plan of descent, energy, conductance, chi-squared divergence
-/

@[expose] public section

open scoped BigOperators ENNReal

open PricedGrammars.DerivationNodes (Stepdata)

namespace PricedGrammars

namespace Skeleton

open StoppedPath

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The solved charge on every stopped path -/

section Solved

variable {Q γ m : G.ProdFun} {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ)
  (hm : G.IsUnnormalizedShares m) (hΓ : G.IsNonnegFixedPoint γ m Γ)

/-- **The solved charge along a stopped path.** At a positive charge and a nonnegative fixed point
`Γ` of the pricing map, on EVERY stopped path from `s`: `Γ(s)·Π(m_p/n_R)·Πθ* = γ(stop)·ΠP(p|R)`, `P`
the pricing output and `θ*` the solved policy. -/
theorem solved_mul_prodAlong_mul_chance : ∀ {s : V} (π : G.StoppedPath s),
    Γ s * (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance (solvedPolicy γ hγ hΓ) π) =
      stopValue γ π * prodAlong (G.pricingOutput γ m Γ) π
  | R, .stop p => by
      have h1 := (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne'
      have h2 : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
      simp only [prodAlong, chance, stopValue, solvedPolicy, pricingOutput_apply]
      field_simp
  | R, .step p o rest => by
      have h1 := (prodCharge_pos_of_pos_charge hγ hΓ.1 p).ne'
      have h2 : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
      have ih := solved_mul_prodAlong_mul_chance rest
      have h3 : (solvedPolicy γ hγ hΓ).step R p o = Γ o.1 / G.prodCharge γ Γ p := rfl
      simp only [prodAlong, chance, stopValue, pricingOutput_apply, h3]
      calc _ = m R p * Γ R / ((G.n R : ℝ) * G.prodCharge γ Γ p) * (Γ o.1 *
            (prodAlong (fun R p => m R p / (G.n R : ℝ)) rest *
              chance (solvedPolicy γ hγ hΓ) rest)) := by field_simp
        _ = _ := by rw [ih]; ring

/-- **The price of a stopped path** under a law `Q` and a policy `θ`: the product of the use ratios
`Q(p|R)·n_R/m_p` along the path times the charge where it stops, over the chance of the path under
the policy. JUNK VALUE: `0` where that chance is `0`. -/
noncomputable def pathPrice (Q : G.ProdFun) (θ : G.ConductancePolicy) (γ m : G.ProdFun) {R : V}
    (π : G.StoppedPath R) : ℝ := prodAlong (useRatio Q m) π * stopValue γ π / chance θ π

include hm in
/-- The chance of every stopped path under the solved policy is positive. Here the charge is
positive, the shares are positive unnormalised and `Γ` is a nonnegative fixed point of the pricing
map. -/
theorem chance_solvedPolicy_pos {s : V} (π : G.StoppedPath s) :
    0 < chance (solvedPolicy γ hγ hΓ) π :=
  chance_pos (solvedPolicy_stop_pos hγ hΓ) (solvedPolicy_step_pos hm hγ hΓ) π

include hm in
/-- The product of the use ratios along a stopped path, times that of the normalised shares, is that
of the probabilities, at positive unnormalised shares. -/
theorem prodAlong_useRatio_mul {s : V} (π : G.StoppedPath s) :
    prodAlong (useRatio Q m) π * prodAlong (fun R p => m R p / (G.n R : ℝ)) π =
      prodAlong Q π := by
  rw [← prodAlong_mul]
  congr 1
  funext R p
  have h1 := (hm R p).ne'
  have h2 : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
  rw [useRatio_apply]
  field_simp

include hm in
/-- The normalised shares along a stopped path have a positive product, at positive unnormalised
shares. -/
theorem prodAlong_share_pos {s : V} (π : G.StoppedPath s) :
    0 < prodAlong (fun R p => m R p / (G.n R : ℝ)) π :=
  prodAlong_pos (fun R p => div_pos (hm R p)
    (by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R))) π

include hm in
/-- **Every stopped path has the same price** under the pricing output at `Γ` and the solved policy:
the price of every stopped path from `s` is `Γ(s)`. Here the charge is positive, the shares are
positive unnormalised and `Γ` is a nonnegative fixed point of the pricing map. -/
theorem pathPrice_solved {s : V} (π : G.StoppedPath s) :
    pathPrice (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) γ m π = Γ s := by
  have h1 := (chance_solvedPolicy_pos hγ hm hΓ π).ne'
  have h2 := (prodAlong_share_pos hm π).ne'
  have h3 := solved_mul_prodAlong_mul_chance (m := m) hγ hΓ π
  rw [← prodAlong_useRatio_mul (Q := G.pricingOutput γ m Γ) hm π] at h3
  rw [pathPrice, div_eq_iff h1]
  apply mul_right_cancel₀ h2
  linear_combination -h3

/-! ### The energy and the conductance as sums over the stopped paths -/

include hm in
/-- **The energy as a sum over the stopped paths.** At positive unnormalised shares, the energy
of any `Q` at `s` is the sum over the stopped paths from `s` of
`Π_p (Q(p|R)²·n_R/m_p)·γ(stop)`, in `[0, ∞]`. -/
theorem energy_eq_tsum_stoppedPath (Q : G.ProdFun) (s : V) :
    G.energy Q γ m s = ∑' π : G.StoppedPath s, ENNReal.ofReal
      (prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π * stopValue γ π) := by
  have hc : ∀ R (p : G.Production R), 0 ≤ Q R p ^ 2 * (G.n R : ℝ) / m R p := fun R p =>
    div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (hm R p).le
  have hf : ∀ {R : V} (π : G.StoppedPath R), ENNReal.ofReal
      (prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π * stopValue γ π) =
      factorProd (fun _ R p => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
          ENNReal.ofReal (γ R p))
        (fun _ R p _ => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p)) π := by
    intro R π
    induction π with
    | stop p => exact ENNReal.ofReal_mul (hc _ p)
    | step p o rest ih =>
      simp only [prodAlong, stopValue, factorProd]
      rw [← ih, ← ENNReal.ofReal_mul (hc _ p), mul_assoc]
  have hstep : ∀ (x : V → ℝ≥0∞) (R : V), G.energyStep Q γ m x R = ∑ p : G.Production R,
      (ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p) +
        ∑ o : (Σ S : V, Fin (G.mult R p S)),
          ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * x o.1) := fun x R => by
    unfold energyStep
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_add, ← Finset.mul_sum, Fintype.sum_sigma]
    simp [nsmul_eq_mul]
  simp only [hf]
  apply le_antisymm
  · refine energy_le_of_energyStep_le (e := fun R => ∑' π : G.StoppedPath R, factorProd
      (fun _ R p => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ENNReal.ofReal (γ R p))
      (fun _ R p _ => ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p)) π) (fun R => ?_) s
    rw [hstep]
    exact (tsum_factorProd _ _ R).ge
  · refine tsum_factorProd_le (x := fun _ => G.energy Q γ m) (fun _ R => ?_) s
    rw [← hstep, G.energyStep_energy]

include hm in
/-- **The conductance as a sum over the stopped paths.** At positive unnormalised shares,
the conductance of a policy `θ` at `s` is the sum over the stopped paths from
`s` of `Π_p (m_p/n_R)·(Πθ)²/γ(stop)`, in `[0, ∞]`. -/
theorem conductance_eq_tsum_stoppedPath (θ : G.ConductancePolicy) (s : V) :
    G.conductance γ m θ s = ∑' π : G.StoppedPath s, ENNReal.ofReal
      (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance θ π ^ 2 / stopValue γ π) := by
  have hc : ∀ R (p : G.Production R), 0 ≤ m R p / (G.n R : ℝ) := fun R p =>
    div_nonneg (hm R p).le (Nat.cast_nonneg _)
  have hf : ∀ {R : V} (π : G.StoppedPath R), ENNReal.ofReal
      (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance θ π ^ 2 / stopValue γ π) =
      factorProd (fun _ R p => ENNReal.ofReal (m R p / (G.n R : ℝ)) *
          ENNReal.ofReal (θ.stop R p ^ 2 / γ R p))
        (fun _ R p o => ENNReal.ofReal (m R p / (G.n R : ℝ)) *
          ENNReal.ofReal (θ.step R p o ^ 2)) π := by
    intro R π
    induction π with
    | stop p =>
      simp only [prodAlong, stopValue, chance, factorProd]
      rw [← ENNReal.ofReal_mul (hc _ p), mul_div_assoc]
    | step p o rest ih =>
      simp only [prodAlong, stopValue, chance, factorProd]
      rw [← ih, ← ENNReal.ofReal_mul (hc _ p),
        ← ENNReal.ofReal_mul (mul_nonneg (hc _ p) (sq_nonneg _))]
      congr 1
      ring
  have hstep : ∀ (x : V → ℝ≥0∞) (R : V), G.conductanceStep θ γ m x R = ∑ p : G.Production R,
      (ENNReal.ofReal (m R p / (G.n R : ℝ)) * ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (m R p / (G.n R : ℝ)) *
          ENNReal.ofReal (θ.step R p o ^ 2) * x o.1) := fun x R => by
    unfold conductanceStep
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  simp only [hf]
  apply le_antisymm
  · refine conductance_le_of_conductanceStep_le θ (C := fun R => ∑' π : G.StoppedPath R, factorProd
      (fun _ R p => ENNReal.ofReal (m R p / (G.n R : ℝ)) *
        ENNReal.ofReal (θ.stop R p ^ 2 / γ R p))
      (fun _ R p o => ENNReal.ofReal (m R p / (G.n R : ℝ)) *
        ENNReal.ofReal (θ.step R p o ^ 2)) π) (fun R => ?_) s
    rw [hstep]
    exact (tsum_factorProd _ _ R).ge
  · refine tsum_factorProd_le (x := fun _ => G.conductance γ m θ) (fun _ R => ?_) s
    rw [← hstep, conductanceStep_conductance]

/-! ### The energy and the conductance by chi-squared divergences of laws of stopped paths -/

include hm in
/-- **The energy by a divergence of two laws on the stopped paths.** At a positive charge, positive
unnormalised shares and a nonnegative fixed point `Γ` of the pricing map, for every proper law `Q`:
`E_Q(s) = Γ(s)·(1 + χ²)`, `χ²` the chi-squared divergence of the law of stopped paths of `(Q, θ*)`
from that of `(P, θ*)`, `P` the pricing output and `θ*` the solved policy; both sides may be
infinite. -/
theorem energy_eq_mul_one_add_tsum_chiSq (hQ : G.IsProperLaw Q) (s : V) :
    G.energy Q γ m s = ENNReal.ofReal (Γ s) * (1 + ∑' π : G.StoppedPath s, ENNReal.ofReal
      ((pathMass Q (solvedPolicy γ hγ hΓ) π -
          pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π) ^ 2 /
        pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π)) := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  have hΓs := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  rw [energy_eq_tsum_stoppedPath hm,
    ← InformationTheory.tsum_ofReal_sq_div_eq_one_add
      (b := pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ))
      (fun π => pathMass_nonneg hQ.1 _ π)
      (fun π => (mul_pos (prodAlong_pos hPp π) (chance_solvedPolicy_pos hγ hm hΓ π) :
        0 < pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π))
      (tsum_pathMass_of_stop_pos hQ hs s) (tsum_pathMass_of_stop_pos hP hs s),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun π => ?_
  rw [← ENNReal.ofReal_mul hΓs.le]
  congr 1
  have h1 := (chance_solvedPolicy_pos hγ hm hΓ π).ne'
  have h2 := (prodAlong_share_pos hm π).ne'
  have h3 := solved_mul_prodAlong_mul_chance (m := m) hγ hΓ π
  have h4 := (prodAlong_pos hPp π).ne'
  have h5 : prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π *
      prodAlong (fun R p => m R p / (G.n R : ℝ)) π = prodAlong Q π ^ 2 := by
    rw [sq, ← prodAlong_mul, ← prodAlong_mul]
    congr 1
    funext R p
    have h1 := (hm R p).ne'
    have h2 : (G.n R : ℝ) ≠ 0 := by exact_mod_cast G.n_ne_zero R
    field_simp
  have h6 : prodAlong (fun R p => Q R p ^ 2 * (G.n R : ℝ) / m R p) π * stopValue γ π *
      prodAlong (G.pricingOutput γ m Γ) π =
        prodAlong Q π ^ 2 * Γ s * chance (solvedPolicy γ hγ hΓ) π := by
    apply mul_right_cancel₀ h2
    linear_combination (prodAlong (G.pricingOutput γ m Γ) π * stopValue γ π) * h5 -
      prodAlong Q π ^ 2 * h3
  rw [pathMass, pathMass]
  field_simp
  linear_combination h6

include hm in
/-- **The conductance by a divergence of two laws on the stopped paths.** At a positive charge,
positive unnormalised shares and a nonnegative fixed point `Γ` on a productive skeleton, for every
policy `θ`: `C_θ(s) = Γ(s)⁻¹·(1 + χ²)`, `χ²` the chi-squared divergence of the law of stopped paths
of `(P, θ)` from that of `(P, θ*)`, `P` the pricing output and `θ*` the solved policy; both sides
may be infinite. -/
theorem conductance_eq_mul_one_add_tsum_chiSq (hG : G.Productive) (θ : G.ConductancePolicy)
    (s : V) :
    G.conductance γ m θ s = ENNReal.ofReal ((Γ s)⁻¹) * (1 + ∑' π : G.StoppedPath s, ENNReal.ofReal
      ((pathMass (G.pricingOutput γ m Γ) θ π -
          pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π) ^ 2 /
        pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π)) := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hs := solvedPolicy_stop_pos hγ hΓ
  have hΓs := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  have hθ1 : ∑' π : G.StoppedPath s, ENNReal.ofReal (pathMass (G.pricingOutput γ m Γ) θ π) = 1 := by
    rw [← tsum_planMass_of_isPositiveLaw hG hP hPp (fun _ => θ) s]
    exact tsum_congr fun π => by rw [pathMass, planChance_const]
  rw [conductance_eq_tsum_stoppedPath hm,
    ← InformationTheory.tsum_ofReal_sq_div_eq_one_add
      (b := pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ))
      (fun π => pathMass_nonneg hP.1 _ π)
      (fun π => (mul_pos (prodAlong_pos hPp π) (chance_solvedPolicy_pos hγ hm hΓ π) :
        0 < pathMass (G.pricingOutput γ m Γ) (solvedPolicy γ hγ hΓ) π))
      hθ1 (tsum_pathMass_of_stop_pos hP hs s),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun π => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΓs.le)]
  congr 1
  have h1 := (chance_solvedPolicy_pos hγ hm hΓ π).ne'
  have h3 := solved_mul_prodAlong_mul_chance (m := m) hγ hΓ π
  have h4 := (prodAlong_pos hPp π).ne'
  have h5 := (stopValue_pos hγ π).ne'
  have h6 := hΓs.ne'
  rw [pathMass, pathMass]
  field_simp
  linear_combination chance θ π ^ 2 * h3

include hm in
/-- **Every plan of descent reads the same solved charge.** At a positive charge, positive
unnormalised shares and a nonnegative fixed point `Γ` on a productive skeleton, let `Θ` be a plan:
the choice of where to stop and where to step may depend on all steps already taken, and may be
random or not. The sum over the stopped paths from `s` of the chance under the plan times
`Π(m_p/n_R)·Πθ*/γ(stop)` is `1/Γ(s)`, `θ*` the solved policy. -/
theorem tsum_planChance_mul_eq_inv (hG : G.Productive)
    (Θ : List (Stepdata G) → G.ConductancePolicy) (s : V) :
    ∑' π : G.StoppedPath s, ENNReal.ofReal (planChance Θ π *
      (prodAlong (fun R p => m R p / (G.n R : ℝ)) π * chance (solvedPolicy γ hγ hΓ) π /
        stopValue γ π)) = ENNReal.ofReal ((Γ s)⁻¹) := by
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hPp := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ
  have hΓs := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ s
  rw [← mul_one (ENNReal.ofReal _), ← tsum_planMass_of_isPositiveLaw hG hP hPp Θ s,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun π => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hΓs.le)]
  congr 1
  have h3 := solved_mul_prodAlong_mul_chance (m := m) hγ hΓ π
  have h5 := (stopValue_pos hγ π).ne'
  have h6 := hΓs.ne'
  field_simp
  linear_combination planChance Θ π * h3

end Solved

end Skeleton

end PricedGrammars
