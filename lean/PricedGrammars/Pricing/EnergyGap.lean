/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.DirichletConductance
public import PricedGrammars.Pricing.ThomsonEnergy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.ChargedOperator.ChargedSolveDynamics
import PricedGrammars.ChargedOperator.ProductionChargePositive
import PricedGrammars.Classical.InformationTheory.ChiSquareSum
import PricedGrammars.Pricing.ThomsonEquality
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The energy gap, the conductance gap, and the only optimal policy

On a productive skeleton, at a positive charge, the solved charge `Γ̄` is at most the energy `E_Q`
of every proper law `Q` (Thomson's inequality), and `1/Γ̄` is at most the conductance `C_θ` of every
policy of descents `θ` (Dirichlet's inequality). This module computes the two differences, the
*energy gap* and the *conductance gap*. Each is the least solution in `[0, ∞]` of the linear system
of the energy, or of the conductance, with a new source, and the source is a chi-squared divergence
at each rule: of the row of `Q` from the row of the pricing output, and of the policy at each
production from the solved policy. The conductance gap gives the equality case: a policy attains
`1/Γ̄` at a rule `s` exactly when it is the solved policy at every production of every rule
reachable from `s`.

## Main definitions

* `Skeleton.rowChiSq` — `χ²(Q(·|R)‖P(·|R)) = Σ_p (Q(p|R) − P(p|R))²/P(p|R)`.
* `Skeleton.ConductancePolicy.chiSq` — the same divergence between two policies at a production,
  over the stop and the references.
* `Skeleton.energyGapStep`, `Skeleton.energyGap` — the system of the energy gap and its least
  solution.
* `Skeleton.conductanceGapStep`, `Skeleton.conductanceGap` — the system of the conductance gap and
  its least solution.

## Main results

On a productive skeleton, at a positive charge and positive unnormalised shares:

* `Skeleton.energy_eq_add_energyGap` — `E_Q = Γ̄ + D`, `D` the least solution of
  `D(R) = Γ̄(R)·χ²(Q(·|R)‖P(·|R)) + Σ_p (Q(p|R)²·n_R/m_p)·Σ_S c_p(S)·D(S)`, for every proper law.
* `Skeleton.conductance_eq_add_conductanceGap` — `C_θ = 1/Γ̄ + D`, `D` the least solution of
  `D(R) = Γ̄(R)⁻¹·Σ_p P(p|R)·χ²(θ_p‖θ*_p) + Σ_p (m_p/n_R)·Σ_i θ_{p,i}²·D(S_i)`, for every policy.
* `Skeleton.conductance_eq_inv_chargedLfp_iff` — `C_θ(s) = 1/Γ̄(s)` iff `θ` is the solved policy at
  every production of every rule reachable from `s`.
* `Skeleton.forall_conductance_eq_inv_chargedLfp_iff` — `C_θ = 1/Γ̄` at every rule iff `θ` is the
  solved policy.
* `Skeleton.energy_mul_conductance_eq_one_iff` — for a proper law `Q`, `E_Q(s)·C_θ(s) = 1` iff `Q`
  is the pricing output and `θ` the solved policy at every rule reachable from `s`.

## Modeling decisions

* Values are in `[0, ∞]`: an energy or a conductance may be infinite, and then so is the energy gap
  or the conductance gap.
* Shares are positive and need not be normalised; the normalised share is `m_p/n_R`.
* A policy assigns a probability to every reference, and two references to the same rule are
  counted as two: the solved policy treats them alike, and equality with it asks the same of `θ`.
* The divergences are real numbers; their denominators (the pricing output, the solved policy) are
  positive in every statement. JUNK VALUE elsewhere: a term with denominator `0` is `0`.
* Reachability is `Skeleton.Reach`, reflexive.

## Scope

* The energy gap and the conductance gap are given as least solutions of linear systems, not in
  closed form.
* The equality case of the energy is `Skeleton.energy_eq_iff_eq_pricingOutput` and is not restated.

## Tags

energy, conductance, solved charge, chi-squared divergence, uniqueness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q γ m : G.ProdFun}

/-! ### The chi-squared divergences -/

/-- **The chi-squared divergence between two rows** at `R`:
`χ²(Q(·|R)‖P(·|R)) = Σ_p (Q(p|R) − P(p|R))²/P(p|R)`. JUNK VALUE: a production with `P(p|R) = 0`
enters as `0`. -/
noncomputable def rowChiSq (Q P : G.ProdFun) (R : V) : ℝ :=
  ∑ p : G.Production R, (Q R p - P R p) ^ 2 / P R p

/-- The divergence of a row from a positive row is nonnegative. -/
theorem rowChiSq_nonneg {P : G.ProdFun} {R : V} (hP : ∀ p : G.Production R, 0 < P R p) :
    0 ≤ rowChiSq Q P R :=
  Finset.sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (hP p).le

/-- The divergence of a row from a positive row vanishes exactly when the rows agree. -/
theorem rowChiSq_eq_zero_iff {P : G.ProdFun} {R : V} (hP : ∀ p : G.Production R, 0 < P R p) :
    rowChiSq Q P R = 0 ↔ ∀ p : G.Production R, Q R p = P R p := by
  rw [rowChiSq, Finset.sum_eq_zero_iff_of_nonneg fun p _ => div_nonneg (sq_nonneg _) (hP p).le]
  refine forall_congr' fun p => ?_
  simp [(hP p).ne', sub_eq_zero]

/-- **The chi-squared divergence between two policies at a production**, over the stop and the
references: `(θ_{p,0} − θ'_{p,0})²/θ'_{p,0} + Σ_i (θ_{p,i} − θ'_{p,i})²/θ'_{p,i}`. JUNK VALUE:
a choice with `θ'` equal to `0` enters as `0`. -/
noncomputable def ConductancePolicy.chiSq (θ θ' : G.ConductancePolicy) (R : V)
    (p : G.Production R) : ℝ :=
  (θ.stop R p - θ'.stop R p) ^ 2 / θ'.stop R p +
    ∑ o : (Σ S : V, Fin (G.mult R p S)), (θ.step R p o - θ'.step R p o) ^ 2 / θ'.step R p o

/-- The divergence between two policies at a production is nonnegative. -/
theorem ConductancePolicy.chiSq_nonneg (θ θ' : G.ConductancePolicy) (R : V)
    (p : G.Production R) : 0 ≤ θ.chiSq θ' R p :=
  add_nonneg (div_nonneg (sq_nonneg _) (θ'.stop_nonneg R p))
    (Finset.sum_nonneg fun o _ => div_nonneg (sq_nonneg _) (θ'.step_nonneg R p o))

/-- The divergence from a policy that is positive at a production, at the stop and at every
reference, vanishes at that production exactly when the two policies agree there. -/
theorem ConductancePolicy.chiSq_eq_zero_iff {θ θ' : G.ConductancePolicy} {R : V}
    {p : G.Production R} (h0 : 0 < θ'.stop R p) (h : ∀ o, 0 < θ'.step R p o) :
    θ.chiSq θ' R p = 0 ↔
      θ.stop R p = θ'.stop R p ∧ ∀ o, θ.step R p o = θ'.step R p o := by
  rw [ConductancePolicy.chiSq, add_eq_zero_iff_of_nonneg
    (div_nonneg (sq_nonneg _) h0.le) (Finset.sum_nonneg fun o _ =>
      div_nonneg (sq_nonneg _) (h o).le),
    Finset.sum_eq_zero_iff_of_nonneg fun o _ => div_nonneg (sq_nonneg _) (h o).le]
  refine and_congr (by simp [h0.ne', sub_eq_zero]) (forall_congr' fun o => ?_)
  simp [(h o).ne', sub_eq_zero]

/-! ### The energy gap -/

/-- **The system of the energy gap**: the energy system of `Q` with its charge replaced by the
source `Γ̄(R)·χ²(Q(·|R)‖P(·|R))`, `P` the pricing output and `Γ̄` the solved charge. JUNK VALUE: a
production with `m_p ≤ 0` gets the coefficient `0`. -/
noncomputable def energyGapStep (Q γ m : G.ProdFun) (D : V → ℝ≥0∞) : V → ℝ≥0∞ := fun R =>
  ENNReal.ofReal (G.chargedLfp γ m R * rowChiSq Q (G.pricingOutput γ m (G.chargedLfp γ m)) R) +
    ∑ p : G.Production R, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
      ∑ S, (G.mult R p S : ℝ≥0∞) * D S

/-- The system of the energy gap is monotone. -/
theorem energyGapStep_mono : Monotone (energyGapStep (G := G) Q γ m) := fun _ _ h R => by
  unfold energyGapStep
  gcongr with p _ S
  exact h S

/-- **The energy gap**: the least solution in `[0, ∞]^V` of its system. -/
noncomputable def energyGap (Q γ m : G.ProdFun) : V → ℝ≥0∞ :=
  OrderHom.lfp ⟨energyGapStep Q γ m, energyGapStep_mono⟩

/-- The energy gap solves its system. -/
theorem energyGapStep_energyGap : energyGapStep Q γ m (energyGap Q γ m) = energyGap Q γ m :=
  OrderHom.map_lfp (⟨energyGapStep Q γ m, energyGapStep_mono⟩ : (V → ℝ≥0∞) →o (V → ℝ≥0∞))

/-- The energy gap is at most every `D` that is at least the right side of its system at `D`. -/
theorem energyGap_le {D : V → ℝ≥0∞} (hD : energyGapStep Q γ m D ≤ D) : energyGap Q γ m ≤ D :=
  OrderHom.lfp_le (⟨energyGapStep Q γ m, energyGapStep_mono⟩ : (V → ℝ≥0∞) →o (V → ℝ≥0∞)) hD

section Gaps

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)

include hγ hm hG in
/-- The energy system at the solved charge plus `D` is the solved charge plus the system of the
energy gap at `D`. Here `G` is productive, `γ` is a positive charge, `m` are positive unnormalised
shares and `Q` is a proper law. -/
theorem energyStep_add (hQ : G.IsProperLaw Q) (D : V → ℝ≥0∞) (R : V) :
    G.energyStep Q γ m (fun S => ENNReal.ofReal (G.chargedLfp γ m S) + D S) R =
      ENNReal.ofReal (G.chargedLfp γ m R) + energyGapStep Q γ m D R := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓR := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have hpc : ∀ p : G.Production R, 0 < G.prodCharge γ (G.chargedLfp γ m) p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hP := fun p => UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ R p
  have hcoef : ∀ p : G.Production R, 0 ≤ Q R p ^ 2 * (G.n R : ℝ) / m R p := fun p =>
    div_nonneg (mul_nonneg (sq_nonneg _) hn.le) (hm R p).le
  have hreal : ∑ p : G.Production R, Q R p ^ 2 * (G.n R : ℝ) / m R p *
      G.prodCharge γ (G.chargedLfp γ m) p = G.chargedLfp γ m R + G.chargedLfp γ m R *
        rowChiSq Q (G.pricingOutput γ m (G.chargedLfp γ m)) R := by
    have h1 := InformationTheory.sum_sq_div_eq_one_add (a := Q R) hP (hQ.2 R)
      ((UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ).2 R)
    have h2 : ∀ p : G.Production R, Q R p ^ 2 * (G.n R : ℝ) / m R p *
        G.prodCharge γ (G.chargedLfp γ m) p = G.chargedLfp γ m R *
          (Q R p ^ 2 / G.pricingOutput γ m (G.chargedLfp γ m) R p) := fun p => by
      have := (hm R p).ne'
      have := (hpc p).ne'
      rw [pricingOutput_apply]
      field_simp
    rw [Finset.sum_congr rfl fun p _ => h2 p, ← Finset.mul_sum, h1, mul_add, mul_one, rowChiSq]
  unfold energyStep energyGapStep
  have h3 : ∀ p : G.Production R, ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) *
      (ENNReal.ofReal (γ R p) + ∑ S, (G.mult R p S : ℝ≥0∞) *
        (ENNReal.ofReal (G.chargedLfp γ m S) + D S)) =
      ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p * G.prodCharge γ (G.chargedLfp γ m) p) +
        ENNReal.ofReal (Q R p ^ 2 * (G.n R : ℝ) / m R p) * ∑ S, (G.mult R p S : ℝ≥0∞) * D S := by
    intro p
    rw [ENNReal.ofReal_mul (hcoef p), ofReal_prodCharge_eq hγ hΓ.1 p, ← mul_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, add_assoc]
  rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hcoef p) (hpc p).le, hreal,
    ENNReal.ofReal_add hΓR.le (mul_nonneg hΓR.le (rowChiSq_nonneg hP)), add_assoc]

include hγ hm hG in
/-- **The energy is the solved charge plus the energy gap.** On a productive skeleton, at a positive
charge and positive unnormalised shares, the energy of a proper law `Q` is the solved charge plus
the least solution of the energy system of `Q` with source `Γ̄(R)·χ²(Q(·|R)‖P(·|R))`; both may be
infinite. -/
theorem energy_eq_add_energyGap (hQ : G.IsProperLaw Q) (R : V) :
    G.energy Q γ m R = ENNReal.ofReal (G.chargedLfp γ m R) + energyGap Q γ m R := by
  have hge : ∀ S, ENNReal.ofReal (G.chargedLfp γ m S) ≤ G.energy Q γ m S :=
    ofReal_chargedLfp_le_energy hγ hm hQ
  apply le_antisymm
  · refine energy_le_of_energyStep_le
      (e := fun S => ENNReal.ofReal (G.chargedLfp γ m S) + energyGap Q γ m S) (fun S => ?_) R
    rw [energyStep_add hγ hm hG hQ, energyGapStep_energyGap]
  · set D : V → ℝ≥0∞ := fun S => G.energy Q γ m S - ENNReal.ofReal (G.chargedLfp γ m S) with hD
    have hsum : (fun S => ENNReal.ofReal (G.chargedLfp γ m S) + D S) = G.energy Q γ m :=
      funext fun S => add_tsub_cancel_of_le (hge S)
    have hfix : energyGapStep Q γ m D ≤ D := fun S => by
      have h1 := energyStep_add hγ hm hG hQ D S
      rw [hsum, G.energyStep_energy, ← congrFun hsum S] at h1
      exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h1).ge
    calc _ ≤ ENNReal.ofReal (G.chargedLfp γ m R) + D R := by gcongr; exact energyGap_le hfix R
      _ = _ := congrFun hsum R

end Gaps

/-! ### The conductance gap -/

/-- **The system of the conductance gap** of a policy `θ` against a policy `θ'`: the conductance
system of `θ` with its source replaced by `Γ̄(R)⁻¹·Σ_p P(p|R)·χ²(θ_p‖θ'_p)`, `P` the pricing output
and `Γ̄` the solved charge. JUNK VALUE: the source is `0` at a rule where the solved charge is `0`.
-/
noncomputable def conductanceGapStep (θ θ' : G.ConductancePolicy) (γ m : G.ProdFun)
    (D : V → ℝ≥0∞) : V → ℝ≥0∞ := fun R =>
  ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹ * ∑ p : G.Production R,
      G.pricingOutput γ m (G.chargedLfp γ m) R p * θ.chiSq θ' R p) +
    ∑ p : G.Production R, ENNReal.ofReal (m R p / (G.n R : ℝ)) *
      ∑ o : (Σ S : V, Fin (G.mult R p S)), ENNReal.ofReal (θ.step R p o ^ 2) * D o.1

/-- The system of the conductance gap is monotone. -/
theorem conductanceGapStep_mono (θ θ' : G.ConductancePolicy) :
    Monotone (conductanceGapStep θ θ' γ m) := fun _ _ h R => by
  unfold conductanceGapStep
  gcongr with p _ o
  exact h o.1

/-- **The conductance gap** of `θ` against `θ'`: the least solution in `[0, ∞]^V` of its
system. -/
noncomputable def conductanceGap (θ θ' : G.ConductancePolicy) (γ m : G.ProdFun) : V → ℝ≥0∞ :=
  OrderHom.lfp ⟨conductanceGapStep θ θ' γ m, conductanceGapStep_mono θ θ'⟩

/-- The conductance gap solves its system. -/
theorem conductanceGapStep_conductanceGap (θ θ' : G.ConductancePolicy) :
    conductanceGapStep θ θ' γ m (conductanceGap θ θ' γ m) = conductanceGap θ θ' γ m :=
  OrderHom.map_lfp
    (⟨conductanceGapStep θ θ' γ m, conductanceGapStep_mono θ θ'⟩ : (V → ℝ≥0∞) →o (V → ℝ≥0∞))

/-- The conductance gap is at most every `D` that is at least the right side of its system at
`D`. -/
theorem conductanceGap_le {θ θ' : G.ConductancePolicy} {D : V → ℝ≥0∞}
    (hD : conductanceGapStep θ θ' γ m D ≤ D) : conductanceGap θ θ' γ m ≤ D :=
  OrderHom.lfp_le
    (⟨conductanceGapStep θ θ' γ m, conductanceGapStep_mono θ θ'⟩ : (V → ℝ≥0∞) →o (V → ℝ≥0∞)) hD

section PolicyGap

variable (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) (hG : G.Productive)

include hγ in
/-- The solved policy stops at every production with positive probability. Here `γ` is a positive
charge and `Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`. -/
theorem solvedPolicy_stop_pos {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V)
    (p : G.Production R) : 0 < (solvedPolicy γ hγ hΓ).stop R p :=
  div_pos (hγ R p) (solved_prodCharge_pos hγ hΓ p)

include hm in
/-- The solved policy descends into every reference with positive probability. Here `γ` is a
positive charge, `m` are positive unnormalised shares and `Γ` is a nonnegative fixed point of the
charged operator at `γ` and `m`. -/
theorem solvedPolicy_step_pos {Γ : V → ℝ} (hγ : G.IsPositiveCharge γ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) (p : G.Production R)
    (o : Σ S : V, Fin (G.mult R p S)) : 0 < (solvedPolicy γ hγ hΓ).step R p o :=
  div_pos (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ o.1)
    (solved_prodCharge_pos hγ hΓ p)

/-- The conductance system at the reciprocal of the solved charge plus `D` is that reciprocal plus
the system of the conductance gap against the solved policy at `D`. Here `G` is productive, `γ` is a
positive charge and `m` are positive unnormalised shares. -/
theorem conductanceStep_add (θ : G.ConductancePolicy) (D : V → ℝ≥0∞) (R : V) :
    G.conductanceStep θ γ m (fun S => ENNReal.ofReal ((G.chargedLfp γ m S)⁻¹) + D S) R =
      ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) + conductanceGapStep θ
        (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) γ m D R := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  set Γ := G.chargedLfp γ m with hΓdef
  set θ' := solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) with hθ'
  have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
  have hΓpos : ∀ S, 0 < Γ S := fun S => UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ S
  have hpc : ∀ p : G.Production R, 0 < G.prodCharge γ Γ p := fun p =>
    prodCharge_pos_of_pos_charge hγ hΓ.1 p
  have hP := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm hΓ
  have hw : ∀ p : G.Production R, 0 ≤ m R p / (G.n R : ℝ) := fun p => div_nonneg (hm R p).le hn.le
  -- the term of a production in the conductance system of `θ` at the solved reciprocal
  have hcost : ∀ p : G.Production R, m R p / (G.n R : ℝ) * (θ.stop R p ^ 2 / γ R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹) =
      (Γ R)⁻¹ * (G.pricingOutput γ m Γ R p * (1 + θ.chiSq θ' R p)) := by
    intro p
    let a : Option (Σ S : V, Fin (G.mult R p S)) → ℝ := fun i => i.elim (θ.stop R p) (θ.step R p)
    let b : Option (Σ S : V, Fin (G.mult R p S)) → ℝ := fun i => i.elim (θ'.stop R p) (θ'.step R p)
    have h1 := InformationTheory.sum_sq_div_eq_one_add (a := a) (b := b)
      (fun i => by
        rcases i with _ | o
        · exact solvedPolicy_stop_pos hγ hΓ R p
        · exact solvedPolicy_step_pos hm hγ hΓ R p o)
      (by rw [Fintype.sum_option]; exact θ.sum_eq_one R p)
      (by rw [Fintype.sum_option]; exact θ'.sum_eq_one R p)
    simp only [Fintype.sum_option, a, b, Option.elim_none, Option.elim_some] at h1
    have h2 : (1 : ℝ) + θ.chiSq θ' R p = G.prodCharge γ Γ p * (θ.stop R p ^ 2 / γ R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹) := by
      rw [ConductancePolicy.chiSq, ← h1, mul_add, Finset.mul_sum]
      have := (hpc p).ne'
      have := (hγ R p).ne'
      congr 1
      · simp only [hθ', solvedPolicy, ← hΓdef]
        field_simp
      · refine Finset.sum_congr rfl fun o _ => ?_
        have := (hΓpos o.1).ne'
        simp only [hθ', solvedPolicy, ← hΓdef]
        field_simp
    rw [h2, pricingOutput_apply]
    have := (hpc p).ne'
    have := (hΓpos R).ne'
    generalize (θ.stop R p ^ 2 / γ R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹) = t
    field_simp
  have hcost0 : ∀ p : G.Production R, 0 ≤ θ.stop R p ^ 2 / γ R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹ := fun p =>
    add_nonneg (div_nonneg (sq_nonneg _) (hγ R p).le) (Finset.sum_nonneg fun o _ =>
      mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hΓpos o.1).le))
  have hsum : ∑ p : G.Production R, m R p / (G.n R : ℝ) * (θ.stop R p ^ 2 / γ R p +
      ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹) = (Γ R)⁻¹ +
        (Γ R)⁻¹ * ∑ p : G.Production R, G.pricingOutput γ m Γ R p * θ.chiSq θ' R p := by
    rw [Finset.sum_congr rfl fun p _ => hcost p, ← Finset.mul_sum]
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hP.2 R]
  unfold conductanceStep conductanceGapStep
  have h3 : ∀ p : G.Production R, ENNReal.ofReal (m R p / (G.n R : ℝ)) *
      (ENNReal.ofReal (θ.stop R p ^ 2 / γ R p) + ∑ o : (Σ S : V, Fin (G.mult R p S)),
        ENNReal.ofReal (θ.step R p o ^ 2) * (ENNReal.ofReal ((Γ o.1)⁻¹) + D o.1)) =
      ENNReal.ofReal (m R p / (G.n R : ℝ) * (θ.stop R p ^ 2 / γ R p +
        ∑ o : (Σ S : V, Fin (G.mult R p S)), θ.step R p o ^ 2 * (Γ o.1)⁻¹)) +
      ENNReal.ofReal (m R p / (G.n R : ℝ)) * ∑ o : (Σ S : V, Fin (G.mult R p S)),
        ENNReal.ofReal (θ.step R p o ^ 2) * D o.1 := by
    intro p
    rw [ENNReal.ofReal_mul (hw p), ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (hγ R p).le)
      (Finset.sum_nonneg fun o _ => mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hΓpos o.1).le)),
      ENNReal.ofReal_sum_of_nonneg fun o _ =>
        mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hΓpos o.1).le), ← mul_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, add_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hw p) (hcost0 p), hsum,
    ENNReal.ofReal_add (inv_nonneg.2 (hΓpos R).le) (mul_nonneg (inv_nonneg.2 (hΓpos R).le)
      (Finset.sum_nonneg fun p _ => mul_nonneg (hP.1 R p) (θ.chiSq_nonneg θ' R p))), add_assoc]

/-- **The conductance is `1/Γ̄` plus the conductance gap.** On a productive skeleton, at a positive
charge and positive unnormalised shares, the conductance of a policy `θ` is the reciprocal of the
solved charge plus the least solution of the conductance system of `θ` with source
`Γ̄(R)⁻¹·Σ_p P(p|R)·χ²(θ_p‖θ*_p)`, `θ*` the solved policy; both may be infinite. -/
theorem conductance_eq_add_conductanceGap (θ : G.ConductancePolicy) (R : V) :
    G.conductance γ m θ R = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) + conductanceGap θ
      (solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)) γ m R := by
  set θ' := solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) with hθ'
  have hge : ∀ S, ENNReal.ofReal ((G.chargedLfp γ m S)⁻¹) ≤ G.conductance γ m θ S :=
    ofReal_inv_chargedLfp_le_conductance hγ hm hG θ
  apply le_antisymm
  · refine conductance_le_of_conductanceStep_le θ
      (C := fun S => ENNReal.ofReal ((G.chargedLfp γ m S)⁻¹) + conductanceGap θ θ' γ m S)
      (fun S => ?_) R
    rw [conductanceStep_add hγ hm hG, conductanceGapStep_conductanceGap]
  · set D : V → ℝ≥0∞ := fun S =>
      G.conductance γ m θ S - ENNReal.ofReal ((G.chargedLfp γ m S)⁻¹) with hD
    have hsum : (fun S => ENNReal.ofReal ((G.chargedLfp γ m S)⁻¹) + D S) = G.conductance γ m θ :=
      funext fun S => add_tsub_cancel_of_le (hge S)
    have hfix : conductanceGapStep θ θ' γ m D ≤ D := fun S => by
      have h1 := conductanceStep_add hγ hm hG θ D S
      rw [hsum, conductanceStep_conductance, ← congrFun hsum S] at h1
      exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h1).ge
    calc _ ≤ ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) + D R := by
          gcongr; exact conductanceGap_le hfix R
      _ = _ := congrFun hsum R

/-- **The only optimal policy.** On a productive skeleton, at a positive charge and positive
unnormalised shares, the conductance of a policy `θ` at `s` is the reciprocal of the solved charge
exactly when `θ` is the solved policy, at the stop and at every reference, at every production of
every rule reachable from `s` (`s` included). At the rules not reachable from `s` the policy is
free. -/
theorem conductance_eq_inv_chargedLfp_iff (θ : G.ConductancePolicy) (s : V) :
    G.conductance γ m θ s = ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹) ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        θ.stop R p = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).stop R p ∧
        ∀ o, θ.step R p o = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).step R p o := by
  have hΓ := ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG
  have hΓpos : ∀ S, 0 < G.chargedLfp γ m S := fun S =>
    UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ S
  set θ' := solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) with hθ'
  constructor
  · intro hs
    -- where the conductance gap is zero the policy is solved, and it is zero at the references
    have key : ∀ R, conductanceGap θ θ' γ m R = 0 → ∀ p : G.Production R,
        (θ.stop R p = θ'.stop R p ∧ ∀ o, θ.step R p o = θ'.step R p o) ∧
          ∀ o : (Σ S : V, Fin (G.mult R p S)), conductanceGap θ θ' γ m o.1 = 0 := by
      intro R hR p
      rw [← conductanceGapStep_conductanceGap] at hR
      obtain ⟨h1, h2⟩ := add_eq_zero.1 hR
      have hPpos := UnnormalizedSharePricing.pricingOutput_pos hγ hm hΓ R
      have hnn : ∀ q ∈ Finset.univ, 0 ≤ G.pricingOutput γ m (G.chargedLfp γ m) R q *
          θ.chiSq θ' R q := fun q _ => mul_nonneg (hPpos q).le (θ.chiSq_nonneg θ' R q)
      have h3 : θ.chiSq θ' R p = 0 := by
        rw [ENNReal.ofReal_eq_zero] at h1
        have h4 := le_antisymm h1 (mul_nonneg (inv_nonneg.2 (hΓpos R).le)
          (Finset.sum_nonneg hnn))
        have h5 := (mul_eq_zero.1 h4).resolve_left (inv_ne_zero (hΓpos R).ne')
        exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 h5 p
          (Finset.mem_univ p))).resolve_left (hPpos p).ne'
      have h6 := (ConductancePolicy.chiSq_eq_zero_iff (solvedPolicy_stop_pos hγ hΓ R p)
        (solvedPolicy_step_pos hm hγ hΓ R p)).1 h3
      refine ⟨h6, fun o => ?_⟩
      have hn : (0 : ℝ) < G.n R := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero R)
      have h7 := (mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 h2 p (Finset.mem_univ p))).resolve_left
        (by simpa using div_pos (hm R p) hn)
      refine (mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 h7 o (Finset.mem_univ o))).resolve_left ?_
      rw [h6.2 o]
      exact (ENNReal.ofReal_pos.2 (pow_pos (solvedPolicy_step_pos hm hγ hΓ R p o) 2)).ne'
    have hgap : ∀ R, G.Reach s R → conductanceGap θ θ' γ m R = 0 := by
      intro R hR
      induction hR with
      | refl =>
        rw [conductance_eq_add_conductanceGap hγ hm hG] at hs
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (hs.trans (add_zero _).symm)
      | step _ q _ hq ih => exact (key _ ih q).2 ⟨_, ⟨0, Nat.pos_of_ne_zero hq⟩⟩
    exact fun R hR p => (key R (hgap R hR) p).1
  · intro h
    classical
    refine le_antisymm ?_ (ofReal_inv_chargedLfp_le_conductance hγ hm hG θ s)
    set C : V → ℝ≥0∞ := fun R =>
      if G.Reach s R then ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) else ⊤ with hC
    have hstep : G.conductanceStep θ γ m C ≤ C := by
      intro R
      by_cases hR : G.Reach s R
      · rw [show C R = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹) from if_pos hR,
          ← conductanceStep_solvedPolicy hγ hm hΓ R]
        refine le_of_eq (Finset.sum_congr rfl fun p _ => ?_)
        rw [(h R hR p).1]
        congr 2
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [(h R hR p).2 o]
        congr 1
        exact if_pos (G.reach_of_reach_of_mult_ne_zero hR p (by have := o.2.pos; omega))
      · rw [show C R = ⊤ from if_neg hR]
        exact le_top
    exact (conductance_le_of_conductanceStep_le θ hstep s).trans_eq
      (if_pos CountFlow.UsedReaches.refl)

/-- **The solved policy is the only policy optimal at every rule.** On a productive skeleton, at a
positive charge and positive unnormalised shares, `C_θ = 1/Γ̄` at every rule iff `θ` is the solved
policy. -/
theorem forall_conductance_eq_inv_chargedLfp_iff (θ : G.ConductancePolicy) :
    (∀ R, G.conductance γ m θ R = ENNReal.ofReal ((G.chargedLfp γ m R)⁻¹)) ↔
      θ = solvedPolicy γ hγ (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) := by
  constructor
  · intro h
    have h1 := fun R => (conductance_eq_inv_chargedLfp_iff hγ hm hG θ R).1 (h R) R
      CountFlow.UsedReaches.refl
    obtain ⟨stop, step, _, _, _⟩ := θ
    simp only [solvedPolicy, ConductancePolicy.mk.injEq]
    exact ⟨funext fun R => funext fun p => (h1 R p).1,
      funext fun R => funext fun p => funext fun o => (h1 R p).2 o⟩
  · rintro rfl R
    exact conductance_solvedPolicy hγ hm hG R

/-- **Both optima at once.** On a productive skeleton, at a positive charge and positive
unnormalised shares, for a proper law `Q`, `E_Q(s)·C_θ(s) = 1` exactly when the law is the pricing
output and the policy the solved policy at every rule reachable from `s`. (The two inequalities are
`Skeleton.ofReal_chargedLfp_le_energy` and `Skeleton.ofReal_inv_chargedLfp_le_conductance`.) -/
theorem energy_mul_conductance_eq_one_iff (hQ : G.IsProperLaw Q) (θ : G.ConductancePolicy)
    (s : V) :
    G.energy Q γ m s * G.conductance γ m θ s = 1 ↔
      ∀ R, G.Reach s R → ∀ p : G.Production R,
        Q R p = G.pricingOutput γ m (G.chargedLfp γ m) R p ∧
        θ.stop R p = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).stop R p ∧
        ∀ o, θ.step R p o = (solvedPolicy γ hγ
          (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG)).step R p o := by
  have hΓs : 0 < G.chargedLfp γ m s := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ hm hG) s
  have hE := ofReal_chargedLfp_le_energy hγ hm hQ s
  have hC := ofReal_inv_chargedLfp_le_conductance hγ hm hG θ s
  have hone : ENNReal.ofReal (G.chargedLfp γ m s) *
      ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hΓs.le, mul_inv_cancel₀ hΓs.ne', ENNReal.ofReal_one]
  have hreach : ∀ R, G.Reach s R ↔ Relation.ReflTransGen (Condensation.Refs G) s R := fun R => by
    rw [G.reach_iff_eq_or_reach, Relation.reflTransGen_iff_eq_or_transGen]
    rfl
  have hsplit : G.energy Q γ m s * G.conductance γ m θ s = 1 ↔
      G.energy Q γ m s = ENNReal.ofReal (G.chargedLfp γ m s) ∧
        G.conductance γ m θ s = ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹) := by
    constructor
    · intro h
      have hEt : G.energy Q γ m s ≠ ⊤ := fun ht => by
        rw [ht, ENNReal.top_mul (ne_of_gt (lt_of_lt_of_le (by simpa using hΓs) hC))] at h
        exact ENNReal.top_ne_one h
      have hE' : G.energy Q γ m s = ENNReal.ofReal (G.chargedLfp γ m s) := by
        refine le_antisymm ?_ hE
        calc G.energy Q γ m s = G.energy Q γ m s * (ENNReal.ofReal (G.chargedLfp γ m s) *
              ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹)) := by rw [hone, mul_one]
          _ = G.energy Q γ m s * ENNReal.ofReal ((G.chargedLfp γ m s)⁻¹) *
              ENNReal.ofReal (G.chargedLfp γ m s) := by ring
          _ ≤ G.energy Q γ m s * G.conductance γ m θ s * ENNReal.ofReal (G.chargedLfp γ m s) := by
              gcongr
          _ = _ := by rw [h, one_mul]
      refine ⟨hE', ?_⟩
      rw [hE', ← hone] at h
      exact (ENNReal.mul_right_inj (by simpa using hΓs) ENNReal.ofReal_ne_top).1 h
    · rintro ⟨h1, h2⟩
      rw [h1, h2, hone]
  rw [hsplit, energy_eq_iff_eq_pricingOutput hγ hm hG hQ s,
    conductance_eq_inv_chargedLfp_iff hγ hm hG θ s]
  simp only [← hreach]
  exact ⟨fun h R hR p => ⟨h.1 R hR p, h.2 R hR p⟩,
    fun h => ⟨fun R hR p => (h R hR p).1, fun R hR p => (h R hR p).2⟩⟩

end PolicyGap

end Skeleton

end PricedGrammars
