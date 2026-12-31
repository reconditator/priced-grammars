/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DepthUnrolled
public import PricedGrammars.Countable.FiniteRuleShareScale
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.ScaledKernel
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The dial as a pricing of the uncapped depth-unrolled skeleton

At the dial `𝔰 > 0` the uncapped depth-unrolled skeleton `G^{[∞]}` charges the copy of `p` at depth
`k` by `γ(p)𝔰^{-(k+1)}`. Read the shares `m` at every depth. A level-scaled vector
`x(R, k) = 𝔰^{-k} X(R)` is sent by the copy's charged operator to the level-scaled vector of
`Φ_{𝔰 m}(X)`, the charged operator at the unnormalised shares `𝔰 m`: the level-scaled fixed points
of the copy are the fixed points of `Φ_{𝔰m}`, the copy's least fixed point is `𝔰^{-k} Γ̄_{γ,𝔰m}`,
and its pricing output at every depth is `P_{γ,𝔰m}`. A law read at every depth has, on the copy, the
expected charge `𝔰^{-k} Γ̄^{γ,𝔰}_Q` at depth `k`: at depth `0` the discounted expected charge, as a
sum over generations. At the read-off at share scale `𝔰 ≤ 1` and under a charge floor, where the
discounted expected charge is finite at every rule, the copy's least fixed point at depth `0` is
that discounted expected charge.

## Main results

* `CountableSkeleton.prodCharge_depthUnrolled_levelScaled`,
  `CountableSkeleton.chargedPhiAtShares_depthUnrolled_levelScaled` — the copy's charged operator on
  level-scaled vectors (`𝔰 ≠ 0`, any shares).
* `CountableSkeleton.chargedPhiAtShares_depthUnrolled_levelScaled_eq_iff` — level-scaled fixed
  points of the copy are the fixed points of `Φ_{𝔰m}`.
* `CountableSkeleton.chargedLfp_depthUnrolled` — the copy's least fixed point is the
  level-scaled least fixed point of `Φ_{𝔰m}`.
* `CountableSkeleton.pricingOutput_depthUnrolled_levelScaled` — the copy's output rows at every
  depth are `P_{γ,𝔰m}`.
* `CountableSkeleton.expectedCharge_depthUnrolled` — the law's expected charge on the copy at
  depth `k` is `𝔰^{-k} Γ̄^{γ,𝔰}_Q` (any row function).
* `CountableSkeleton.chargedLfp_depthUnrolled_shareScaleReadOff_zero` — under a charge
  floor, at `𝔰 ≤ 1` and finite `Γ̄^{γ,𝔰}_Q`, the copy's least fixed point at depth `0` at the
  read-off at share scale `𝔰` is `Γ̄^{γ,𝔰}_Q`.
* `CountableSkeleton.hasChargeFloor_depthUnrolledCharge` — at `𝔰 ≤ 1` a charge floor of `γ` is one
  of the copy's charges.
* `CountableSkeleton.shareScale_shareScaleReadOff`,
  `CountableSkeleton.eq_chargedLfp_depthUnrolled_of_hasChargeFloor` — for a law with `Γ̄^{γ,𝔰}_Q`
  finite at every rule, the read-off at share scale `𝔰 ∈ (0, ∞)` has share scale one at a charge
  positive on every production, and under a charge floor at `𝔰 ≤ 1` every finite positive fixed
  point of the copy at that read-off is its least one.

## Modeling decisions

* **The dial `𝔰 ∈ ℝ≥0`**, with `𝔰 ≠ 0` carried by every statement (the copy's charge reads `𝔰⁻¹`).
* **Level-scaled vectors are written inline**, `fun x => (𝔰⁻¹)^{x.2} * X x.1`.
* **The generation reading.** The copy's expected charge is the potential of its mean matrix at its
  charge per node, a sum over generations; its reading as an expectation over possibly infinite
  derivations is not stated here
  (`CountableSkeleton.lintegral_tsum_sum_generation_depthUnrolledCharge` states it for a proper law
  and countably many rules).

## Scope

The equality at depth `0` is proved under a charge floor at `𝔰 ≤ 1` only. At `𝔰 > 1` it can fail
under a floor, and the copy can have other solved charges, some of them not level-scaled
(`PricedGrammars/Witness/CountableDialAboveOneWitness.lean`).

## Tags

countable skeleton, dial, depth unrolling, discounted expected charge, read-off at a share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The copy prices a level-scaled vector level by level**: on `G^{[∞]}` at the dial `𝔰 ≠ 0`,
the production charge of the copy of `p` at depth `k` at `x(R, k) = 𝔰^{-k} X(R)` is
`𝔰^{-(k+1)} γ_X(p)`. -/
theorem prodCharge_depthUnrolled_levelScaled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) (X : V → ℝ≥0∞) (R : V) (k : ℕ) (p : G.Production R) :
    G.depthUnrolled.prodCharge (G.depthUnrolledCharge γ s)
        (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) (R := (R, k)) p =
      ((s : ℝ≥0∞)⁻¹) ^ (k + 1) * G.prodCharge γ X p := by
  change ((γ R p * s⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞) +
      ∑ y ∈ ((G.mult R p).embDomain (depthEmbedding (k + 1))).support,
        ((((G.mult R p).embDomain (depthEmbedding (k + 1))) y : ℕ) : ℝ≥0∞) *
          (((s : ℝ≥0∞)⁻¹) ^ y.2 * X y.1) = _
  rw [Finsupp.support_embDomain, Finset.sum_map, prodCharge, mul_add, Finset.mul_sum]
  simp only [Finsupp.embDomain_apply_self, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv hs]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun S _ => ?_
    change (G.mult R p S : ℝ≥0∞) * (((s : ℝ≥0∞)⁻¹) ^ (k + 1) * X S) = _
    ring

/-- **The copy's charged operator on a level-scaled vector**: at the dial `𝔰 ≠ 0`, with the shares
`m` read at every depth, `Φ_copy(𝔰^{-k} X)(R, k) = 𝔰^{-k} Φ_{𝔰 m}(X)(R)`. -/
theorem chargedPhiAtShares_depthUnrolled_levelScaled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) (m : ∀ R, G.Production R → ℝ≥0∞) (X : V → ℝ≥0∞) (R : V) (k : ℕ) :
    G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ s) (G.depthUnrolledRows m)
        (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) (R, k) =
      ((s : ℝ≥0∞)⁻¹) ^ k * G.chargedPhiAtShares γ ((s : ℝ≥0∞) • m) X R := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs
  have hst : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hc0 : ((s : ℝ≥0∞)⁻¹) ^ (k + 1) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hst)
  have hct : ((s : ℝ≥0∞)⁻¹) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hs0)
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  change (∑' p : G.Production R, m R p / G.depthUnrolled.prodCharge (G.depthUnrolledCharge γ s)
    (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) (R := (R, k)) p)⁻¹ = _
  simp_rw [prodCharge_depthUnrolled_levelScaled γ hs X R k]
  rw [ENNReal.inv_tsum_div_const_mul _ _ hc0 hct]
  have h2 : (∑' p, ((s : ℝ≥0∞) • m) R p / G.prodCharge γ X p)⁻¹ =
      (s : ℝ≥0∞)⁻¹ * (∑' p, m R p / G.prodCharge γ X p)⁻¹ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_inv (Or.inl hs0) (Or.inl hst)]
  rw [h2, pow_succ]
  ring

/-- **The level-scaled fixed points of the copy are the fixed points of `Φ_{𝔰m}`.** -/
theorem chargedPhiAtShares_depthUnrolled_levelScaled_eq_iff (γ : ∀ R, G.Production R → ℝ≥0)
    {s : ℝ≥0} (hs : s ≠ 0) (m : ∀ R, G.Production R → ℝ≥0∞) (X : V → ℝ≥0∞) :
    G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ s) (G.depthUnrolledRows m)
        (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) = (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) ↔
      G.chargedPhiAtShares γ ((s : ℝ≥0∞) • m) X = X := by
  constructor
  · intro h
    funext R
    have := congrFun h (R, 0)
    rw [chargedPhiAtShares_depthUnrolled_levelScaled γ hs, pow_zero, one_mul, one_mul] at this
    exact this
  · intro h
    funext x
    obtain ⟨R, k⟩ := x
    rw [chargedPhiAtShares_depthUnrolled_levelScaled γ hs, h]

/-- **The copy's least fixed point is level-scaled**: at the dial `𝔰 ≠ 0`, the least fixed point of
the copy's charged operator is `𝔰^{-k} Γ̄_{γ,𝔰m}` at depth `k`. -/
theorem chargedLfp_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s) (G.depthUnrolledRows m) =
      fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * G.chargedLfp γ ((s : ℝ≥0∞) • m) x.1 := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs
  have hst : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  set Φc := G.depthUnrolled.chargedPhiAtShares (G.depthUnrolledCharge γ s) (G.depthUnrolledRows m)
  set Φ := G.chargedPhiAtShares γ ((s : ℝ≥0∞) • m)
  refine le_antisymm (OrderHom.lfp_le _ ?_) (OrderHom.le_lfp _ fun x hx => ?_)
  · exact ((chargedPhiAtShares_depthUnrolled_levelScaled_eq_iff γ hs m _).2
      (chargedPhiAtShares_chargedLfp γ _)).le
  · -- a post-fixed point of the copy dominates a level-scaled post-fixed point
    set X : V → ℝ≥0∞ := fun R => ⨅ k : ℕ, (s : ℝ≥0∞) ^ k * x (R, k)
    have hinv : ∀ k : ℕ, ((s : ℝ≥0∞)⁻¹) ^ k * (s : ℝ≥0∞) ^ k = 1 := fun k => by
      rw [← mul_pow, ENNReal.inv_mul_cancel hs0 hst, one_pow]
    have hle : (fun y : V × ℕ => ((s : ℝ≥0∞)⁻¹) ^ y.2 * X y.1) ≤ x := fun y => by
      calc ((s : ℝ≥0∞)⁻¹) ^ y.2 * X y.1 ≤ ((s : ℝ≥0∞)⁻¹) ^ y.2 * ((s : ℝ≥0∞) ^ y.2 * x y) :=
            mul_le_mul' le_rfl (iInf_le (fun k : ℕ => (s : ℝ≥0∞) ^ k * x (y.1, k)) y.2)
        _ = x y := by rw [← mul_assoc, hinv, one_mul]
    have hfix : Φ X ≤ X := fun R => le_iInf fun k => by
      have h1 := (Φc.monotone hle).trans hx (R, k)
      rw [chargedPhiAtShares_depthUnrolled_levelScaled γ hs] at h1
      calc Φ X R = (s : ℝ≥0∞) ^ k * (((s : ℝ≥0∞)⁻¹) ^ k * Φ X R) := by
            rw [← mul_assoc, mul_comm ((s : ℝ≥0∞) ^ k), hinv, one_mul]
        _ ≤ (s : ℝ≥0∞) ^ k * x (R, k) := mul_le_mul' le_rfl h1
    refine le_trans (fun y => ?_) hle
    exact mul_le_mul' le_rfl (OrderHom.lfp_le Φ hfix y.1)

/-- **The copy's output rows at every depth are `P_{γ,𝔰m}`**: at a level-scaled vector, the copy's
pricing output at depth `k` is the pricing output at the unnormalised shares `𝔰 m`. -/
theorem pricingOutput_depthUnrolled_levelScaled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0}
    (hs : s ≠ 0) (m : ∀ R, G.Production R → ℝ≥0∞) (X : V → ℝ≥0∞) (R : V) (k : ℕ)
    (p : G.Production R) :
    G.depthUnrolled.pricingOutput (G.depthUnrolledCharge γ s) (G.depthUnrolledRows m)
        (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) (R, k) p =
      G.pricingOutput γ ((s : ℝ≥0∞) • m) X R p := by
  have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs
  have hst : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hc0 : ((s : ℝ≥0∞)⁻¹) ^ (k + 1) ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hst)
  have hct : ((s : ℝ≥0∞)⁻¹) ^ (k + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hs0)
  change m R p * (((s : ℝ≥0∞)⁻¹) ^ k * X R) / G.depthUnrolled.prodCharge
    (G.depthUnrolledCharge γ s) (fun x => ((s : ℝ≥0∞)⁻¹) ^ x.2 * X x.1) (R := (R, k)) p =
      ((s : ℝ≥0∞) • m) R p * X R / G.prodCharge γ X p
  rw [prodCharge_depthUnrolled_levelScaled γ hs X R k, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  have h3 : (((s : ℝ≥0∞)⁻¹) ^ (k + 1))⁻¹ = (s : ℝ≥0∞) ^ (k + 1) := by
    rw [← ENNReal.inv_pow, inv_inv]
  rw [h3, pow_succ]
  have h1 : ((s : ℝ≥0∞)⁻¹) ^ k * (s : ℝ≥0∞) ^ k = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel hs0 hst, one_pow]
  calc m R p * (((s : ℝ≥0∞)⁻¹) ^ k * X R) *
        ((s : ℝ≥0∞) ^ k * (s : ℝ≥0∞) * (G.prodCharge γ X p)⁻¹)
      = (((s : ℝ≥0∞)⁻¹) ^ k * (s : ℝ≥0∞) ^ k) * ((s : ℝ≥0∞) * m R p * X R *
          (G.prodCharge γ X p)⁻¹) := by ring
    _ = _ := by rw [h1, one_mul]

/-- **The copy's mean matrix moves one depth down**: `(M_copy f)(R, k) = (M_Q f(·, k+1))(R)`. -/
theorem meanMatrix_depthUnrolledRows_smul_apply (Q : ∀ R, G.Production R → ℝ≥0∞)
    (f : V × ℕ → ℝ≥0∞) (R : V) (k : ℕ) :
    (G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) • f) (R, k) =
      (G.meanMatrix Q • fun S => f (S, k + 1)) R := by
  rw [smul_apply, smul_apply]
  rw [ENNReal.tsum_prod (f := fun S j =>
    G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) (R, k) (S, j) * f (S, j))]
  refine tsum_congr fun S => ?_
  rw [tsum_eq_single (k + 1) fun j hj => by
    rw [meanMatrix_depthUnrolledRows_of_ne Q R S k hj, zero_mul],
    meanMatrix_depthUnrolledRows_succ]

/-- **The powers of the copy's mean matrix move `n` depths down**:
`(M_copy^n f)(R, k) = (M_Q^n f(·, k+n))(R)`. -/
theorem meanMatrix_depthUnrolledRows_pow_smul_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (n : ℕ)
    (f : V × ℕ → ℝ≥0∞) (R : V) (k : ℕ) :
    (G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) ^ n • f) (R, k) =
      (G.meanMatrix Q ^ n • fun S => f (S, k + n)) R := by
  induction n generalizing f k with
  | zero => simp
  | succ n ih =>
    rw [(pow_succ_smul _ n f).1, ih, (pow_succ_smul _ n _).1]
    have h : (fun S => (G.depthUnrolled.meanMatrix (G.depthUnrolledRows Q) • f) (S, k + n)) =
        G.meanMatrix Q • fun S => f (S, k + (n + 1)) := by
      funext S
      rw [meanMatrix_depthUnrolledRows_smul_apply, add_assoc]
    rw [h]

/-- At a dial `𝔰 ≠ 0` the copy's charge per node at depth `j` is `𝔰^{-(j+1)} d^γ_Q`. -/
theorem chargePerNode_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (j : ℕ) :
    G.depthUnrolled.chargePerNode (G.depthUnrolledCharge γ s) (G.depthUnrolledRows Q) (R, j) =
      ((s : ℝ≥0∞)⁻¹) ^ (j + 1) * G.chargePerNode γ Q R := by
  rw [chargePerNode_apply, chargePerNode_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p => ?_
  change Q R p * ((γ R p * s⁻¹ ^ (j + 1) : ℝ≥0) : ℝ≥0∞) = _
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv hs]
  ring

/-- **The law's expected charge on the copy is the discounted expected charge**: on `G^{[∞]}` at
the dial `𝔰 ≠ 0`, a row function read at every depth has, at depth `k`, the expected charge
`𝔰^{-k} Γ̄^{γ,𝔰}_Q`; at depth `0`, `Γ̄^{γ,𝔰}_Q = Σ_k 𝔰^{-(k+1)} M_Q^k d^γ_Q`, a sum over
generations. -/
theorem expectedCharge_depthUnrolled (γ : ∀ R, G.Production R → ℝ≥0) {s : ℝ≥0} (hs : s ≠ 0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (k : ℕ) :
    G.depthUnrolled.expectedCharge (G.depthUnrolledCharge γ s) (G.depthUnrolledRows Q) (R, k) =
      ((s : ℝ≥0∞)⁻¹) ^ k * G.discountedExpectedCharge γ Q s R := by
  rw [expectedCharge_apply, discountedExpectedCharge_apply, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [meanMatrix_depthUnrolledRows_pow_smul_apply]
  have h : (fun S => G.depthUnrolled.chargePerNode (G.depthUnrolledCharge γ s)
      (G.depthUnrolledRows Q) (S, k + n)) =
      ((s : ℝ≥0∞)⁻¹) ^ (k + n + 1) • G.chargePerNode γ Q := by
    funext S
    rw [chargePerNode_depthUnrolled γ hs, Pi.smul_apply, smul_eq_mul]
  rw [h, ← smul_comm, Pi.smul_apply, smul_eq_mul]
  ring

/-- At a dial `0 < 𝔰 ≤ 1` a charge floor of `γ` is a charge floor of the copy's charges. -/
theorem hasChargeFloor_depthUnrolledCharge {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.HasChargeFloor γ) {s : ℝ≥0} (hs0 : s ≠ 0) (hs1 : s ≤ 1) :
    G.depthUnrolled.HasChargeFloor (G.depthUnrolledCharge γ s) := by
  obtain ⟨c, hc0, hc⟩ := hγ
  refine ⟨c, hc0, fun x p => ?_⟩
  have h1 : 1 ≤ s⁻¹ := one_le_inv₀ (pos_iff_ne_zero.mpr hs0) |>.mpr hs1
  exact (hc x.1 p).trans (le_mul_of_one_le_right bot_le (one_le_pow₀ h1))

/-- **Under a charge floor and at `0 < 𝔰 ≤ 1` the copy's least fixed point at depth `0` is the
discounted expected charge**: for a law, at the read-off at share scale `𝔰` read at every depth,
with `Γ̄^{γ,𝔰}_Q` finite at every rule. -/
theorem chargedLfp_depthUnrolled_shareScaleReadOff_zero {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.HasChargeFloor γ) (Q : G.ProperLaw) {s : ℝ≥0} (hs0 : s ≠ 0) (hs1 : s ≤ 1)
    (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) (R : V) :
    G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s)
        (G.depthUnrolledRows (G.shareScaleReadOff γ s Q)) (R, 0) =
      G.discountedExpectedCharge γ Q.rows s R := by
  have hσ0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hs0
  have hσt : (s : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hpos := hγ.hasPerRuleChargeFloor.isPositiveCharge
  set Y := G.discountedExpectedCharge γ Q.rows s
  have hYpos : ∀ R, 0 < Y R := discountedExpectedCharge_pos hpos Q hσt
  rw [chargedLfp_depthUnrolled γ hs0, smul_shareScaleReadOff hσ0 hσt Q]
  simp only [pow_zero, one_mul]
  have hsc : ∀ R, G.shareScale (G.lawFamily γ Q Y) R ≤ 1 := fun R => by
    have h1 := congrFun (chargePerNode_add_meanMatrix_smul_lawFamily (γ := γ) Q hYpos hfin) R
    have h2 := congrFun (isLeast_discountedExpectedCharge γ Q.rows hσ0 hσt).1 R
    rw [h2, Pi.smul_apply, smul_eq_mul] at h1
    have h3 := (ENNReal.mul_left_inj (hYpos R).ne' (hfin R)).1 h1.symm
    rw [h3]
    exact ENNReal.coe_le_one_iff.mpr hs1
  have hsol : G.IsSolvedCharge γ (G.lawFamily γ Q Y) Y :=
    ⟨hYpos, hfin, chargedPhiAtShares_lawFamily hpos Q hfin⟩
  exact (congrFun (eq_chargedLfp_of_hasChargeFloor hγ hsc hsol) R).symm

/-- **The read-off at share scale `𝔰` has share scale one** at every rule, for a law at a charge
positive on every production with `Γ̄^{γ,𝔰}_Q` finite, `𝔰 ∈ (0, ∞)`. -/
theorem shareScale_shareScaleReadOff {γ : ∀ R, G.Production R → ℝ≥0} (hpos : G.IsPositiveCharge γ)
    (Q : G.ProperLaw) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hst : s ≠ ⊤)
    (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) (R : V) :
    G.shareScale (G.shareScaleReadOff γ s Q) R = 1 := by
  set Y := G.discountedExpectedCharge γ Q.rows s
  have hYpos : ∀ R, 0 < Y R := discountedExpectedCharge_pos hpos Q hst
  have h1 := congrFun (chargePerNode_add_meanMatrix_smul_lawFamily (γ := γ) Q hYpos hfin) R
  have h2 := congrFun (isLeast_discountedExpectedCharge γ Q.rows hs0 hst).1 R
  rw [h2, Pi.smul_apply, smul_eq_mul, ← smul_shareScaleReadOff hs0 hst Q, shareScale_smul] at h1
  have h3 := (ENNReal.mul_left_inj (hYpos R).ne' (hfin R)).1 h1.symm
  exact (ENNReal.mul_right_inj hs0 hst).1 (h3.trans (mul_one s).symm)

/-- **Under a charge floor and at `𝔰 ≤ 1` the copy's solved charge is unique**: every finite
positive fixed point of the copy's pricing at the read-off at share scale `𝔰` is its least fixed
point. Here `Q` is a law, `𝔰 ≠ 0` and `Γ̄^{γ,𝔰}_Q` is finite at every rule. -/
theorem eq_chargedLfp_depthUnrolled_of_hasChargeFloor {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.HasChargeFloor γ) (Q : G.ProperLaw) {s : ℝ≥0} (hs0 : s ≠ 0) (hs1 : s ≤ 1)
    (hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) {x : V × ℕ → ℝ≥0∞}
    (hx : G.depthUnrolled.IsSolvedCharge (G.depthUnrolledCharge γ s)
      (G.depthUnrolledRows (G.shareScaleReadOff γ s Q)) x) :
    x = G.depthUnrolled.chargedLfp (G.depthUnrolledCharge γ s)
      (G.depthUnrolledRows (G.shareScaleReadOff γ s Q)) :=
  eq_chargedLfp_of_hasChargeFloor (hasChargeFloor_depthUnrolledCharge hγ hs0 hs1)
    (fun y => (shareScale_shareScaleReadOff hγ.hasPerRuleChargeFloor.isPositiveCharge Q
      (ENNReal.coe_ne_zero.mpr hs0) ENNReal.coe_ne_top hfin y.1).le) hx

end CountableSkeleton

end PricedGrammars

end
