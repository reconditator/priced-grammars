/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Rates
public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.NonnegKernel.RealAction
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The law priced at a solved charge, and every profile under a charge floor

At a nonnegative function `γ` in place of the charge, unnormalised shares `m` and a solved charge
`x` (a fixed point of the charged operator finite and positive at every rule), the pricing output
`P = P_x` is a proper law with charge per node `d = d_x` and mean matrix `M = M_x`. This module
reads off what the fixed point says about them, on every countable skeleton, and then specialises to
the least fixed point `Γ̄_sp` of a share profile `sp` on a productive skeleton under a charge floor,
where it is a solved charge.

## Main results

At a solved charge `x` (no positivity of `γ` is assumed anywhere below):
* `CountableSkeleton.IsSolvedCharge.pricingOutput_mul_prodCharge`,
  `CountableSkeleton.IsSolvedCharge.tsum_pricingOutput_mul_prodCharge` — the contribution
  identities `P(p|R)·γ_x(p) = m_p·x(R)` and `Σ_p P(p|R)·γ_x(p) = ms_R(m)·x(R)`.
* `CountableSkeleton.IsSolvedCharge.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul`,
  `CountableSkeleton.IsSolvedCharge.eq_chargePerNode_add_meanMatrix_smul` —
  `d + M x = ms ⊙ x`, and `x = d + M x` at share scale one at every rule.
* `CountableSkeleton.IsSolvedCharge.chargePerNode_ne_top`,
  `CountableSkeleton.IsSolvedCharge.meanMatrix_smul_ne_top`,
  `CountableSkeleton.IsSolvedCharge.meanMatrix_apply_ne_top` — at a rule of finite share scale
  the charge per node, `(M x)(R)` and every entry `M(R,S)` are finite.
* `CountableSkeleton.ProperLaw.leastCharge_le_chargePerNode` — the charge per node of any law is at
  least the least charge `γ_min`.
* At share scale at most one: `CountableSkeleton.IsSolvedCharge.meanMatrix_apply_le_div`
  (`M(R,S) ≤ x(R)/x(S)`), `CountableSkeleton.IsSolvedCharge.leastCharge_le` (`γ_min ≤ x`),
  `CountableSkeleton.IsSolvedCharge.tsum_meanMatrix_le_div_leastCharge`
  (`Σ_S M(R,S) ≤ x(R)/γ_min`), `CountableSkeleton.IsSolvedCharge.pow_meanMatrix_apply_self_le_one`
  (`M^n(R,R) ≤ 1`), `CountableSkeleton.IsSolvedCharge.convergenceNorm_meanMatrix_le_one` (the
  convergence norm of `M` at every rule is at most one),
  `CountableSkeleton.IsSolvedCharge.expectedCharge_pricingOutput_le` (`Γ̄^γ_P ≤ x`),
  `CountableSkeleton.IsSolvedCharge.hasFiniteExpectedCharge_pricingOutput`,
  `CountableSkeleton.IsSolvedCharge.expectedSize_pricingOutput_le` (expected size at most
  `x(R)/γ_min`), `CountableSkeleton.IsSolvedCharge.tsum_derivMass_mul_nodeCount_le_div` (the
  expected number of nodes of a finite derivation at most `x(R)/γ_min`).
* `CountableSkeleton.IsSolvedCharge.tsum_pricingOutput_mul_sum_mult_eq_sub` — the one-step
  drift: at a rule of share scale one, `Σ_p P(p|R)·Σ_S c_p(S)·x(S) = x(R) − d(R)`.
* Under a charge floor, at share scale at most one:
  `CountableSkeleton.IsSolvedCharge.hasFiniteExpectedSize_pricingOutput` and, at unnormalised
  shares, `CountableSkeleton.IsSolvedCharge.isSafeLaw_pricedLaw` (the priced law is strictly
  positive and of finite expected size, hence finishes).

At a fixed point `x` of the charged operator:
* `CountableSkeleton.isSolvedCharge_of_tsum_pricingOutput_eq_one` — if the pricing output at `x`
  sums to one at every rule, `x` is a solved charge; no other hypothesis.

On a productive skeleton, at a share profile `sp` and a charge with a charge floor:
* `CountableSkeleton.isSolvedCharge_chargedLfp_of_hasChargeFloor` — `Γ̄_sp` is a solved
  charge.
* `CountableSkeleton.safe_pricing_proper_of_hasChargeFloor` — `P_sp` is proper and strictly
  positive, with both contribution identities.
* `CountableSkeleton.safe_pricing_meanMatrix_of_hasChargeFloor` — `Γ̄ = d + MΓ̄` with every term
  finite, `d ≥ γ_min`, `M(R,S) ≤ Γ̄(R)/Γ̄(S)`, `Σ_S M(R,S) ≤ Γ̄(R)/γ_min`, `M^n(R,R) ≤ 1` and the
  convergence norm at most one at every rule.
* `CountableSkeleton.safe_pricing_finishing_of_hasChargeFloor` — `Γ̄^γ_P ≤ Γ̄`, finite expected
  charge, expected size at most `Γ̄(R)/γ_min`, finite expected size, and finishing.
* `CountableSkeleton.safe_pricing_ranking_of_hasChargeFloor` — the drift identity
  `Σ_p P(p|R)·Σ_S c_p(S)·Γ̄(S) = Γ̄(R) − d(R) ≤ Γ̄(R) − γ_min` and the expected number of nodes of
  a finite derivation from `R` at most `Γ̄(R)/γ_min`.

## Modeling decisions

* **At any solved charge.** The general statements take a solved charge `x` at unnormalised
  shares `m` and use only its three properties (finite, positive, fixed); the least fixed point
  of a profile enters through `isSolvedCharge_chargedLfp_of_hasChargeFloor`. Without a
  floor, every statement above that carries no floor hypothesis holds wherever `Γ̄_sp` is finite
  and positive at every rule.
* **No positivity of `γ`.** At a solved charge a production of nonzero share has a nonzero
  solved charge through it, which is all the identities need; so a charge that vanishes on
  productions off the rules reached from a start is covered.
* **Share scale as a hypothesis.** Identities that need the row normalisation read `ms_R(m) = 1`
  (a profile, or a closed share profile); inequalities read `ms_R(m) ≤ 1`; finiteness reads
  `ms_R(m) ≠ ⊤`.
* **`γ_min` is the infimum** `CountableSkeleton.leastCharge` in `[0, ∞]`. Bounds of the form
  `x(R)/γ_min` are read in `[0, ∞]`: without a floor `γ_min = 0` and the bound is `⊤`, true and
  empty. A charge floor is exactly `0 < γ_min`.
* **The local rate** is `NonnegKernel.convergenceNorm`, `limsup_n M^n(R,R)^{1/n}`; the bound holds
  at every rule, irreducible or not.
* **The ranking reading** is stated analytically: the expected sum of `x` over the children of an
  `R`-node falls short of `x(R)` by the charge per node `d(R) ≥ γ_min`, and the expected number of
  nodes of a derivation (its expansions) is bounded through the expected size. The expected node
  count is the series over finite derivations of `CountableSkeleton.derivMass` times the node count.

## Scope

* No process on partial derivations is built: the statement that the sum of `x` over the open
  nodes of a partial derivation is a supermartingale in the number of expansions is not stated;
  only its one-step drift and the bound on the expected number of expansions are.
* Not claimed: a global rate or an `ℓ∞` rate below one, nor `Γ̄^γ_P = Γ̄` (the inequality may be
  strict where the harmonic part is nonzero).
* Without a floor row sums of `M` can be infinite
  (`CountableSkeleton.UnflooredPricingWitness.tsum_meanMatrix_none_eq_top`) and finishing can fail
  (`SolvedChargeContinuumWitness.extinctionVector_pricingOutput_chargedLfp_lt_one`).
* Finishing and finite expected size are proved only under a charge floor.

## Tags

countable skeleton, solved charge, pricing output, mean matrix, charge per node, charge floor,
finite expected charge, expected size, finishing, ranking function
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-! ### The contribution identities -/

/-- **The contribution identity** at a solved charge: `P_x(p|R)·γ_x(p) = m_p·x(R)`. -/
theorem IsSolvedCharge.pricingOutput_mul_prodCharge (hx : G.IsSolvedCharge γ m x) {R : V}
    (p : G.Production R) :
    G.pricingOutput γ m x R p * G.prodCharge γ x p = m R p * x R := by
  by_cases hm : m R p = 0
  · simp [pricingOutput_apply, hm]
  · rw [pricingOutput_apply]
    exact ENNReal.div_mul_cancel (hx.prodCharge_ne_zero hm) (prodCharge_ne_top γ hx.ne_top p)

/-- **The row average of the production charges** at a solved charge:
`Σ_p P_x(p|R)·γ_x(p) = ms_R(m)·x(R)`. -/
theorem IsSolvedCharge.tsum_pricingOutput_mul_prodCharge (hx : G.IsSolvedCharge γ m x)
    (R : V) :
    ∑' p, G.pricingOutput γ m x R p * G.prodCharge γ x p = G.shareScale m R * x R := by
  simp_rw [hx.pricingOutput_mul_prodCharge]
  rw [ENNReal.tsum_mul_right, shareScale_apply]

/-! ### The affine system and finiteness -/

/-- **The charge per node plus the mean matrix reproduce the share scale** at a solved charge:
`d_x(R) + (M_x x)(R) = ms_R(m)·x(R)`. -/
theorem IsSolvedCharge.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul
    (hx : G.IsSolvedCharge γ m x) (R : V) :
    (G.chargePerNode γ (G.pricingOutput γ m x) + G.meanMatrix (G.pricingOutput γ m x) • x) R =
      G.shareScale m R * x R := by
  rw [chargePerNode_add_meanMatrix_smul_apply, hx.tsum_pricingOutput_mul_prodCharge]

/-- **A solved charge at share scale one solves its affine system**: `x = d_x + M_x x`. -/
theorem IsSolvedCharge.eq_chargePerNode_add_meanMatrix_smul (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) :
    x = G.chargePerNode γ (G.pricingOutput γ m x) + G.meanMatrix (G.pricingOutput γ m x) • x := by
  funext R
  rw [hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul, hm R, one_mul]

/-- At a solved charge and a rule of share scale at most one, `d_x(R) + (M_x x)(R) ≤ x(R)`. -/
theorem IsSolvedCharge.chargePerNode_add_meanMatrix_smul_apply_le (hx : G.IsSolvedCharge γ m x)
    {R : V} (hms : G.shareScale m R ≤ 1) :
    G.chargePerNode γ (G.pricingOutput γ m x) R + (G.meanMatrix (G.pricingOutput γ m x) • x) R ≤
      x R := by
  have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
  rw [Pi.add_apply] at h
  rw [h]
  calc G.shareScale m R * x R ≤ 1 * x R := by gcongr
    _ = x R := one_mul _

/-- **A solved charge is excessive for its mean matrix** at share scale at most one:
`M_x x ≤ x`. -/
theorem IsSolvedCharge.isExcessive_meanMatrix (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    (G.meanMatrix (G.pricingOutput γ m x)).IsExcessive x :=
  fun R => le_add_self.trans (hx.chargePerNode_add_meanMatrix_smul_apply_le (hms R))

/-- At a solved charge and a rule of finite share scale, the charge per node is finite. -/
theorem IsSolvedCharge.chargePerNode_ne_top (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≠ ⊤) : G.chargePerNode γ (G.pricingOutput γ m x) R ≠ ⊤ := by
  have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
  rw [Pi.add_apply] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hms (hx.ne_top R)) (le_self_add.trans h.le)

/-- At a solved charge and a rule of finite share scale, `(M_x x)(R)` is finite. -/
theorem IsSolvedCharge.meanMatrix_smul_ne_top (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≠ ⊤) : (G.meanMatrix (G.pricingOutput γ m x) • x) R ≠ ⊤ := by
  have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
  rw [Pi.add_apply] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hms (hx.ne_top R)) (le_add_self.trans h.le)

/-- **Every entry of the mean matrix is finite** at a solved charge, in a row of finite share
scale. -/
theorem IsSolvedCharge.meanMatrix_apply_ne_top (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≠ ⊤) (S : V) : G.meanMatrix (G.pricingOutput γ m x) R S ≠ ⊤ :=
  NonnegKernel.ne_top_of_smul_ne_top (hx.meanMatrix_smul_ne_top hms) (hx.pos S).ne'

/-! ### Bounds at share scale at most one -/

/-- **`M_x(R,S) ≤ x(R)/x(S)`** at a solved charge and a rule of share scale at most one. -/
theorem IsSolvedCharge.meanMatrix_apply_le_div (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≤ 1) (S : V) :
    G.meanMatrix (G.pricingOutput γ m x) R S ≤ x R / x S := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hx.pos S).ne') (Or.inl (hx.ne_top S))]
  calc G.meanMatrix (G.pricingOutput γ m x) R S * x S
      ≤ (G.meanMatrix (G.pricingOutput γ m x) • x) R :=
        ENNReal.le_tsum (f := fun T => G.meanMatrix (G.pricingOutput γ m x) R T * x T) S
    _ ≤ x R := le_add_self.trans (hx.chargePerNode_add_meanMatrix_smul_apply_le hms)

/-- **A solved charge is at least the least charge** at a rule of share scale at most one. -/
theorem IsSolvedCharge.leastCharge_le (hx : G.IsSolvedCharge γ m x) {R : V}
    (hms : G.shareScale m R ≤ 1) : G.leastCharge γ ≤ x R := by
  rw [← congrFun hx.fixed R]
  exact leastCharge_le_chargedPhiAtShares γ hms x

/-- **The charge per node of a law is at least the least charge** at every rule: `γ_min ≤
d^γ_Q(R)`. -/
theorem ProperLaw.leastCharge_le_chargePerNode (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) (R : V) : G.leastCharge γ ≤ G.chargePerNode γ Q.rows R := by
  calc G.leastCharge γ = ∑' p, Q.rows R p * G.leastCharge γ := by
        rw [ENNReal.tsum_mul_right, Q.tsum_rows, one_mul]
    _ ≤ G.chargePerNode γ Q.rows R := by
        rw [chargePerNode_apply]
        exact ENNReal.tsum_le_tsum fun p => by gcongr; exact leastCharge_le γ R p

/-- **The row sums of the mean matrix** at a solved charge and share scale at most one:
`Σ_S M_x(R,S) ≤ x(R)/γ_min` (the bound is `⊤` when `γ_min = 0`). -/
theorem IsSolvedCharge.tsum_meanMatrix_le_div_leastCharge (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    ∑' S, G.meanMatrix (G.pricingOutput γ m x) R S ≤ x R / G.leastCharge γ := by
  by_cases hc : G.leastCharge γ = 0
  · rw [hc, ENNReal.div_zero (hx.pos R).ne']
    exact le_top
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inr (hx.ne_top R)), ← ENNReal.tsum_mul_right]
  calc ∑' S, G.meanMatrix (G.pricingOutput γ m x) R S * G.leastCharge γ
      ≤ ∑' S, G.meanMatrix (G.pricingOutput γ m x) R S * x S :=
        ENNReal.tsum_le_tsum fun S => by gcongr; exact hx.leastCharge_le (hms S)
    _ = (G.meanMatrix (G.pricingOutput γ m x) • x) R := (NonnegKernel.smul_apply _ _ _).symm
    _ ≤ x R := le_add_self.trans (hx.chargePerNode_add_meanMatrix_smul_apply_le (hms R))

/-- **The return masses of the mean matrix are at most one**: `M_x^n(R,R) ≤ 1` for every `n`, at
a solved charge and share scale at most one (the kernel statement is
`NonnegKernel.pow_apply_self_le_one_of_isExcessive`; with a certificate on a communicating class,
`CountableSkeleton.pow_meanMatrix_apply_self_le_one`). -/
theorem IsSolvedCharge.pow_meanMatrix_apply_self_le_one (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (n : ℕ) (R : V) :
    (G.meanMatrix (G.pricingOutput γ m x) ^ n) R R ≤ 1 :=
  NonnegKernel.pow_apply_self_le_one_of_isExcessive (hx.isExcessive_meanMatrix hms)
    (hx.pos R).ne' (hx.ne_top R) n

/-- **The local rate of the mean matrix is at most one** at every rule: the convergence norm
`limsup_n M_x^n(R,R)^{1/n} ≤ 1`, at a solved charge and share scale at most one. -/
theorem IsSolvedCharge.convergenceNorm_meanMatrix_le_one (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    NonnegKernel.convergenceNorm (G.meanMatrix (G.pricingOutput γ m x)) R ≤ 1 :=
  NonnegKernel.convergenceNorm_le_one fun n => hx.pow_meanMatrix_apply_self_le_one hms n R

/-! ### The output's expected charge, its expected size and finishing -/

/-- **The output's expected charge is at most the solved charge**: `Γ̄^γ_{P_x} ≤ x`, at share
scale at most one. -/
theorem IsSolvedCharge.expectedCharge_pricingOutput_le (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) : G.expectedCharge γ (G.pricingOutput γ m x) ≤ x :=
  expectedCharge_le_of_le fun R => hx.chargePerNode_add_meanMatrix_smul_apply_le (hms R)

/-- **The output has finite expected charge** at a solved charge and share scale at most one. -/
theorem IsSolvedCharge.hasFiniteExpectedCharge_pricingOutput (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) :
    G.HasFiniteExpectedCharge γ (G.pricingOutput γ m x) := fun R =>
  ne_top_of_le_ne_top (hx.ne_top R) (hx.expectedCharge_pricingOutput_le hms R)

/-- **The output's expected size is at most `x(R)/γ_min`** at a solved charge and share scale at
most one (the bound is `⊤` when `γ_min = 0`). -/
theorem IsSolvedCharge.expectedSize_pricingOutput_le (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    G.expectedSize (G.pricingOutput γ m x) R ≤ x R / G.leastCharge γ := by
  set c := G.leastCharge γ with hcdef
  by_cases hc : c = 0
  · rw [hc, ENNReal.div_zero (hx.pos R).ne']
    exact le_top
  have hctop : c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      (CountableSkeleton.leastCharge_le γ R (G.nonempty R).some)
  set M := G.meanMatrix (G.pricingOutput γ m x) with hMdef
  set d := G.chargePerNode γ (G.pricingOutput γ m x) with hddef
  have hsup : (1 : V → ℝ≥0∞) + M • (c⁻¹ • x) ≤ c⁻¹ • x := by
    intro S
    have hd : c ≤ d S := ProperLaw.leastCharge_le_chargePerNode γ hx.pricedLaw S
    have hle : d S + (M • x) S ≤ x S := hx.chargePerNode_add_meanMatrix_smul_apply_le (hms S)
    rw [smul_comm, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      Pi.one_apply]
    calc 1 + c⁻¹ * (M • x) S ≤ c⁻¹ * d S + c⁻¹ * (M • x) S := by
          gcongr
          calc (1 : ℝ≥0∞) = c⁻¹ * c := (ENNReal.inv_mul_cancel hc hctop).symm
            _ ≤ c⁻¹ * d S := by gcongr
      _ = c⁻¹ * (d S + (M • x) S) := (mul_add _ _ _).symm
      _ ≤ c⁻¹ * x S := by gcongr
  calc G.expectedSize (G.pricingOutput γ m x) R ≤ (c⁻¹ • x) R :=
        NonnegKernel.potential_le_of_le _ hsup R
    _ = x R / c := by rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- **Under a charge floor the output has finite expected size**, at a solved charge and share
scale at most one. -/
theorem IsSolvedCharge.hasFiniteExpectedSize_pricingOutput (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (hfl : G.HasChargeFloor γ) :
    G.HasFiniteExpectedSize (G.pricingOutput γ m x) := fun R =>
  ne_top_of_le_ne_top
    (ENNReal.div_ne_top (hx.ne_top R) ((G.hasChargeFloor_iff_leastCharge_pos γ).mp hfl).ne')
    (hx.expectedSize_pricingOutput_le hms R)

/-- **Under a charge floor the priced law is safe**: strictly positive and of finite expected size,
at a solved charge and unnormalised shares of share scale at most one. -/
theorem IsSolvedCharge.isSafeLaw_pricedLaw (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsUnnormalizedShares m) (hms : ∀ R, G.shareScale m R ≤ 1)
    (hfl : G.HasChargeFloor γ) : G.IsSafeLaw hx.pricedLaw :=
  ⟨hx.isPositiveLaw_pricedLaw hm, hx.hasFiniteExpectedSize_pricingOutput hms hfl⟩

/-! ### The ranking reading -/

/-- **The one-step drift** at a solved charge and a rule of share scale one: the expected sum of
`x` over the references of the production drawn at an `R`-node is `x(R) − d_x(R)`. -/
theorem IsSolvedCharge.tsum_pricingOutput_mul_sum_mult_eq_sub (hx : G.IsSolvedCharge γ m x)
    {R : V} (hms : G.shareScale m R = 1) :
    ∑' p, G.pricingOutput γ m x R p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S =
      x R - G.chargePerNode γ (G.pricingOutput γ m x) R := by
  rw [← meanMatrix_smul_apply]
  have h := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R
  rw [Pi.add_apply, hms, one_mul, add_comm] at h
  exact ENNReal.eq_sub_of_add_eq (hx.chargePerNode_ne_top (hms ▸ ENNReal.one_ne_top)) h

/-- **The expected number of expansions is at most `x(R)/γ_min`**: the series over finite
derivations from `R` of their mass under the output times their number of nodes, at a solved
charge and share scale at most one. -/
theorem IsSolvedCharge.tsum_derivMass_mul_nodeCount_le_div (hx : G.IsSolvedCharge γ m x)
    (hms : ∀ R, G.shareScale m R ≤ 1) (R : V) :
    ∑' τ : G.Derivation R, G.derivMass (G.pricingOutput γ m x) τ * (τ.nodeCount : ℝ≥0∞) ≤
      x R / G.leastCharge γ :=
  (CountableSkeleton.tsum_derivMass_mul_nodeCount_le hx.pricedLaw R).trans
    (hx.expectedSize_pricingOutput_le hms R)

/-! ### Every profile under a charge floor -/

/-- **Under a charge floor the least fixed point of a share profile is a solved charge**, on a
productive skeleton. -/
theorem isSolvedCharge_chargedLfp_of_hasChargeFloor (hG : G.Productive)
    (hm : G.IsShareProfile m) (hfl : G.HasChargeFloor γ) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
  isSolvedCharge_chargedLfp hG hm.1
    (hfl.hasPerRuleChargeFloor.hasPositiveRuleFloor_of_isShareProfile hm)

/-- **Every profile prices a proper, strictly positive law under a charge floor**: on a
productive skeleton, at a share profile `sp` with `Γ̄ = Γ̄_sp` and `P = P_sp`, `P` is a strictly
positive probability row at every rule, `P(p|R)·Γ̄(p) = sp_p·Γ̄(R)` and
`Σ_p P(p|R)·Γ̄(p) = Γ̄(R)`, with `Γ̄(p)` the solved charge through `p`. -/
theorem safe_pricing_proper_of_hasChargeFloor (hG : G.Productive) (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) :
    (∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p = 1) ∧
    (∀ R p, 0 < G.pricingOutput γ m (G.chargedLfp γ m) R p) ∧
    (∀ R p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        G.prodCharge γ (G.chargedLfp γ m) p = m R p * G.chargedLfp γ m R) ∧
    ∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        G.prodCharge γ (G.chargedLfp γ m) p = G.chargedLfp γ m R := by
  have h := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  refine ⟨fun R => tsum_pricingOutput (h.pos R) (h.ne_top R) (congrFun h.fixed R),
    fun R p => h.isPositiveLaw_pricedLaw hm.1 R p, fun R p => h.pricingOutput_mul_prodCharge p,
    fun R => ?_⟩
  rw [h.tsum_pricingOutput_mul_prodCharge, hm.2 R, one_mul]

/-- **The mean matrix of every profile under a charge floor**: on a productive skeleton, at a
share profile with `Γ̄ = Γ̄_sp`, charge per node `d` and mean matrix `M` of its pricing output:
`Γ̄ = d + MΓ̄` with `Γ̄`, `d` and `MΓ̄` finite at every rule; `d ≥ γ_min`;
`M(R,S) ≤ Γ̄(R)/Γ̄(S)`; `Σ_S M(R,S) ≤ Γ̄(R)/γ_min`; `M^n(R,R) ≤ 1` for every `n`; and the
convergence norm of `M` is at most one at every rule. -/
theorem safe_pricing_meanMatrix_of_hasChargeFloor (hG : G.Productive) (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) :
    G.chargedLfp γ m =
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) +
          G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) •
            G.chargedLfp γ m ∧
    (∀ R, G.chargedLfp γ m R ≠ ⊤ ∧
      G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≠ ⊤ ∧
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) •
        G.chargedLfp γ m) R ≠ ⊤) ∧
    (∀ R, G.leastCharge γ ≤
      G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R) ∧
    (∀ R S, G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S ≤
      G.chargedLfp γ m R / G.chargedLfp γ m S) ∧
    (∀ R, ∑' S, G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) R S ≤
      G.chargedLfp γ m R / G.leastCharge γ) ∧
    (∀ n R, (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m)) ^ n) R R ≤ 1) ∧
    ∀ R, NonnegKernel.convergenceNorm
      (G.meanMatrix (G.pricingOutput γ m (G.chargedLfp γ m))) R ≤ 1 := by
  have h := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms1 : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  have hmsT : ∀ R, G.shareScale m R ≠ ⊤ := fun R => by rw [hm.2 R]; exact ENNReal.one_ne_top
  exact ⟨h.eq_chargePerNode_add_meanMatrix_smul hm.2,
    fun R => ⟨h.ne_top R, h.chargePerNode_ne_top (hmsT R), h.meanMatrix_smul_ne_top (hmsT R)⟩,
    fun R => ProperLaw.leastCharge_le_chargePerNode γ h.pricedLaw R,
    fun R S => h.meanMatrix_apply_le_div (hms1 R) S,
    h.tsum_meanMatrix_le_div_leastCharge hms1,
    h.pow_meanMatrix_apply_self_le_one hms1,
    h.convergenceNorm_meanMatrix_le_one hms1⟩

/-- **Every profile prices a law of finite expected charge that finishes, under a charge floor**:
on a productive skeleton, at a share profile with `Γ̄ = Γ̄_sp` and pricing output `P`: the
expected charge of `P` is at most `Γ̄` and finite, the expected size of `P` from `R` is at most
`Γ̄(R)/γ_min` and finite, and `P` finishes from every rule. -/
theorem safe_pricing_finishing_of_hasChargeFloor (hG : G.Productive) (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) :
    G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) ≤
        G.chargedLfp γ m ∧
    G.HasFiniteExpectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) ∧
    (∀ R, G.expectedSize (G.pricingOutput γ m (G.chargedLfp γ m)) R ≤
      G.chargedLfp γ m R / G.leastCharge γ) ∧
    G.HasFiniteExpectedSize (G.pricingOutput γ m (G.chargedLfp γ m)) ∧
    G.IsFinishing (G.pricingOutput γ m (G.chargedLfp γ m)) := by
  have h := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms1 : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  exact ⟨h.expectedCharge_pricingOutput_le hms1, h.hasFiniteExpectedCharge_pricingOutput hms1,
    h.expectedSize_pricingOutput_le hms1, h.hasFiniteExpectedSize_pricingOutput hms1 hfl,
    isFinishing_of_hasFiniteExpectedSize h.pricedLaw
      (h.hasFiniteExpectedSize_pricingOutput hms1 hfl)⟩

/-- **The ranking reading under a charge floor**: on a productive skeleton, at a share profile
with `Γ̄ = Γ̄_sp`, pricing output `P` and charge per node `d`, the expected sum of `Γ̄` over the
references of the production drawn at an `R`-node is `Γ̄(R) − d(R) ≤ Γ̄(R) − γ_min`, and the
expected number of nodes of a finite derivation from `R` is at most `Γ̄(R)/γ_min`. -/
theorem safe_pricing_ranking_of_hasChargeFloor (hG : G.Productive) (hm : G.IsShareProfile m)
    (hfl : G.HasChargeFloor γ) :
    (∀ R, ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * G.chargedLfp γ m S =
      G.chargedLfp γ m R -
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R) ∧
    (∀ R, G.chargedLfp γ m R -
        G.chargePerNode γ (G.pricingOutput γ m (G.chargedLfp γ m)) R ≤
      G.chargedLfp γ m R - G.leastCharge γ) ∧
    ∀ R, ∑' τ : G.Derivation R,
        G.derivMass (G.pricingOutput γ m (G.chargedLfp γ m)) τ * (τ.nodeCount : ℝ≥0∞) ≤
      G.chargedLfp γ m R / G.leastCharge γ := by
  have h := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms1 : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  exact ⟨fun R => h.tsum_pricingOutput_mul_sum_mult_eq_sub (hm.2 R),
    fun R => tsub_le_tsub_left (ProperLaw.leastCharge_le_chargePerNode γ h.pricedLaw R) _,
    h.tsum_derivMass_mul_nodeCount_le_div hms1⟩

/-- **A fixed point with a proper output is a solved charge**: if `x` is fixed by the charged
operator and the pricing output at `x` sums to one at every rule, then `x` is finite and positive at
every rule. -/
theorem isSolvedCharge_of_tsum_pricingOutput_eq_one (hfix : G.chargedPhiAtShares γ m x = x)
    (h1 : ∀ R, ∑' p, G.pricingOutput γ m x R p = 1) : G.IsSolvedCharge γ m x where
  pos R := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h := h1 R
    simp only [pricingOutput_apply, h0, mul_zero, ENNReal.zero_div, tsum_zero] at h
    exact zero_ne_one h
  ne_top R := by
    intro htop
    have hfR := congrFun hfix R
    rw [htop, chargedPhiAtShares_apply, ENNReal.inv_eq_top, ENNReal.tsum_eq_zero] at hfR
    have h := h1 R
    rw [ENNReal.tsum_eq_zero.mpr fun p => ?_] at h
    · exact zero_ne_one h
    rw [pricingOutput_apply, htop]
    rcases ENNReal.div_eq_zero_iff.mp (hfR p) with hm | hγ
    · rw [hm, zero_mul, ENNReal.zero_div]
    · rw [hγ, ENNReal.div_top]
  fixed := hfix

end CountableSkeleton

end PricedGrammars

end
