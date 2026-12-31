/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Analysis.ENNRealSeriesLimit
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FixedPointExactFiniteRules
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap

/-!
# The tangent calculus of the charged operator on a countable skeleton

On a countable skeleton, at a nonnegative function `γ` in place of the charge and unnormalised
shares `m` (every share profile among them), the charged operator `Φ_m(x)(R) = (Σ_p m_p/γ_x(p))⁻¹`
is a weighted harmonic mean over the productions of the rule, and Thomson's principle reads it as an
energy: `Φ_m(x)(R)` is the infimum of `Σ_p flw_p²·γ_x(p)/m_p` over the probability vectors `flw` on
the productions of the rule, attained where `Φ_m(x)(R)` is positive and finite, at `flw_p =
m_p·Φ_m(x)(R)/γ_x(p)`, which at a rule where `x` is fixed is the pricing output. Freezing that
minimiser at `y` and reading the energy at `z` gives the *tangent linearisation* `Φ^lin_y(z) =
Φ^lin_y(0) + D_y z`: exact at `y` where `Φ_m(y)(R)` is finite, and above `Φ_m(z)(R)` at every `z`
where `Φ_m(y)(R)` is positive and finite, so at a rule where `Φ_m(z)(R)` is positive and finite it
is the least of these tangent values. Its matrix `D_y` and constant `Φ^lin_y(0)` are the mean matrix
and the charge per node of the row `Φ_m(y)(R)²·m_p/γ_y(p)²`, which at a rule where `x` is fixed is
the row `P_x(p|R)·x(R)/γ_x(p)`. Where the least fixed point `Γ̄_m` is finite at every rule, `Γ̄_m`
is the potential `Σ_k J^k Φ^lin_{Γ̄}(0)` of its tangent linearisation (`J` the solver Jacobian) and
`J^n Γ̄_m → 0`; at a rule where `Γ̄_m` is positive and finite, `J` is the one-sided derivative of
the charged operator at `Γ̄_m` along every nonnegative direction finite at every rule.

## Main definitions

* `CountableSkeleton.tangentMap` — the tangent map `D_y`, a `NonnegKernel V`.
* `CountableSkeleton.tangentConst` — the tangent constant `Φ^lin_y(0)`.
* `CountableSkeleton.tangentAffine` — the tangent linearisation `z ↦ Φ^lin_y(0) + D_y z`.
* `CountableSkeleton.solverJacobian` — the solver Jacobian `J = D_{Γ̄_m}`.

## Main results

Every statement is at unnormalised shares (positive and finite at every production) and at `γ` with
values in `ℝ≥0` (zero allowed) unless it says otherwise.

* `CountableSkeleton.chargedPhiAtShares_eq_iInf_tsum_sq_mul_div` — Thomson's principle: `Φ_m(x)(R)`
  is the infimum of the energies over probability vectors on the productions of `R`, at every `x`.
* `CountableSkeleton.isLeast_tsum_sq_mul_div` — where `Φ_m(x)(R)` is positive and finite, the
  flow `m_p·Φ_m(x)(R)/γ_x(p)` is a probability vector attaining the least energy.
* `CountableSkeleton.isLeast_tsum_sq_pricingOutput_mul_div` — at a rule where `x` is fixed,
  positive and finite, the minimiser is the pricing output `P_x(·|R)` and the least energy `x(R)`.
* `CountableSkeleton.tsum_sq_mul_div_eq_tangentAffine`,
  `CountableSkeleton.tsum_sq_pricingOutput_mul_div_eq_tangentAffine` — the minimiser's energy read
  at `z` is `Φ^lin_y(z)(R)` (at a fixed point: the energy of the pricing output).
* `CountableSkeleton.chargedPhiAtShares_le_tangentAffine` — `Φ_m(z)(R) ≤ Φ^lin_y(z)(R)` where
  `Φ_m(y)(R)` is positive and finite.
* `CountableSkeleton.tangentAffine_self_apply`, `CountableSkeleton.tangentAffine_self` —
  `Φ^lin_y(y) = Φ_m(y)` where `Φ_m(y)` is finite.
* `CountableSkeleton.isLeast_tangentAffine` — `Φ_m(z)(R)` is the least value of `Φ^lin_y(z)(R)`
  over the `y` with `Φ_m(y)(R)` positive and finite, where `Φ_m(z)(R)` is positive and finite.
* `CountableSkeleton.tangentMap_eq_meanMatrix_of_fixed`,
  `CountableSkeleton.tangentConst_eq_chargePerNode_of_fixed` — at a fixed point `x`, `D_x` and
  `Φ^lin_x(0)` are the mean matrix and the charge per node of the row `P_x(p|R)·x(R)/γ_x(p)`.
* `CountableSkeleton.solverJacobian_apply`,
  `CountableSkeleton.tangentConst_chargedLfp_apply` — with no hypothesis,
  `J(R,S) = Σ_p P(p|R)·(Γ̄(R)/Γ̄(p))·c_p(S)` and `Φ^lin_{Γ̄}(0)(R) = Σ_p P(p|R)·γ(p)·Γ̄(R)/Γ̄(p)`.
* `CountableSkeleton.tangentConst_add_solverJacobian_smul` — `Γ̄_m = Φ^lin_{Γ̄}(0) + J Γ̄_m` where
  `Γ̄_m` is finite at every rule.
* `CountableSkeleton.chargedLfp_eq_potential_solverJacobian`,
  `CountableSkeleton.tendsto_solverJacobian_pow_smul_chargedLfp` — where `Γ̄_m` is finite
  at every rule, `Γ̄_m = Σ_k J^k Φ^lin_{Γ̄}(0)` and `(J^n Γ̄_m)(R) → 0`.
* `CountableSkeleton.harmonicPart_chargedLfp_eq_sub` — at a charge positive on every
  production and a share profile, where `Γ̄_sp` is finite at every rule,
  `𝔥_sp = Σ_k J^k Φ^lin_{Γ̄}(0) − Σ_k M^k d`.
* `CountableSkeleton.tendsto_meanMatrix_pow_smul_harmonicPart` — at any charge, at any shares of
  share scale at most one at every rule and at any vector `x`, `(M_x^n x)(R) → 𝔥(R)`.
* `CountableSkeleton.iSup_solverJacobian_smul_div_eq` — where `Γ̄_m` is positive and finite at
  every rule, `sup_R (J Γ̄)(R)/Γ̄(R) = 1 − inf_R Φ^lin_{Γ̄}(0)(R)/Γ̄(R)`.
* `CountableSkeleton.tendsto_chargedPhiAtShares_add_smul_sub_div`,
  `CountableSkeleton.tendsto_chargedPhiAtShares_chargedLfp_add_smul_sub_div` — where
  `Φ_m(y)(R)` (resp. `Γ̄_m(R)`) is positive and finite, along every direction `h` finite at every
  rule, `(Φ_m(y + t h)(R) − Φ_m(y)(R))/t → (D_y h)(R)` as `t → 0⁺` (resp. `(J h)(R)` at `Γ̄_m`).
* `CountableSkeleton.tsum_sq_mul_div_pos` — at a charge positive at every production of `R` and
  shares finite there, every probability vector on the productions of `R` has positive energy, at
  every vector `x`.

## Modeling decisions

* **Values in `[0, ∞]`.** Vectors, rows and the tangent objects take values in `ℝ≥0∞`; the
  series need no summability hypothesis. The tangent map is a `NonnegKernel V`, so its powers and
  its potential are composition and Neumann series in `[0, ∞]`.
* **One row, two moments.** `D_y` and `Φ^lin_y(0)` are `CountableSkeleton.meanMatrix` and
  `CountableSkeleton.chargePerNode` of the row `p ↦ Φ_m(y)(R)²·m_p/γ_y(p)²`, the same definitions
  as for a law's rows; at a finite skeleton's share vector read at `m / n_R` (the profile
  normalisation) this is the formula of the finite library's tangent map, though no bridge lemma
  is proved here.
* **Total definitions, hypotheses in the statements.** The tangent objects are defined at every
  `y`. Where `Φ_m(y)(R) = 0` the row vanishes and the envelope can fail, so the envelope and the
  derivative carry `Φ_m(y)(R) ≠ 0, ∞`; exactness needs only `Φ_m(y)(R) ≠ ∞`.
* **Thomson's energy** is written `flw_p²·γ_x(p)/m_p`; unnormalised shares are positive and finite,
  so no indeterminate quotient `0/0` or `∞/∞` occurs.
* **The minimiser off a fixed point** is `m_p·Φ_m(x)(R)/γ_x(p)`; the pricing output
  `m_p·x(R)/γ_x(p)` is a probability vector only where `x` is fixed, and there the two agree.
* **The derivative** is a one-sided directional derivative on the cone `[0, ∞]^V`: the difference
  quotient in `[0, ∞]` along `t → 0⁺` with `t ∈ [0, ∞]`, along directions finite at every rule;
  its value may be `∞` on a rule with infinitely many productions.
* **The solver Jacobian** is the tangent map at the least fixed point `Γ̄_m`, which always exists
  in `[0, ∞]^V`; statements carry the finiteness of `Γ̄_m` where they need it.

## Scope

* No spectral radius of `J` or `D_y` is bounded here: the bound for finitely many rules by the least
  charge is replaced by the potential form `Γ̄_m = Σ_k J^k Φ^lin_{Γ̄}(0)` and `J^n Γ̄_m → 0`.
* The derivative is only the one-sided directional derivative along finite nonnegative
  directions; no two-sided, Fréchet or uniform derivative is claimed.
* That `J` and the mean matrix `M` do not dominate one another entrywise, and that a fixed point
  above the least one can also be the potential of its tangent linearisation, are in
  `CountableSkeleton.BoundaryWalkWitness.exists_meanMatrix_lt_solverJacobian`,
  `CountableSkeleton.BoundaryWalkWitness.exists_solverJacobian_lt_meanMatrix` and
  `CountableSkeleton.SolvedChargeContinuumWitness.gfp_eq_potential_tangentMap`.
* The harmonic-part identity assumes a charge positive on every production and a share profile; the
  tangent margin is not named, only the identity
  `sup_R (J Γ̄)(R)/Γ̄(R) = 1 − inf_R Φ^lin_{Γ̄}(0)(R)/Γ̄(R)` is proved, at unnormalised shares where
  `Γ̄_m` is positive and finite at every rule (`CountableSkeleton.iSup_solverJacobian_smul_div_eq`).

## References

* W. Thomson (Lord Kelvin), the minimum-energy principle for unit flows; see R. Lyons and Y. Peres,
  *Probability on Trees and Networks*, Cambridge University Press, 2016, ch. 2.

## Tags

countable skeleton, charged operator, tangent map, tangent linearisation, Thomson's principle,
envelope, solver Jacobian, potential, harmonic part, directional derivative
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-! ### The tangent linearisation -/

/-- **The tangent map** `D_y(R,S) = Φ_m(y)(R)²·Σ_{p ∈ out(R)} m_p·c_p(S)/γ_y(p)²` of the charged
operator at a vector `y`: the mean matrix of the row `p ↦ Φ_m(y)(R)²·m_p/γ_y(p)²`. It is zero at a
rule `R` where `Φ_m(y)(R) = 0`. -/
def tangentMap (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : NonnegKernel V :=
  G.meanMatrix fun R p => G.chargedPhiAtShares γ m y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2)

/-- **The tangent constant** `Φ^lin_y(0)(R) = Φ_m(y)(R)²·Σ_{p ∈ out(R)} m_p·γ(p)/γ_y(p)²` of the
charged operator at a vector `y`: the charge per node of the row `p ↦ Φ_m(y)(R)²·m_p/γ_y(p)²`. It is
zero at a rule `R` where `Φ_m(y)(R) = 0`. -/
def tangentConst (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : V → ℝ≥0∞ :=
  G.chargePerNode γ fun R p => G.chargedPhiAtShares γ m y R ^ 2 * (m R p / G.prodCharge γ y p ^ 2)

/-- **The tangent linearisation** `Φ^lin_y(z) = Φ^lin_y(0) + D_y z` of the charged operator at a
vector `y`, a monotone affine map of `[0, ∞]^V`. -/
def tangentAffine (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) : (V → ℝ≥0∞) →o (V → ℝ≥0∞) :=
  NonnegKernel.affineOrderHom (G.tangentMap γ m y) (G.tangentConst γ m y)

/-- **The solver Jacobian** `J = D_{Γ̄_m}`: the tangent map at the least fixed point. -/
def solverJacobian (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞) :
    NonnegKernel V :=
  G.tangentMap γ m (G.chargedLfp γ m)

variable {G}

theorem tangentMap_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) (R S : V) :
    G.tangentMap γ m y R S = ∑' p, G.chargedPhiAtShares γ m y R ^ 2 *
      (m R p / G.prodCharge γ y p ^ 2) * G.mult R p S := rfl

theorem tangentConst_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y : V → ℝ≥0∞) (R : V) :
    G.tangentConst γ m y R = ∑' p, G.chargedPhiAtShares γ m y R ^ 2 *
      (m R p / G.prodCharge γ y p ^ 2) * γ R p := rfl

theorem tangentAffine_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (y z : V → ℝ≥0∞) :
    G.tangentAffine γ m y z = G.tangentConst γ m y + G.tangentMap γ m y • z := rfl

/-- The tangent linearisation along the productions:
`Φ^lin_y(z)(R) = Σ_p Φ_m(y)(R)²·m_p·γ_z(p)/γ_y(p)²`. -/
theorem tangentAffine_apply_eq_tsum (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (y z : V → ℝ≥0∞) (R : V) :
    G.tangentAffine γ m y z R = ∑' p, G.chargedPhiAtShares γ m y R ^ 2 *
      (m R p / G.prodCharge γ y p ^ 2) * G.prodCharge γ z p :=
  chargePerNode_add_meanMatrix_smul_apply γ _ z R

/-! ### Thomson's principle on a row -/

section Thomson

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- **Thomson's principle on the productions of a rule**: at unnormalised shares, for every vector
`x` and rule `R`, `Φ_m(x)(R)` is the infimum of the energies `Σ_p flw_p²·γ_x(p)/m_p` over the
probability vectors `flw` on the productions of `R`. -/
theorem chargedPhiAtShares_eq_iInf_tsum_sq_mul_div (hm : G.IsUnnormalizedShares m)
    (x : V → ℝ≥0∞) (R : V) :
    G.chargedPhiAtShares γ m x R = ⨅ (flw : G.Production R → ℝ≥0∞) (_ : ∑' p, flw p = 1),
      ∑' p, flw p ^ 2 * G.prodCharge γ x p / m R p :=
  ENNReal.weightedHarmonicMean_eq_iInf (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2)

/-- **The energy of the flow `m_p·Φ_m(y)(R)/γ_y(p)` is the tangent linearisation at `y`**: at
unnormalised shares, for all vectors `y`, `z`,
`Σ_p (m_p·Φ_m(y)(R)/γ_y(p))²·γ_z(p)/m_p = Φ^lin_y(z)(R)`. -/
theorem tsum_sq_mul_div_eq_tangentAffine (hm : G.IsUnnormalizedShares m) (y z : V → ℝ≥0∞)
    (R : V) :
    ∑' p, (m R p / G.prodCharge γ y p * G.chargedPhiAtShares γ m y R) ^ 2 *
      G.prodCharge γ z p / m R p = G.tangentAffine γ m y z R := by
  rw [tangentAffine_apply_eq_tsum]
  exact tsum_congr fun p => ENNReal.div_mul_sq_mul_div_eq (hm R p).1.ne' (hm R p).2

/-- **Thomson's minimiser**: at unnormalised shares and a rule where `Φ_m(x)(R)` is positive and
finite, the flow `flw_p = m_p·Φ_m(x)(R)/γ_x(p)` is a probability vector on the productions of `R`
whose energy is `Φ_m(x)(R)`, the least energy of a probability vector. -/
theorem isLeast_tsum_sq_mul_div (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞} {R : V}
    (h0 : G.chargedPhiAtShares γ m x R ≠ 0) (htop : G.chargedPhiAtShares γ m x R ≠ ⊤) :
    (∑' p, m R p / G.prodCharge γ x p * G.chargedPhiAtShares γ m x R = 1) ∧
      IsLeast {e | ∃ flw : G.Production R → ℝ≥0∞, ∑' p, flw p = 1 ∧
        ∑' p, flw p ^ 2 * G.prodCharge γ x p / m R p = e} (G.chargedPhiAtShares γ m x R) := by
  have hsum : ∑' p, m R p / G.prodCharge γ x p * G.chargedPhiAtShares γ m x R = 1 :=
    ENNReal.tsum_div_mul_weightedHarmonicMean h0 htop
  refine ⟨hsum, ⟨_, hsum, ENNReal.tsum_sq_mul_div_eq_weightedHarmonicMean htop⟩, ?_⟩
  rintro e ⟨flw, hflw, rfl⟩
  exact ENNReal.weightedHarmonicMean_le_tsum_sq_mul_div (fun p h => absurd h (hm R p).1.ne')
    (fun p h => absurd h (hm R p).2) hflw

/-- At a rule where `x` is fixed by the charged operator, Thomson's minimiser is the pricing output:
`m_p·Φ_m(x)(R)/γ_x(p) = P_x(p|R)`. -/
theorem div_mul_chargedPhiAtShares_eq_pricingOutput {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (p : G.Production R) :
    m R p / G.prodCharge γ x p * G.chargedPhiAtShares γ m x R = G.pricingOutput γ m x R p := by
  rw [hfix, pricingOutput_apply, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

/-- **Thomson's principle at a fixed point**: at unnormalised shares and a rule where `x` is
fixed by the charged operator, positive and finite, the pricing output `P_x(·|R)` is a probability
vector whose energy `Σ_p P_x(p|R)²·γ_x(p)/m_p` is `x(R)`, the least energy of a probability vector
on the productions of `R`. -/
theorem isLeast_tsum_sq_pricingOutput_mul_div (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    {R : V} (hfix : G.chargedPhiAtShares γ m x R = x R) (h0 : x R ≠ 0) (htop : x R ≠ ⊤) :
    ∑' p, G.pricingOutput γ m x R p = 1 ∧
      ∑' p, G.pricingOutput γ m x R p ^ 2 * G.prodCharge γ x p / m R p = x R ∧
      IsLeast {e | ∃ flw : G.Production R → ℝ≥0∞, ∑' p, flw p = 1 ∧
        ∑' p, flw p ^ 2 * G.prodCharge γ x p / m R p = e} (x R) := by
  have h := isLeast_tsum_sq_mul_div (γ := γ) hm (x := x) (R := R) (hfix ▸ h0) (hfix ▸ htop)
  simp only [div_mul_chargedPhiAtShares_eq_pricingOutput hfix] at h
  refine ⟨h.1, ?_, hfix ▸ h.2⟩
  have := ENNReal.tsum_sq_mul_div_eq_weightedHarmonicMean (w := m R)
    (u := fun p => G.prodCharge γ x p)
    (by rw [← chargedPhiAtShares_apply_eq_weightedHarmonicMean, hfix]; exact htop)
  simp only [← chargedPhiAtShares_apply_eq_weightedHarmonicMean,
    div_mul_chargedPhiAtShares_eq_pricingOutput hfix] at this
  rw [this, hfix]

/-- **The minimising affine map**: at unnormalised shares and a rule where `x` is fixed by the
charged operator, the energy of the pricing output read at any vector `z` is the tangent
linearisation, `Σ_p P_x(p|R)²·γ_z(p)/m_p = Φ^lin_x(z)(R) = Φ^lin_x(0)(R) + (D_x z)(R)`. -/
theorem tsum_sq_pricingOutput_mul_div_eq_tangentAffine (hm : G.IsUnnormalizedShares m)
    {x : V → ℝ≥0∞} {R : V} (hfix : G.chargedPhiAtShares γ m x R = x R) (z : V → ℝ≥0∞) :
    ∑' p, G.pricingOutput γ m x R p ^ 2 * G.prodCharge γ z p / m R p =
      G.tangentAffine γ m x z R := by
  rw [← tsum_sq_mul_div_eq_tangentAffine hm]
  simp only [div_mul_chargedPhiAtShares_eq_pricingOutput hfix]

/-! ### The envelope -/

/-- **Every tangent linearisation lies above the charged operator**: at unnormalised shares and a
rule where `Φ_m(y)(R)` is positive and finite, `Φ_m(z)(R) ≤ Φ^lin_y(z)(R)` for every vector `z`. -/
theorem chargedPhiAtShares_le_tangentAffine (hm : G.IsUnnormalizedShares m) {y : V → ℝ≥0∞}
    {R : V} (h0 : G.chargedPhiAtShares γ m y R ≠ 0) (htop : G.chargedPhiAtShares γ m y R ≠ ⊤)
    (z : V → ℝ≥0∞) : G.chargedPhiAtShares γ m z R ≤ G.tangentAffine γ m y z R := by
  rw [← tsum_sq_mul_div_eq_tangentAffine hm, chargedPhiAtShares_eq_iInf_tsum_sq_mul_div hm]
  exact iInf₂_le (κ := fun flw : G.Production R → ℝ≥0∞ => ∑' p, flw p = 1)
    (f := fun flw _ => ∑' p, flw p ^ 2 * G.prodCharge γ z p / m R p) _
    (isLeast_tsum_sq_mul_div hm h0 htop).1

/-- **The tangent linearisation is exact at its base point**: at unnormalised shares and a rule
where `Φ_m(y)(R)` is finite, `Φ^lin_y(y)(R) = Φ_m(y)(R)`. -/
theorem tangentAffine_self_apply (hm : G.IsUnnormalizedShares m) {y : V → ℝ≥0∞} {R : V}
    (htop : G.chargedPhiAtShares γ m y R ≠ ⊤) :
    G.tangentAffine γ m y y R = G.chargedPhiAtShares γ m y R := by
  rw [← tsum_sq_mul_div_eq_tangentAffine hm]
  exact ENNReal.tsum_sq_mul_div_eq_weightedHarmonicMean htop

/-- **The tangent linearisation is exact at its base point**: at unnormalised shares and a vector
`y` with `Φ_m(y)` finite at every rule, `Φ^lin_y(y) = Φ_m(y)`. -/
theorem tangentAffine_self (hm : G.IsUnnormalizedShares m) {y : V → ℝ≥0∞}
    (htop : ∀ R, G.chargedPhiAtShares γ m y R ≠ ⊤) :
    G.tangentAffine γ m y y = G.chargedPhiAtShares γ m y :=
  funext fun R => tangentAffine_self_apply hm (htop R)

/-- **The charged operator is the lower envelope of its tangent linearisations**: at unnormalised
shares and a rule where `Φ_m(z)(R)` is positive and finite, `Φ_m(z)(R)` is the least value of
`Φ^lin_y(z)(R)` over the vectors `y` with `Φ_m(y)(R)` positive and finite, attained at `y = z`. -/
theorem isLeast_tangentAffine (hm : G.IsUnnormalizedShares m) {z : V → ℝ≥0∞} {R : V}
    (h0 : G.chargedPhiAtShares γ m z R ≠ 0) (htop : G.chargedPhiAtShares γ m z R ≠ ⊤) :
    IsLeast {t | ∃ y, G.chargedPhiAtShares γ m y R ≠ 0 ∧ G.chargedPhiAtShares γ m y R ≠ ⊤ ∧
      G.tangentAffine γ m y z R = t} (G.chargedPhiAtShares γ m z R) := by
  refine ⟨⟨z, h0, htop, tangentAffine_self_apply hm htop⟩, ?_⟩
  rintro t ⟨y, hy0, hytop, rfl⟩
  exact chargedPhiAtShares_le_tangentAffine hm hy0 hytop z

/-- **Every probability vector on the productions of a rule has positive energy**: at a charge
positive at every production of `R` and shares finite at every production of `R`, for every vector
`x` and every probability vector `flw` on the productions of `R`, `0 < Σ_p flw_p²·γ_x(p)/m_p`. -/
theorem tsum_sq_mul_div_pos {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}
    {R : V} (hγ : ∀ p : G.Production R, 0 < γ R p) (hm : ∀ p : G.Production R, m R p ≠ ⊤)
    (x : V → ℝ≥0∞) {flw : G.Production R → ℝ≥0∞} (hflw : ∑' p, flw p = 1) :
    0 < ∑' p, flw p ^ 2 * G.prodCharge γ x p / m R p := by
  obtain ⟨p, hp⟩ : ∃ p, flw p ≠ 0 := by
    by_contra h
    push Not at h
    rw [tsum_congr h, tsum_zero] at hflw
    exact zero_ne_one hflw
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum p)
  exact ENNReal.div_pos_iff.mpr ⟨mul_ne_zero (pow_ne_zero 2 hp) (prodCharge_pos x (hγ p)).ne',
    hm p⟩

end Thomson

/-! ### The tangent linearisation at a fixed point, through the pricing output -/

section FixedPoint

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- At a rule where `x` is fixed by the charged operator, the row of the tangent linearisation is
the pricing output scaled by `x(R)/γ_x(p)`: `Φ_m(x)(R)²·m_p/γ_x(p)² = P_x(p|R)·x(R)/γ_x(p)`. -/
theorem sq_mul_div_eq_pricingOutput_mul {x : V → ℝ≥0∞} {R : V}
    (hfix : G.chargedPhiAtShares γ m x R = x R) (p : G.Production R) :
    G.chargedPhiAtShares γ m x R ^ 2 * (m R p / G.prodCharge γ x p ^ 2) =
      G.pricingOutput γ m x R p * (x R / G.prodCharge γ x p) := by
  rw [hfix, pricingOutput_apply]
  simp only [div_eq_mul_inv, ENNReal.inv_pow]
  ring

/-- **The tangent map at a fixed point through the pricing output**: if `Φ_m(x) = x`, then
`D_x(R,S) = Σ_p P_x(p|R)·(x(R)/γ_x(p))·c_p(S)`, the mean matrix of the row
`P_x(p|R)·x(R)/γ_x(p)`. -/
theorem tangentMap_eq_meanMatrix_of_fixed {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) :
    G.tangentMap γ m x =
      G.meanMatrix fun R p => G.pricingOutput γ m x R p * (x R / G.prodCharge γ x p) := by
  unfold tangentMap
  congr 1
  funext R p
  exact sq_mul_div_eq_pricingOutput_mul (congrFun hfix R) p

/-- **The tangent constant at a fixed point through the pricing output**: if `Φ_m(x) = x`, then
`Φ^lin_x(0)(R) = Σ_p P_x(p|R)·γ(p)·x(R)/γ_x(p)`, the charge per node of the row
`P_x(p|R)·x(R)/γ_x(p)`. -/
theorem tangentConst_eq_chargePerNode_of_fixed {x : V → ℝ≥0∞}
    (hfix : G.chargedPhiAtShares γ m x = x) :
    G.tangentConst γ m x =
      G.chargePerNode γ fun R p => G.pricingOutput γ m x R p * (x R / G.prodCharge γ x p) := by
  unfold tangentConst
  congr 1
  funext R p
  exact sq_mul_div_eq_pricingOutput_mul (congrFun hfix R) p

/-- **The solver Jacobian through the pricing output**, with no hypothesis:
`J(R,S) = Σ_p P(p|R)·(Γ̄(R)/Γ̄(p))·c_p(S)`, with `Γ̄ = Γ̄_m`, `Γ̄(p) = γ_{Γ̄}(p)` and
`P = P_{Γ̄}`. -/
theorem solverJacobian_apply (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    (R S : V) :
    G.solverJacobian γ m R S = ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
      (G.chargedLfp γ m R / G.prodCharge γ (G.chargedLfp γ m) p) *
        G.mult R p S := by
  rw [solverJacobian,
    tangentMap_eq_meanMatrix_of_fixed (chargedPhiAtShares_chargedLfp γ m),
    meanMatrix_apply]

/-- **The tangent constant at the least fixed point through the pricing output**, with no
hypothesis: `Φ^lin_{Γ̄}(0)(R) = Σ_p P(p|R)·γ(p)·Γ̄(R)/Γ̄(p)`. -/
theorem tangentConst_chargedLfp_apply (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.tangentConst γ m (G.chargedLfp γ m) R =
      ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p *
        (G.chargedLfp γ m R / G.prodCharge γ (G.chargedLfp γ m) p) * γ R p := by
  rw [tangentConst_eq_chargePerNode_of_fixed (chargedPhiAtShares_chargedLfp γ m),
    chargePerNode_apply]

/-- **The solver Jacobian fixes the least fixed point up to the tangent constant**: at unnormalised
shares, where `Γ̄_m` is finite at every rule, `Γ̄_m = Φ^lin_{Γ̄}(0) + J Γ̄_m`. -/
theorem tangentConst_add_solverJacobian_smul (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    G.tangentConst γ m (G.chargedLfp γ m) +
      G.solverJacobian γ m • G.chargedLfp γ m = G.chargedLfp γ m := by
  have h := tangentAffine_self (γ := γ) hm (y := G.chargedLfp γ m)
    (fun R => by rw [chargedPhiAtShares_chargedLfp]; exact hfin R)
  rwa [chargedPhiAtShares_chargedLfp] at h

/-- **The least fixed point is the potential of its tangent linearisation**: at unnormalised
shares, where `Γ̄_m` is finite at every rule, `Γ̄_m = Σ_k J^k Φ^lin_{Γ̄}(0)`. The route is a
supersolution comparison: the potential is a supersolution of the charged operator by the
envelope. -/
theorem chargedLfp_eq_potential_solverJacobian (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    G.chargedLfp γ m =
      (G.solverJacobian γ m).potential (G.tangentConst γ m (G.chargedLfp γ m)) := by
  set Γ := G.chargedLfp γ m with hΓ
  set y := (G.solverJacobian γ m).potential (G.tangentConst γ m Γ)
  have hfix : G.chargedPhiAtShares γ m Γ = Γ := chargedPhiAtShares_chargedLfp γ m
  have hyΓ : y ≤ Γ :=
    NonnegKernel.potential_le_of_le _ (tangentConst_add_solverJacobian_smul hm hfin).le
  refine le_antisymm (chargedLfp_le_of_isSupersolution fun R => ?_) hyΓ
  by_cases h0 : Γ R = 0
  · calc G.chargedPhiAtShares γ m y R ≤ G.chargedPhiAtShares γ m Γ R :=
          (G.chargedPhiAtShares γ m).monotone hyΓ R
      _ = 0 := by rw [hfix, h0]
      _ ≤ y R := zero_le
  · have hle := chargedPhiAtShares_le_tangentAffine (γ := γ) hm (y := Γ) (R := R)
      (by rw [hfix]; exact h0) (by rw [hfix]; exact hfin R) y
    rwa [tangentAffine_apply, ← solverJacobian, ← NonnegKernel.potential_eq] at hle

/-- **The powers of the solver Jacobian dissipate the least fixed point**: at unnormalised shares,
where `Γ̄_m` is finite at every rule, `(J^n Γ̄_m)(R) → 0` at every rule. -/
theorem tendsto_solverJacobian_pow_smul_chargedLfp (hm : G.IsUnnormalizedShares m)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) (R : V) :
    Tendsto (fun n => (G.solverJacobian γ m ^ n • G.chargedLfp γ m) R) atTop (𝓝 0) := by
  have hsol := (tangentConst_add_solverJacobian_smul hm hfin).symm
  have hzero := (NonnegKernel.harmonicPart_eq_zero_iff_eq_potential hsol hfin).mpr
    (chargedLfp_eq_potential_solverJacobian hm hfin)
  exact (NonnegKernel.harmonicPart_eq_zero_iff_tendsto
    (NonnegKernel.isExcessive_of_eq hsol)).mp hzero R

/-- **The powers of the mean matrix converge to the harmonic part**: at any charge, at any shares
of share scale at most one at every rule and at any vector `x`, `(M_x^n x)(R) → 𝔥(R)`. -/
theorem tendsto_meanMatrix_pow_smul_harmonicPart
    (hm : ∀ R, G.shareScale m R ≤ 1) (x : V → ℝ≥0∞) (R : V) :
    Tendsto (fun n => (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R) atTop
      (𝓝 (G.harmonicPart γ m x R)) := by
  have hex : NonnegKernel.IsExcessive (G.meanMatrix (G.pricingOutput γ m x)) x := fun S =>
    (le_self_add.trans (meanMatrix_smul_add_chargePerNode_le γ m x S)).trans
      (mul_le_of_le_one_right zero_le (hm S))
  rw [harmonicPart_apply]
  exact tendsto_atTop_iInf fun _ _ hab => hex.antitone_pow_smul hab R

/-- **The harmonic part at the least fixed point as a difference of two potentials**: at a charge
positive on every production and a share profile, where `Γ̄_sp` is finite at every rule,
`𝔥_sp = Σ_k J^k Φ^lin_{Γ̄}(0) − Σ_k M^k d`, with `M`, `d` the mean matrix and the charge per node of
the pricing output at `Γ̄_sp`. -/
theorem harmonicPart_chargedLfp_eq_sub (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareProfile m) (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    G.harmonicPart γ m (G.chargedLfp γ m) =
      (G.solverJacobian γ m).potential (G.tangentConst γ m (G.chargedLfp γ m)) -
        G.expectedCharge γ (G.pricingOutput γ m (G.chargedLfp γ m)) := by
  rw [← chargedLfp_eq_potential_solverJacobian hm.1 hfin]
  have h := expectedCharge_add_harmonicPart hγ hm.2 hfin
  funext R
  have hR := congrFun h R
  rw [Pi.add_apply] at hR
  rw [Pi.sub_apply]
  refine ENNReal.eq_sub_of_add_eq ?_ (by rw [add_comm]; exact hR)
  exact ne_top_of_le_ne_top (hfin R) (hR ▸ le_self_add)

/-- **The tangent margin is one minus the weighted norm of the solver Jacobian**: at unnormalised
shares, where `Γ̄_m` is positive and finite at every rule,
`sup_R (J Γ̄)(R)/Γ̄(R) = 1 − inf_R Φ^lin_{Γ̄}(0)(R)/Γ̄(R)`. -/
theorem iSup_solverJacobian_smul_div_eq (hm : G.IsUnnormalizedShares m)
    (hpos : ∀ R, G.chargedLfp γ m R ≠ 0)
    (hfin : ∀ R, G.chargedLfp γ m R ≠ ⊤) :
    ⨆ R, (G.solverJacobian γ m • G.chargedLfp γ m) R / G.chargedLfp γ m R =
      1 - ⨅ R, G.tangentConst γ m (G.chargedLfp γ m) R / G.chargedLfp γ m R := by
  rw [ENNReal.sub_iInf]
  refine iSup_congr fun R => ?_
  have h := congrFun (tangentConst_add_solverJacobian_smul hm hfin) R
  rw [Pi.add_apply] at h
  have hc : G.tangentConst γ m (G.chargedLfp γ m) R ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin R) (h ▸ le_self_add)
  have hJ : (G.solverJacobian γ m • G.chargedLfp γ m) R =
      G.chargedLfp γ m R - G.tangentConst γ m (G.chargedLfp γ m) R :=
    ENNReal.eq_sub_of_add_eq hc (by rw [add_comm]; exact h)
  rw [hJ, ENNReal.sub_div fun _ _ => hpos R, ENNReal.div_self (hpos R) (hfin R)]

end FixedPoint

/-! ### The tangent map is the derivative of the charged operator -/

section Derivative

variable {γ : ∀ R, G.Production R → ℝ≥0} {m : ∀ R, G.Production R → ℝ≥0∞}

/-- The production charge along a ray: `γ_{y + t h}(p) = γ_y(p) + t·(c_p·h)`. -/
theorem prodCharge_add_smul_eq_add_mul (γ : ∀ R, G.Production R → ℝ≥0) (y h : V → ℝ≥0∞) (t : ℝ≥0∞)
    {R : V} (p : G.Production R) :
    G.prodCharge γ (y + t • h) p =
      G.prodCharge γ y p + t * ∑' S, (G.mult R p S : ℝ≥0∞) * h S := by
  simp only [prodCharge_eq_tsum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    ENNReal.tsum_add, ← ENNReal.tsum_mul_left, add_assoc]
  congr 2
  exact tsum_congr fun S => by ring

/-- The references of a production read a finite vector finitely: `Σ_S c_p(S)·h(S) < ∞`. -/
theorem tsum_mult_mul_ne_top {h : V → ℝ≥0∞} (hh : ∀ S, h S ≠ ⊤) {R : V} (p : G.Production R) :
    ∑' S, (G.mult R p S : ℝ≥0∞) * h S ≠ ⊤ := by
  rw [tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
    rw [Finsupp.notMem_support_iff.mp hS, Nat.cast_zero, zero_mul]]
  exact ENNReal.sum_ne_top.mpr fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hh S)

/-- **The tangent map is the derivative of the charged operator**: at unnormalised shares and a rule
where `Φ_m(y)(R)` is positive and finite, along every direction `h` finite at every rule,
`(Φ_m(y + t h)(R) − Φ_m(y)(R))/t → (D_y h)(R)` as `t → 0⁺` (a one-sided directional derivative
on the cone `[0, ∞]^V`, its value in `[0, ∞]`). -/
theorem tendsto_chargedPhiAtShares_add_smul_sub_div (hm : G.IsUnnormalizedShares m)
    {y : V → ℝ≥0∞} {R : V} (h0 : G.chargedPhiAtShares γ m y R ≠ 0)
    (htop : G.chargedPhiAtShares γ m y R ≠ ⊤) {h : V → ℝ≥0∞} (hh : ∀ S, h S ≠ ⊤) :
    Tendsto (fun t : ℝ≥0∞ =>
        (G.chargedPhiAtShares γ m (y + t • h) R - G.chargedPhiAtShares γ m y R) / t)
      (𝓝[>] 0) (𝓝 ((G.tangentMap γ m y • h) R)) := by
  set Φy := G.chargedPhiAtShares γ m y R with hΦy
  set g : G.Production R → ℝ≥0∞ := fun p => G.prodCharge γ y p with hg
  set A : G.Production R → ℝ≥0∞ := fun p => ∑' S, (G.mult R p S : ℝ≥0∞) * h S with hAdef
  set F := ∑' p, m R p / g p with hF
  have hFΦ : F = Φy⁻¹ := by rw [hΦy, chargedPhiAtShares_apply, inv_inv]
  have hF0 : F ≠ 0 := by rw [hFΦ]; exact ENNReal.inv_ne_zero.mpr htop
  have hFt : F ≠ ⊤ := by rw [hFΦ]; exact ENNReal.inv_ne_top.mpr h0
  have hm0 : ∀ p, m R p ≠ 0 := fun p => (hm R p).1.ne'
  have hmt : ∀ p, m R p ≠ ⊤ := fun p => (hm R p).2
  have hAt : ∀ p, A p ≠ ⊤ := fun p => tsum_mult_mul_ne_top hh p
  have hg0 : ∀ p, g p ≠ 0 := fun p hp => hFt (by
    refine top_le_iff.mp ((le_of_eq ?_).trans (ENNReal.le_tsum p))
    rw [hp, ENNReal.div_zero (hm0 p)])
  -- the series along the ray
  set f : ℝ≥0∞ → ℝ≥0∞ := fun t => ∑' p, m R p / (g p + t * A p) with hfdef
  set D : ℝ≥0∞ → ℝ≥0∞ := fun t => ∑' p, m R p * A p / (g p * (g p + t * A p)) with hDdef
  have hΦt : ∀ t, G.chargedPhiAtShares γ m (y + t • h) R = (f t)⁻¹ := fun t => by
    rw [chargedPhiAtShares_apply]
    simp only [prodCharge_add_smul_eq_add_mul, hfdef, hg, hAdef]
  -- the pointwise splitting `m/g = m/(g + tA) + t·mA/(g(g + tA))`
  have hsplit : ∀ t, t ≠ ⊤ → ∀ p, m R p / g p =
      m R p / (g p + t * A p) + t * (m R p * A p / (g p * (g p + t * A p))) := by
    intro t ht p
    have hsum0 : g p + t * A p ≠ 0 := fun h' => hg0 p (add_eq_zero.mp h').1
    by_cases hgt : g p = ⊤
    · simp [hgt]
    have hsumt : g p + t * A p ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hgt, ENNReal.mul_ne_top ht (hAt p)⟩
    rw [← ENNReal.mul_div_mul_left (m R p) (g p + t * A p) (hg0 p) hgt,
      ← ENNReal.mul_div_mul_right (m R p) (g p) hsum0 hsumt, ← mul_div_assoc,
      ENNReal.div_add_div_same]
    congr 1
    ring
  have hFsplit : ∀ t, t ≠ ⊤ → F = f t + t * D t := fun t ht => by
    rw [hF, hfdef, hDdef, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact tsum_congr (hsplit t ht)
  have hfle : ∀ t, f t ≤ F := fun t => ENNReal.tsum_le_tsum fun p =>
    ENNReal.div_le_div_left le_self_add _
  have hf0 : ∀ t, t ≠ ⊤ → f t ≠ 0 := by
    intro t ht hzero
    apply hF0
    rw [hF, ENNReal.tsum_eq_zero]
    intro p
    have := (ENNReal.tsum_eq_zero.mp hzero) p
    rw [ENNReal.div_eq_zero_iff] at this ⊢
    rcases this with h' | h'
    · exact Or.inl h'
    · exact Or.inr (ENNReal.add_eq_top.mp h' |>.resolve_right
        (ENNReal.mul_ne_top ht (hAt p)))
  -- the difference quotient
  have hquot : ∀ t, t ≠ 0 → t ≠ ⊤ →
      ((f t)⁻¹ - Φy) / t = D t / (f t * F) := by
    intro t ht0 htt
    have hft : f t ≠ ⊤ := ne_top_of_le_ne_top hFt (hfle t)
    have hf0' := hf0 t htt
    have hinv : (f t)⁻¹ = Φy + t * (D t / (f t * F)) := by
      have e1 : Φy = f t / (f t * F) := by
        rw [← mul_one (f t), mul_assoc, one_mul, ENNReal.mul_div_mul_left _ _ hf0' hft, hFΦ,
          one_div, inv_inv]
      rw [e1, ← mul_div_assoc, ENNReal.div_add_div_same, ← hFsplit t htt, mul_comm (f t) F,
        ← mul_one F, mul_assoc, one_mul, ENNReal.mul_div_mul_left _ _ hF0 hFt, one_div]
    rw [hinv, ENNReal.add_sub_cancel_left htop, mul_comm,
      ENNReal.mul_div_cancel_right ht0 htt]
  -- the limits of the two series
  have hgg : ∀ p, Tendsto (fun t : ℝ≥0∞ => g p + t * A p) (𝓝[>] 0) (𝓝 (g p)) := fun p => by
    have := (tendsto_const_nhds (x := g p)).add
      (ENNReal.Tendsto.mul_const (tendsto_id : Tendsto (fun t : ℝ≥0∞ => t) (𝓝 0) (𝓝 0))
        (Or.inr (hAt p)))
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlimD : Tendsto D (𝓝[>] 0) (𝓝 (∑' p, m R p * A p / (g p * g p))) := by
    refine ENNReal.tendsto_tsum_of_le_of_tendsto (Eventually.of_forall fun t p =>
      ENNReal.div_le_div_left (by gcongr; exact le_self_add) _) fun p => ?_
    exact ENNReal.Tendsto.div tendsto_const_nhds (Or.inr (mul_ne_zero (hg0 p) (hg0 p)))
      (ENNReal.Tendsto.const_mul (hgg p) (Or.inl (hg0 p)))
      (Or.inr (ENNReal.mul_ne_top (hmt p) (hAt p)))
  have hlimf : Tendsto f (𝓝[>] 0) (𝓝 F) := by
    refine ENNReal.tendsto_tsum_of_le_of_tendsto (Eventually.of_forall fun t p =>
      ENNReal.div_le_div_left le_self_add _) fun p => ?_
    exact ENNReal.Tendsto.div tendsto_const_nhds (Or.inr (hg0 p)) (hgg p) (Or.inr (hmt p))
  have hlim := ENNReal.Tendsto.div hlimD (Or.inr (mul_ne_zero hF0 hF0))
    (ENNReal.Tendsto.mul_const hlimf (Or.inl hF0)) (Or.inl (ENNReal.mul_ne_top hFt hFt))
  -- the value of the limit
  have hval : (∑' p, m R p * A p / (g p * g p)) / (F * F) = (G.tangentMap γ m y • h) R := by
    rw [NonnegKernel.smul_apply]
    simp only [tangentMap_apply]
    rw [ENNReal.tsum_tsum_mul_assoc, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [hFΦ, ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr htop))
      (Or.inl (ENNReal.inv_ne_top.mpr h0)), inv_inv]
    simp only [hg, hAdef, hΦy, div_eq_mul_inv, ENNReal.inv_pow]
    rw [ENNReal.mul_inv (Or.inl (hg0 p)) (Or.inr (hg0 p))]
    ring
  rw [← hval]
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with t ht
  rw [hΦt, hquot t ht.1.ne' (ht.2.trans ENNReal.one_lt_top).ne]

/-- **The solver Jacobian is the derivative of the charged operator at the least fixed point**: at
unnormalised shares and a rule where `Γ̄_m(R)` is positive and finite, along every direction `h`
finite at every rule, `(Φ_m(Γ̄_m + t h)(R) − Γ̄_m(R))/t → (J h)(R)` as `t → 0⁺`. -/
theorem tendsto_chargedPhiAtShares_chargedLfp_add_smul_sub_div
    (hm : G.IsUnnormalizedShares m) {R : V} (h0 : G.chargedLfp γ m R ≠ 0)
    (htop : G.chargedLfp γ m R ≠ ⊤) {h : V → ℝ≥0∞} (hh : ∀ S, h S ≠ ⊤) :
    Tendsto (fun t : ℝ≥0∞ => (G.chargedPhiAtShares γ m (G.chargedLfp γ m + t • h) R -
        G.chargedLfp γ m R) / t) (𝓝[>] 0) (𝓝 ((G.solverJacobian γ m • h) R)) := by
  have hfix := congrFun (chargedPhiAtShares_chargedLfp γ m) R
  have h := tendsto_chargedPhiAtShares_add_smul_sub_div (γ := γ) hm (y := G.chargedLfp γ m)
    (R := R) (hfix ▸ h0) (hfix ▸ htop) hh
  rwa [hfix] at h


end Derivative

end CountableSkeleton

end PricedGrammars

end
