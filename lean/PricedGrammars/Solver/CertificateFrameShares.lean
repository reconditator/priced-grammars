/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Solver.SolverCalculus

/-!
# The bounded-depth certificate frame at a general charge and general shares

`PricedGrammars.Solver.SolverCalculus` names, at a charge `γ` and unnormalised shares `m`, the
residual
`e_x = x − Φ_{γ,m}(x)`, the error `ξ_x = x − Γ̄` against a reference vector `Γ̄`, its `Γ̄`-weighted
norm `ξ^rel_∞ = ‖ξ_x‖_Γ̄`, and the tangent map `D_x` (from
`PricedGrammars.ChargedOperator.ChargedSolve`).
This file names the certificate frame built from those objects alone: the certificate profile
`Ψ₂ = max(ξ − ξ^rel_∞·Γ̄/2, ξ − Jξ, 0)` with `J = D_Γ̄`, the truncated Neumann sums
`𝒮_K = Σ_{k<K} D_x^k`, feasible profiles `Ψ ≥ 0`, `Ψ ≤ e_x + D_xΨ`, the depth-`K` test at a rule
`R` (`Ψ₂(R) ≤ (𝒮_K e_x + D_x^K Ψ₂)(R)`), mixed-depth tests with a depth chosen per rule,
certificates of depth at most `K` at a rule, the depth-one defect `Ψ_def = Ψ₂ − e_x − D_xΨ₂`, and
the total vector `(I − D_x)⁻¹𝟙`.

## Main definitions

* `Skeleton.chargedCertProfile` — `Ψ₂ = max(ξ − ξ^rel_∞·Γ̄/2, ξ − D_Γ̄ ξ, 0)`,
  `ξ^rel_∞ = errorNorm Γ x`.
* `Skeleton.chargedTruncSum` — the matrix `𝒮_K = Σ_{k<K} D_x^k`.
* `Skeleton.IsChargedFeasibleProfile` — `Ψ ≥ 0` and `Ψ ≤ e_x + D_xΨ`.
* `Skeleton.chargedDepthOp` — the unrolling operator
  `Ψ ↦ (R ↦ (𝒮_{dep R} e_x)(R) + (D_x^{dep R} Ψ)(R))` for a depth assignment `dep`.
* `Skeleton.chargedDepthSlack` — `(𝒮_K e_x + D_x^K Ψ₂)(R) − Ψ₂(R)`, the margin of the
  depth-`K` test at `R`.
* `Skeleton.ChargedDepthRuleAt` — the depth-`K` test at the rule `R`.
* `IsDepthAssignment` — a depth `dep R ≥ 1` at every rule.
* `Skeleton.ChargedMixedDepthRule` — the depth-`dep R` test holds at every rule `R`.
* `IsCertificateOfDepthAt` — a depth assignment whose depth at `R` is at most `K`.
* `Skeleton.chargedDepthOneDefect` — `Ψ_def = Ψ₂ − e_x − D_xΨ₂`.
* `Skeleton.chargedCertTotal` — `tot = (I − D_x)⁻¹𝟙`.

## Main results

Only definitional lemmas: unfolding equations, nonnegativity of the profile, the empty and depth-one
truncated sums, the unrolling operator at depth one, the slack reading of the depth test, the
mixed-depth test as a comparison of the profile with its image under the unrolling operator, and the
depth-one test as nonpositivity of the defect.

## Modeling decisions

* **Charge and shares are arguments.** Every object takes a charge `γ` and unnormalised shares `m`
  on productions and reads the operator only through `residual`, `tangentMap`, `errorVec` and
  `errorNorm`; the skeleton's `cost` field is never read. No probability row is formed.
* **The reference vector is an argument.** The profile takes the reference `Γ̄` explicitly and
  uses `J = tangentMap γ m Γ`; the intended instance is the fixed point, which statements supply
  (as in `SolverCalculus`). The linear part of every test and sum is `D_x = tangentMap γ m x` at
  the state `x` itself.
* **The scale is fixed.** The profile uses `ξ^rel_∞ = errorNorm Γ x = ‖x − Γ̄‖_Γ̄`, not a free
  parameter; a statement at a prescribed scale states `errorNorm Γ x = ξ^rel_∞`.
* **Tests are pointwise.** `ChargedDepthRuleAt γ m Γ x K R` is the depth-`K` inequality at the
  single rule `R`; "holds everywhere" is the quantified form, which `ChargedMixedDepthRule`
  takes with a depth per rule. A depth-`0` test is the tautology `Ψ₂ ≤ Ψ₂`, so depth
  assignments ask `dep R ≥ 1` (`IsDepthAssignment`), and a certificate of depth at most `K` at
  `R` is such an assignment with `dep R ≤ K`. Failure of a certificate at `R` is failure of its
  test at `R`, i.e. `chargedDepthSlack γ m Γ x (dep R) R < 0`.
* **The total vector uses the matrix inverse.** JUNK VALUE: `chargedCertTotal γ m x = 0` where
  `det (I − D_x)` is not a unit (Mathlib's `Matrix.inv`); where it is a unit it is the solution of
  `T = 𝟙 + D_x T`, whether or not `ρ(D_x) < 1`.
* **Division conventions** are those of `SolverCalculus` and `ChargedSolve` (`a / 0 = 0` in the
  tangent map; the weighted norm's truncation and empty-type conventions).

## Scope

Objects only. Nothing here proves that the frame is sound (that feasible profiles lie below
`x − x⁺`, that mixed-depth operators contract), any bound on the defect, the sign of the defect
at self-referencing rules, or that some grammar defeats every certificate of bounded depth.
The bridge from these objects to the unit-charge, equal-share frame is not stated here.
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

/-- **A depth assignment**: a depth `dep R ≥ 1` at every rule (the depth-`0` test is a
tautology and is excluded). -/
def IsDepthAssignment {V : Type*} (dep : V → ℕ) : Prop :=
  ∀ R, 1 ≤ dep R

/-- **A certificate of depth at most `K` at the rule `R`**: a depth assignment whose depth at `R`
is at most `K`. -/
def IsCertificateOfDepthAt {V : Type*} (K : ℕ) (dep : V → ℕ) (R : V) : Prop :=
  IsDepthAssignment dep ∧ dep R ≤ K

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The certificate profile -/

/-- **The certificate profile** `Ψ₂(R) = max(ξ(R) − ξ^rel_∞·Γ(R)/2, ξ(R) − (Jξ)(R), 0)` at a state
`x` against a reference vector `Γ`, with `ξ = x − Γ`, `ξ^rel_∞ = ‖x − Γ‖_Γ` (`errorNorm`) and
`J = tangentMap γ m Γ`. It inherits the junk values of `errorNorm` and `tangentMap`. -/
noncomputable def chargedCertProfile (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) : V → ℝ :=
  fun R => max (errorVec Γ x R - errorNorm Γ x * Γ R / 2)
    (max (errorVec Γ x R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0)

/-- Unfolding the certificate profile. -/
lemma chargedCertProfile_apply (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.chargedCertProfile γ m Γ x R = max (errorVec Γ x R - errorNorm Γ x * Γ R / 2)
      (max (errorVec Γ x R - (G.tangentMap γ m Γ *ᵥ errorVec Γ x) R) 0) := rfl

/-- The certificate profile is nonnegative. -/
lemma chargedCertProfile_nonneg (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    0 ≤ G.chargedCertProfile γ m Γ x R :=
  le_max_of_le_right (le_max_right _ _)

/-! ### Feasible profiles and the depth-one defect -/

/-- **Feasible profile** at a state `x`: `Ψ ≥ 0` and `Ψ ≤ e_x + D_xΨ` at every rule, with
`e_x = residual γ m x` and `D_x = tangentMap γ m x`. -/
def IsChargedFeasibleProfile (γ m : ∀ R, G.Production R → ℝ) (x Ψ : V → ℝ) : Prop :=
  (∀ R, 0 ≤ Ψ R) ∧ ∀ R, Ψ R ≤ G.residual γ m x R + (G.tangentMap γ m x *ᵥ Ψ) R

/-- **The depth-one defect** `Ψ_def(R) = Ψ₂(R) − e_x(R) − (D_xΨ₂)(R)`, with
`Ψ₂ = chargedCertProfile γ m Γ x`, `e_x = residual γ m x` and `D_x = tangentMap γ m x`. -/
noncomputable def chargedDepthOneDefect (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) : V → ℝ :=
  fun R => G.chargedCertProfile γ m Γ x R - G.residual γ m x R -
    (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R

/-- Unfolding the depth-one defect. -/
lemma chargedDepthOneDefect_apply (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.chargedDepthOneDefect γ m Γ x R = G.chargedCertProfile γ m Γ x R - G.residual γ m x R -
      (G.tangentMap γ m x *ᵥ G.chargedCertProfile γ m Γ x) R := rfl

/-! ### Truncated sums and the unrolling operator -/

section Depth

variable [DecidableEq V]

/-- **The truncated Neumann sum** `𝒮_K = Σ_{k<K} D_x^k` of the tangent map at `x`. -/
noncomputable def chargedTruncSum (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (K : ℕ) :
    Matrix V V ℝ :=
  ∑ k ∈ Finset.range K, G.tangentMap γ m x ^ k

/-- Unfolding the truncated sum. -/
lemma chargedTruncSum_eq (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (K : ℕ) :
    G.chargedTruncSum γ m x K = ∑ k ∈ Finset.range K, G.tangentMap γ m x ^ k := rfl

/-- The empty truncated sum is the zero matrix. -/
@[simp]
lemma chargedTruncSum_zero (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.chargedTruncSum γ m x 0 = 0 := by
  simp [chargedTruncSum]

/-- The truncated sum of depth one is the identity matrix. -/
@[simp]
lemma chargedTruncSum_one (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.chargedTruncSum γ m x 1 = 1 := by
  simp [chargedTruncSum]

/-- **The unrolling operator** of a depth assignment `dep` at a state `x`:
`Ψ ↦ (R ↦ (𝒮_{dep R} e_x)(R) + (D_x^{dep R} Ψ)(R))`, with `𝒮_K = chargedTruncSum γ m x K`,
`e_x = residual γ m x` and `D_x = tangentMap γ m x`. At a constant depth `1` it is `Ψ ↦ e_x + D_xΨ`.
-/
noncomputable def chargedDepthOp (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (dep : V → ℕ)
    (Ψ : V → ℝ) : V → ℝ :=
  fun R => (G.chargedTruncSum γ m x (dep R) *ᵥ G.residual γ m x) R +
    (G.tangentMap γ m x ^ dep R *ᵥ Ψ) R

/-- Unfolding the unrolling operator. -/
lemma chargedDepthOp_apply (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) (dep : V → ℕ) (Ψ : V → ℝ)
    (R : V) :
    G.chargedDepthOp γ m x dep Ψ R = (G.chargedTruncSum γ m x (dep R) *ᵥ G.residual γ m x) R +
      (G.tangentMap γ m x ^ dep R *ᵥ Ψ) R := rfl

/-- At depth one the unrolling operator is `Ψ ↦ e_x + D_xΨ`, with `e_x = residual γ m x` and
`D_x = tangentMap γ m x`. -/
lemma chargedDepthOp_one (γ m : ∀ R, G.Production R → ℝ) (x Ψ : V → ℝ) (R : V) :
    G.chargedDepthOp γ m x (fun _ => 1) Ψ R =
      G.residual γ m x R + (G.tangentMap γ m x *ᵥ Ψ) R := by
  simp [chargedDepthOp]

/-! ### Depth tests and certificates -/

/-- **The slack of the depth-`K` test at `R`**: `(𝒮_K e_x + D_x^K Ψ₂)(R) − Ψ₂(R)`, with
`Ψ₂ = chargedCertProfile γ m Γ x`, `𝒮_K = chargedTruncSum γ m x K`, `e_x = residual γ m x` and
`D_x = tangentMap γ m x`. The test holds at `R` exactly when the slack is nonnegative; a margin of
failure `ℓ` reads `slack ≤ −ℓ`. -/
noncomputable def chargedDepthSlack (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (K : ℕ) (R : V) :
    ℝ :=
  G.chargedDepthOp γ m x (fun _ => K) (G.chargedCertProfile γ m Γ x) R -
    G.chargedCertProfile γ m Γ x R

/-- Unfolding the slack. -/
lemma chargedDepthSlack_eq (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (K : ℕ) (R : V) :
    G.chargedDepthSlack γ m Γ x K R =
      G.chargedDepthOp γ m x (fun _ => K) (G.chargedCertProfile γ m Γ x) R -
        G.chargedCertProfile γ m Γ x R := rfl

/-- **The depth-`K` test at the rule `R`**: `Ψ₂(R) ≤ (𝒮_K e_x + D_x^K Ψ₂)(R)`, with
`Ψ₂ = chargedCertProfile γ m Γ x`, `𝒮_K = chargedTruncSum γ m x K`, `e_x = residual γ m x`,
`D_x = tangentMap γ m x`. -/
def ChargedDepthRuleAt (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (K : ℕ) (R : V) : Prop :=
  G.chargedCertProfile γ m Γ x R ≤
    G.chargedDepthOp γ m x (fun _ => K) (G.chargedCertProfile γ m Γ x) R

/-- The depth-`K` test holds at `R` exactly when its slack is nonnegative. -/
lemma chargedDepthRuleAt_iff_slack (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (K : ℕ) (R : V) :
    G.ChargedDepthRuleAt γ m Γ x K R ↔ 0 ≤ G.chargedDepthSlack γ m Γ x K R :=
  sub_nonneg.symm

/-- **The mixed-depth test** of a depth assignment `dep`: the depth-`dep R` test holds at every
rule `R`. (Whether `dep` is a depth assignment, `dep ≥ 1`, is the separate predicate
`IsDepthAssignment`.) -/
def ChargedMixedDepthRule (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (dep : V → ℕ) : Prop :=
  ∀ R, G.ChargedDepthRuleAt γ m Γ x (dep R) R

/-- The mixed-depth test holds exactly when the profile lies below its image under the unrolling
operator of `dep`. -/
lemma chargedMixedDepthRule_iff (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (dep : V → ℕ) :
    G.ChargedMixedDepthRule γ m Γ x dep ↔ ∀ R, G.chargedCertProfile γ m Γ x R ≤
      G.chargedDepthOp γ m x dep (G.chargedCertProfile γ m Γ x) R :=
  Iff.rfl

/-! ### Depth one and the total vector -/

/-- The depth-one test holds at `R` exactly when the depth-one defect is nonpositive there. -/
lemma chargedDepthRuleAt_one_iff (γ m : ∀ R, G.Production R → ℝ) (Γ x : V → ℝ) (R : V) :
    G.ChargedDepthRuleAt γ m Γ x 1 R ↔ G.chargedDepthOneDefect γ m Γ x R ≤ 0 := by
  rw [ChargedDepthRuleAt, chargedDepthOp_one, chargedDepthOneDefect_apply]
  constructor <;> intro h <;> linarith

/-- **The total vector** `tot = (I − D_x)⁻¹𝟙` at a state `x`, with `D_x` the tangent map there and
Mathlib's matrix inverse. JUNK VALUE: `0` where `det (I − D_x)` is not a unit. -/
noncomputable def chargedCertTotal (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : V → ℝ :=
  (1 - G.tangentMap γ m x)⁻¹ *ᵥ fun _ => 1

/-- Unfolding the total vector. -/
lemma chargedCertTotal_eq (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.chargedCertTotal γ m x = (1 - G.tangentMap γ m x)⁻¹ *ᵥ fun _ => 1 := rfl

end Depth

end Skeleton

end PricedGrammars
