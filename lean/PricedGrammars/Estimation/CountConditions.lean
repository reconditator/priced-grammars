/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.ChartCoordinates

/-!
# Count conditions, expected uses, the count function and the refusal certificate

Conditions on the expected production uses from a start rule are finitely many linear
inequalities `Σ_p a_i(p)·N(p) ≤ a_{i,0}`. This file names the objects in which the closest pricing
under such conditions, and the certificate that no share vector meets them, are stated: the base
laws (the pricing output of a share vector at a positive charge, on either arm), the conditions
and what it means for a vector on productions, or for the expected uses of a law on derivations,
to meet them, the count function
`𝒦(N) = Σ_R Σ_{p∈R} N(p)·ln(N(p)/(N(R)·P⁰(p|R)))` of a base law, and the reduced cost and the
defining property of a refusal certificate `(ζ, π)`.

## Main definitions

* `Skeleton.IsBaseLaw` — `P⁰` is the drawn rows of some share vector at some positive
  charge, on the full skeleton or on the cut skeleton.
* `Skeleton.MeetsCountConditions` — `Σ_R Σ_{p∈R} a_i(p)·N(p) ≤ a_{i,0}` for every `i : Fin k`.
* `Skeleton.UsesMeetCountConditions` — the expected uses of a law on `Der(s)` are finite
  and meet the conditions.
* `Skeleton.countDivergence` — the count function `𝒦` of a base law.
* `Skeleton.refusalReducedCost` —
  `r(p) = Σ_i ζ_i·a_i(p) + π(R) − Σ_S c_p(S)·π(S)`.
* `Skeleton.refusalValue` — `Σ_i ζ_i·a_{i,0} + π(s)`.
* `Skeleton.IsRefusalCertificate` — `ζ ≥ 0`, `r ≥ 0` at every production, and either
  `Σ_i ζ_i·a_{i,0} + π(s) < 0`, or `≤ 0` with `r(p) > 0` at some production.

## Main results

Only definitional lemmas: the unfolding equations `usesMeetCountConditions_iff`,
`countDivergence_eq`, `refusalReducedCost_apply` (the reduced cost at a production),
`refusalValue_eq` and `isRefusalCertificate_iff`; and `countDivergence_zero` (`𝒦(0) = 0`).

## Modeling decisions

* **Base laws are pricing outputs.** `IsBaseLaw Pb` asks for a charge positive on every
  production, a share vector `m` and an arm `cut`, and `Pb = drawnChart cut γ m`: the chart of the
  priced skeleton read on the productions of the grammar, which on the cut arm is the cut law
  of the cut pricing. No row is formed any other way.
* **Conditions are unbundled.** The conditions are `a : Fin k → G.ProdFun` and `ā : Fin k → ℝ`;
  `MeetsCountConditions` is, by definition, the inline form used by the
  `Skeleton.countTarget_linearConstraints`. An equality is written as two conditions.
* **Expected uses of a law.** For a law `μ` on `Der(s)` the expected uses are the lower integrals
  `∫⁻ derivProductionCount G p ∂μ ∈ [0, ∞]`; their real reading is the
  `Skeleton.expectedCountsUnder` (`toReal`, junk `0` at `∞`). `UsesMeetCountConditions`
  requires every lower integral finite before reading the conditions on the real vector, so an
  infinite expected use never meets a condition by the junk value.
* **Expected uses of a share vector.** `U_m(p) = v_s(R)·P_{γ,m}(p|R)` is not redefined here: it
  is `Skeleton.drawnUses cut γ m s`, the tree-law visitation of the drawn rows times the row, on
  either arm. Conditions on it are read as `MeetsCountConditions a ā (drawnUses cut γ m s)`.
* **The count function.** `countDivergence Pb N` uses `Real.log` and real division, so
  `0·ln 0 = 0` as in the definition, and `N(R) = ruleMass N R` is the rule mass. Where
  `N(p) > 0` and `N(R)·P⁰(p|R) = 0` the extended-real value is `+∞`; here the summand is the junk
  value `N(p)·ln 0 = 0`. At rows positive on every production and `N ≥ 0` the junk case does not
  arise, since `N(p) > 0` forces `N(R) > 0`.
* **The reduced cost** reads the references `c_p(S) = mult R p S` of the grammar `G` itself (the
  skeleton on which expected uses and flow are read), cast to `ℝ`.

## Scope

Definitions and their unfolding only. Nothing here proves that the count function equals the
derivation divergence at a pricing output, that it is convex, that a closest pricing exists or is
unique, that a refusal certificate exists exactly when no share vector meets the conditions, the
exponential form or the Pythagorean identity, or that the expected uses of the law at `(γ, m)`
read through `UsesMeetCountConditions` agree with `Skeleton.drawnUses`. No
algorithm for a minimiser or a certificate is given. The count function is real-valued with the
junk convention above, not the `[0, ∞]`-valued function.

## Tags

count conditions, expected uses, relative entropy, refusal certificate, linear duality
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Count conditions -/

/-- **A vector on productions meets the count conditions** `(a_i, a_{i,0})`, `i : Fin k`:
`Σ_R Σ_{p∈R} a_i(p)·N(p) ≤ a_{i,0}` for every `i`. -/
def MeetsCountConditions {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (N : G.ProdFun) :
    Prop :=
  ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ abar i

/-! ### The count function -/

/-- **The count function** of rows `P⁰` at a vector `N` on productions:
`𝒦(N) = Σ_R Σ_{p∈R} N(p)·ln(N(p)/(N(R)·P⁰(p|R)))` with `N(R)` the rule mass of `N`
(`0·ln 0 = 0`). JUNK VALUE: a production with `P⁰(p|R) = 0` enters as `0`, where the function is `∞`
if `N(p) > 0`. -/
noncomputable def countDivergence (Pb N : G.ProdFun) : ℝ :=
  ∑ R, ∑ p : G.Production R, N R p * Real.log (N R p / (G.ruleMass N R * Pb R p))

/-- Unfolding the count function. -/
lemma countDivergence_eq (Pb N : G.ProdFun) :
    G.countDivergence Pb N =
      ∑ R, ∑ p : G.Production R, N R p * Real.log (N R p / (G.ruleMass N R * Pb R p)) :=
  rfl

/-- The count function vanishes at the zero vector. -/
@[simp]
lemma countDivergence_zero (Pb : G.ProdFun) : G.countDivergence Pb (fun _ _ => 0) = 0 := by
  simp [countDivergence_eq]

/-! ### The refusal certificate -/

/-- **The reduced cost** of multipliers `ζ` on the conditions and potentials `π` on rules, at a
production `p` of `R`: `r(p) = Σ_i ζ_i·a_i(p) + π(R) − Σ_S c_p(S)·π(S)`. -/
noncomputable def refusalReducedCost {k : ℕ} (a : Fin k → G.ProdFun) (ζ : Fin k → ℝ)
    (π : V → ℝ) : G.ProdFun :=
  fun R p => ∑ i, ζ i * a i R p + π R - ∑ S, (G.mult R p S : ℝ) * π S

/-- **The reduced cost at a production.** -/
lemma refusalReducedCost_apply {k : ℕ} (a : Fin k → G.ProdFun) (ζ : Fin k → ℝ) (π : V → ℝ)
    (R : V) (p : G.Production R) :
    G.refusalReducedCost a ζ π R p =
      ∑ i, ζ i * a i R p + π R - ∑ S, (G.mult R p S : ℝ) * π S :=
  rfl

omit [Fintype V] in
/-- **The value of a certificate** at the start `s`: `Σ_i ζ_i·a_{i,0} + π(s)`. -/
def refusalValue {k : ℕ} (abar : Fin k → ℝ) (ζ : Fin k → ℝ) (π : V → ℝ) (s : V) : ℝ :=
  ∑ i, ζ i * abar i + π s

omit [Fintype V] in
/-- Unfolding the value of a certificate. -/
lemma refusalValue_eq {k : ℕ} (abar : Fin k → ℝ) (ζ : Fin k → ℝ) (π : V → ℝ) (s : V) :
    refusalValue abar ζ π s = ∑ i, ζ i * abar i + π s :=
  rfl

/-- **A refusal certificate** for the count conditions `(a_i, a_{i,0})` from the start `s`:
nonnegative multipliers `ζ` and real potentials `π` on rules whose reduced cost is nonnegative at
every production, with value `Σ_i ζ_i·a_{i,0} + π(s)` either negative, or nonpositive with a
strictly positive reduced cost at some production. -/
def IsRefusalCertificate {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V)
    (ζ : Fin k → ℝ) (π : V → ℝ) : Prop :=
  (∀ i, 0 ≤ ζ i) ∧ (∀ R (p : G.Production R), 0 ≤ G.refusalReducedCost a ζ π R p) ∧
    (refusalValue abar ζ π s < 0 ∨
      (refusalValue abar ζ π s ≤ 0 ∧ ∃ R, ∃ p : G.Production R, 0 < G.refusalReducedCost a ζ π R p))

/-- Unfolding the refusal certificate. -/
lemma isRefusalCertificate_iff {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) (s : V)
    (ζ : Fin k → ℝ) (π : V → ℝ) :
    G.IsRefusalCertificate a abar s ζ π ↔
      (∀ i, 0 ≤ ζ i) ∧ (∀ R (p : G.Production R), 0 ≤ G.refusalReducedCost a ζ π R p) ∧
        (refusalValue abar ζ π s < 0 ∨
          (refusalValue abar ζ π s ≤ 0 ∧
            ∃ R, ∃ p : G.Production R, 0 < G.refusalReducedCost a ζ π R p)) :=
  Iff.rfl

section Laws

variable [DecidableEq V]

/-! ### Base laws and the expected uses of a law -/

/-- **A base law**: the drawn rows `P⁰ = drawnChart cut γ m` of some share vector `m` at some
charge `γ` positive on every production, on the full skeleton or on the cut skeleton. -/
def IsBaseLaw (Pb : G.ProdFun) : Prop :=
  ∃ (cut : Bool) (γ m : G.ProdFun),
    G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ Pb = G.drawnChart cut γ m

/-- **The expected uses of a law on derivations meet the count conditions**: every expected use
`U_μ(p) = ∫⁻ derivProductionCount G p ∂μ` is finite, and the real vector of expected uses meets
the conditions. -/
def UsesMeetCountConditions {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) {s : V}
    (μ : Measure (G.Derivation s)) : Prop :=
  (∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂μ ≠ ∞) ∧
    G.MeetsCountConditions a abar (G.expectedCountsUnder μ)

/-- Unfolding the count conditions on the expected uses of a law. -/
lemma usesMeetCountConditions_iff {k : ℕ} (a : Fin k → G.ProdFun) (abar : Fin k → ℝ) {s : V}
    (μ : Measure (G.Derivation s)) :
    G.UsesMeetCountConditions a abar μ ↔
      (∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂μ ≠ ∞) ∧
        G.MeetsCountConditions a abar (G.expectedCountsUnder μ) :=
  Iff.rfl

end Laws

end Skeleton

end PricedGrammars
