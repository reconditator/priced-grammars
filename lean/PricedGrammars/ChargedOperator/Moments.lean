/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Basic
public import PricedGrammars.Skeleton.Basic

/-!
# Second moments, algebraic core

The second-moment layer of the harmonic fixed-point system: the mean matrix of an
arbitrary production assignment, the per-rule reward mean, the production charge, the covariance
source, and the Neumann solutions of the mean and covariance systems.

## Main definitions

* `meanMatrix`, `statRowMean`, `prodCharge`, `covSource` —
  the moment objects for an ARBITRARY assignment `P` and reward `r`: the
  mean matrix `M[R,S] = Σ_p P(p|R)·c_p(S)`, the per-rule reward mean `r̄`,
  the production charges `Y_p = r_p + Σ_S c_p(S)·φ(S)`, and the covariance source
  `d_C(R) = 𝔼_p[Y·Y′] − 𝔼_p[Y]·𝔼_p[Y′]`. The variance source `d_V(R) = 𝔼_p[Y²] − (𝔼_p[Y])²`
  (`Skeleton.varSource`) and its nonnegativity are in
  `PricedGrammars.DerivationLaw.Moments.SecondMomentSources`.
* `meanVector`, `covVector` — the Neumann solutions of the affine systems `φ = r̄ + M·φ` and
  `C = d_C + M·C`.

## Main results

* `meanVector_eq`, `eq_meanVector` — **solvability and uniqueness** of the mean system: under
  entrywise summability of the powers of `M` (the operational form of `ρ(M) < 1`),
  `φ = r̄ + M·φ` is solved uniquely by the Neumann series `Matrix.neumannSolve`.
* `eq_covVector` — **uniqueness** of the covariance system under the same hypothesis: any
  solution of `C = d_C + M·C` is `covVector`.
* `Skeleton.prodCharge_transport` — the production charge of a charge carried along a
  bijection of the productions that preserves the multiplicities.
* `Skeleton.prodCharge_sub_prodCharge_eq_sum` — the difference of the production charges at two
  states is the sum over the references of the differences of the states.
* `Skeleton.abs_prodCharge_sub_prodCharge_le` — two states within `e` of one another at every rule
  a production references give production charges within `Σ_S c_p(S)·e_S` of one another.
* `ShareCeilingFence.sum_meanMatrix_mul_eq` — a row of `meanMatrix` against a vector,
  summed over a set of targets, resummed by production.
* `Skeleton.meanMatrix_nonneg` — the mean matrix of a nonnegative assignment is entrywise
  nonnegative.
* `Skeleton.meanMatrix_eq_of_productionEquiv` — relabelling the productions changes nothing:
  the mean matrix transports along an equivalence `ε R : G.Production R ≃ G'.Production R` that
  preserves the multiplicities and carries the assignment across.

## Modeling decisions

* `P : ∀ R, G.Production R → ℝ` is an arbitrary real row per rule: the definitions and the
  solvability results take it as input, with no normalisation or sign required. The instances of
  interest are pricing outputs, such as the harmonic probabilities `Skeleton.P` at the
  charge `1 + cost`.
* "`ρ(M) < 1`" is carried operationally as entrywise summability of the powers of `M`; the
  vectors are the Neumann sums, with junk-free meaning only under that hypothesis.
* Everything is real-valued linear algebra on a finite rule set; no measure enters.
* **Relabelling is an equivalence.** A grammar has no order on its productions, so invariance
  under reordering is stated as transport along an equivalence of production types; it is not a
  statement about a procedure that reads productions in order.

## Scope

* The solvability and uniqueness results are conditional on summability of the powers of `M`;
  that hypothesis is not proved here for any assignment.
* For the covariance system only uniqueness is stated here; that `covVector` solves it is not.
  No vector solving the variance system `V = d_V + M·V` is named here, and no probabilistic
  reading (variance of the derivation functional) is stated in this module.
* Nothing is claimed for `covSource` beyond its system.

## Tags

skeleton, second moment, variance, covariance, mean matrix, Neumann series
-/

@[expose] public section

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Assignments, rewards, and the moment objects -/

/-- The mean matrix of an ARBITRARY assignment `P`:
`M[R,S] = Σ_p P(p|R)·c_p(S)`. -/
noncomputable def meanMatrix (P : ∀ R, G.Production R → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => ∑ p : G.Production R, P R p * (G.mult R p S : ℝ)

/-- Entrywise formula for `meanMatrix`: the `(R, S)` entry is the assignment-weighted count of
type-`S` children over the productions at `R`. -/
lemma meanMatrix_apply (P : ∀ R, G.Production R → ℝ) (R S : V) :
    G.meanMatrix P R S = ∑ p : G.Production R, P R p * (G.mult R p S : ℝ) := rfl

/-- The per-rule reward mean `r̄(R) = Σ_p P(p|R)·r_p`. -/
noncomputable def statRowMean (P r : ∀ R, G.Production R → ℝ) : V → ℝ :=
  fun R => ∑ p : G.Production R, P R p * r R p

/-- The production charge `Y_p = r_p + Σ_S c_p(S)·φ(S)` of a production `p`, at a charge or reward
`r` and a value `φ(S)` at each rule. Where `φ` holds the means of the functional that accumulates
`r`, it is the mean of that functional given the root production `p`. -/
noncomputable def prodCharge (r : ∀ R, G.Production R → ℝ) (φ : V → ℝ) {R : V}
    (p : G.Production R) : ℝ :=
  r R p + ∑ S, (G.mult R p S : ℝ) * φ S

/-- The covariance source `d_C(R) = 𝔼_p[Y·Y′] − 𝔼_p[Y]·𝔼_p[Y′]`. Here `Y_p = r_p + Σ_S c_p(S)·φ(S)`,
`Y′_p` is the same with `r′` and `φ′`, and `𝔼_p` averages over the productions of `R` under the
assignment `P`. -/
noncomputable def covSource (P r r' : ∀ R, G.Production R → ℝ) (φ φ' : V → ℝ) :
    V → ℝ :=
  fun R => (∑ p : G.Production R,
      P R p * (G.prodCharge r φ p * G.prodCharge r' φ' p))
    - (∑ p : G.Production R, P R p * G.prodCharge r φ p)
      * (∑ p : G.Production R, P R p * G.prodCharge r' φ' p)

/-! ### The production charge at two states -/

section Difference

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The difference of the production charges at two states** is the sum over the references of the
differences of the states. -/
theorem prodCharge_sub_prodCharge_eq_sum {γ : ∀ R, G.Production R → ℝ} (x y : V → ℝ) {R : V}
    (p : G.Production R) :
    G.prodCharge γ x p - G.prodCharge γ y p = ∑ S, (G.mult R p S : ℝ) * (x S - y S) := by
  simp only [prodCharge, mul_sub, Finset.sum_sub_distrib]
  ring

/-- **The production charges at two states differ by at most the references' share of a bound on
the states.** If `|u_S − v_S| ≤ e_S` at every rule `S` that the production `p` references, then
`|u(p) − v(p)| ≤ Σ_S c_p(S)·e_S`, where `u(p)` and `v(p)` are the production charges of `p` at the
charge `γ` and the states `u` and `v`. -/
theorem abs_prodCharge_sub_prodCharge_le {γ : ∀ R, G.Production R → ℝ} {u v e : V → ℝ} {R : V}
    (p : G.Production R) (h : ∀ S, G.mult R p S ≠ 0 → |u S - v S| ≤ e S) :
    |G.prodCharge γ u p - G.prodCharge γ v p| ≤ ∑ S, (G.mult R p S : ℝ) * e S := by
  rw [prodCharge_sub_prodCharge_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_mul, Nat.abs_cast]
  by_cases hm0 : G.mult R p S = 0
  · rw [hm0, Nat.cast_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h S hm0) (Nat.cast_nonneg _)

end Difference

/-! ### Solvability and uniqueness via the Neumann solver -/

section Solve

variable [DecidableEq V]

/-- The mean vector of a statistic against an assignment: the Neumann solution of the affine system
`φ = r̄ + M·φ`, the source being the per-rule mean `r̄(R) = Σ_p P(p|R)·r_p` of the statistic. Its
value at `R` is `Σ_k (M^k·r̄)(R)`, and `0` where that series is not summable. -/
noncomputable def meanVector (P r : ∀ R, G.Production R → ℝ) : V → ℝ :=
  neumannSolve (G.meanMatrix P) (G.statRowMean P r)

/-- **Solvability.** Under entrywise summability of the powers of the mean
matrix (the operational `ρ(M) < 1`), the mean vector solves its affine
system. -/
theorem meanVector_eq {P r : ∀ R, G.Production R → ℝ}
    (hsum : ∀ i j, Summable fun k => ((G.meanMatrix P) ^ k) i j) :
    G.meanVector P r = G.statRowMean P r + G.meanMatrix P *ᵥ G.meanVector P r :=
  neumannSolve_eq hsum _

/-- **Uniqueness.** Any solution of the mean system is the Neumann one, when the powers of the mean
matrix are entrywise summable. -/
theorem eq_meanVector {P r : ∀ R, G.Production R → ℝ}
    (hsum : ∀ i j, Summable fun k => ((G.meanMatrix P) ^ k) i j) {y : V → ℝ}
    (hy : y = G.statRowMean P r + G.meanMatrix P *ᵥ y) :
    y = G.meanVector P r :=
  eq_neumannSolve hsum hy

/-- The covariance vector: the Neumann solution of `C = d_C + M·C`. Its value at `R` is
`Σ_k (M^k·d_C)(R)`, and `0` where that series is not summable. -/
noncomputable def covVector (P r r' : ∀ R, G.Production R → ℝ) (φ φ' : V → ℝ) :
    V → ℝ :=
  neumannSolve (G.meanMatrix P) (G.covSource P r r' φ φ')

/-- **Uniqueness (covariance).** Any solution of `C = d_C + M·C` is `covVector`, when the powers of
the mean matrix `M` are entrywise summable. -/
theorem eq_covVector {P r r' : ∀ R, G.Production R → ℝ} {φ φ' : V → ℝ}
    (hsum : ∀ i j, Summable fun k => ((G.meanMatrix P) ^ k) i j)
    {y : V → ℝ}
    (hy : y = G.covSource P r r' φ φ' + G.meanMatrix P *ᵥ y) :
    y = G.covVector P r r' φ φ' :=
  eq_neumannSolve hsum hy

end Solve

/-! ### Carrying a charge along a bijection of the productions -/

section Transport

variable {V : Type*} [Fintype V] {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production
    R)

/-- The production charge of a charge carried along a bijection `e` of the productions of `G` with
those of `G'`, at the image of a production, is the production charge of the charge at that
production, when `e` preserves the multiplicities. -/
theorem prodCharge_transport (hmult : ∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p
    S)
    (γ : ∀ R, G.Production R → ℝ) (x : V → ℝ) {R : V} (p : G.Production R) :
    G'.prodCharge (fun R p' => γ R ((e R).symm p')) x (e R p) = G.prodCharge γ x p := by
  simp only [prodCharge, Equiv.symm_apply_apply, hmult]

end Transport

end Skeleton

open scoped BigOperators ENNReal in
open Matrix in
open Skeleton in
/-- The row of the mean matrix of an assignment, resummed by production: the mass row `R` sends
into `C`, weighted by `x`, is `Σ_p P(p∣R)·(Σ_{S ∈ C} c_p(S)·x(S))`. -/
theorem ShareCeilingFence.sum_meanMatrix_mul_eq {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) (P : (R : V) → G.Production R → ℝ) (x : V → ℝ) (R
        : V)
    (C : Finset V) : ∑ S ∈ C, G.meanMatrix P R S * x S = ∑ p, P R p * ∑ S ∈ C, (↑(G.mult R p S) :
    ℝ) * x S := by
  calc ∑ S ∈ C, G.meanMatrix P R S * x S
      = ∑ S ∈ C, ∑ p : G.Production R, P R p * ((G.mult R p S : ℝ) * x S) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [meanMatrix_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ p : G.Production R, ∑ S ∈ C, P R p * ((G.mult R p S : ℝ) * x S) := Finset.sum_comm
    _ = ∑ p : G.Production R, P R p * ∑ S ∈ C, (G.mult R p S : ℝ) * x S :=
        Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm

/-- The mean matrix transports along a multiplicity-preserving equivalence of production types that
carries the assignment across. -/
theorem Skeleton.meanMatrix_eq_of_productionEquiv {V : Type*} [Fintype V]
    (G G' : PricedGrammars.Skeleton V) (Q : (R : V) → G.Production R → ℝ)
    (Q' : (R : V) → G'.Production R → ℝ) (ε : (R : V) → G.Production R ≃ G'.Production R)
    (hQ : ∀ (R : V) (p : G.Production R), Q' R ((ε R : G.Production R → G'.Production R) p) = Q R p)
    (hmult : ∀ (R : V) (p : G.Production R) (S : V), G'.mult R ((ε R : G.Production R
        → G'.Production R) p) S = G.mult R p S) :
    G'.meanMatrix Q' = G.meanMatrix Q := by
  ext R S
  rw [Skeleton.meanMatrix_apply, Skeleton.meanMatrix_apply]
  exact (Fintype.sum_equiv (ε R) (fun p => Q R p * (G.mult R p S : ℝ))
    (fun p' => Q' R p' * (G'.mult R p' S : ℝ))
    (fun p => by rw [hQ R p, hmult R p S])).symm

open scoped ENNReal NNReal in
/-- The mean matrix of a nonnegative assignment is entrywise nonnegative. -/
lemma Skeleton.meanMatrix_nonneg {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {P : (R : V) → G.Production R → ℝ}
    (hP : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ P R p) (R S : V) : (0 : ℝ) ≤ G.meanMatrix P R S
        :=
  Finset.sum_nonneg fun p _ => mul_nonneg (hP R p) (Nat.cast_nonneg _)

end PricedGrammars
