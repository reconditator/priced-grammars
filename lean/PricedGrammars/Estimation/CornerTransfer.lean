/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Moments
public import PricedGrammars.Classical.Order.Dinkelbach
public import PricedGrammars.Classical.Probability.ConfidenceBox
import Mathlib.Algebra.Order.Ring.Star

/-!
# The corner definitions and the monotone corner transfer

The confidence box of `PricedGrammars.Classical.Probability.ConfidenceBox` turns into two
matrices and two operators. The corner *engines* — entrywise monotonicity of
the spectral radius and both Collatz–Wielandt directions — are not in this
module; it supplies the corner *definitions* and the transfer, and the
certified decision built on them is in `PricedGrammars.Estimation.CertifiedFlag`.

## Main definitions

* `cornerUp`, `cornerDn` — the corner matrices `M_up`, `M_dn`.
* `affineOp` — the corner operator `F(x) = d + A·x` of an affine system.

## Main results

* `sum_mul_sub_smul`, `zero_lt_sub_iff_lt_div` — the algebraic pieces for a rowwise
  linear-fractional form: the linearised objective is linear in the row, and its coefficient
  is positive exactly where the per-production ratio exceeds `t` (positive denominators).
* `meanMatrix_le_cornerUp`, `cornerDn_le_meanMatrix`, `cornerDn_nonneg`, `cornerUp_nonneg` — the
  entrywise sandwich `M_dn ≤ M(P) ≤ M_up`, for an assignment `P` whose row at every rule lies in its
  box, and nonnegativity, for empirical rows `P̂` that are rows at every rule and radii `h ≥ 0`.
* `cornerMatrix_attained` — **the corner matrices are attained**: for empirical rows `P̂` that are
  rows at every rule and radii `h ≥ 0`, at all rules `R` and `S`, some row `q` of the box `𝔹_R` has
  `M_up[R,S] = Σ_p q_p·c_p(S)` and `Σ_p q_p·c_p(S) ≤ M_up[R,S]` for every row `q` of the box;
  likewise some row of the box has `M_dn[R,S] = Σ_p q_p·c_p(S)` and `M_dn[R,S] ≤ Σ_p q_p·c_p(S)` for
  every row of the box.
* `iterate_le_of_fixedPoint`, `iterate_le_of_postfix`, `le_of_postfix_of_tendsto`,
  `le_of_fixedPoint_of_tendsto` — the brackets of the corner operators `affineOp`:
  every Kleene iterate of a smaller nonnegative system from `0` is below any nonnegative
  fixed point of the true system, and any nonnegative supersolution of a larger system is
  above every Kleene iterate, and hence the Kleene limit, of the true system. Neither
  statement carries a uniqueness or a spectral hypothesis.

## Modeling decisions

* **The box bounds an observed law.** `Phat` and the radii `h` are supplied, and the corners are
  extremes over the box of `PricedGrammars.Classical.Probability.ConfidenceBox`; no law is
  built or changed,
  the corners bound an unknown one.
* **Corner matrices read multiplicities only.** `cornerUp` and `cornerDn` optimise the expected
  child count `Σ_p q_p c_p(S)` row by row; no charge enters.
* **The operators are generic.** `affineOp` and its brackets hold for any real matrices and
  vectors under the stated nonnegativity and entrywise-order hypotheses.

## Scope

The sandwich `M_dn ≤ M(P) ≤ M_up` holds on the event that the row of `P` at every rule lies in its
box; the probability of that event is not treated here. The brackets need a nonnegative fixed point
(lower) or a nonnegative supersolution (upper), and at the limit the convergence of the iterates
they bound; no convergence of the corner iterations and no spectral statement about the corner
matrices is proved. The attainment `cornerMatrix_attained` does not say which threshold rule of the
box is an extremiser.

## Implementation notes

### The exchange argument, and what it buys

The corner values over the box — the objective `Dinkelbach.boxObj`, its box maximum and
minimum `Dinkelbach.boxSup`, `Dinkelbach.boxInf`, the exchange argument, their attainment
and closeness, and Dinkelbach's reduction — are in
`PricedGrammars.Classical.Order.Dinkelbach`; this module reads them row by row.

A box maximiser of a linear objective is a *threshold rule*: coordinates
whose coefficient exceeds the threshold sit at their box
maximum, coordinates below it at their box minimum. `Dinkelbach.sum_mul_le_of_threshold`
proves exactly that, **as a verification condition**: any `q` in the box with
that shape dominates every other box element. No sorting, no greedy
construction, and no linear-programming duality is used — the proof is an
exchange argument, three lines of sign bookkeeping on

    Σ_p (q'_p − q_p)·a_p = Σ_p (q'_p − q_p)·(a_p − t),

the rewriting being legitimate because both rows sum to one. This is the same
posture as the flag's Collatz–Wielandt witness: *how the rule was found is
immaterial; that it verifies is all that soundness needs.*

Existence of a maximiser is separate and comes from compactness of the box
(`Dinkelbach.exists_isGreatest_boxImage`), so the corner values are genuine maxima and
minima, not merely suprema.

## Tags

confidence box, corner matrix, exchange argument, Dinkelbach, Kleene iteration
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Filter Matrix PricedGrammars PricedGrammars.Skeleton

namespace PricedGrammars

namespace CornerTransfer

open ProbabilityTheory.ConfidenceBox

/-! ### The exchange argument -/

variable {ι : Type*} [Fintype ι]

/-! ### The corner values -/

/-! #### Quantitative closeness: the band closes as the radius shrinks -/

/-! ### Dinkelbach: linear-fractional rows -/

section Dinkelbach

variable {α : Type*}

end Dinkelbach

/-- The linearised objective of a **rowwise linear-fractional** form is linear
in the row, with coefficient `ν_p − t·den_p`, so the threshold-rule argument
applies to it. -/
theorem sum_mul_sub_smul (q ν den : ι → ℝ) (t : ℝ) :
    (∑ p, q p * ν p) - t * (∑ p, q p * den p) = ∑ p, q p * (ν p - t * den p) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- **The coefficient's sign is thresholded in the per-production ratio**: the linearised
coefficient is positive exactly where the per-production ratio exceeds `t`, so a threshold row for
the linearised objective is a threshold in that ratio. Here the denominator is positive. -/
theorem zero_lt_sub_iff_lt_div {ν den : ℝ} {t : ℝ} (hden : 0 < den) :
    0 < ν - t * den ↔ t < ν / den := by
  rw [lt_div_iff₀ hden, sub_pos]

/-! ### The corner matrices -/

section Corners

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **`M_up[R,S] := max_{q ∈ B_R} Σ_p q_p c_p(S)`.** This is the upward corner matrix, with `B_R`
the confidence box of radius `h_R` around the empirical row at `R` and `c_p(S)` the number of
references of `p` to `S`. JUNK VALUE: `0` where the box is empty. -/
noncomputable def cornerUp (Phat : ∀ R, G.Production R → ℝ) (h : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => Dinkelbach.boxSup (Phat R) (h R) (fun p => (G.mult R p S : ℝ))

/-- **`M_dn[R,S] := min_{q ∈ B_R} Σ_p q_p c_p(S)`.** This is the downward corner matrix, with `B_R`
the confidence box of radius `h_R` around the empirical row at `R` and `c_p(S)` the number of
references of `p` to `S`. JUNK VALUE: `0` where the box is empty. -/
noncomputable def cornerDn (Phat : ∀ R, G.Production R → ℝ) (h : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun R S => Dinkelbach.boxInf (Phat R) (h R) (fun p => (G.mult R p S : ℝ))

variable {G}


/-- **The corner sandwich, upper half.** On the confidence-box event, where the environment's row at
every rule lies in its box, its mean matrix is dominated entrywise by the upward corner. -/
theorem meanMatrix_le_cornerUp {P Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hmem : ∀ R, P R ∈ box (Phat R) (h R)) (R S : V) :
    G.meanMatrix P R S ≤ cornerUp G Phat h R S := by
  rw [Skeleton.meanMatrix_apply]
  exact Dinkelbach.le_boxSup _ (hmem R)

/-- **The corner sandwich, lower half.** On the confidence-box event, where the environment's row at
every rule lies in its box, its mean matrix dominates the downward corner entrywise. -/
theorem cornerDn_le_meanMatrix {P Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hmem : ∀ R, P R ∈ box (Phat R) (h R)) (R S : V) :
    cornerDn G Phat h R S ≤ G.meanMatrix P R S := by
  rw [Skeleton.meanMatrix_apply]
  exact Dinkelbach.boxInf_le _ (hmem R)

/-- The downward corner matrix is entrywise nonnegative. Here the empirical row at every rule is a
probability row and the radii are nonnegative. -/
theorem cornerDn_nonneg {Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (R S : V) :
    0 ≤ cornerDn G Phat h R S := by
  refine le_csInf ⟨_, ⟨Phat R, self_mem_box (hrow R) (hh R), rfl⟩⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hq.1.nonneg p) (by positivity)

/-- The upward corner matrix is entrywise nonnegative. Here the empirical row at every rule is a
probability row and the radii are nonnegative. -/
theorem cornerUp_nonneg {Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (R S : V) :
    0 ≤ cornerUp G Phat h R S :=
  le_trans (cornerDn_nonneg hrow hh R S)
    (Dinkelbach.boxInf_le_boxSup (hrow R) (hh R) _)

/-- The downward corner is entrywise at most the upward corner — the arithmetic behind "the arms
cannot both fire". Here the empirical row at every rule is a probability row and the radii are
nonnegative. -/
theorem cornerDn_le_cornerUp {Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (R S : V) :
    cornerDn G Phat h R S ≤ cornerUp G Phat h R S := by
  exact Dinkelbach.boxInf_le_boxSup (hrow R) (hh R) _

/-- **The band's width is controlled by the radius.** Each entry of the upward corner is within
`h_R·Σ_p c_p(S)` of the same entry of the empirical mean matrix `M(P̂)`, with `c_p(S)` the number of
references of `p` to `S`; the downward corner obeys the same bound (`abs_cornerDn_sub_le`). Here the
empirical row at every rule is a probability row and the radii are nonnegative. -/
theorem abs_cornerUp_sub_le {Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (R S : V) :
    |cornerUp G Phat h R S - G.meanMatrix Phat R S|
      ≤ h R * ∑ p : G.Production R, (G.mult R p S : ℝ) := by
  have := Dinkelbach.abs_boxSup_sub_le (hrow R) (hh R) (fun p => (G.mult R p S : ℝ))
  rw [Skeleton.meanMatrix_apply]
  refine le_trans this (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (by positivity)

/-- Each entry of the downward corner is within `h_R·Σ_p c_p(S)` of the same entry of the empirical
mean matrix, with `c_p(S)` the number of references of `p` to `S`. Here the empirical row at every
rule is a probability row and the radii are nonnegative. -/
theorem abs_cornerDn_sub_le {Phat : ∀ R, G.Production R → ℝ} {h : V → ℝ}
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) (R S : V) :
    |cornerDn G Phat h R S - G.meanMatrix Phat R S|
      ≤ h R * ∑ p : G.Production R, (G.mult R p S : ℝ) := by
  have := Dinkelbach.abs_boxInf_sub_le (hrow R) (hh R) (fun p => (G.mult R p S : ℝ))
  rw [Skeleton.meanMatrix_apply]
  refine le_trans this (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun p _ => abs_of_nonneg (by positivity)

end Corners

section CornersAttained

variable {V : Type*} [Fintype V]

/-- **The corner matrices are attained.** At every rule and every target rule, some row of the
confidence box realises the upper corner entry, which dominates the value of every row of the box;
and some row realises the lower corner entry, which lies below the value of every row of the box.
Here the empirical row at every rule is a probability row and the radii are nonnegative. -/
theorem cornerMatrix_attained (G : Skeleton V) (Phat : ∀ R, G.Production R → ℝ) (h : V → ℝ)
    (hrow : ∀ R, IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R) :
    ∀ R S : V,
      ((∃ q : G.Production R → ℝ, IsRow q ∧ q ∈ box (Phat R) (h R) ∧
          cornerUp G Phat h R S = ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) ∧
        ∀ q : G.Production R → ℝ, q ∈ box (Phat R) (h R) →
          ∑ p : G.Production R, q p * (G.mult R p S : ℝ) ≤ cornerUp G Phat h R S) ∧
      ((∃ q : G.Production R → ℝ, IsRow q ∧ q ∈ box (Phat R) (h R) ∧
          cornerDn G Phat h R S = ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) ∧
        ∀ q : G.Production R → ℝ, q ∈ box (Phat R) (h R) →
          cornerDn G Phat h R S ≤ ∑ p : G.Production R, q p * (G.mult R p S : ℝ)) := by
  intro R S
  obtain ⟨q, hq, heq⟩ := Dinkelbach.exists_isGreatest_boxImage (hrow R) (hh R)
    (fun p => (G.mult R p S : ℝ))
  obtain ⟨q', hq', heq'⟩ := Dinkelbach.exists_isLeast_boxImage (hrow R) (hh R)
    (fun p => (G.mult R p S : ℝ))
  exact ⟨⟨⟨q, hq.1, hq, heq⟩, fun r hr => Dinkelbach.le_boxSup _ hr⟩,
    ⟨⟨q', hq'.1, hq', heq'⟩, fun r hr => Dinkelbach.boxInf_le _ hr⟩⟩

end CornersAttained

/-! ### The corner operators and their brackets -/

section Operators

variable {V : Type*} [Fintype V]

/-- The **corner operator** of an affine system: `F(x) = d + A·x`. The corner
instances are obtained by replacing `A` and `d` by their corner values. -/
noncomputable def affineOp (A : Matrix V V ℝ) (d : V → ℝ) (x : V → ℝ) : V → ℝ :=
  fun R => d R + (A *ᵥ x) R

/-- The corner operator, written out coordinatewise. -/
theorem affineOp_apply (A : Matrix V V ℝ) (d x : V → ℝ) (R : V) :
    affineOp A d x R = d R + ∑ S, A R S * x S := by
  simp [affineOp, Matrix.mulVec, dotProduct]

/-- A nonnegative matrix makes the corner operator **monotone**. -/
theorem affineOp_mono {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (d : V → ℝ) :
    Monotone (affineOp A d) := by
  intro x y hxy R
  rw [affineOp_apply, affineOp_apply]
  have hle : ∑ S, A R S * x S ≤ ∑ S, A R S * y S :=
    Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hxy S) (hA R S)
  linarith

/-- Corner domination, a matrix and an offset entrywise at most another pair, is pointwise
domination of the operators, on nonnegative arguments. -/
theorem affineOp_le_affineOp {A B : Matrix V V ℝ} {d e : V → ℝ}
    (hAB : ∀ i j, A i j ≤ B i j) (hde : ∀ R, d R ≤ e R) {x : V → ℝ}
    (hx : ∀ R, 0 ≤ x R) (R : V) : affineOp A d x R ≤ affineOp B e x R := by
  rw [affineOp_apply, affineOp_apply]
  refine add_le_add (hde R) (Finset.sum_le_sum fun S _ => ?_)
  exact mul_le_mul_of_nonneg_right (hAB R S) (hx S)

/-- **Kleene, the lower bracket.** Every iterate of the down-corner operator from `0` lies below any
nonnegative fixed point `x` of the true system: `(Φ^dn)^k(0) ≤ x`, with `Φ^dn` the down-corner
operator. No uniqueness and no spectral hypothesis. Here the down-corner matrix is nonnegative, and
it and its offset are entrywise at most those of the true system. -/
theorem iterate_le_of_fixedPoint {Adn A : Matrix V V ℝ} {ddn d x : V → ℝ}
    (hAdn : ∀ i j, 0 ≤ Adn i j) (hAle : ∀ i j, Adn i j ≤ A i j)
    (hdle : ∀ R, ddn R ≤ d R) (hx0 : ∀ R, 0 ≤ x R) (hfix : affineOp A d x = x) (k : ℕ) :
    ∀ R, (affineOp Adn ddn)^[k] 0 R ≤ x R := by
  induction k with
  | zero => simpa using hx0
  | succ k ih =>
      intro R
      rw [Function.iterate_succ_apply']
      calc affineOp Adn ddn ((affineOp Adn ddn)^[k] 0) R
          ≤ affineOp Adn ddn x R := affineOp_mono hAdn ddn (fun S => ih S) R
        _ ≤ affineOp A d x R := affineOp_le_affineOp hAle hdle hx0 R
        _ = x R := by rw [hfix]

/-- **Knaster–Tarski, the upper bracket.** A nonnegative `u` with `Φ^up(u) ≤ u`, `Φ^up` the
up-corner operator, is a supersolution of the true system, so every Kleene iterate of the true
operator from `0` stays below it. Here the matrix of the true system is nonnegative, and it and its
offset are entrywise at most those of the up-corner operator. -/
theorem iterate_le_of_postfix {A Aup : Matrix V V ℝ} {d dup u : V → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAle : ∀ i j, A i j ≤ Aup i j) (hdle : ∀ R, d R ≤ dup R)
    (hu0 : ∀ R, 0 ≤ u R) (hu : ∀ R, affineOp Aup dup u R ≤ u R) (k : ℕ) :
    ∀ R, (affineOp A d)^[k] 0 R ≤ u R := by
  induction k with
  | zero => simpa using hu0
  | succ k ih =>
      intro R
      rw [Function.iterate_succ_apply']
      calc affineOp A d ((affineOp A d)^[k] 0) R
          ≤ affineOp A d u R := affineOp_mono hA d (fun S => ih S) R
        _ ≤ affineOp Aup dup u R := affineOp_le_affineOp hAle hdle hu0 R
        _ ≤ u R := hu R

/-- **The upper bracket at the limit.** If the iterates of the true system from `0` converge, their
limit is below every nonnegative supersolution of the up-corner operator. Here the matrix of the
true system is nonnegative, and it and its offset are entrywise at most those of the up-corner
operator. -/
theorem le_of_postfix_of_tendsto {A Aup : Matrix V V ℝ} {d dup u x : V → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAle : ∀ i j, A i j ≤ Aup i j) (hdle : ∀ R, d R ≤ dup R)
    (hu0 : ∀ R, 0 ≤ u R) (hu : ∀ R, affineOp Aup dup u R ≤ u R)
    (hlim : ∀ R, Tendsto (fun k => (affineOp A d)^[k] 0 R) atTop (𝓝 (x R))) (R : V) :
    x R ≤ u R :=
  le_of_tendsto (hlim R)
    (Eventually.of_forall fun k => iterate_le_of_postfix hA hAle hdle hu0 hu k R)

/-- **The lower bracket at the limit**: if the iterates of the down-corner operator from `0`
converge, their limit is below any nonnegative fixed point of the true system. Here the down-corner
matrix is nonnegative, and it and its offset are entrywise at most those of the true system. -/
theorem le_of_fixedPoint_of_tendsto {Adn A : Matrix V V ℝ} {ddn d x y : V → ℝ}
    (hAdn : ∀ i j, 0 ≤ Adn i j) (hAle : ∀ i j, Adn i j ≤ A i j) (hdle : ∀ R, ddn R ≤ d R)
    (hx0 : ∀ R, 0 ≤ x R) (hfix : affineOp A d x = x)
    (hlim : ∀ R, Tendsto (fun k => (affineOp Adn ddn)^[k] 0 R) atTop (𝓝 (y R))) (R : V) :
    y R ≤ x R :=
  le_of_tendsto (hlim R)
    (Eventually.of_forall fun k => iterate_le_of_fixedPoint hAdn hAle hdle hx0 hfix k R)

end Operators

end CornerTransfer

end PricedGrammars
