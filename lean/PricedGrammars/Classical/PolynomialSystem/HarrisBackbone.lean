/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.SpectralRadius
public import PricedGrammars.Classical.PolynomialSystem.Basic
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# Harris's dual and backbone for a multitype process

For a probabilistic monotone polynomial system `𝔉` on a finite set `V` of types (the offspring
generating function of a multitype Galton–Watson process with finitely many offspring vectors)
with extinction vector `q`, the least solution read in real numbers, this file builds the two
systems of Harris's decomposition as coefficient tables and proves their generating-function
identities: the dual `𝔉̂(s) = 𝔉(q ⊙ s) ⊘ q` and the backbone
`𝔉̃(s) = (𝔉(q + (𝟙 − q) ⊙ s) − q) ⊘ (𝟙 − q)`. It also proves Harris's theorem that `𝔉′(q)` has
spectral radius at most one, and below one for an irreducible supercritical system. Everything
is at the level of the polynomial system; no process is constructed.

## Main definitions

* `MonotonePolySystem.extinctionProb`, `MonotonePolySystem.survivalProb` — the extinction vector
  `q` and the survival vector `𝟙 − q`.
* `MonotonePolySystem.dual` — the dual system, coefficients `c · q^a / q_R`.
* `MonotonePolySystem.backbone` — the backbone system: a monomial `c · Y^a` of `𝔉_R` splits into
  the monomials `s^b`, `0 ≠ b ≤ a`, with coefficients `c · split_b(q, 𝟙 − q) / (1 − q_R)`.
* `MonotonePolySystem.splitTerm` — `split_b(x, y) = ∏_S C(a_S, b_S) x_S^{a_S − b_S} y_S^{b_S}`, the
  terms of the multivariate binomial expansion of `∏_S (x_S + y_S)^{a_S}`.

## Main results

Throughout, `𝔉` is probabilistic where a statement says so (`hF`).
* `MonotonePolySystem.evalReal_dual` — `𝔉̂(s) = 𝔉(q ⊙ s) ⊘ q` at every real `s`;
  `MonotonePolySystem.isProbabilistic_dual` (`hF`, `q > 0`) — the dual is probabilistic;
  `MonotonePolySystem.leastSolution_dual` (`hF`, `q > 0`) — its least solution is `𝟙`;
  `MonotonePolySystem.iterate_evalReal_dual` (`q > 0`) — `𝔉̂^n(s) = 𝔉^n(q ⊙ s) ⊘ q`.
* `MonotonePolySystem.jacobian_dual`, `MonotonePolySystem.meanMatrix_dual` — the dual's
  Jacobian at `z` is `D_q⁻¹ 𝔉′(q ⊙ z) D_q`, its mean matrix `D_q⁻¹ 𝔉′(q) D_q` (no hypothesis);
  `MonotonePolySystem.spectralRadius_meanMatrix_dual` (`q > 0`) — the same spectral radius.
* `MonotonePolySystem.spectralRadius_jacobian_extinctionProb_le_one` (`hF`, `q > 0`) —
  `ρ(𝔉′(q)) ≤ 1`; `MonotonePolySystem.spectralRadius_jacobian_extinctionProb_lt_one` (`hF`,
  irreducible mean matrix, `0 < q < 𝟙`, `ρ(𝔉′(𝟙)) > 1`) — **Harris's theorem** `ρ(𝔉′(q)) < 1`;
  the same, under the same hypotheses, for the dual's mean matrix:
  `MonotonePolySystem.spectralRadius_meanMatrix_dual_le_one`,
  `MonotonePolySystem.spectralRadius_meanMatrix_dual_lt_one`.
* `MonotonePolySystem.evalReal_backbone` (`hF`) — `𝔉̃(s) = (𝔉(q + (𝟙 − q) ⊙ s) − q) ⊘ (𝟙 − q)`;
  `MonotonePolySystem.evalReal_backbone_zero`, `MonotonePolySystem.leastSolution_backbone` (no
  hypothesis) — `𝔉̃(0) = 0` and the backbone's least solution is `0`;
  `MonotonePolySystem.isProbabilistic_backbone` (`hF`, `q < 𝟙`) — it is probabilistic;
  `MonotonePolySystem.iterate_evalReal_backbone` (`hF`, `q < 𝟙`) — its iterates.
* `MonotonePolySystem.jacobian_backbone` — the backbone's Jacobian at `z` is
  `D_p⁻¹ 𝔉′(q + p ⊙ z) D_p`, `p` the survival vector (no hypothesis);
  `MonotonePolySystem.meanMatrix_backbone` (`hF`) — its mean matrix is
  `D_{𝟙−q}⁻¹ 𝔉′(𝟙) D_{𝟙−q}`; `MonotonePolySystem.jacobian_backbone_zero` (`hF`) — its Jacobian at
  `0` is `D_{𝟙−q}⁻¹ 𝔉′(q) D_{𝟙−q}`; `MonotonePolySystem.spectralRadius_meanMatrix_backbone`
  (`hF`, `q < 𝟙`) — it has the spectral radius of `𝔉′(𝟙)`.
* The decomposition identities: `MonotonePolySystem.evalReal_extinctionProb_mul` and
  `MonotonePolySystem.iterate_evalReal_extinctionProb_mul` (`q > 0`) —
  `𝔉^n(q ⊙ s) = q ⊙ 𝔉̂^n(s)`; `MonotonePolySystem.evalReal_extinctionProb_add_mul` and
  `MonotonePolySystem.iterate_evalReal_extinctionProb_add_mul` (`hF`, `q < 𝟙`) —
  `𝔉^n(q + (𝟙 − q) ⊙ s) = q + (𝟙 − q) ⊙ 𝔉̃^n(s)`.
* The split into doomed and surviving children:
  `MonotonePolySystem.sum_coeff_mul_splitTerm_mul_prod` (no hypothesis) — the masses
  `c · split_b(q, 𝟙 − q)` on the pairs (offspring monomial, surviving choice `b`) have
  generating function `𝔉(q ⊙ u + (𝟙 − q) ⊙ v)` in the marks `u` (doomed), `v` (surviving);
  `MonotonePolySystem.coeff_mul_splitTerm_nonneg`, `MonotonePolySystem.sum_coeff_mul_splitTerm`
  (`hF`) — they are nonnegative and sum to one; `MonotonePolySystem.sum_backbone_coeff_mul_prod`
  (no hypothesis) — the backbone's version, `(𝔉(q ⊙ u + p ⊙ v) − 𝔉(q ⊙ u)) ⊘ p`.
* Tools: `MonotonePolySystem.sum_splitTerm` (the multivariate binomial theorem),
  `MonotonePolySystem.sum_splitTerm_mul_jacobianTerm` (its partial derivatives),
  `MonotonePolySystem.sum_jacobian_zero` (the Jacobian at `0` sums the linear monomials),
  `MonotonePolySystem.isIrreducible_jacobian` (at a positive point the Jacobian of an irreducible
  system is irreducible), `MonotonePolySystem.jacobian_eq_meanMatrix_of_sum_exponent_le_one`.

## Modeling decisions

* The extinction vector is `q_R = (Z_R).toReal` for the least solution `Z` in `[0, ∞]^V`, and the
  survival vector is `(1 − Z_R).toReal`, computed in `[0, ∞]`: both are nonnegative for every
  system, so the coefficient tables of `dual` and `backbone` are nonnegative with no hypothesis,
  and for a probabilistic system they are `q ∈ [0, 1]^V` and `𝟙 − q`
  (`MonotonePolySystem.survivalProb_eq`). Where `q_R = 0` (dual) or `q_R = 1` (backbone) the
  division is Lean's `x / 0 = 0` and the row is zero; the statements that need the division to
  be genuine carry `q > 0` or `q < 𝟙` at every type.
* The dual keeps the monomials of `𝔉`. The backbone's monomials of `𝔉̃_R` are the pairs
  `(k, b)` of a monomial `k` of `𝔉_R` with exponent `a` and a vector `b` with `b_S ≤ a_S` (a
  `Fin (a_S + 1)` per type), the survivors among the children; the pair `b = 0` is kept with
  coefficient `0`, so that the index type is a plain `Σ`-type. Two pairs may have the same
  exponent vector `b`, which `MonotonePolySystem` allows.
* Mean matrices and Jacobians are compared through `Matrix.diagConj`, `A ↦ D_d⁻¹ A D_d` entrywise
  `A(i, j) d_j / d_i`; spectral radii are those of the complexified matrix, as in
  `PricedGrammars.Classical.PolynomialSystem.LeastSolution`.
* "Supercritical" is the pair of hypotheses `ρ(𝔉′(𝟙)) > 1` and `q < 𝟙` at every type, with
  irreducibility of the mean matrix; `q > 0` at every type is a hypothesis wherever it is used.
* Harris's theorem is proved through the backbone: `𝔉̃′(0)` is conjugate to `𝔉′(q)`, its row
  `R` sums the coefficients of the one-child monomials of `𝔉̃_R`, hence is at most one, and below
  one at a type with a monomial of degree at least two; irreducibility carries the strict row to
  every row. Without such a monomial the system is affine, `𝔉′(q) = 𝔉′(𝟙)`, and
  `ρ(𝔉′(q)) ≤ 1` contradicts `ρ(𝔉′(𝟙)) > 1`. The bound `ρ(𝔉′(q)) ≤ 1` is the library's
  divergence bridge read at the finite least solution.

## Scope

* No process is constructed: the readings of `dual` as the process conditioned on extinction,
  of `backbone` as the process of individuals with an infinite line of descent, and of the split
  as the one-generation law of (doomed, surviving) children are classical interpretations,
  not statements of this file. A process-level form needs a multitype Galton–Watson tree measure
  with the branching property and conditioning on extinction and survival.
* The strict bound `ρ(𝔉′(q)) < 1` is proved for an irreducible mean matrix only; the reducible
  case is not covered. Neither bound is proved without `q > 0` at every type, and the strict
  bound also needs `q < 𝟙` at every type; that `ρ(𝔉′(𝟙)) > 1` and irreducibility force `q < 𝟙` at
  every type is `MonotonePolySystem.extinctionProb_lt_one` in
  `PricedGrammars/Classical/Probability/GaltonWatson/Multitype/FixedPoint.lean`.
* Only finitely many monomials per type (the setting of `MonotonePolySystem`); power series
  offspring generating functions are not covered.
* All identities are in real arithmetic; in `[0, ∞]` only least solutions are stated.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972.

## Tags

multitype branching process, Harris decomposition, backbone, dual process, extinction,
polynomial system, spectral radius
-/

@[expose] public section

open scoped ENNReal

open Finset

namespace MonotonePolySystem

section Split

variable {V : Type*} [Fintype V]

/-- The binomial theorem over `Fin (n + 1)`. -/
theorem sum_fin_choose_mul_pow (x y : ℝ) (n : ℕ) :
    ∑ j : Fin (n + 1), (n.choose j : ℝ) * x ^ (n - j) * y ^ (j : ℕ) = (x + y) ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) * x ^ (n - j) * y ^ j),
    show x + y = y + x from add_comm x y, add_pow]
  exact sum_congr rfl fun j _ => by ring

/-- The derivative of `(x + y z) ^ n` in `z`, coefficient by coefficient:
`∑_j j z^{j − 1} C(n, j) x^{n − j} y^j = n y (x + y z)^{n − 1}`. -/
theorem sum_fin_natCast_mul_choose_mul_pow (x y z : ℝ) (n : ℕ) :
    ∑ j : Fin (n + 1), (j : ℝ) * z ^ ((j : ℕ) - 1) *
        ((n.choose j : ℝ) * x ^ (n - j) * y ^ (j : ℕ)) = n * y * (x + y * z) ^ (n - 1) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun j => (j : ℝ) * z ^ (j - 1) * ((n.choose j : ℝ) * x ^ (n - j) * y ^ j))]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', Nat.add_sub_cancel, add_comm x, add_pow, mul_sum]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hc : ((m + 1).choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (m + 1 : ℝ) * (m.choose i : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m i).symm
    rw [Nat.add_sub_cancel, Nat.add_sub_add_right]
    push_cast at hc ⊢
    linear_combination (z ^ i * x ^ (m - i) * y ^ (i + 1)) * hc

/-- **The split of a monomial** with exponent vector `a`: for a choice `b ≤ a` of marked factors
in each variable, `∏_S C(a_S, b_S) x_S^{a_S − b_S} y_S^{b_S}`. Summed over `b` it expands
`∏_S (x_S + y_S)^{a_S}` (`MonotonePolySystem.sum_splitTerm`). -/
noncomputable def splitTerm (a : V → ℕ) (x y : V → ℝ) (b : ∀ S, Fin (a S + 1)) : ℝ :=
  ∏ S, ((a S).choose (b S) : ℝ) * x S ^ (a S - b S) * y S ^ (b S : ℕ)

theorem splitTerm_nonneg (a : V → ℕ) {x y : V → ℝ} (hx : ∀ S, 0 ≤ x S) (hy : ∀ S, 0 ≤ y S)
    (b : ∀ S, Fin (a S + 1)) : 0 ≤ splitTerm a x y b :=
  prod_nonneg fun S _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx S) _))
    (pow_nonneg (hy S) _)

theorem splitTerm_zero (a : V → ℕ) (x y : V → ℝ) : splitTerm a x y 0 = ∏ S, x S ^ a S := by
  simp [splitTerm]

theorem splitTerm_last (a : V → ℕ) (x y : V → ℝ) :
    splitTerm a x y (fun S => Fin.last (a S)) = ∏ S, y S ^ a S := by
  simp [splitTerm]

theorem splitTerm_mul (a : V → ℕ) (x y u v : V → ℝ) (b : ∀ S, Fin (a S + 1)) :
    splitTerm a (fun S => x S * u S) (fun S => y S * v S) b =
      splitTerm a x y b * ∏ S, u S ^ (a S - b S) * v S ^ (b S : ℕ) := by
  rw [splitTerm, splitTerm, ← prod_mul_distrib]
  exact prod_congr rfl fun S _ => by ring

variable [DecidableEq V]

/-- **The multivariate binomial theorem**: `∑_b split_b(x, y) = ∏_S (x_S + y_S)^{a_S}`. -/
theorem sum_splitTerm (a : V → ℕ) (x y : V → ℝ) :
    ∑ b, splitTerm a x y b = ∏ S, (x S + y S) ^ a S := by
  simp_rw [← sum_fin_choose_mul_pow]
  rw [Fintype.prod_sum]
  rfl

/-- **The partial derivative of the split** in the marked variable `z_S`:
`∑_b split_b(x, y) · b_S z_S^{b_S − 1} ∏_{T ≠ S} z_T^{b_T}
= a_S y_S (x_S + y_S z_S)^{a_S − 1} ∏_{T ≠ S} (x_T + y_T z_T)^{a_T}`. -/
theorem sum_splitTerm_mul_jacobianTerm (a : V → ℕ) (x y z : V → ℝ) (S : V) :
    ∑ b, splitTerm a x y b * ((b S : ℕ) * (z S ^ ((b S : ℕ) - 1) *
        ∏ T ∈ univ.erase S, z T ^ (b T : ℕ))) =
      a S * y S * (x S + y S * z S) ^ (a S - 1) *
        ∏ T ∈ univ.erase S, (x T + y T * z T) ^ a T := by
  set g : ∀ T, Fin (a T + 1) → ℝ := fun T j =>
    (if T = S then (j : ℝ) * z S ^ ((j : ℕ) - 1) else z T ^ (j : ℕ)) *
      (((a T).choose j : ℝ) * x T ^ (a T - j) * y T ^ (j : ℕ)) with hg
  have hterm : ∀ b : ∀ T, Fin (a T + 1), splitTerm a x y b * ((b S : ℕ) *
      (z S ^ ((b S : ℕ) - 1) * ∏ T ∈ univ.erase S, z T ^ (b T : ℕ))) = ∏ T, g T (b T) := by
    intro b
    have hite : ∏ T, (if T = S then ((b T : ℕ) : ℝ) * z S ^ ((b T : ℕ) - 1)
        else z T ^ (b T : ℕ)) = (b S : ℕ) * z S ^ ((b S : ℕ) - 1) *
          ∏ T ∈ univ.erase S, z T ^ (b T : ℕ) := by
      rw [← mul_prod_erase univ _ (mem_univ S), if_pos rfl,
        prod_congr rfl fun T hT => if_neg (ne_of_mem_erase hT)]
    rw [show ∏ T, g T (b T) = _ * splitTerm a x y b from prod_mul_distrib, hite]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ S)]
  congr 1
  · simp only [hg, if_true]
    exact sum_fin_natCast_mul_choose_mul_pow _ _ _ _
  · refine prod_congr rfl fun T hT => ?_
    simp only [hg, if_neg (ne_of_mem_erase hT)]
    rw [← sum_fin_choose_mul_pow]
    exact sum_congr rfl fun j _ => by ring

end Split

universe u v

variable {V : Type u} [Fintype V] (F : MonotonePolySystem.{u, v} V)

/-! ### The extinction and survival vectors -/

/-- The **extinction vector** `q`: the least solution read in real numbers. For a probabilistic
system it lies in `[0, 1]^V` and is the vector of extinction probabilities. JUNK VALUE: `0` at an
index where the least solution is infinite. -/
noncomputable def extinctionProb (R : V) : ℝ :=
  (F.leastSolution R).toReal

/-- The **survival vector** `𝟙 − q`, computed in `[0, ∞]` so that it is nonnegative for every
system; for a probabilistic system it is `1 − q` (`MonotonePolySystem.survivalProb_eq`). -/
noncomputable def survivalProb (R : V) : ℝ :=
  (1 - F.leastSolution R).toReal

theorem extinctionProb_nonneg (R : V) : 0 ≤ F.extinctionProb R :=
  ENNReal.toReal_nonneg

theorem survivalProb_nonneg (R : V) : 0 ≤ F.survivalProb R :=
  ENNReal.toReal_nonneg

theorem survivalProb_eq (hF : F.IsProbabilistic) (R : V) :
    F.survivalProb R = 1 - F.extinctionProb R := by
  rw [survivalProb, extinctionProb, ENNReal.toReal_sub_of_le (F.leastSolution_le_one hF R)
    ENNReal.one_ne_top, ENNReal.toReal_one]

theorem extinctionProb_le_one (hF : F.IsProbabilistic) (R : V) : F.extinctionProb R ≤ 1 := by
  have := F.survivalProb_nonneg R
  rw [F.survivalProb_eq hF] at this
  linarith

theorem leastSolution_ne_top (hF : F.IsProbabilistic) (R : V) : F.leastSolution R ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (F.leastSolution_le_one hF R)

/-- **`q` is a fixed point**: `𝔉(q) = q` in real arithmetic for a probabilistic system, `q` the
extinction vector. -/
theorem evalReal_extinctionProb (hF : F.IsProbabilistic) :
    F.evalReal F.extinctionProb = F.extinctionProb :=
  F.evalReal_toReal_leastSolution (F.leastSolution_ne_top hF)

/-! ### The dual system -/

/-- **Harris's dual system** `𝔉̂_R(s) = 𝔉_R(q ⊙ s) / q_R`: the same monomials as `𝔉`, the
monomial `c · Y^a` of `𝔉_R` carrying the coefficient `c · q^a / q_R`. For a probabilistic
system with `q > 0` it is probabilistic (`MonotonePolySystem.isProbabilistic_dual`); it is the
system classically read as the offspring generating function of the process conditioned on
extinction, a reading no statement of this file proves. JUNK VALUE: the coefficients of type `R` are
`0` where `q_R = 0`. -/
noncomputable def dual : MonotonePolySystem V where
  Monomial := F.Monomial
  monomialFintype := F.monomialFintype
  coeff R k := F.coeff R k * (∏ S, F.extinctionProb S ^ F.exponent R k S) / F.extinctionProb R
  coeff_nonneg R k := div_nonneg (mul_nonneg (F.coeff_nonneg R k)
    (prod_nonneg fun S _ => pow_nonneg (F.extinctionProb_nonneg S) _))
    (F.extinctionProb_nonneg R)
  exponent := F.exponent

/-- **The dual is `𝔉(q ⊙ s) / q`** at every real point. -/
theorem evalReal_dual (s : V → ℝ) :
    F.dual.evalReal s =
      fun R => F.evalReal (fun S => F.extinctionProb S * s S) R / F.extinctionProb R := by
  funext R
  simp only [evalReal, dual, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_pow, prod_mul_distrib]
  ring

/-- **The dual decomposition**: `𝔉(q ⊙ s) = q ⊙ 𝔉̂(s)` when the extinction vector `q` is positive at
every type. -/
theorem evalReal_extinctionProb_mul (hq : ∀ R, 0 < F.extinctionProb R) (s : V → ℝ) :
    F.evalReal (fun S => F.extinctionProb S * s S) =
      fun R => F.extinctionProb R * F.dual.evalReal s R := by
  funext R
  rw [evalReal_dual, mul_div_cancel₀ _ (hq R).ne']

/-- **The `n`-step dual decomposition**: `𝔉^n(q ⊙ s) = q ⊙ 𝔉̂^n(s)`, for an extinction vector `q`
positive at every type. -/
theorem iterate_evalReal_extinctionProb_mul (hq : ∀ R, 0 < F.extinctionProb R) (n : ℕ)
    (s : V → ℝ) :
    (F.evalReal)^[n] (fun S => F.extinctionProb S * s S) =
      fun R => F.extinctionProb R * (F.dual.evalReal)^[n] s R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      F.evalReal_extinctionProb_mul hq]

/-- **The iterates of the dual are conjugate to those of `𝔉`**: `𝔉̂^n(s) = 𝔉^n(q ⊙ s) ⊘ q` when the
extinction vector `q` is positive at every type. -/
theorem iterate_evalReal_dual (hq : ∀ R, 0 < F.extinctionProb R) (n : ℕ) (s : V → ℝ) :
    (F.dual.evalReal)^[n] s =
      fun R => (F.evalReal)^[n] (fun S => F.extinctionProb S * s S) R / F.extinctionProb R := by
  rw [F.iterate_evalReal_extinctionProb_mul hq]
  funext R
  rw [mul_div_cancel_left₀ _ (hq R).ne']

/-- **The dual is probabilistic** when the system is probabilistic and its extinction vector `q` is
positive at every type. -/
theorem isProbabilistic_dual (hF : F.IsProbabilistic) (hq : ∀ R, 0 < F.extinctionProb R) :
    F.dual.IsProbabilistic := by
  have h := F.evalReal_dual 1
  simp only [Pi.one_apply, mul_one] at h
  rw [IsProbabilistic, h]
  funext R
  rw [show (fun S => F.extinctionProb S) = F.extinctionProb from rfl,
    F.evalReal_extinctionProb hF, Pi.one_apply, div_self (hq R).ne']

/-- **Every variable dies out under the dual**: its least solution is `𝟙` when the system is
probabilistic and its extinction vector `q` is positive at every type. -/
theorem leastSolution_dual (hF : F.IsProbabilistic) (hq : ∀ R, 0 < F.extinctionProb R) :
    F.dual.leastSolution = 1 := by
  have hD := F.isProbabilistic_dual hF hq
  have hfin := F.dual.leastSolution_ne_top hD
  set z : V → ℝ := fun R => (F.dual.leastSolution R).toReal with hz
  have hz0 : ∀ R, 0 ≤ z R := fun R => ENNReal.toReal_nonneg
  have hzfix : F.dual.evalReal z = z := F.dual.evalReal_toReal_leastSolution hfin
  -- `q ⊙ z` solves `𝔉`, so it lies above `q`
  have hsol : ∀ R, F.evalReal (fun S => F.extinctionProb S * z S) R ≤
      F.extinctionProb R * z R := fun R => by
    rw [F.evalReal_extinctionProb_mul hq, hzfix]
  have hle := (F.isLeast_toReal_leastSolution (F.leastSolution_ne_top hF)).2
    ⟨fun S => mul_nonneg (F.extinctionProb_nonneg S) (hz0 S), hsol⟩
  funext R
  have h1 : 1 ≤ z R := by
    have := hle R
    simp only at this
    change F.extinctionProb R ≤ F.extinctionProb R * z R at this
    nlinarith [hq R]
  have h2 : F.dual.leastSolution R ≤ 1 := F.dual.leastSolution_le_one hD R
  refine le_antisymm h2 ?_
  rw [← ENNReal.ofReal_toReal (hfin R), Pi.one_apply, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h1

section Jacobian

variable [DecidableEq V]

/-- **The chain rule for the dual**: `𝔉̂′(z) = D_q⁻¹ 𝔉′(q ⊙ z) D_q`. Here `q` is the extinction
vector. -/
theorem jacobian_dual (z : V → ℝ) :
    F.dual.jacobian z =
      (F.jacobian fun S => F.extinctionProb S * z S).diagConj F.extinctionProb := by
  ext R S
  rw [Matrix.diagConj_apply, jacobian_apply, jacobian_apply, sum_mul, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [dual]
  rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
  · simp [h0]
  · rw [← mul_prod_erase univ (fun T => F.extinctionProb T ^ F.exponent R k T) (mem_univ S),
      ← pow_sub_one_mul h0.ne']
    simp_rw [mul_pow, prod_mul_distrib]
    ring

/-- **The mean matrix of the dual** is `D_q⁻¹ 𝔉′(q) D_q`. Here `q` is the extinction vector. -/
theorem meanMatrix_dual :
    F.dual.meanMatrix = (F.jacobian F.extinctionProb).diagConj F.extinctionProb := by
  rw [← jacobian_one, jacobian_dual]
  simp only [Pi.one_apply, mul_one]

/-- The dual has the spectral radius of `𝔉′(q)` when `q > 0`. Here `q` is the extinction vector. -/
theorem spectralRadius_meanMatrix_dual (hq : ∀ R, 0 < F.extinctionProb R) :
    spectralRadius ℂ (F.dual.meanMatrix.map Complex.ofReal) =
      spectralRadius ℂ ((F.jacobian F.extinctionProb).map Complex.ofReal) := by
  rw [meanMatrix_dual, Matrix.spectralRadius_diagConj _ hq]

/-- **`ρ(𝔉′(q)) ≤ 1`** for a probabilistic system with `q > 0`. Here `q` is the extinction vector.
-/
theorem spectralRadius_jacobian_extinctionProb_le_one (hF : F.IsProbabilistic)
    (hq : ∀ R, 0 < F.extinctionProb R) :
    spectralRadius ℂ ((F.jacobian F.extinctionProb).map Complex.ofReal) ≤ 1 := by
  have h := F.spectralRadius_jacobian_blockOn_le_one (y := F.extinctionProb)
    F.extinctionProb_nonneg (fun S => ENNReal.ofReal_toReal_le) (C := Set.univ)
    (fun S _ => hq S) (fun R _ => F.leastSolution_ne_top hF R)
  rwa [Matrix.blockOn_univ] at h

/-- The factor of a Jacobian entry at `0`: `∑_S a_S 0^{a_S − 1} ∏_{T ≠ S} 0^{a_T}` is `1` on a
linear monomial (`∑ a = 1`) and `0` otherwise. -/
theorem sum_natCast_mul_zero_pow_mul_prod (a : V → ℕ) :
    ∑ S, (a S : ℝ) * ((0 : ℝ) ^ (a S - 1) * ∏ T ∈ univ.erase S, (0 : ℝ) ^ a T) =
      if ∑ S, a S = 1 then 1 else 0 := by
  have hsupp : ∀ S, (a S : ℝ) * ((0 : ℝ) ^ (a S - 1) * ∏ T ∈ univ.erase S, (0 : ℝ) ^ a T) ≠ 0 →
      a S = 1 ∧ ∀ T ∈ univ.erase S, a T = 0 := by
    intro S hS
    simp only [ne_eq, mul_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', true_and,
      prod_eq_zero_iff, not_or, not_and, not_not, not_exists] at hS
    obtain ⟨h1, h2, h3⟩ := hS
    exact ⟨by omega, fun T hT => h3 T hT⟩
  have hsum : ∀ S, a S = 1 → (∀ T ∈ univ.erase S, a T = 0) → ∑ T, a T = 1 := by
    intro S h1 h0
    rw [← add_sum_erase univ _ (mem_univ S), sum_eq_zero h0, h1, add_zero]
  split_ifs with h
  · obtain ⟨S, hS⟩ : ∃ S, a S ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at h
    have hS1 : a S = 1 := by
      have := single_le_sum (fun T _ => Nat.zero_le (a T)) (mem_univ S)
      omega
    have hT : ∀ T ∈ univ.erase S, a T = 0 := by
      intro T hT
      have := add_le_sum (f := a) (fun T _ => Nat.zero_le _) (mem_univ S) (mem_univ T)
        (ne_of_mem_erase hT).symm
      omega
    rw [sum_eq_single S (fun T _ hTS => by
      rw [hT T (mem_erase.2 ⟨hTS, mem_univ T⟩), Nat.cast_zero, zero_mul])
      fun h => absurd (mem_univ S) h]
    rw [hS1, prod_congr rfl fun T hT' => by rw [hT T hT']]
    simp
  · exact sum_eq_zero fun S _ => by
      by_contra hc
      obtain ⟨h1, h0⟩ := hsupp S hc
      exact h (hsum S h1 h0)

/-- **The Jacobian at `0` is the linear part of the system**: the row sum `∑_S 𝔉′(0)(R, S)` is
the total coefficient of the monomials of `𝔉_R` of degree exactly one. -/
theorem sum_jacobian_zero (R : V) :
    ∑ S, F.jacobian 0 R S =
      ∑ k, if ∑ S, F.exponent R k S = 1 then F.coeff R k else 0 := by
  simp only [jacobian_apply, Pi.zero_apply]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sum_natCast_mul_zero_pow_mul_prod]
  split_ifs <;> simp

/-! ### The backbone system -/

/-- **Harris's backbone system** `𝔉̃_R(s) = (𝔉_R(q + (𝟙 − q) ⊙ s) − q_R) / (1 − q_R)`, as a
coefficient table: a monomial `c · Y^a` of `𝔉_R` splits into the monomials `s^b`, `b ≤ a`
(`b_S` of the `a_S` children of type `S` survive), with coefficient
`c · ∏_S C(a_S, b_S) q_S^{a_S − b_S} (1 − q_S)^{b_S} / (1 − q_R)`, and the constant term
`b = 0` is dropped. Here `1 − q` is `MonotonePolySystem.survivalProb`. For a probabilistic
system with `q < 𝟙` it is probabilistic (`MonotonePolySystem.isProbabilistic_backbone`); it is
the system classically read as the offspring generating function of the individuals with an
infinite line of descent, a reading no statement of this file proves. JUNK VALUE: the coefficients
of type `R` are `0` where `1 - q_R = 0`. -/
noncomputable def backbone : MonotonePolySystem.{u, max u v} V where
  Monomial R := Σ k : F.Monomial R, ∀ S, Fin (F.exponent R k S + 1)
  monomialFintype _ := inferInstance
  coeff R kb := if kb.2 = 0 then 0 else
    F.coeff R kb.1 * splitTerm (F.exponent R kb.1) F.extinctionProb F.survivalProb kb.2 /
      F.survivalProb R
  coeff_nonneg R kb := by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (F.coeff_nonneg R kb.1) (splitTerm_nonneg _
        F.extinctionProb_nonneg F.survivalProb_nonneg _)) (F.survivalProb_nonneg R)
  exponent _ kb S := kb.2 S

theorem backbone_coeff (R : V) (k : F.Monomial R) (b : ∀ S, Fin (F.exponent R k S + 1)) :
    F.backbone.coeff R ⟨k, b⟩ = if b = 0 then 0 else
      F.coeff R k * splitTerm (F.exponent R k) F.extinctionProb F.survivalProb b /
        F.survivalProb R :=
  rfl

/-- **The doomed and surviving children of a backbone individual**: the coefficient of the monomial
`(k, b)` of `𝔉̃_R` times `u^{a − b} v^b` (the `a − b` doomed children marked by `u`, the `b`
surviving children by `v`), summed, is `(𝔉_R(q ⊙ u + p ⊙ v) − 𝔉_R(q ⊙ u)) / p_R`, `p` the survival
vector and `q` the extinction vector. -/
theorem sum_backbone_coeff_mul_prod (u v : V → ℝ) (R : V) :
    ∑ kb : F.backbone.Monomial R, F.backbone.coeff R kb *
        ∏ S, u S ^ (F.exponent R kb.1 S - kb.2 S) * v S ^ (kb.2 S : ℕ) =
      (F.evalReal (fun S => F.extinctionProb S * u S + F.survivalProb S * v S) R -
        F.evalReal (fun S => F.extinctionProb S * u S) R) / F.survivalProb R := by
  change ∑ kb : Σ k : F.Monomial R, ∀ S, Fin (F.exponent R k S + 1), _ = _
  rw [Fintype.sum_sigma, evalReal, evalReal, ← sum_sub_distrib, sum_div]
  refine sum_congr rfl fun k _ => ?_
  have key : ∀ b : ∀ S, Fin (F.exponent R k S + 1), F.backbone.coeff R ⟨k, b⟩ *
      ∏ S, u S ^ (F.exponent R k S - b S) * v S ^ (b S : ℕ) =
        F.coeff R k / F.survivalProb R * splitTerm (F.exponent R k)
          (fun S => F.extinctionProb S * u S) (fun S => F.survivalProb S * v S) b -
        if b = 0 then F.coeff R k / F.survivalProb R * splitTerm (F.exponent R k)
          (fun S => F.extinctionProb S * u S) (fun S => F.survivalProb S * v S) 0 else 0 := by
    intro b
    rw [backbone_coeff, splitTerm_mul]
    split_ifs with hb
    · subst hb; rw [splitTerm_mul]; ring
    · ring
  rw [sum_congr rfl fun b _ => key b, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _),
    ← mul_sum, sum_splitTerm, splitTerm_zero]
  ring

/-- **The backbone has no constant term**: `𝔉̃(0) = 0`. -/
theorem evalReal_backbone_zero : F.backbone.evalReal 0 = 0 := by
  funext R
  refine sum_eq_zero fun kb _ => ?_
  obtain ⟨k, b⟩ := kb
  by_cases hb : b = 0
  · rw [backbone_coeff, if_pos hb, zero_mul]
  · obtain ⟨S, hS⟩ := Function.ne_iff.1 hb
    refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ S) ?_)
    simp only [Pi.zero_apply]
    exact zero_pow fun h => hS (Fin.ext h)

/-- **Nothing dies out under the backbone**: its least solution is `0`. -/
theorem leastSolution_backbone : F.backbone.leastSolution = 0 := by
  have h : F.backbone.eval 0 = 0 := by
    have := F.backbone.eval_ofReal (y := 0) fun _ => le_rfl
    simp only [Pi.zero_apply, ENNReal.ofReal_zero, evalReal_backbone_zero] at this
    exact this
  exact le_antisymm (F.backbone.leastSolution_le_of_eval_le h.le) fun _ => bot_le

/-- **The backbone is `(𝔉(q + (𝟙 − q) ⊙ s) − q) ⊘ (𝟙 − q)`** at every real point, for a
probabilistic system, `q` its extinction vector. -/
theorem evalReal_backbone (hF : F.IsProbabilistic) (s : V → ℝ) :
    F.backbone.evalReal s = fun R =>
      (F.evalReal (fun S => F.extinctionProb S + (1 - F.extinctionProb S) * s S) R -
        F.extinctionProb R) / (1 - F.extinctionProb R) := by
  funext R
  have h := F.sum_backbone_coeff_mul_prod 1 s R
  simp only [Pi.one_apply, one_pow, one_mul, mul_one] at h
  rw [show (fun S => F.extinctionProb S) = F.extinctionProb from rfl,
    F.evalReal_extinctionProb hF] at h
  simp only [F.survivalProb_eq hF] at h
  exact h

/-- **The backbone is probabilistic** when the system is probabilistic and its extinction vector `q`
is below one at every type. -/
theorem isProbabilistic_backbone (hF : F.IsProbabilistic) (hq : ∀ R, F.extinctionProb R < 1) :
    F.backbone.IsProbabilistic := by
  rw [IsProbabilistic, F.evalReal_backbone hF]
  funext R
  simp only [Pi.one_apply, mul_one, add_sub_cancel]
  rw [show (fun _ : V => (1 : ℝ)) = 1 from rfl, hF, Pi.one_apply,
    div_self (sub_ne_zero.2 (hq R).ne')]

/-- **The backbone decomposition**: `𝔉(q + (𝟙 − q) ⊙ s) = q + (𝟙 − q) ⊙ 𝔉̃(s)`. Here the system is
probabilistic and its extinction vector `q` is below one at every type. -/
theorem evalReal_extinctionProb_add_mul (hF : F.IsProbabilistic)
    (hq : ∀ R, F.extinctionProb R < 1) (s : V → ℝ) :
    F.evalReal (fun S => F.extinctionProb S + (1 - F.extinctionProb S) * s S) =
      fun R => F.extinctionProb R + (1 - F.extinctionProb R) * F.backbone.evalReal s R := by
  funext R
  rw [F.evalReal_backbone hF, mul_div_cancel₀ _ (sub_ne_zero.2 (hq R).ne')]
  ring

/-- **The `n`-step backbone decomposition**: `𝔉^n(q + (𝟙 − q) ⊙ s) = q + (𝟙 − q) ⊙ 𝔉̃^n(s)`. Here
the system is probabilistic and its extinction vector `q` is below one at every type. -/
theorem iterate_evalReal_extinctionProb_add_mul (hF : F.IsProbabilistic)
    (hq : ∀ R, F.extinctionProb R < 1) (n : ℕ) (s : V → ℝ) :
    (F.evalReal)^[n] (fun S => F.extinctionProb S + (1 - F.extinctionProb S) * s S) =
      fun R => F.extinctionProb R + (1 - F.extinctionProb R) *
        (F.backbone.evalReal)^[n] s R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      F.evalReal_extinctionProb_add_mul hF hq]

/-- **The iterates of the backbone**: `𝔉̃^n(s) = (𝔉^n(q + (𝟙 − q) ⊙ s) − q) ⊘ (𝟙 − q)`. Here the
system is probabilistic and its extinction vector `q` is below one at every type. -/
theorem iterate_evalReal_backbone (hF : F.IsProbabilistic) (hq : ∀ R, F.extinctionProb R < 1)
    (n : ℕ) (s : V → ℝ) :
    (F.backbone.evalReal)^[n] s = fun R =>
      ((F.evalReal)^[n] (fun S => F.extinctionProb S + (1 - F.extinctionProb S) * s S) R -
        F.extinctionProb R) / (1 - F.extinctionProb R) := by
  rw [F.iterate_evalReal_extinctionProb_add_mul hF hq]
  funext R
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.2 (hq R).ne')]

/-- **The chain rule for the backbone**: `𝔉̃′(z) = D_p⁻¹ 𝔉′(q + p ⊙ z) D_p` with `p` the survival
vector and `q` the extinction vector. -/
theorem jacobian_backbone (z : V → ℝ) :
    F.backbone.jacobian z =
      (F.jacobian fun S => F.extinctionProb S + F.survivalProb S * z S).diagConj
        F.survivalProb := by
  ext R S
  rw [Matrix.diagConj_apply, jacobian_apply, jacobian_apply, sum_mul, sum_div]
  change ∑ kb : Σ k : F.Monomial R, ∀ S, Fin (F.exponent R k S + 1), _ = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  have key : ∀ b : ∀ S, Fin (F.exponent R k S + 1), F.backbone.coeff R ⟨k, b⟩ *
      (((b S : ℕ) : ℝ) * (z S ^ ((b S : ℕ) - 1) * ∏ T ∈ univ.erase S, z T ^ (b T : ℕ))) =
        F.coeff R k / F.survivalProb R *
          (splitTerm (F.exponent R k) F.extinctionProb F.survivalProb b *
            (((b S : ℕ) : ℝ) * (z S ^ ((b S : ℕ) - 1) *
              ∏ T ∈ univ.erase S, z T ^ (b T : ℕ)))) := by
    intro b
    rw [backbone_coeff]
    split_ifs with hb
    · subst hb; simp
    · ring
  change ∑ b, F.backbone.coeff R ⟨k, b⟩ * (((b S : ℕ) : ℝ) * (z S ^ ((b S : ℕ) - 1) *
    ∏ T ∈ univ.erase S, z T ^ (b T : ℕ))) = _
  simp_rw [key]
  rw [← mul_sum, sum_splitTerm_mul_jacobianTerm]
  ring

/-- **The mean matrix of the backbone** is `D_{𝟙−q}⁻¹ 𝔉′(𝟙) D_{𝟙−q}`, for a probabilistic system,
`q` its extinction vector. -/
theorem meanMatrix_backbone (hF : F.IsProbabilistic) :
    F.backbone.meanMatrix = F.meanMatrix.diagConj fun S => 1 - F.extinctionProb S := by
  rw [← jacobian_one, jacobian_backbone, ← jacobian_one]
  have h1 : (fun S => F.extinctionProb S + F.survivalProb S * (1 : V → ℝ) S) = 1 := by
    funext S
    rw [F.survivalProb_eq hF]
    simp
  rw [h1]
  congr 1
  funext S
  exact F.survivalProb_eq hF S

/-- **The backbone's linear part**: `𝔉̃′(0) = D_{𝟙−q}⁻¹ 𝔉′(q) D_{𝟙−q}`, for a probabilistic system:
the Jacobian of `𝔉` at `q` is conjugate to the one-child part of the backbone. Here `q` is the
extinction vector. -/
theorem jacobian_backbone_zero (hF : F.IsProbabilistic) :
    F.backbone.jacobian 0 =
      (F.jacobian F.extinctionProb).diagConj fun S => 1 - F.extinctionProb S := by
  rw [jacobian_backbone]
  simp only [Pi.zero_apply, mul_zero, add_zero]
  congr 1
  funext S
  exact F.survivalProb_eq hF S

/-- The backbone has the spectral radius of the mean matrix `𝔉′(𝟙)` when the system is probabilistic
and its extinction vector `q` is below one at every type. -/
theorem spectralRadius_meanMatrix_backbone (hF : F.IsProbabilistic)
    (hq : ∀ R, F.extinctionProb R < 1) :
    spectralRadius ℂ (F.backbone.meanMatrix.map Complex.ofReal) =
      spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) := by
  rw [F.meanMatrix_backbone hF, Matrix.spectralRadius_diagConj _ fun R => sub_pos.2 (hq R)]

/-! ### The split into doomed and surviving children -/

/-- **The split of `𝔉` along two marks**: summing `c · split_b(x, y) · u^{a − b} v^b` over the
pairs (offspring monomial `k` with coefficient `c` and exponent `a`, marked choice `b ≤ a`)
gives `𝔉(x ⊙ u + y ⊙ v)`. -/
theorem sum_coeff_mul_splitTerm_mul_prod (x y u v : V → ℝ) (R : V) :
    ∑ k, ∑ b, F.coeff R k * splitTerm (F.exponent R k) x y b *
        ∏ S, u S ^ (F.exponent R k S - b S) * v S ^ (b S : ℕ) =
      F.evalReal (fun S => x S * u S + y S * v S) R := by
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_assoc, ← mul_sum, ← splitTerm_mul, sum_splitTerm]

omit [DecidableEq V] in
/-- **The (doomed, surviving) children of an individual**: for a probabilistic system, the masses
`c · ∏_S C(a_S, b_S) q_S^{a_S − b_S} (1 − q_S)^{b_S}` on the pairs (offspring monomial, choice `b`
of surviving children) are nonnegative. Here `q` is the extinction vector. -/
theorem coeff_mul_splitTerm_nonneg (hF : F.IsProbabilistic) (R : V) (k : F.Monomial R)
    (b : ∀ S, Fin (F.exponent R k S + 1)) :
    0 ≤ F.coeff R k *
      splitTerm (F.exponent R k) F.extinctionProb (fun S => 1 - F.extinctionProb S) b :=
  mul_nonneg (F.coeff_nonneg R k) (splitTerm_nonneg _ F.extinctionProb_nonneg
    (fun S => sub_nonneg.2 (F.extinctionProb_le_one hF S)) b)

/-- **The (doomed, surviving) children of an individual**: the masses of
`MonotonePolySystem.coeff_mul_splitTerm_nonneg` sum to one, for a probabilistic system; their
generating function in the marks `u` (doomed) and `v` (surviving) is `𝔉(q ⊙ u + (𝟙 − q) ⊙ v)`
(`MonotonePolySystem.sum_coeff_mul_splitTerm_mul_prod`). Here `q` is the extinction vector. -/
theorem sum_coeff_mul_splitTerm (hF : F.IsProbabilistic) (R : V) :
    ∑ k, ∑ b, F.coeff R k *
      splitTerm (F.exponent R k) F.extinctionProb (fun S => 1 - F.extinctionProb S) b = 1 := by
  have h := F.sum_coeff_mul_splitTerm_mul_prod F.extinctionProb
    (fun S => 1 - F.extinctionProb S) 1 1 R
  simp only [Pi.one_apply, one_pow, mul_one, prod_const_one, add_sub_cancel] at h
  rw [h, show (fun _ : V => (1 : ℝ)) = 1 from rfl, hF, Pi.one_apply]

/-! ### Harris's theorem: the dual is subcritical -/

/-- At a positive point the Jacobian has the positive pattern of the mean matrix. -/
theorem jacobian_pos_iff {y : V → ℝ} (hy : ∀ S, 0 < y S) (R S : V) :
    0 < F.jacobian y R S ↔ 0 < F.meanMatrix R S := by
  rw [meanMatrix_pos_iff, jacobian_apply, sum_pos_iff_of_nonneg fun k _ =>
    mul_nonneg (F.coeff_nonneg R k) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (pow_nonneg (hy S).le _) (prod_nonneg fun T _ => pow_nonneg (hy T).le _)))]
  simp only [mem_univ, true_and]
  refine exists_congr fun k => ⟨fun h => ?_, fun ⟨hc, he⟩ => ?_⟩
  · have hc := F.coeff_nonneg R k
    refine ⟨lt_of_le_of_ne hc fun h0 => by simp [← h0] at h, ?_⟩
    rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
    · simp [h0] at h
    · exact h0
  · exact mul_pos hc (mul_pos (Nat.cast_pos.2 he) (mul_pos (pow_pos (hy S) _)
      (prod_pos fun T _ => pow_pos (hy T) _)))

/-- **At a positive point the Jacobian of an irreducible system is irreducible.** -/
theorem isIrreducible_jacobian {y : V → ℝ} (hy : ∀ S, 0 < y S)
    (h : F.meanMatrix.IsIrreducible) : (F.jacobian y).IsIrreducible := by
  have hQ : Matrix.toQuiver (F.jacobian y) = Matrix.toQuiver F.meanMatrix := by
    unfold Matrix.toQuiver
    congr 1
    funext i j
    rw [propext (F.jacobian_pos_iff hy i j)]
  refine ⟨F.jacobian_nonneg fun S => (hy S).le, ?_⟩
  rw [hQ]
  exact h.connected

/-- A system whose monomials of positive coefficient all have degree at most one is affine: its
Jacobian is the mean matrix at every point. -/
theorem jacobian_eq_meanMatrix_of_sum_exponent_le_one
    (h : ∀ R k, 0 < F.coeff R k → ∑ S, F.exponent R k S ≤ 1) (y : V → ℝ) :
    F.jacobian y = F.meanMatrix := by
  ext R S
  rw [jacobian_apply, meanMatrix, Matrix.of_apply]
  refine sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with hc | hc
  · rw [← hc, zero_mul, zero_mul]
  rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
  · simp [h0]
  have hk := h R k hc
  have hS : F.exponent R k S = 1 := by
    have := single_le_sum (fun T _ => Nat.zero_le (F.exponent R k T)) (mem_univ S)
    omega
  have hT : ∀ T ∈ univ.erase S, F.exponent R k T = 0 := fun T hT => by
    have := add_le_sum (f := F.exponent R k) (fun T _ => Nat.zero_le _) (mem_univ S)
      (mem_univ T) (ne_of_mem_erase hT).symm
    omega
  rw [hS, prod_congr rfl fun T hT' => by rw [hT T hT']]
  simp

/-- **Harris's theorem: `ρ(𝔉′(q)) < 1`** for a probabilistic system with an irreducible mean matrix
of spectral radius above one and `0 < q < 𝟙` at every type, `q` the extinction vector: the dual of a
supercritical irreducible process is subcritical. Proved through the backbone, whose one-child part
`𝔉̃′(0) = D_{𝟙−q}⁻¹ 𝔉′(q) D_{𝟙−q}` has row sums at most one, below one at a type with a monomial of
degree at least two. -/
theorem spectralRadius_jacobian_extinctionProb_lt_one (hF : F.IsProbabilistic)
    (hirr : F.meanMatrix.IsIrreducible) (hq0 : ∀ R, 0 < F.extinctionProb R)
    (hq1 : ∀ R, F.extinctionProb R < 1)
    (hρ : 1 < spectralRadius ℂ (F.meanMatrix.map Complex.ofReal)) :
    spectralRadius ℂ ((F.jacobian F.extinctionProb).map Complex.ofReal) < 1 := by
  have hp : ∀ R, 0 < 1 - F.extinctionProb R := fun R => sub_pos.2 (hq1 R)
  -- a monomial of degree at least two: otherwise `𝔉′(q) = 𝔉′(𝟙)`
  obtain ⟨R₀, k₀, hc₀, hdeg⟩ : ∃ R k, 0 < F.coeff R k ∧ 2 ≤ ∑ S, F.exponent R k S := by
    by_contra hcon
    push Not at hcon
    have hJ := F.jacobian_eq_meanMatrix_of_sum_exponent_le_one
      (fun R k hc => Nat.lt_succ_iff.1 (hcon R k hc)) F.extinctionProb
    have hle := F.spectralRadius_jacobian_extinctionProb_le_one hF hq0
    rw [hJ] at hle
    exact absurd hρ (not_lt.2 hle)
  have hne : Nonempty V := ⟨R₀⟩
  have hAeq := F.jacobian_backbone_zero hF
  have hA0 : ∀ i j, 0 ≤ F.backbone.jacobian 0 i j :=
    F.backbone.jacobian_nonneg fun _ => le_rfl
  have hBsum := F.backbone.isProbabilistic_iff.1 (F.isProbabilistic_backbone hF hq1)
  have hrow : ∀ R, ∑ S, F.backbone.jacobian 0 R S ≤ 1 := fun R => by
    rw [sum_jacobian_zero, ← hBsum R]
    exact sum_le_sum fun kb _ => by
      split_ifs
      · exact le_rfl
      · exact F.backbone.coeff_nonneg R kb
  have hstrict : ∑ S, F.backbone.jacobian 0 R₀ S < 1 := by
    rw [sum_jacobian_zero, ← hBsum R₀]
    refine sum_lt_sum (fun kb _ => ?_) ⟨⟨k₀, fun S => Fin.last _⟩, mem_univ _, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact F.backbone.coeff_nonneg R₀ kb
    · have hexp : ∑ S, F.backbone.exponent R₀ ⟨k₀, fun S => Fin.last _⟩ S =
          ∑ S, F.exponent R₀ k₀ S := by
        simp [backbone]
      have hlast : (fun S => Fin.last (F.exponent R₀ k₀ S)) ≠ 0 := by
        intro h0
        have : ∀ S, F.exponent R₀ k₀ S = 0 := fun S => by
          simpa using congrArg Fin.val (congrFun h0 S)
        simp [this] at hdeg
      rw [if_neg (by omega), backbone_coeff, if_neg hlast, splitTerm_last]
      have hps : ∀ S, 0 < F.survivalProb S := fun S => by
        rw [F.survivalProb_eq hF]; exact hp S
      exact div_pos (mul_pos hc₀ (prod_pos fun S _ => pow_pos (hps S) _)) (hps R₀)
  have hreach : ∀ i, ∃ j k, 0 < (F.backbone.jacobian 0 ^ k) i j ∧
      ∑ l, F.backbone.jacobian 0 j l < 1 := fun i => by
    obtain ⟨k, hk⟩ := (F.isIrreducible_jacobian hq0 hirr).exists_pow_pos i R₀
    refine ⟨R₀, k, ?_, hstrict⟩
    rw [hAeq, Matrix.diagConj_pow _ hp, Matrix.diagConj_apply]
    exact div_pos (mul_pos hk (hp R₀)) (hp i)
  have hlt := Matrix.spectralRadius_lt_one_of_rowSum_le_of_reach hA0 hrow hreach
  rwa [hAeq, Matrix.spectralRadius_diagConj _ hp] at hlt

/-- **The dual is subcritical or critical**: `ρ(𝔉̂′(𝟙)) ≤ 1` when the system is probabilistic and
its extinction vector `q` is positive at every type. -/
theorem spectralRadius_meanMatrix_dual_le_one (hF : F.IsProbabilistic)
    (hq : ∀ R, 0 < F.extinctionProb R) :
    spectralRadius ℂ (F.dual.meanMatrix.map Complex.ofReal) ≤ 1 := by
  rw [F.spectralRadius_meanMatrix_dual hq]
  exact F.spectralRadius_jacobian_extinctionProb_le_one hF hq

/-- **The dual of a supercritical irreducible system is subcritical**: `ρ(𝔉̂′(𝟙)) < 1` when
`0 < q < 𝟙`. Here the system is probabilistic and `q` is its extinction vector. -/
theorem spectralRadius_meanMatrix_dual_lt_one (hF : F.IsProbabilistic)
    (hirr : F.meanMatrix.IsIrreducible) (hq0 : ∀ R, 0 < F.extinctionProb R)
    (hq1 : ∀ R, F.extinctionProb R < 1)
    (hρ : 1 < spectralRadius ℂ (F.meanMatrix.map Complex.ofReal)) :
    spectralRadius ℂ (F.dual.meanMatrix.map Complex.ofReal) < 1 := by
  rw [F.spectralRadius_meanMatrix_dual hq0]
  exact F.spectralRadius_jacobian_extinctionProb_lt_one hF hirr hq0 hq1 hρ

end Jacobian

end MonotonePolySystem
