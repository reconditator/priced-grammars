/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.HarrisBackbone
public import PricedGrammars.Classical.SingularityAnalysis.TreeSystemFunction
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.PolynomialSystem.MarkedSeries

/-!
# The sizes of a probabilistic polynomial system

Let `𝔉` be a monotone polynomial system on a finite set `V` of variables, `M` its mean matrix,
`a_n(R)` the coefficients of its tree function and `q` its extinction vector. The sizes of `R` are
the `n` with `a_n(R) > 0`. This module proves the total mass of the coefficients, the one-step
description of the sizes, that `𝔉_R` depends only on the variables `S` with `M R S > 0`, and what
finishing gives.

## Main definitions

* `MonotonePolySystem.Slot` — the slots of a monomial: its factors, one by one.
* `MonotonePolySystem.sizes` — the sizes of a variable.

## Main results

* `MonotonePolySystem.sizeSeries_eq_and_mem` — for a probabilistic system the size series on
  `[0, 1]` solves `f = x 𝔉(f)` and takes values in `[0, 1]`.
* `MonotonePolySystem.tsum_treeCoeff_eq_extinctionProb` — for a probabilistic system,
  `Σ_n a_n(R) = q_R`.
* `MonotonePolySystem.mem_sizes_iff` — the sizes of `R`, read at the first monomial.
* `MonotonePolySystem.tsum_treeCoeff_eq_one`, `MonotonePolySystem.sizes_nonempty` — in a system that
  finishes (`leastSolution = 1`) the coefficients sum to one and every variable has a size.
* `Polynomial.coeff_prod_pos_iff_exists` — the positive coefficients of a product of polynomials
  with nonnegative coefficients.

## Modeling decisions

* "The system finishes" is `F.leastSolution = 1` in `[0, ∞]^V`; such a system is probabilistic
  (`MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one`).
* A monomial is positive when its coefficient is positive; two monomials with the same exponents are
  kept apart, and so are two factors of one monomial in the same variable (`Slot`).
* `sizes` is the set of the `n` with `0 < F.treeCoeff R n`.

## Scope

* The mass of the coefficients is computed for a probabilistic system only;
  `MonotonePolySystem.mem_sizes_iff` needs no hypothesis.
* No communicating class of the mean matrix is considered here.

## Tags

polynomial system, tree function, extinction probability, size series
-/

@[expose] public section

open Matrix

noncomputable section

namespace Polynomial

/-- A coefficient of a product of polynomials with nonnegative coefficients is positive exactly
when the index splits into indices of positive coefficients of the factors. -/
theorem coeff_prod_pos_iff_exists {ι : Type*} (s : Finset ι) {p : ι → Polynomial ℝ}
    (hp : ∀ i n, 0 ≤ (p i).coeff n) (n : ℕ) :
    0 < (∏ i ∈ s, p i).coeff n ↔
      ∃ m : ι → ℕ, (∀ i ∈ s, 0 < (p i).coeff (m i)) ∧ n = ∑ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    constructor
    · intro h
      refine ⟨0, by simp, ?_⟩
      by_contra hne
      simp_all
    · rintro ⟨m, -, hn⟩
      simp_all
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, coeff_mul, Finset.sum_pos_iff_of_nonneg fun x _ =>
      mul_nonneg (hp i x.1) (coeff_prod_nonneg s (fun j _ => hp j) x.2)]
    constructor
    · rintro ⟨x, hx, hpos⟩
      obtain ⟨m, hm, hsum⟩ :=
        (ih x.2).1 (pos_of_mul_pos_right hpos (hp i x.1))
      have hne : ∀ j ∈ s, j ≠ i := fun j hj h => hi (h ▸ hj)
      refine ⟨Function.update m i x.1, fun j hj => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simpa using pos_of_mul_pos_left hpos (coeff_prod_nonneg s (fun j _ => hp j) x.2)
        · simpa [hne j hj] using hm j hj
      · rw [Finset.sum_insert hi, Function.update_self,
          Finset.sum_congr rfl fun j hj => Function.update_of_ne (hne j hj) _ _, ← hsum,
          Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    · rintro ⟨m, hm, hn⟩
      refine ⟨(m i, ∑ j ∈ s, m j), ?_, mul_pos (hm i (Finset.mem_insert_self i s)) ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal, hn, Finset.sum_insert hi]
      · exact (ih _).2 ⟨m, fun j hj => hm j (Finset.mem_insert_of_mem hj), rfl⟩

end Polynomial

namespace MonotonePolySystem

universe u v

variable {V : Type u} (F : MonotonePolySystem.{u, v} V)

/-- The **slots** of a monomial `k` of the coordinate `R`: a variable `S` and one of the
`F.exponent R k S` factors of `k` in `S`. The variable of the slot `z` is `z.1`. -/
abbrev Slot (R : V) (k : F.Monomial R) : Type u := Σ S : V, Fin (F.exponent R k S)

variable [Fintype V]

/-- The **sizes** of `R`: the `n` at which the tree function of `R` has a positive coefficient. -/
def sizes (R : V) : Set ℕ := {n | 0 < F.treeCoeff R n}

theorem mem_sizes {R : V} {n : ℕ} : n ∈ F.sizes R ↔ 0 < F.treeCoeff R n := Iff.rfl

/-- A monomial is the product of its slots. -/
theorem prod_pow_exponent_eq_prod_slot {A : Type*} [CommMonoid A] (R : V) (k : F.Monomial R)
    (y : V → A) : ∏ S, y S ^ F.exponent R k S = ∏ z : F.Slot R k, y z.1 := by
  simp [Fintype.prod_sigma]

variable {F}

/-! ### The mass of the coefficients -/

/-- For a probabilistic system the coefficients of the tree function are summable. -/
theorem summable_treeCoeff (hF : F.IsProbabilistic) (R : V) :
    Summable fun n => F.treeCoeff R n := by
  have := summable_treeCoeff_mul_pow (F := F) (ρ := 1) (τ := 1) zero_le_one
    (fun _ => zero_le_one) (fun S => by rw [one_mul, hF]) R
  simpa using this

/-- For a probabilistic system the size series `f_R(x) = Σ_n a_n(R) xⁿ` on `[0, 1]` solves
`f = x 𝔉(f)` and takes values in `[0, 1]`. Here `a_n(R)` are the coefficients of the tree function.
-/
theorem sizeSeries_eq_and_mem (hF : F.IsProbabilistic) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (R : V) :
    (∑' n, F.treeCoeff R n * x ^ n)
        = x * F.evalReal (fun S => ∑' n, F.treeCoeff S n * x ^ n) R ∧
      0 ≤ ∑' n, F.treeCoeff R n * x ^ n ∧ ∑' n, F.treeCoeff R n * x ^ n ≤ 1 := by
  have h1 : ∀ S : V, (0 : ℝ) ≤ (1 : V → ℝ) S := fun _ => zero_le_one
  have hsup : ∀ S, (1 : ℝ) * F.evalReal 1 S ≤ (1 : V → ℝ) S := fun S => by rw [one_mul, hF]
  have hsupx : ∀ S, x * F.evalReal 1 S ≤ (1 : V → ℝ) S := fun S => by
    rw [hF]; simpa using hx1
  refine ⟨?_, tsum_nonneg fun n => mul_nonneg (F.treeCoeff_nonneg R n) (pow_nonneg hx0 n),
    tsum_treeCoeff_mul_pow_le hx0 h1 hsupx R⟩
  have h := congrFun (treeFunction_eq_smul_evalComplex zero_le_one h1 hsup
    (z := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hx0])).1 R
  have ht : F.treeFunction (x : ℂ) = fun S => ((∑' n, F.treeCoeff S n * x ^ n : ℝ) : ℂ) :=
    funext fun S => by simp [treeFunction, Complex.ofReal_tsum]
  have he : F.evalComplex (fun S => ((∑' n, F.treeCoeff S n * x ^ n : ℝ) : ℂ)) R
      = ((F.evalReal (fun S => ∑' n, F.treeCoeff S n * x ^ n) R : ℝ) : ℂ) := by
    simp only [evalComplex, evalReal, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  rw [ht, Pi.smul_apply, he, smul_eq_mul] at h
  beta_reduce at h
  exact_mod_cast h

/-- **The mass of the sizes is the extinction probability**: `Σ_n a_n(R) = q_R` for a probabilistic
system, `a_n(R)` the coefficients of its tree function. -/
theorem tsum_treeCoeff_eq_extinctionProb (hF : F.IsProbabilistic) (R : V) :
    ∑' n, F.treeCoeff R n = F.extinctionProb R := by
  have hnn : ∀ S, 0 ≤ ∑' n, F.treeCoeff S n := fun S => tsum_nonneg (F.treeCoeff_nonneg S)
  have hfix : ∀ S, F.evalReal (fun T => ∑' n, F.treeCoeff T n) S = ∑' n, F.treeCoeff S n :=
    fun S => by simpa using (sizeSeries_eq_and_mem hF zero_le_one le_rfl S).1.symm
  refine le_antisymm ?_ ?_
  · simpa using tsum_treeCoeff_mul_pow_le (F := F) (ρ := 1) zero_le_one
      F.extinctionProb_nonneg (fun S => by rw [one_mul, F.evalReal_extinctionProb hF]) R
  · exact ENNReal.toReal_le_of_le_ofReal (hnn R)
      (F.leastSolution_le_ofReal hnn (fun S => (hfix S).le) R)

/-! ### The sizes, one step -/

/-- **The sizes, one step.** `n` is a size of `R` exactly when some monomial of `R` of positive
coefficient and sizes `m z` of the variables of its slots give `n = 1 + Σ_z m z`. -/
theorem mem_sizes_iff {R : V} {n : ℕ} :
    n ∈ F.sizes R ↔ ∃ k : F.Monomial R, 0 < F.coeff R k ∧
      ∃ m : F.Slot R k → ℕ, (∀ z, m z ∈ F.sizes z.1) ∧ n = 1 + ∑ z, m z := by
  rcases n with - | n
  · constructor
    · intro h
      simp [mem_sizes, treeCoeff, treeIterate_succ] at h
    · rintro ⟨_, _, _, _, h⟩
      omega
  rw [mem_sizes, treeCoeff, treeIterate_succ, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, F.prod_pow_exponent_eq_prod_slot]
  have hnn := F.coeff_treeIterate_nonneg (n + 1)
  rw [Finset.sum_pos_iff_of_nonneg fun k _ => mul_nonneg (F.coeff_nonneg R k)
    (Polynomial.coeff_prod_nonneg _ (fun z _ => hnn z.1) n)]
  refine exists_congr fun k => ?_
  have hiff := Polynomial.coeff_prod_pos_iff_exists (Finset.univ : Finset (F.Slot R k))
    (fun z => hnn z.1) n
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨m, hm, hs⟩ := hiff.1 (pos_of_mul_pos_right h (F.coeff_nonneg R k))
    refine ⟨pos_of_mul_pos_left h (Polynomial.coeff_prod_nonneg _ (fun z _ => hnn z.1) n), m,
      fun z => ?_, by omega⟩
    exact (hm z (Finset.mem_univ z)).trans_le (F.coeff_treeIterate_le_treeCoeff _ _ _)
  · rintro ⟨hk, m, hm, hs⟩
    refine ⟨Finset.mem_univ k, mul_pos hk (hiff.2 ⟨m, fun z _ => ?_, by omega⟩)⟩
    have hz : m z ≤ ∑ z, m z := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
    rw [F.coeff_treeIterate_of_le (by omega)]
    exact hm z

/-- Zero is not a size. -/
theorem zero_notMem_sizes (R : V) : 0 ∉ F.sizes R := fun h => by
  obtain ⟨_, _, _, _, h0⟩ := mem_sizes_iff.1 h
  omega

/-! ### Dependence on the variables of positive mean entry -/

/-- Two vectors that agree at the variables `S` with `M R S > 0` agree on every monomial of `R` of
positive coefficient. Here `M` is the mean matrix. -/
theorem prod_pow_exponent_congr_of_meanMatrix_pos {A : Type*} [CommMonoid A] {R : V} {y y' : V → A}
    (h : ∀ S, 0 < F.meanMatrix R S → y S = y' S) {k : F.Monomial R} (hk : 0 < F.coeff R k) :
    ∏ S, y S ^ F.exponent R k S = ∏ S, y' S ^ F.exponent R k S := by
  refine Finset.prod_congr rfl fun S _ => ?_
  rcases Nat.eq_zero_or_pos (F.exponent R k S) with h0 | h0
  · rw [h0, pow_zero, pow_zero]
  · rw [h S ((F.meanMatrix_pos_iff R S).2 ⟨k, hk, h0⟩)]

/-- `𝔉_R(y)` depends only on the values of `y` at the variables `S` with `M R S > 0`. Here `M` is
the mean matrix. -/
theorem evalReal_congr_of_meanMatrix_pos {R : V} {y y' : V → ℝ}
    (h : ∀ S, 0 < F.meanMatrix R S → y S = y' S) : F.evalReal y R = F.evalReal y' R := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
  · simp [← hk]
  · rw [prod_pow_exponent_congr_of_meanMatrix_pos h hk]

/-- `𝔉_R(y)` at a complex point depends only on the values of `y` at the variables `S` with
`M R S > 0`. Here `M` is the mean matrix. -/
theorem evalComplex_congr_of_meanMatrix_pos {R : V} {y y' : V → ℂ}
    (h : ∀ S, 0 < F.meanMatrix R S → y S = y' S) : F.evalComplex y R = F.evalComplex y' R := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (F.coeff_nonneg R k).eq_or_lt with hk | hk
  · simp [← hk]
  · rw [prod_pow_exponent_congr_of_meanMatrix_pos h hk]

/-! ### What finishing gives -/

section Finishing

variable (hF : F.leastSolution = 1)
include hF

/-- In a system that finishes (its least solution is `𝟙`) every extinction probability is one. -/
theorem extinctionProb_eq_one_of_leastSolution_eq_one (R : V) : F.extinctionProb R = 1 := by
  simp [extinctionProb, hF]

/-- In a system that finishes (its least solution is `𝟙`) the coefficients of the tree function sum
to one. -/
theorem tsum_treeCoeff_eq_one (R : V) : ∑' n, F.treeCoeff R n = 1 := by
  rw [tsum_treeCoeff_eq_extinctionProb (isProbabilistic_of_leastSolution_eq_one F hF),
    extinctionProb_eq_one_of_leastSolution_eq_one hF]

/-- In a system that finishes (its least solution is `𝟙`) every variable has a size. -/
theorem sizes_nonempty (R : V) : (F.sizes R).Nonempty := by
  by_contra hne
  have h0 : ∀ n, F.treeCoeff R n = 0 := fun n =>
    le_antisymm (not_lt.1 fun h => hne ⟨n, h⟩) (F.treeCoeff_nonneg R n)
  have h1 := tsum_treeCoeff_eq_one hF R
  simp [h0] at h1

/-- In a system that finishes (its least solution is `𝟙`) the tree function solves
`y(z) = z 𝔉(y(z))` on the closed unit disc and is bounded there by one. -/
theorem treeFunction_eq_and_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    F.treeFunction z = z • F.evalComplex (F.treeFunction z) ∧ ∀ R, ‖F.treeFunction z R‖ ≤ 1 := by
  exact treeFunction_eq_smul_evalComplex (ρ := 1) (τ := 1) zero_le_one (fun _ => zero_le_one)
    (fun S => by rw [one_mul, isProbabilistic_of_leastSolution_eq_one F hF]) hz

/-- In a system that finishes (its least solution is `𝟙`) the tree function is continuous on the
closed unit disc. -/
theorem continuousOn_treeFunction_closedBall_one :
    ContinuousOn F.treeFunction (Metric.closedBall 0 1) := by
  exact continuousOn_treeFunction (ρ := 1) (τ := 1) zero_le_one (fun _ => zero_le_one)
    (fun S => by rw [one_mul, isProbabilistic_of_leastSolution_eq_one F hF])

end Finishing

open scoped Classical in
/-- The sum over `C` of a row of the mean matrix is the sum over the monomials of the coefficient
times the degree in the variables of `C`. -/
theorem sum_ite_meanMatrix_eq (C : Set V) (R : V) :
    (∑ S, if S ∈ C then F.meanMatrix R S else 0) =
      ∑ k, F.coeff R k * ((∑ S, if S ∈ C then F.exponent R k S else 0 : ℕ) : ℝ) := by
  simp only [meanMatrix, Matrix.of_apply, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> simp

end MonotonePolySystem
