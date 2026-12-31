/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import PricedGrammars.Classical.PolynomialSystem.Basic
import Mathlib.RingTheory.PowerSeries.PiTopology
import PricedGrammars.Classical.PolynomialSystem.LeastSolution

/-!
# The marked generating function of a monotone polynomial system

Let `𝔉` be a monotone polynomial system on a finite set `V` (`MonotonePolySystem`) and let every
monomial `k` of every coordinate `R` carry a *mark count* `m R k ∈ ℕ`. The *marked system* is
`𝔉(X, Y)_R = Σ_k coeff R k · X ^ m R k · Π_S Y_S ^ exponent R k S`: at `X = 1` it is `𝔉`, at `X = 0`
it is the system with the marked monomials deleted, and with every mark count zero it is `𝔉` at
every `X`. This file iterates the marked system from zero in formal power series over `ℝ`, shows
that the coefficients of the iterates are nonnegative, nondecreasing along the iteration and, below
a finite least solution of `𝔉`, bounded by it; defines the *formal least solution* `h` as their
coefficientwise limit; and proves, where the least solution of `𝔉` is finite at every variable, that
`h` solves the marked system, is the least power-series supersolution with nonnegative coefficients,
has the least solution of the unmarked part as constant coefficients and the least solution of `𝔉`
as the sum of its coefficients, is constant at every coordinate from which no marked monomial is
reachable, and has constant coefficient below one at every other coordinate when the least solution
of `𝔉` is `𝟙`.

## Main definitions

* `MonotonePolySystem.markedEval` — the marked system in a commutative `ℝ`-algebra, at a value
  `x` of the mark variable.
* `MonotonePolySystem.markedIterate` — its iteration from zero.
* `MonotonePolySystem.unmarkedPart` — the system with the marked monomials deleted.
* `MonotonePolySystem.markedLeastSolution` — the formal least solution `h : V → ℝ⟦X⟧`.
* `MonotonePolySystem.IsEmitting` — a coordinate from which a monomial with positive mark count
  and positive coefficient is reachable through monomials with positive coefficients.

## Main results

* `PowerSeries.coeff_mul_le_coeff_mul`, `PowerSeries.coeff_prod_le_coeff_prod`,
  `PowerSeries.coeff_pow_le_coeff_pow` — over an ordered commutative semiring, products of power
  series with nonnegative coefficients are coefficientwise monotone; `PowerSeries.coeff_mul_pos`,
  `PowerSeries.coeff_prod_pos`, `PowerSeries.coeff_pow_pos` — over a strictly ordered one, for
  series with nonnegative coefficients, positive coefficients multiply to a positive coefficient at
  the sum of the indices.
* `MonotonePolySystem.isProbabilistic_of_leastSolution_eq_one` — a least solution `𝟙` makes the
  system probabilistic.
* `MonotonePolySystem.map_markedEval`, `MonotonePolySystem.map_markedIterate` — ring
  homomorphisms compatible with `ℝ` commute with the marked system and its iteration;
  `MonotonePolySystem.coe_markedIterate` — the iterates over `ℝ⟦X⟧` are polynomials;
  `MonotonePolySystem.eval_one_markedIterate` — at `X = 1` they are the real iterates of `𝔉`.
* `MonotonePolySystem.monotone_coeff_markedIterate` — every coefficient is nondecreasing along
  the iteration; `MonotonePolySystem.coeff_markedIterate_le_toReal` — at a coordinate where the
  least solution of `𝔉` is finite, every coefficient of every iterate is at most its value.
* `MonotonePolySystem.markedEval_markedLeastSolution` — **the fixed-point equation**
  `𝔉(X, h) = h` in `ℝ⟦X⟧`, when every coefficient of the iteration is bounded;
  `MonotonePolySystem.markedEval_markedLeastSolution_of_ne_top` — the same when the least
  solution of `𝔉` is finite at every variable.
* `MonotonePolySystem.coeff_markedLeastSolution_le` — **leastness**: `h` lies coefficientwise
  below every `g` with nonnegative coefficients and `𝔉(X, g) ≤ g` coefficientwise (no further
  hypothesis).
* `MonotonePolySystem.constantCoeff_markedLeastSolution` — the constant coefficient of `h_R` is
  the least solution of the unmarked part at `R`, where that is finite.
* `MonotonePolySystem.tsum_ofReal_coeff_markedLeastSolution` — the coefficients of `h_R` sum to
  the least solution of `𝔉` at `R` in `[0, ∞]`, when the coefficients of the iteration at `R` are
  bounded; `MonotonePolySystem.hasSum_coeff_markedLeastSolution` — the real sum, where the least
  solution of `𝔉` at `R` is finite.
* `MonotonePolySystem.markedLeastSolution_eq_C_of_not_isEmitting`,
  `MonotonePolySystem.markedLeastSolution_eq_one_of_not_isEmitting` — at a non-emitting
  coordinate where the least solution of `𝔉` is finite, `h_R` is that constant; it is `1` when
  the least solution there is `1`.
* `MonotonePolySystem.exists_coeff_markedLeastSolution_pos_of_isEmitting`,
  `MonotonePolySystem.constantCoeff_markedLeastSolution_lt_toReal` — at an emitting coordinate,
  when the least solution of `𝔉` is finite and nonzero at every variable, `h_R` has a positive
  coefficient of positive index and its constant coefficient is below the least solution at
  `R`; `MonotonePolySystem.constantCoeff_markedLeastSolution_lt_one` — below one when the least
  solution of `𝔉` is `𝟙`.
* `PowerSeries.ofReal_coeff_prod` — over `ℝ`, for a finite product of power series with
  nonnegative coefficients, the `j`-th coefficient read in `[0, ∞]` is the sum over the
  splittings of `j` among the factors of the products of their coefficients.

## Modeling decisions

* The mark is a function `m : ∀ R, F.Monomial R → ℕ` beside the system, not a field of a new
  structure: the system keeps its form, every monomial carries its own count (two
  monomials with the same exponent vector may carry different counts), and the system is
  recovered at `X = 1` (`MonotonePolySystem.markedEval_one`) and with every count zero
  (`MonotonePolySystem.markedEval_of_mark_zero`).
* The marked system is defined in every commutative `ℝ`-algebra at a value `x` of the mark
  variable, with the coefficients embedded by `algebraMap`. Polynomials, power series and real
  numbers are instances, related by the coercion `ℝ[X] → ℝ⟦X⟧`, evaluation at `1` and the
  constant coefficient.
* Order on power series is coefficientwise and written out pointwise
  (`∀ j, coeff j f ≤ coeff j g`); no order instance on `ℝ⟦X⟧` is introduced.
* The formal least solution is the coefficientwise supremum in `ℝ` of the iterates. Where a
  coefficient sequence is unbounded the real supremum is `0` by convention; no statement reads
  such a coefficient: each carries boundedness of the iteration, finiteness of a least solution
  (which implies it, `MonotonePolySystem.bddAbove_coeff_markedIterate`), or none when the claim
  holds regardless (leastness, nonnegativity).
* The fixed-point equation is obtained in the product topology on `ℝ⟦X⟧`
  (`PowerSeries.WithPiTopology`), opened only inside its proof.
* Emitting is an inductive predicate: a monomial with positive coefficient and positive mark
  count, or a variable with positive exponent in a monomial with positive coefficient that is
  itself emitting.

## Scope

* One mark variable: several marks and multivariate series are not covered.
* Nothing here states that the coefficients of `h_R` are the law of a count of a branching
  process; the identities are formal, and the probabilistic reading is not proved in this file.
* The fixed-point equation needs every coefficient of the iteration bounded; for systems where
  some coefficient diverges, no equation is claimed.
* The constant coefficients below one need the least solution of `𝔉` finite and nonzero at
  every variable; the dies-out corollary assumes it is `𝟙`.
* No statement here on the algebraic or transcendental nature of `h`.

## References

* N. Chomsky and M.-P. Schützenberger, *The algebraic theory of context-free languages*, in
  Computer Programming and Formal Systems, North-Holland, 1963.
* K. Etessami and M. Yannakakis, *Recursive Markov chains, stochastic grammars, and monotone
  systems of nonlinear equations*, J. ACM 56 (2009).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, ch. II.

## Tags

monotone polynomial system, formal power series, generating function, least fixed point,
Kleene iteration, marked monomial, multitype branching process
-/

@[expose] public section

open scoped ENNReal Topology

open Filter PowerSeries

noncomputable section

namespace PowerSeries

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

omit [IsOrderedRing R] in
/-- A monomial `c · X ^ e` with `c ≥ 0` has nonnegative coefficients. -/
theorem coeff_C_mul_X_pow_nonneg {c : R} (hc : 0 ≤ c) (e n : ℕ) :
    0 ≤ coeff n (C c * (X : R⟦X⟧) ^ e) := by
  rw [coeff_C_mul_X_pow]
  split_ifs <;> simp [hc]

/-- The product of two power series with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_mul_nonneg {p q : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) (hq : ∀ n, 0 ≤ coeff n q)
    (n : ℕ) : 0 ≤ coeff n (p * q) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp _) (hq _)

/-- Multiplication of power series with nonnegative coefficients is monotone in each factor,
coefficientwise. -/
theorem coeff_mul_le_coeff_mul {p p' q q' : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p)
    (hq : ∀ n, 0 ≤ coeff n q) (hpp : ∀ n, coeff n p ≤ coeff n p')
    (hqq : ∀ n, coeff n q ≤ coeff n q') (n : ℕ) : coeff n (p * q) ≤ coeff n (p' * q') := by
  rw [coeff_mul, coeff_mul]
  exact Finset.sum_le_sum fun x _ ↦ mul_le_mul (hpp _) (hqq _) (hq _) ((hp _).trans (hpp _))

/-- A finite product of power series with nonnegative coefficients has nonnegative
coefficients. -/
theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι) {p : ι → R⟦X⟧}
    (hp : ∀ i ∈ s, ∀ n, 0 ≤ coeff n (p i)) : ∀ n, 0 ≤ coeff n (∏ i ∈ s, p i) :=
  Finset.prod_induction _ (fun q : R⟦X⟧ ↦ ∀ n, 0 ≤ coeff n q)
    (fun _ _ ha hb ↦ coeff_mul_nonneg ha hb)
    (fun n ↦ by rw [coeff_one]; split_ifs <;> simp) hp

/-- A finite product of power series with nonnegative coefficients is monotone in each factor,
coefficientwise. -/
theorem coeff_prod_le_coeff_prod {ι : Type*} (s : Finset ι) {p q : ι → R⟦X⟧}
    (hp : ∀ i ∈ s, ∀ n, 0 ≤ coeff n (p i)) (hpq : ∀ i ∈ s, ∀ n, coeff n (p i) ≤ coeff n (q i)) :
    ∀ n, coeff n (∏ i ∈ s, p i) ≤ coeff n (∏ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; rfl
  | insert i s hi ih =>
    intro n
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact coeff_mul_le_coeff_mul (hp i (Finset.mem_insert_self i s))
      (coeff_prod_nonneg s fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
      (hpq i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hpq j (Finset.mem_insert_of_mem hj)) n

theorem coeff_pow_nonneg {p : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) (a : ℕ) :
    ∀ n, 0 ≤ coeff n (p ^ a) := by
  rw [← Finset.card_range a, ← Finset.prod_const]
  exact coeff_prod_nonneg _ fun _ _ ↦ hp

/-- Powers of a power series with nonnegative coefficients are monotone in it,
coefficientwise. -/
theorem coeff_pow_le_coeff_pow {p q : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p)
    (hpq : ∀ n, coeff n p ≤ coeff n q) (a : ℕ) : ∀ n, coeff n (p ^ a) ≤ coeff n (q ^ a) := by
  rw [← Finset.card_range a, ← Finset.prod_const, ← Finset.prod_const]
  exact coeff_prod_le_coeff_prod _ (fun _ _ ↦ hp) fun _ _ ↦ hpq

section Pos

variable {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]

/-- If two power series with nonnegative coefficients have positive coefficients at `i` and
`j`, their product has a positive coefficient at `i + j`. -/
theorem coeff_mul_pos {p q : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) (hq : ∀ n, 0 ≤ coeff n q)
    {i j : ℕ} (hi : 0 < coeff i p) (hj : 0 < coeff j q) : 0 < coeff (i + j) (p * q) := by
  rw [coeff_mul]
  exact lt_of_lt_of_le (mul_pos hi hj) (Finset.single_le_sum
    (f := fun x : ℕ × ℕ ↦ coeff x.1 p * coeff x.2 q) (fun x _ ↦ mul_nonneg (hp _) (hq _))
    (a := (i, j)) (Finset.mem_antidiagonal.2 rfl))

/-- If every factor of a finite product of power series with nonnegative coefficients has a
positive coefficient at `d i`, the product has a positive coefficient at `Σ d i`. -/
theorem coeff_prod_pos {ι : Type*} (s : Finset ι) {p : ι → R⟦X⟧}
    (hp : ∀ i ∈ s, ∀ n, 0 ≤ coeff n (p i)) (d : ι → ℕ) (hd : ∀ i ∈ s, 0 < coeff (d i) (p i)) :
    0 < coeff (∑ i ∈ s, d i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mul_pos (hp i (Finset.mem_insert_self i s))
      (coeff_prod_nonneg s fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
      (hd i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hd j (Finset.mem_insert_of_mem hj))

/-- **A positive coefficient of a power.** If a power series with nonnegative coefficients has a
positive coefficient at `d`, its `a`-th power has a positive coefficient at `a * d`. -/
theorem coeff_pow_pos {p : R⟦X⟧} (hp : ∀ n, 0 ≤ coeff n p) {d : ℕ} (hd : 0 < coeff d p)
    (a : ℕ) : 0 < coeff (a * d) (p ^ a) := by
  have h := coeff_prod_pos (Finset.range a) (fun _ _ ↦ hp) (fun _ ↦ d) fun _ _ ↦ hd
  rwa [Finset.prod_const, Finset.sum_const, Finset.card_range, smul_eq_mul] at h

end Pos

/-- **The coefficients of a finite product of power series with nonnegative coefficients**, read
in `[0, ∞]`: the `j`-th coefficient is the sum over the splittings `z` of `j` among the factors
of the products of the `z i`-th coefficients. -/
theorem ofReal_coeff_prod {ι : Type*} [Fintype ι] {P : ι → PowerSeries ℝ}
    (hP : ∀ i n, 0 ≤ PowerSeries.coeff n (P i)) (j : ℕ) :
    ENNReal.ofReal (PowerSeries.coeff j (∏ i, P i)) =
      ∑' z : ι → ℕ, if ∑ i, z i = j then ∏ i, ENNReal.ofReal (PowerSeries.coeff (z i) (P i))
        else 0 := by
  classical
  rw [PowerSeries.coeff_prod, ENNReal.ofReal_sum_of_nonneg
    (fun l _ ↦ Finset.prod_nonneg fun i _ ↦ hP _ _)]
  simp_rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hP _ _)]
  rw [← (Finsupp.equivFunOnFinite (α := ι) (M := ℕ)).tsum_eq]
  rw [tsum_eq_sum (s := Finset.finsuppAntidiag Finset.univ j)]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at hl
    simp [hl.1]
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    simp only [Finsupp.equivFunOnFinite_apply]
    rw [if_neg]
    intro h
    exact hl ⟨h, by simp⟩

end PowerSeries

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] (F : MonotonePolySystem V) (m : ∀ R, F.Monomial R → ℕ)

/-- **A system whose least solution is `𝟙` is probabilistic**: `𝔉(𝟙) = 𝟙` because `𝟙` is a
fixed point. -/
theorem isProbabilistic_of_leastSolution_eq_one (h1 : F.leastSolution = 1) :
    F.IsProbabilistic := by
  have h2 := F.eval_ofReal (y := 1) fun _ ↦ zero_le_one
  have h3 := F.eval_leastSolution
  rw [h1] at h3
  funext R
  have h4 := congrFun h2 R
  simp only [Pi.one_apply, ENNReal.ofReal_one] at h4
  rw [show (fun _ : V ↦ (1 : ℝ≥0∞)) = 1 from rfl, h3] at h4
  simpa using (ENNReal.ofReal_eq_one.1 h4.symm)

/-! ### The marked system -/

/-- The **marked system** evaluated in a commutative `ℝ`-algebra `A`, at a value `x` of the
mark variable and a point `y ∈ A^V`:
`Σ_k coeff R k · x ^ m R k · Π_S y_S ^ exponent R k S`. The monomial `k` of the coordinate `R`
carries the mark count `m R k`. -/
def markedEval {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (y : V → A) (R : V) : A :=
  ∑ k, algebraMap ℝ A (F.coeff R k) * x ^ m R k * ∏ S, y S ^ F.exponent R k S

/-- The **iteration from zero** of the marked system in a commutative `ℝ`-algebra, at a value
`x` of the mark variable. -/
def markedIterate {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (n : ℕ) : V → A :=
  (F.markedEval m x)^[n] 0

/-- The system with the marked monomials deleted: the coefficient of every monomial with a
positive mark count is replaced by `0`. Its real evaluation is the marked system at `x = 0`. -/
def unmarkedPart : MonotonePolySystem V where
  Monomial := F.Monomial
  monomialFintype := F.monomialFintype
  coeff R k := if m R k = 0 then F.coeff R k else 0
  coeff_nonneg R k := by
    split_ifs
    · exact F.coeff_nonneg R k
    · exact le_rfl
  exponent := F.exponent

/-- The **formal least solution** of the marked system: the power series whose `j`-th
coefficient at `R` is the supremum over `n` of the `j`-th coefficient of the `n`-th iterate from
zero, `𝔉(X, ·)^n(0)_R`. It is the coefficientwise limit of the iteration wherever that limit is
finite (`MonotonePolySystem.tendsto_coeff_markedIterate`). JUNK VALUE: a coefficient reads `0` where
the coefficients of the iterates are unbounded. -/
def markedLeastSolution (R : V) : PowerSeries ℝ :=
  PowerSeries.mk fun j ↦ ⨆ n, PowerSeries.coeff j (F.markedIterate m (X : PowerSeries ℝ) n R)

/-- A coordinate is **emitting** when a monomial with a positive mark count and a positive
coefficient is reachable from it through monomials with positive coefficients: either one of
its own monomials, or one of a variable occurring in a monomial with positive coefficient of
it. -/
inductive IsEmitting : V → Prop
  /-- A monomial with positive coefficient and positive mark count. -/
  | marked {R : V} (k : F.Monomial R) : 0 < F.coeff R k → 0 < m R k → IsEmitting R
  /-- A monomial with positive coefficient contains a variable that is emitting. -/
  | child {R S : V} (k : F.Monomial R) : 0 < F.coeff R k → 0 < F.exponent R k S →
      IsEmitting S → IsEmitting R

variable {F m}

theorem markedIterate_zero {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) :
    F.markedIterate m x 0 = 0 := rfl

theorem markedIterate_succ {A : Type*} [CommSemiring A] [Algebra ℝ A] (x : A) (n : ℕ) :
    F.markedIterate m x (n + 1) = F.markedEval m x (F.markedIterate m x n) :=
  Function.iterate_succ_apply' _ _ _

/-- A ring homomorphism compatible with the embeddings of `ℝ` commutes with the marked
system. -/
theorem map_markedEval {A B : Type*} [CommSemiring A] [Algebra ℝ A] [CommSemiring B]
    [Algebra ℝ B] (φ : A →+* B) (hφ : ∀ c : ℝ, φ (algebraMap ℝ A c) = algebraMap ℝ B c)
    (x : A) (y : V → A) (R : V) :
    φ (F.markedEval m x y R) = F.markedEval m (φ x) (fun S ↦ φ (y S)) R := by
  simp [markedEval, map_sum, map_mul, map_pow, map_prod, hφ]

/-- A ring homomorphism compatible with the embeddings of `ℝ` commutes with the iteration of
the marked system. -/
theorem map_markedIterate {A B : Type*} [CommSemiring A] [Algebra ℝ A] [CommSemiring B]
    [Algebra ℝ B] (φ : A →+* B) (hφ : ∀ c : ℝ, φ (algebraMap ℝ A c) = algebraMap ℝ B c)
    (x : A) (n : ℕ) (R : V) :
    φ (F.markedIterate m x n R) = F.markedIterate m (φ x) n R := by
  induction n generalizing R with
  | zero => simp [markedIterate_zero]
  | succ n ih =>
    rw [markedIterate_succ, markedIterate_succ, map_markedEval φ hφ]
    simp only [ih]

/-- At `x = 1` the marked system is the system itself. -/
theorem markedEval_one (y : V → ℝ) : F.markedEval m (1 : ℝ) y = F.evalReal y := by
  funext R
  simp [markedEval, evalReal]

/-- At `x = 0` the marked system is the system with the marked monomials deleted. -/
theorem markedEval_zero (y : V → ℝ) :
    F.markedEval m (0 : ℝ) y = (F.unmarkedPart m).evalReal y := by
  funext R
  simp only [markedEval, evalReal, unmarkedPart, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : m R k = 0
  · simp [hk]
  · simp [hk, zero_pow hk]

/-- With every mark count zero, the marked system is the system, at every value of the mark
variable. -/
theorem markedEval_of_mark_zero (x : ℝ) (y : V → ℝ) :
    F.markedEval (fun _ _ ↦ 0) x y = F.evalReal y := by
  funext R
  simp [markedEval, evalReal]

theorem markedIterate_at_one (n : ℕ) :
    F.markedIterate m (1 : ℝ) n = (F.evalReal)^[n] 0 := by
  rw [markedIterate]
  congr 1
  funext y
  exact markedEval_one y

theorem markedIterate_at_zero (n : ℕ) :
    F.markedIterate m (0 : ℝ) n = ((F.unmarkedPart m).evalReal)^[n] 0 := by
  rw [markedIterate]
  congr 1
  funext y
  exact markedEval_zero y

/-! ### Coefficients of the iterates -/

/-- The marked system over power series, with the embedding of `ℝ` written as `C`. -/
theorem markedEval_eq_sum_C (x : ℝ⟦X⟧) (y : V → ℝ⟦X⟧) (R : V) :
    F.markedEval m x y R = ∑ k, C (F.coeff R k) * x ^ m R k * ∏ S, y S ^ F.exponent R k S := by
  simp only [markedEval, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- At `x = X` and a point with nonnegative coefficients, the marked system has nonnegative
coefficients. -/
theorem coeff_markedEval_nonneg {y : V → ℝ⟦X⟧} (hy : ∀ S n, 0 ≤ PowerSeries.coeff n (y S))
    (R : V) (n : ℕ) : 0 ≤ PowerSeries.coeff n (F.markedEval m X y R) := by
  rw [markedEval_eq_sum_C, map_sum]
  exact Finset.sum_nonneg fun k _ ↦ coeff_mul_nonneg
    (coeff_C_mul_X_pow_nonneg (F.coeff_nonneg R k) _)
    (coeff_prod_nonneg _ fun S _ ↦ coeff_pow_nonneg (hy S) _) n

/-- The marked system is monotone, coefficientwise, on power series with nonnegative coefficients,
at `x = X`. -/
theorem coeff_markedEval_le {y z : V → ℝ⟦X⟧} (hy : ∀ S n, 0 ≤ PowerSeries.coeff n (y S))
    (hyz : ∀ S n, PowerSeries.coeff n (y S) ≤ PowerSeries.coeff n (z S)) (R : V) (n : ℕ) :
    PowerSeries.coeff n (F.markedEval m X y R) ≤ PowerSeries.coeff n (F.markedEval m X z R) := by
  rw [markedEval_eq_sum_C, markedEval_eq_sum_C, map_sum, map_sum]
  exact Finset.sum_le_sum fun k _ ↦ coeff_mul_le_coeff_mul
    (coeff_C_mul_X_pow_nonneg (F.coeff_nonneg R k) _)
    (coeff_prod_nonneg _ fun S _ ↦ coeff_pow_nonneg (hy S) _) (fun _ ↦ le_rfl)
    (coeff_prod_le_coeff_prod _ (fun S _ ↦ coeff_pow_nonneg (hy S) _)
      fun S _ ↦ coeff_pow_le_coeff_pow (hy S) (hyz S) _) n

/-- The iterates of the marked system over power series have nonnegative coefficients. -/
theorem coeff_markedIterate_nonneg (n : ℕ) (R : V) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R) := by
  induction n generalizing R j with
  | zero => simp [markedIterate_zero]
  | succ n ih =>
    rw [markedIterate_succ]
    exact coeff_markedEval_nonneg (fun S i ↦ ih S i) R j

theorem coeff_markedIterate_le_succ (n : ℕ) (R : V) (j : ℕ) :
    PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)
      ≤ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) (n + 1) R) := by
  induction n generalizing R j with
  | zero =>
    simpa [markedIterate_zero] using coeff_markedIterate_nonneg (F := F) (m := m) 1 R j
  | succ n ih =>
    rw [markedIterate_succ, markedIterate_succ (n := n + 1)]
    exact coeff_markedEval_le (fun S i ↦ coeff_markedIterate_nonneg n S i) (fun S i ↦ ih S i) R j

/-- **The coefficients of the iterates are nondecreasing** along the iteration. -/
theorem monotone_coeff_markedIterate (R : V) (j : ℕ) :
    Monotone fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R) :=
  monotone_nat_of_le_succ fun n ↦ coeff_markedIterate_le_succ n R j

/-- **The iterates are polynomials**: the iterate over power series is the iterate over
polynomials, read as a power series. -/
theorem coe_markedIterate (n : ℕ) (R : V) :
    ((F.markedIterate m (Polynomial.X : Polynomial ℝ) n R : Polynomial ℝ) : ℝ⟦X⟧)
      = F.markedIterate m (X : ℝ⟦X⟧) n R := by
  have h := map_markedIterate (F := F) (m := m) (Polynomial.coeToPowerSeries.ringHom (R := ℝ))
    (fun c ↦ ?_) Polynomial.X n R
  · simpa using h
  · simp [Polynomial.algebraMap_eq]

/-- At `X = 1` the polynomial iterate is the real iteration of the system. -/
theorem eval_one_markedIterate (n : ℕ) (R : V) :
    Polynomial.eval 1 (F.markedIterate m (Polynomial.X : Polynomial ℝ) n R)
      = (F.evalReal)^[n] 0 R := by
  have h := map_markedIterate (F := F) (m := m) (Polynomial.evalRingHom (1 : ℝ))
    (fun c ↦ by simp [Polynomial.algebraMap_eq]) Polynomial.X n R
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X] at h
  rw [h, markedIterate_at_one]

/-- The partial sums of the coefficients of an iterate are at most the real iterate. -/
theorem sum_coeff_markedIterate_le (n : ℕ) (R : V) (N : ℕ) :
    ∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R)
      ≤ (F.evalReal)^[n] 0 R := by
  have hc : ∀ i, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R)
      = (F.markedIterate m (Polynomial.X : Polynomial ℝ) n R).coeff i := fun i ↦ by
    rw [← coe_markedIterate, Polynomial.coeff_coe]
  rw [← eval_one_markedIterate (m := m), Polynomial.eval_eq_sum_range'
    (n := max N ((F.markedIterate m (Polynomial.X : Polynomial ℝ) n R).natDegree + 1))
    (by omega)]
  simp only [one_pow, mul_one, ← hc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    fun i _ _ ↦ coeff_markedIterate_nonneg n R i

/-- Some partial sum of the coefficients of an iterate is the real iterate. -/
theorem exists_sum_coeff_markedIterate_eq (n : ℕ) (R : V) :
    ∃ N, ∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R)
      = (F.evalReal)^[n] 0 R := by
  set p := F.markedIterate m (Polynomial.X : Polynomial ℝ) n R
  refine ⟨p.natDegree + 1, ?_⟩
  rw [← eval_one_markedIterate (m := m), Polynomial.eval_eq_sum_range]
  simp only [one_pow, mul_one, ← coe_markedIterate, Polynomial.coeff_coe, p]

/-- Below a finite least solution of the system, every coefficient of every iterate is at most
the least solution's value. -/
theorem coeff_markedIterate_le_toReal {R : V} (hR : F.leastSolution R ≠ ⊤) (n j : ℕ) :
    PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R) ≤ (F.leastSolution R).toReal := by
  calc PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)
      ≤ ∑ i ∈ Finset.range (j + 1), PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R) :=
        Finset.single_le_sum (fun i _ ↦ coeff_markedIterate_nonneg n R i)
          (Finset.self_mem_range_succ j)
    _ ≤ (F.evalReal)^[n] 0 R := sum_coeff_markedIterate_le n R _
    _ ≤ (F.leastSolution R).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal hR, ← congrFun (F.iterate_eq_ofReal n) R]
      exact F.iterate_le_leastSolution n R

theorem bddAbove_coeff_markedIterate {R : V} (hR : F.leastSolution R ≠ ⊤) (j : ℕ) :
    BddAbove (Set.range fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)) :=
  ⟨_, Set.forall_mem_range.2 fun n ↦ coeff_markedIterate_le_toReal hR n j⟩

/-! ### The formal least solution -/

theorem coeff_markedLeastSolution (R : V) (j : ℕ) :
    PowerSeries.coeff j (F.markedLeastSolution m R)
      = ⨆ n, PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R) :=
  coeff_mk _ _

theorem coeff_markedLeastSolution_nonneg (R : V) (j : ℕ) :
    0 ≤ PowerSeries.coeff j (F.markedLeastSolution m R) := by
  rw [coeff_markedLeastSolution]
  exact Real.iSup_nonneg fun n ↦ coeff_markedIterate_nonneg n R j

/-- **The coefficients of the iterates converge** to those of the formal least solution, where
they are bounded. -/
theorem tendsto_coeff_markedIterate {R : V} {j : ℕ}
    (hb : BddAbove (Set.range fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R))) :
    Tendsto (fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)) atTop
      (𝓝 (PowerSeries.coeff j (F.markedLeastSolution m R))) := by
  rw [coeff_markedLeastSolution]
  exact tendsto_atTop_ciSup (monotone_coeff_markedIterate R j) hb

theorem coeff_markedIterate_le_coeff_markedLeastSolution {R : V} {j : ℕ}
    (hb : BddAbove (Set.range fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)))
    (n : ℕ) :
    PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)
      ≤ PowerSeries.coeff j (F.markedLeastSolution m R) := by
  rw [coeff_markedLeastSolution]
  exact le_ciSup hb n

open PowerSeries.WithPiTopology in
/-- **The formal least solution solves the marked system** in power series,
`h = 𝔉(X, h)`, whenever every coefficient of every iterate is bounded along the iteration. -/
theorem markedEval_markedLeastSolution
    (hb : ∀ R j,
      BddAbove (Set.range fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R))) :
    F.markedEval m X (F.markedLeastSolution m) = F.markedLeastSolution m := by
  have ht : ∀ R, Tendsto (fun n ↦ F.markedIterate m (X : ℝ⟦X⟧) n R) atTop
      (𝓝 (F.markedLeastSolution m R)) := fun R ↦
    (tendsto_iff_coeff_tendsto ℝ _ _ _).2 fun j ↦ tendsto_coeff_markedIterate (hb R j)
  have hy : Tendsto (fun n ↦ F.markedIterate m (X : ℝ⟦X⟧) n) atTop
      (𝓝 (F.markedLeastSolution m)) := tendsto_pi_nhds.2 ht
  funext R
  have hc : Continuous fun y : V → ℝ⟦X⟧ ↦ F.markedEval m X y R := by
    unfold markedEval
    fun_prop
  refine tendsto_nhds_unique (((hc.tendsto _).comp hy).congr fun n ↦ ?_)
    ((ht R).comp (tendsto_add_atTop_nat 1))
  simp [markedIterate_succ]

/-- The fixed-point equation `h = 𝔉(X, h)` when the least solution of the system is finite. -/
theorem markedEval_markedLeastSolution_of_ne_top (hfin : ∀ R, F.leastSolution R ≠ ⊤) :
    F.markedEval m X (F.markedLeastSolution m) = F.markedLeastSolution m :=
  markedEval_markedLeastSolution fun R ↦ bddAbove_coeff_markedIterate (hfin R)

/-- **Leastness of the formal least solution**: it lies below every power-series supersolution
`𝔉(X, g) ≤ g` (coefficientwise) with nonnegative coefficients. -/
theorem coeff_markedLeastSolution_le {g : V → ℝ⟦X⟧} (hg0 : ∀ R j, 0 ≤ PowerSeries.coeff j (g R))
    (hg : ∀ R j, PowerSeries.coeff j (F.markedEval m X g R) ≤ PowerSeries.coeff j (g R))
    (R : V) (j : ℕ) :
    PowerSeries.coeff j (F.markedLeastSolution m R) ≤ PowerSeries.coeff j (g R) := by
  have hit : ∀ n R j, PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R)
      ≤ PowerSeries.coeff j (g R) := by
    intro n
    induction n with
    | zero => intro R j; simpa [markedIterate_zero] using hg0 R j
    | succ n ih =>
      intro R j
      rw [markedIterate_succ]
      exact (coeff_markedEval_le (fun S i ↦ coeff_markedIterate_nonneg n S i)
        (fun S i ↦ ih S i) R j).trans (hg R j)
  rw [coeff_markedLeastSolution]
  exact ciSup_le fun n ↦ hit n R j

/-- The constant coefficient of an iterate is the real iterate of the system with the marked
monomials deleted. -/
theorem constantCoeff_markedIterate (n : ℕ) (R : V) :
    constantCoeff (F.markedIterate m (X : ℝ⟦X⟧) n R)
      = ((F.unmarkedPart m).evalReal)^[n] 0 R := by
  have h := map_markedIterate (F := F) (m := m) (constantCoeff (R := ℝ))
    (fun c ↦ by simp) X n R
  rw [h, constantCoeff_X, markedIterate_at_zero]

/-- **The constant coefficients are the least solution of the system with the marked monomials
deleted** (the system at `X = 0`), where that least solution is finite. -/
theorem constantCoeff_markedLeastSolution {R : V}
    (hR : (F.unmarkedPart m).leastSolution R ≠ ⊤) :
    constantCoeff (F.markedLeastSolution m R) = ((F.unmarkedPart m).leastSolution R).toReal := by
  have h1 := (F.unmarkedPart m).tendsto_iterate_evalReal hR
  have hmono : Monotone fun n ↦ ((F.unmarkedPart m).evalReal)^[n] 0 R := fun a b hab ↦ by
    have := monotone_coeff_markedIterate (F := F) (m := m) R 0 hab
    simpa [coeff_zero_eq_constantCoeff_apply, constantCoeff_markedIterate] using this
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_markedLeastSolution]
  simp_rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_markedIterate]
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono h1.bddAbove_range) h1

/-- **The coefficients of the formal least solution sum to the least solution of the system**,
in `[0, ∞]`, whenever every coefficient of the iterates at `R` is bounded. -/
theorem tsum_ofReal_coeff_markedLeastSolution {R : V}
    (hb : ∀ j,
      BddAbove (Set.range fun n ↦ PowerSeries.coeff j (F.markedIterate m (X : ℝ⟦X⟧) n R))) :
    ∑' j, ENNReal.ofReal (PowerSeries.coeff j (F.markedLeastSolution m R)) = F.leastSolution R := by
  have h0 := coeff_markedLeastSolution_nonneg (F := F) (m := m) R
  refine le_antisymm ?_ ?_
  · rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
    have ht : Tendsto (fun n ↦ ENNReal.ofReal
        (∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R))) atTop
        (𝓝 (ENNReal.ofReal
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedLeastSolution m R)))) :=
      ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun i _ ↦ tendsto_coeff_markedIterate (hb i))
    refine le_of_tendsto' ht fun n ↦ ?_
    calc ENNReal.ofReal
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R))
        ≤ ENNReal.ofReal ((F.evalReal)^[n] 0 R) :=
          ENNReal.ofReal_le_ofReal (sum_coeff_markedIterate_le n R N)
      _ = F.iterate n R := (congrFun (F.iterate_eq_ofReal n) R).symm
      _ ≤ F.leastSolution R := F.iterate_le_leastSolution n R
  · rw [← F.iSup_iterate, iSup_apply]
    refine iSup_le fun n ↦ ?_
    obtain ⟨N, hN⟩ := exists_sum_coeff_markedIterate_eq (F := F) (m := m) n R
    calc F.iterate n R = ENNReal.ofReal ((F.evalReal)^[n] 0 R) := congrFun (F.iterate_eq_ofReal n) R
      _ = ENNReal.ofReal
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedIterate m (X : ℝ⟦X⟧) n R)) := by
          rw [hN]
      _ ≤ ENNReal.ofReal
          (∑ i ∈ Finset.range N, PowerSeries.coeff i (F.markedLeastSolution m R)) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦
            coeff_markedIterate_le_coeff_markedLeastSolution (hb i) n)
      _ = ∑ i ∈ Finset.range N,
          ENNReal.ofReal (PowerSeries.coeff i (F.markedLeastSolution m R)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i
      _ ≤ _ := ENNReal.sum_le_tsum _

/-- **The coefficients of the formal least solution sum to the least solution of the system**
where the latter is finite. -/
theorem hasSum_coeff_markedLeastSolution {R : V} (hR : F.leastSolution R ≠ ⊤) :
    HasSum (fun j ↦ PowerSeries.coeff j (F.markedLeastSolution m R))
      (F.leastSolution R).toReal := by
  have ht := tsum_ofReal_coeff_markedLeastSolution (bddAbove_coeff_markedIterate (m := m) hR)
  have h0 := coeff_markedLeastSolution_nonneg (F := F) (m := m) R
  have hs : Summable fun j ↦ PowerSeries.coeff j (F.markedLeastSolution m R) :=
    summable_of_sum_range_le h0 fun N ↦ by
      rw [← ENNReal.ofReal_le_iff_le_toReal hR, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i, ← ht]
      exact ENNReal.sum_le_tsum _
  convert hs.hasSum using 1
  rw [← ht, ← ENNReal.ofReal_tsum_of_nonneg h0 hs, ENNReal.toReal_ofReal (tsum_nonneg h0)]

/-! ### Emitting and non-emitting coordinates -/

/-- At a non-emitting coordinate every iterate is the constant series of the real iterate of the
system. -/
theorem markedIterate_eq_C_of_not_isEmitting (n : ℕ) {R : V} (hR : ¬ F.IsEmitting m R) :
    F.markedIterate m (X : ℝ⟦X⟧) n R = C ((F.evalReal)^[n] 0 R) := by
  induction n generalizing R with
  | zero => simp [markedIterate_zero]
  | succ n ih =>
    rw [markedIterate_succ, markedEval_eq_sum_C, Function.iterate_succ_apply', evalReal, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases (F.coeff_nonneg R k).lt_or_eq with hk | hk
    · have hm : m R k = 0 := by
        by_contra h
        exact hR (IsEmitting.marked k hk (Nat.pos_of_ne_zero h))
      rw [hm, pow_zero, mul_one, map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      rcases Nat.eq_zero_or_pos (F.exponent R k S) with he | he
      · simp [he]
      · rw [ih fun hS ↦ hR (IsEmitting.child k hk he hS), map_pow]
    · simp [← hk]

/-- **A non-emitting coordinate has a constant formal least solution**, the least solution of
the system there, when that is finite. -/
theorem markedLeastSolution_eq_C_of_not_isEmitting {R : V} (hR : ¬ F.IsEmitting m R)
    (hfin : F.leastSolution R ≠ ⊤) :
    F.markedLeastSolution m R = C (F.leastSolution R).toReal := by
  have h1 := F.tendsto_iterate_evalReal hfin
  have hmono : Monotone fun n ↦ (F.evalReal)^[n] 0 R := fun a b hab ↦ by
    have := monotone_coeff_markedIterate (F := F) (m := m) R 0 hab
    simpa [markedIterate_eq_C_of_not_isEmitting _ hR] using this
  ext j
  rw [coeff_markedLeastSolution]
  simp_rw [markedIterate_eq_C_of_not_isEmitting _ hR, coeff_C]
  split_ifs
  · exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono h1.bddAbove_range) h1
  · simp

/-- **A non-emitting coordinate at which the process dies out has formal least solution `1`.** -/
theorem markedLeastSolution_eq_one_of_not_isEmitting {R : V} (hR : ¬ F.IsEmitting m R)
    (h1 : F.leastSolution R = 1) : F.markedLeastSolution m R = 1 := by
  rw [markedLeastSolution_eq_C_of_not_isEmitting hR (by simp [h1]), h1, ENNReal.toReal_one, map_one]

/-- **An emitting coordinate has a positive coefficient of positive index**, when the least
solution of the system is finite and nonzero at every variable. -/
theorem exists_coeff_markedLeastSolution_pos_of_isEmitting (hfin : ∀ T, F.leastSolution T ≠ ⊤)
    (hne : ∀ T, F.leastSolution T ≠ 0) {R : V} (hR : F.IsEmitting m R) :
    ∃ j, 0 < j ∧ 0 < PowerSeries.coeff j (F.markedLeastSolution m R) := by
  classical
  have hb := fun T ↦ bddAbove_coeff_markedIterate (F := F) (m := m) (hfin T)
  have hfix := markedEval_markedLeastSolution hb
  have h0 := coeff_markedLeastSolution_nonneg (F := F) (m := m)
  have hex : ∀ T, ∃ i, 0 < PowerSeries.coeff i (F.markedLeastSolution m T) := fun T ↦ by
    by_contra hcon
    push Not at hcon
    have hz : ∀ i, PowerSeries.coeff i (F.markedLeastSolution m T) = 0 :=
      fun i ↦ le_antisymm (hcon i) (h0 T i)
    have := tsum_ofReal_coeff_markedLeastSolution (hb T)
    simp only [hz, ENNReal.ofReal_zero, tsum_zero] at this
    exact hne T this.symm
  choose d hd using hex
  have hterm : ∀ R (k : F.Monomial R) j, PowerSeries.coeff j (C (F.coeff R k) * X ^ m R k *
      ∏ S, F.markedLeastSolution m S ^ F.exponent R k S)
        ≤ PowerSeries.coeff j (F.markedLeastSolution m R) := by
    intro R k j
    rw [← congrFun hfix R, markedEval_eq_sum_C, map_sum]
    exact Finset.single_le_sum (f := fun k ↦ PowerSeries.coeff j (C (F.coeff R k) * X ^ m R k *
      ∏ S, F.markedLeastSolution m S ^ F.exponent R k S))
      (fun k _ ↦ coeff_mul_nonneg (coeff_C_mul_X_pow_nonneg (F.coeff_nonneg R k) _)
        (coeff_prod_nonneg _ fun S _ ↦ coeff_pow_nonneg (h0 S) _) j) (Finset.mem_univ k)
  have hprod : ∀ R (k : F.Monomial R) (e : V → ℕ),
      (∀ T, 0 < PowerSeries.coeff (e T) (F.markedLeastSolution m T)) →
      0 < PowerSeries.coeff (∑ S, F.exponent R k S * e S)
        (∏ S, F.markedLeastSolution m S ^ F.exponent R k S) := fun R k e he ↦
    coeff_prod_pos _ (fun S _ ↦ coeff_pow_nonneg (h0 S) _) _
      fun S _ ↦ coeff_pow_pos (h0 S) (he S) _
  have hshift : ∀ R (k : F.Monomial R) (i : ℕ), 0 < F.coeff R k →
      0 < PowerSeries.coeff i (∏ S, F.markedLeastSolution m S ^ F.exponent R k S) →
      0 < PowerSeries.coeff (m R k + i) (F.markedLeastSolution m R) := by
    intro R k i hk hi
    refine lt_of_lt_of_le ?_ (hterm R k (m R k + i))
    rw [mul_comm (C _), mul_assoc, coeff_X_pow_mul', if_pos (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, coeff_C_mul]
    exact mul_pos hk hi
  induction hR with
  | marked k hk hm => exact ⟨_, Nat.add_pos_left hm _, hshift _ k _ hk (hprod _ k d hd)⟩
  | @child R S k hk he _ ih =>
    obtain ⟨j, hj, hjpos⟩ := ih
    set e := Function.update d S j with hedef
    have he' : ∀ T, 0 < PowerSeries.coeff (e T) (F.markedLeastSolution m T) := fun T ↦ by
      rcases eq_or_ne T S with rfl | hT
      · simpa [hedef] using hjpos
      · simpa [hedef, hT] using hd T
    have hsum : 0 < ∑ S', F.exponent R k S' * e S' := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun S' ↦ F.exponent R k S' * e S')
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S))
      simpa [hedef] using Nat.mul_pos he hj
    exact ⟨_, Nat.add_pos_right _ hsum, hshift _ k _ hk (hprod _ k e he')⟩

/-- **An emitting coordinate has constant coefficient below the least solution of the
system**, when the latter is finite and nonzero at every variable. -/
theorem constantCoeff_markedLeastSolution_lt_toReal (hfin : ∀ T, F.leastSolution T ≠ ⊤)
    (hne : ∀ T, F.leastSolution T ≠ 0) {R : V} (hR : F.IsEmitting m R) :
    constantCoeff (F.markedLeastSolution m R) < (F.leastSolution R).toReal := by
  obtain ⟨j, hj, hjpos⟩ := exists_coeff_markedLeastSolution_pos_of_isEmitting hfin hne hR
  have h := sum_le_hasSum {0, j} (fun i _ ↦ coeff_markedLeastSolution_nonneg R i)
    (hasSum_coeff_markedLeastSolution (m := m) (hfin R))
  rw [Finset.sum_pair hj.ne] at h
  rw [← coeff_zero_eq_constantCoeff_apply]
  linarith

/-- **When the process dies out, an emitting coordinate has constant coefficient below one.** -/
theorem constantCoeff_markedLeastSolution_lt_one (h1 : F.leastSolution = 1) {R : V}
    (hR : F.IsEmitting m R) : constantCoeff (F.markedLeastSolution m R) < 1 := by
  have h := constantCoeff_markedLeastSolution_lt_toReal (fun T ↦ by simp [h1])
    (fun T ↦ by simp [h1]) hR
  simpa [h1] using h

end MonotonePolySystem
