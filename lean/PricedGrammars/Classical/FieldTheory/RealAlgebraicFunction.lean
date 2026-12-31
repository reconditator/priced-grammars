/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Polynomial
import PricedGrammars.Classical.FieldTheory.JacobianAlgebraic

/-!
# Analytic solutions of a polynomial system with invertible Jacobian are algebraic functions

Let `I ⊆ ℝ` be a preconnected set and let `z : ι → ℝ → ℝ` be finitely many functions, real-analytic
at every point of `I`, that solve a polynomial system `F_i(x, z(x)) = 0` (`F_i` a polynomial in the
unknowns with coefficients in `ℝ[x]`) at every `x ∈ I`, whose Jacobian in the unknowns is invertible
at one point of `I`. Then every function `g` that is a quotient `r(x, z(x))/s(x, z(x))` of two such
polynomials, with `s(x, z(x)) ≠ 0` on `I`, satisfies one nonzero bivariate polynomial relation
`P(x, g(x)) = 0` with `P ∈ ℝ[x][y]`, at every point of `I`.

The proof: the polynomials vanishing on the curve `x ↦ (x, z(x))` form a prime ideal (the identity
theorem for analytic functions), the solution is a point of the fraction field of the quotient
where the system's Jacobian is invertible, so every coordinate is algebraic over `ℝ[x]`
(`MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero`), and the relation is read back at each
`x ∈ I` through the localization away from `s`.

## Main results

* `RealAlgebraicFunction.analyticAt_tsum_pow_mul` — a power series with nonnegative coefficients,
  summable at `x₁`, is analytic at every `x₀` with `|x₀| < x₁`.
* `RealAlgebraicFunction.vanishingIdeal_isPrime` — the polynomials vanishing on an analytic curve
  over a nonempty preconnected set form a prime ideal.
* `RealAlgebraicFunction.exists_rel_of_isRatFn` — the main theorem above.
* `RealAlgebraicFunction.IsRatFn` and its closure lemmas (`add`, `sub`, `mul`, `inv`, `div`,
  `sum`, `prod`, `pow`, `det`, `inv_apply`): the functions that are quotients of polynomial
  expressions in `x` and `z(x)` with a denominator that does not vanish on `I`.

## Modeling decisions

* The unknowns and the parameter are kept apart: the system lives in `MvPolynomial ι ℝ[X]`, read
  at `x` by `evalAt z x`, which evaluates the coefficients at `x` and the unknowns at `z(x)`.
* A relation is `(P.map (Polynomial.evalRingHom x)).eval (g x) = 0` for `P : ℝ[X][X]`: the outer
  variable is the function value, the inner one the parameter `x`.
* The relation `P` is nonzero as a bivariate polynomial; it is not claimed that its leading
  coefficient in the function value is nonzero on `I`.

## Scope

Real parameter, real values, a preconnected set `I`, open or not, with the functions analytic on a
neighbourhood of each of its points; the Jacobian is asked to be invertible at one point of `I`
only. Nothing is said outside `I`, and nothing about the degree of `P`.
-/

@[expose] public section

open MvPolynomial Polynomial Filter Topology

namespace RealAlgebraicFunction

variable {ι : Type*}

/-- Reading a polynomial of the system at the parameter `x`: coefficients in `ℝ[X]` evaluated at
`x`, unknowns at `z(x)`. -/
noncomputable def evalAt (z : ι → ℝ → ℝ) (x : ℝ) : MvPolynomial ι ℝ[X] →+* ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.evalRingHom x) fun i => z i x

lemma evalAt_C (z : ι → ℝ → ℝ) (x : ℝ) (a : ℝ[X]) :
    evalAt z x (MvPolynomial.C a) = a.eval x := by
  simp [evalAt]

lemma evalAt_X (z : ι → ℝ → ℝ) (x : ℝ) (i : ι) : evalAt z x (MvPolynomial.X i) = z i x := by
  simp [evalAt]

/-! ### Power series with nonnegative coefficients are analytic inside their domain -/

/-- **A power series with nonnegative coefficients summable at `x₁` is analytic** at every `x₀`
with `|x₀| < x₁`. -/
theorem analyticAt_tsum_pow_mul {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {x₀ x₁ : ℝ}
    (hs : Summable fun n => x₁ ^ n * a n) (hx : |x₀| < x₁) :
    AnalyticAt ℝ (fun x => ∑' n, x ^ n * a n) x₀ := by
  set p := FormalMultilinearSeries.ofScalars ℝ a
  have hx1 : 0 ≤ x₁ := (abs_nonneg _).trans hx.le
  set r : NNReal := ⟨x₁, hx1⟩
  have hrad : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    simp only [p, r, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (ha _)]
    have h' : Summable fun n => a n * x₁ ^ n := by simpa [mul_comm] using hs
    exact h'
  have hball : edist x₀ 0 < p.radius := by
    refine lt_of_lt_of_le ?_ hrad
    rw [edist_zero_right, Real.enorm_eq_ofReal_abs, show (r : ENNReal) = ENNReal.ofReal x₁ from
      (ENNReal.ofReal_eq_coe_nnreal hx1).symm]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [abs_nonneg x₀])).2 hx
  have hpos : 0 < p.radius := lt_of_le_of_lt bot_le hball
  have h := (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hball
  convert h using 1
  funext x
  change _ = FormalMultilinearSeries.ofScalarsSum a x
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp [smul_eq_mul, mul_comm]

/-! ### The vanishing ideal of an analytic curve is prime -/

/-- The polynomials of the system that vanish along the curve `x ↦ (x, z(x))` on `I`. -/
def vanishingIdeal (I : Set ℝ) (z : ι → ℝ → ℝ) : Ideal (MvPolynomial ι ℝ[X]) where
  carrier := {p | ∀ x ∈ I, evalAt z x p = 0}
  add_mem' ha hb x hx := by simp [ha x hx, hb x hx]
  zero_mem' _ _ := map_zero _
  smul_mem' c p hp x hx := by simp [smul_eq_mul, hp x hx]

lemma mem_vanishingIdeal {I : Set ℝ} {z : ι → ℝ → ℝ} {p : MvPolynomial ι ℝ[X]} :
    p ∈ vanishingIdeal I z ↔ ∀ x ∈ I, evalAt z x p = 0 := Iff.rfl

/-- Reading a polynomial along an analytic curve gives an analytic function. -/
theorem analyticOnNhd_evalAt {I : Set ℝ} {z : ι → ℝ → ℝ} (hz : ∀ i, AnalyticOnNhd ℝ (z i) I)
    (p : MvPolynomial ι ℝ[X]) : AnalyticOnNhd ℝ (fun x => evalAt z x p) I := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro x _
    simp only [evalAt_C]
    exact AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) a x (Set.mem_univ x)
  | add p q hp hq =>
    intro x hx
    simp only [map_add]
    exact (hp x hx).add (hq x hx)
  | mul_X p i hp =>
    intro x hx
    simp only [map_mul, evalAt_X]
    exact (hp x hx).mul (hz i x hx)

/-- **The vanishing ideal of an analytic curve is prime** over a nonempty preconnected set. -/
theorem vanishingIdeal_isPrime {I : Set ℝ} (hpc : IsPreconnected I)
    (hne : I.Nonempty) {z : ι → ℝ → ℝ} (hz : ∀ i, AnalyticOnNhd ℝ (z i) I) :
    (vanishingIdeal I z).IsPrime := by
  refine ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · obtain ⟨x, hx⟩ := hne
    have h1 : (1 : MvPolynomial ι ℝ[X]) ∈ vanishingIdeal I z := h ▸ Submodule.mem_top
    simpa using h1 x hx
  · exact (analyticOnNhd_evalAt hz p).eq_zero_or_eq_zero_of_mul_eq_zero
      (analyticOnNhd_evalAt hz q) (fun x hx => by simpa using hpq x hx) hpc

/-! ### Rational functions along the curve -/

/-- `g` is a **rational function along the curve** `x ↦ (x, z(x))` on `I`: a quotient
`r(x, z(x))/s(x, z(x))` of two polynomials of the system whose denominator does not vanish on
`I`. -/
def IsRatFn (I : Set ℝ) (z : ι → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ r s : MvPolynomial ι ℝ[X], ∀ x ∈ I, evalAt z x s ≠ 0 ∧ g x = evalAt z x r / evalAt z x s

namespace IsRatFn

variable {I : Set ℝ} {z : ι → ℝ → ℝ} {g h : ℝ → ℝ}

theorem congr (hg : IsRatFn I z g) (he : ∀ x ∈ I, g x = h x) : IsRatFn I z h := by
  obtain ⟨r, s, hrs⟩ := hg
  exact ⟨r, s, fun x hx => ⟨(hrs x hx).1, by rw [← he x hx]; exact (hrs x hx).2⟩⟩

theorem poly (p : MvPolynomial ι ℝ[X]) : IsRatFn I z fun x => evalAt z x p :=
  ⟨p, 1, fun x _ => ⟨by simp, by simp⟩⟩

theorem const (c : ℝ) : IsRatFn I z fun _ => c :=
  (poly (MvPolynomial.C (Polynomial.C c))).congr fun x _ => by simp [evalAt_C]

theorem param : IsRatFn I z fun x => x :=
  (poly (MvPolynomial.C Polynomial.X)).congr fun x _ => by simp [evalAt_C]

theorem coord (i : ι) : IsRatFn I z (z i) :=
  (poly (MvPolynomial.X i)).congr fun x _ => evalAt_X z x i

/-- **A sum of rational functions along the curve is one**: if `g` and `h` are rational functions
along the curve `x ↦ (x, z(x))` on `I`, so is `g + h`. -/
theorem add (hg : IsRatFn I z g) (hh : IsRatFn I z h) : IsRatFn I z fun x => g x + h x := by
  obtain ⟨r₁, s₁, h₁⟩ := hg
  obtain ⟨r₂, s₂, h₂⟩ := hh
  refine ⟨r₁ * s₂ + r₂ * s₁, s₁ * s₂, fun x hx => ?_⟩
  obtain ⟨a₁, b₁⟩ := h₁ x hx
  obtain ⟨a₂, b₂⟩ := h₂ x hx
  refine ⟨by simpa using mul_ne_zero a₁ a₂, ?_⟩
  change g x + h x = _
  rw [b₁, b₂, div_add_div _ _ a₁ a₂]
  simp only [map_add, map_mul]
  ring

/-- **A product of rational functions along the curve is one**: if `g` and `h` are rational
functions along the curve `x ↦ (x, z(x))` on `I`, so is `g · h`. -/
theorem mul (hg : IsRatFn I z g) (hh : IsRatFn I z h) : IsRatFn I z fun x => g x * h x := by
  obtain ⟨r₁, s₁, h₁⟩ := hg
  obtain ⟨r₂, s₂, h₂⟩ := hh
  refine ⟨r₁ * r₂, s₁ * s₂, fun x hx => ?_⟩
  obtain ⟨a₁, b₁⟩ := h₁ x hx
  obtain ⟨a₂, b₂⟩ := h₂ x hx
  refine ⟨by simpa using mul_ne_zero a₁ a₂, ?_⟩
  change g x * h x = _
  rw [b₁, b₂, div_mul_div_comm]
  simp only [map_mul]

/-- **A difference of rational functions along the curve is one**: if `g` and `h` are rational
functions along the curve `x ↦ (x, z(x))` on `I`, so is `g − h`. -/
theorem sub (hg : IsRatFn I z g) (hh : IsRatFn I z h) : IsRatFn I z fun x => g x - h x :=
  (hg.add ((const (-1)).mul hh)).congr fun _ _ => by ring

/-- **The inverse of a rational function along the curve is one**: if `g` is a rational function
along the curve `x ↦ (x, z(x))` on `I` and vanishes nowhere on `I`, so is `g⁻¹`. -/
theorem inv (hg : IsRatFn I z g) (hne : ∀ x ∈ I, g x ≠ 0) : IsRatFn I z fun x => (g x)⁻¹ := by
  obtain ⟨r, s, hrs⟩ := hg
  refine ⟨s, r, fun x hx => ?_⟩
  obtain ⟨a, b⟩ := hrs x hx
  have hr : evalAt z x r ≠ 0 := fun h0 => hne x hx (by rw [b, h0, zero_div])
  exact ⟨hr, by change (g x)⁻¹ = _; rw [b, inv_div]⟩

/-- **A quotient of rational functions along the curve is one**: if `g` and `h` are rational
functions along the curve `x ↦ (x, z(x))` on `I` and `h` vanishes nowhere on `I`, so is `g / h`. -/
theorem div (hg : IsRatFn I z g) (hh : IsRatFn I z h) (hne : ∀ x ∈ I, h x ≠ 0) :
    IsRatFn I z fun x => g x / h x :=
  (hg.mul (hh.inv hne)).congr fun _ _ => (div_eq_mul_inv _ _).symm

/-- **A finite sum of rational functions along the curve is one**: if `f a` is a rational function
along the curve `x ↦ (x, z(x))` on `I` for every `a` in the finite set `t`, so is
`x ↦ Σ_{a ∈ t} f a x`. -/
theorem sum {α : Type*} (t : Finset α) {f : α → ℝ → ℝ} (hf : ∀ a ∈ t, IsRatFn I z (f a)) :
    IsRatFn I z fun x => ∑ a ∈ t, f a x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (const 0).congr fun x _ => by simp
  | insert a t ha ih =>
    refine ((hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))).congr fun x _ => ?_
    rw [Finset.sum_insert ha]

/-- **A finite product of rational functions along the curve is one**: if `f a` is a rational
function along the curve `x ↦ (x, z(x))` on `I` for every `a` in the finite set `t`, so is
`x ↦ Π_{a ∈ t} f a x`. -/
theorem prod {α : Type*} (t : Finset α) {f : α → ℝ → ℝ} (hf : ∀ a ∈ t, IsRatFn I z (f a)) :
    IsRatFn I z fun x => ∏ a ∈ t, f a x := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (const 1).congr fun x _ => by simp
  | insert a t ha ih =>
    refine ((hf a (Finset.mem_insert_self a t)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))).congr fun x _ => ?_
    rw [Finset.prod_insert ha]

/-- **A power of a rational function along the curve is one**: if `g` is a rational function along
the curve `x ↦ (x, z(x))` on `I`, so is `g ^ n` for every natural number `n`. -/
theorem pow (hg : IsRatFn I z g) (n : ℕ) : IsRatFn I z fun x => g x ^ n :=
  (prod (Finset.range n) fun _ _ => hg).congr fun x _ => by simp

/-- The determinant of a matrix of rational functions along the curve is a rational function along
it. -/
theorem det {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (hA : ∀ i j, IsRatFn I z fun x => A x i j) : IsRatFn I z fun x => (A x).det := by
  refine (sum Finset.univ fun σ _ => (const ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul
    (prod Finset.univ fun i _ => hA (σ i) i)).congr fun x _ => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

/-- The entries of the inverse of a matrix of rational functions along the curve are rational
functions along it, when its determinant vanishes nowhere on `I`. -/
theorem inv_apply {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    (hA : ∀ i j, IsRatFn I z fun x => A x i j) (hdet : ∀ x ∈ I, (A x).det ≠ 0) (i j : n) :
    IsRatFn I z fun x => (A x)⁻¹ i j := by
  have hadj : IsRatFn I z fun x => (A x).adjugate i j := by
    refine (det (A := fun x => (A x).updateRow j (Pi.single i 1)) fun k l => ?_).congr
      fun x _ => (Matrix.adjugate_apply _ _ _).symm
    by_cases hk : k = j
    · subst hk
      exact (const ((Pi.single i 1 : n → ℝ) l)).congr fun x _ => by simp
    · exact (hA k l).congr fun x _ => by simp [Matrix.updateRow_ne hk]
  refine ((det hA).inv (fun x hx => hdet x hx) |>.mul hadj).congr fun x _ => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']

end IsRatFn

/-- **Analytic solutions of a polynomial system with invertible Jacobian are algebraic
functions.** If `z` is analytic at every point of the nonempty preconnected set `I` and solves
`F_i(x, z(x)) = 0` there, with the Jacobian `det (∂F_i/∂z_j)` nonzero at one point of `I`, then
every rational function `g` along the curve satisfies a nonzero relation `P(x, g(x)) = 0` with
`P ∈ ℝ[x][y]`, at every `x ∈ I`. -/
theorem exists_rel_of_isRatFn [Fintype ι] [DecidableEq ι] {I : Set ℝ}
    (hpc : IsPreconnected I) {z : ι → ℝ → ℝ} (hz : ∀ i, AnalyticOnNhd ℝ (z i) I)
    (F : ι → MvPolynomial ι ℝ[X]) (hF : ∀ i, ∀ x ∈ I, evalAt z x (F i) = 0)
    (hJ : ∃ x₀ ∈ I, (Matrix.of fun i j => evalAt z x₀ (pderiv j (F i))).det ≠ 0)
    {g : ℝ → ℝ} (hg : IsRatFn I z g) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ x ∈ I, (P.map (Polynomial.evalRingHom x)).eval (g x) = 0 := by
  obtain ⟨x₀, hx₀, hdet₀⟩ := hJ
  set 𝔭 := vanishingIdeal I z
  have : 𝔭.IsPrime := vanishingIdeal_isPrime hpc ⟨x₀, hx₀⟩ hz
  set B := MvPolynomial ι ℝ[X] ⧸ 𝔭
  set L := FractionRing B
  set φ : MvPolynomial ι ℝ[X] →ₐ[ℝ[X]] L :=
    (IsScalarTower.toAlgHom ℝ[X] B L).comp (Ideal.Quotient.mkₐ ℝ[X] 𝔭)
  set η : ι → L := fun i => φ (X i)
  have key : ∀ p, MvPolynomial.aeval η p = φ p := fun p => by
    rw [MvPolynomial.aeval_unique φ]; rfl
  have hφ0 : ∀ p, φ p = 0 ↔ p ∈ 𝔭 := fun p => by
    change algebraMap B L (Ideal.Quotient.mk 𝔭 p) = 0 ↔ _
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hP : ∀ i, MvPolynomial.aeval η (F i) = 0 := fun i => by rw [key, hφ0]; exact hF i
  have hdet : (Matrix.of fun i j => MvPolynomial.aeval η (pderiv j (F i))).det ≠ 0 := by
    have : (Matrix.of fun i j => MvPolynomial.aeval η (pderiv j (F i))) =
        (φ : MvPolynomial ι ℝ[X] →+* L).mapMatrix (Matrix.of fun i j => pderiv j (F i)) := by
      ext i j; simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]; exact key _
    rw [this, ← RingHom.map_det]
    change φ _ ≠ 0
    rw [Ne, hφ0]
    intro hmem
    apply hdet₀
    have := hmem x₀ hx₀
    rw [RingHom.map_det] at this
    convert this using 2
    ext i j
    rfl
  have hη : ∀ i, IsAlgebraic ℝ[X] (η i) := fun i =>
    MvPolynomial.isAlgebraic_of_det_jacobian_ne_zero η F hP hdet i
  have hφalg : ∀ p, IsAlgebraic ℝ[X] (φ p) := fun p => by
    rw [← key]
    have hle : Algebra.adjoin ℝ[X] (Set.range η) ≤ Subalgebra.algebraicClosure ℝ[X] L :=
      Algebra.adjoin_le fun _ ⟨i, hi⟩ => hi ▸ hη i
    refine hle ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have hBalg : ∀ p, IsAlgebraic ℝ[X] (Ideal.Quotient.mk 𝔭 p) := fun p =>
    (isAlgebraic_algebraMap_iff (IsFractionRing.injective B L)).1 (hφalg p)
  obtain ⟨r, s, hrs⟩ := hg
  set b : B := Ideal.Quotient.mk 𝔭 s
  set C := Localization.Away b
  set k : C := IsLocalization.Away.invSelf b * algebraMap B C (Ideal.Quotient.mk 𝔭 r)
  have hkb : algebraMap B C b * k = algebraMap B C (Ideal.Quotient.mk 𝔭 r) := by
    simp only [k, ← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul]
  have hCalg : ∀ p, IsAlgebraic ℝ[X] (algebraMap B C (Ideal.Quotient.mk 𝔭 p)) := fun p =>
    (hBalg p).algHom (IsScalarTower.toAlgHom ℝ[X] B C)
  have hk : IsAlgebraic ℝ[X] k :=
    IsAlgebraic.of_mul (IsLocalization.Away.algebraMap_isUnit b).mem_nonZeroDivisors
      (hCalg s) (hkb ▸ hCalg r)
  obtain ⟨P, hP0, hPk⟩ := hk
  refine ⟨P, hP0, fun x hx => ?_⟩
  obtain ⟨hs0, hgx⟩ := hrs x hx
  set evB : B →+* ℝ := Ideal.Quotient.lift 𝔭 (evalAt z x) fun p hp => hp x hx
  have hbu : IsUnit (evB b) := isUnit_iff_ne_zero.2 (by
    exact hs0)
  set evC : C →+* ℝ := IsLocalization.Away.lift b hbu
  have hevC : ∀ p, evC (algebraMap B C (Ideal.Quotient.mk 𝔭 p)) = evalAt z x p := fun p => by
    simp only [evC, IsLocalization.Away.lift, IsLocalization.lift_eq]
    rfl
  have hcoef : ∀ a, algebraMap ℝ[X] C a = algebraMap B C (Ideal.Quotient.mk 𝔭 (MvPolynomial.C a)) :=
    fun a => by rw [IsScalarTower.algebraMap_apply ℝ[X] B C]; rfl
  have hcomp : evC.comp (algebraMap ℝ[X] C) = Polynomial.evalRingHom x := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, hcoef, hevC, evalAt_C, Polynomial.coe_evalRingHom]
  have hkx : evC k = g x := by
    have h := congrArg evC hkb
    rw [map_mul, hevC, hevC] at h
    rw [hgx, eq_div_iff hs0, mul_comm, h]
  have := congrArg evC hPk
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hcomp, hkx, map_zero] at this
  rw [Polynomial.eval_map]
  exact this

end RealAlgebraicFunction

end
