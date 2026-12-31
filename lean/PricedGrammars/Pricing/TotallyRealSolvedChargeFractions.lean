/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.TotallyRealSolvedChargeConstruction
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Real.Irrational
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.FieldTheory.InterlacedPartialFractions

/-!
# Every positive totally real algebraic number is a solved charge at a rational share vector

A positive real algebraic number all of whose conjugates are real is the solved charge, at the
start, of a two-rule admissible skeleton at a positive rational charge and a rational share
vector (positive shares summing to the number of productions at each rule). The start rule has
one terminal production and `k + 1` identical productions `⟨S⟩`; the second rule has two terminal
productions and `k` productions `⟨S⟩` with their own charges.

The construction sends the number by a rational Möbius map to a positive number whose other
conjugates are negative, and writes its inverse as `c + ∑ i, w i / (z + β i)` with
positive rationals and poles so close above the negative conjugates that `∑ i, w i < 1`
(`Polynomial.exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly`, in
`PricedGrammars.Classical.FieldTheory.InterlacedPartialFractions`); the slack `1 - ∑ i, w i` is
the share left for the terminal productions of the second rule.

## Main definitions

* `PricedGrammars.TotallyRealShareVectorWitness.normCharge`, `normShares` — the charge and the
  shares on `PricedGrammars.TotallyRealSolvedChargeWitness.mobiusGrammar`.

## Main results

* `PricedGrammars.TotallyRealShareVectorWitness.chargedLfp_normGrammar` — at positive data, a
  positive pair solving the two pricing equations is the solved charge.
* `exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal`
  — **every positive real algebraic number all of whose conjugates are real is the solved charge
  at the start of an admissible two-rule skeleton at a positive rational charge and a rational
  share vector.**

* `Polynomial.isIntegral_and_real_roots_minpoly_of_natDegree_le_two` — a real root `y` of a
  nonzero polynomial over `ℚ` of degree at most two is algebraic over `ℚ`, and every complex root
  of its minimal polynomial is real; `Polynomial.isIntegral_and_real_roots_minpoly_rat` is the same
  for a rational number.
* `TotallyRealShareVectorWitness.exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_three`
  — the three clauses of the totally real result at a share vector, in one statement: every
  positive totally real algebraic number, every positive real root of a nonzero rational
  polynomial of degree at most two, and every positive rational.
* `PricedGrammars.TotallyRealShareVectorWitness.exists_oneRule_isShareVector_chargedLfp_eq_iff`
  — **the one-rule column at share vectors**: `y` is the solved charge of an admissible one-rule
  skeleton at a positive rational charge and a rational share vector exactly when `y > 0`, `y`
  is algebraic and every other conjugate is a negative real (the column at unnormalised shares).
* `PricedGrammars.TotallyRealShareVectorWitness.goldenSquare_two_rules_needed` — `(3 + √5) / 2`
  is a two-rule solved charge at a share vector and no one-rule one: two rules are the least.

## Modeling decisions

* The conjugates of a real algebraic `y` are the complex roots of `minpoly ℚ y`; "totally real"
  is `∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0`.
* Admissibility is `Skeleton.IsAdmissibleGrammar` at the start, rule `0`; a share vector is
  `Skeleton.IsShareVector`; rationality of the data is `∀ R p, ∃ q : ℚ, γ R p = q`.
* The skeleton is `mobiusGrammar k`, which has `k + 2` productions at each rule, so the start
  rule carries `k + 1` identical productions `⟨S⟩` (each with the same charge and share).
  Productions with the same references and charge add their shares in the pricing equation, so
  this prices as `T → ⟨S⟩ | ε` at shares `(2ω, 2 - 2ω)` with `ω = 1/2`.
* The charges are scaled by `q² / (2 (q - p))` against the Möbius data `p < q`; the pricing
  equation is homogeneous of degree `-1` in the charges, so scaling moves the solved charge by
  the same factor.

## Scope

* The totally real result uses two rules for every degree, including degree one; the one-rule
  column at share vectors and the number `(3 + √5) / 2` needing two rules are treated below.
* The converse (every solved charge at rational data is algebraic) and the question whether a
  solved charge can have a non-real conjugate are not treated here.
* No bound on the size of the rational data is given here.
* Numbers with a non-real conjugate are not treated here.

## Tags

witness, solved charge, totally real, share vector, partial fractions, Möbius transformation
-/

@[expose] public section

noncomputable section

namespace Polynomial

open Finset

/-- A real root `y` of a nonzero rational polynomial of degree at most two is algebraic over `ℚ`,
and every complex root of its minimal polynomial is real. -/
lemma isIntegral_and_real_roots_minpoly_of_natDegree_le_two {y : ℝ} {P : ℚ[X]} (hP : P ≠ 0)
    (hd : P.natDegree ≤ 2) (hy : aeval y P = 0) :
    IsIntegral ℚ y ∧ ∀ z : ℂ, aeval z (minpoly ℚ y) = 0 → z.im = 0 := by
  have hint : IsIntegral ℚ y := IsAlgebraic.isIntegral ⟨P, hP, hy⟩
  refine ⟨hint, fun z hz => ?_⟩
  have hdvd : minpoly ℚ y ∣ P := minpoly.dvd ℚ y hy
  have hq2 : (minpoly ℚ y).natDegree ≤ 2 :=
    (natDegree_le_of_dvd hdvd hP).trans hd
  have hqm : (minpoly ℚ y).Monic := minpoly.monic hint
  have hqy : aeval y (minpoly ℚ y) = 0 := minpoly.aeval ℚ y
  have hpos : 0 < (minpoly ℚ y).natDegree := minpoly.natDegree_pos hint
  have hxe : ∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),
      aeval x (minpoly ℚ y) = x ^ (minpoly ℚ y).natDegree +
        ∑ i ∈ Finset.range (minpoly ℚ y).natDegree, (minpoly ℚ y).coeff i • x ^ i := by
    intro K _ _ x
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hqm.coeff_natDegree]
    simp [add_comm]
  have hq : (minpoly ℚ y).natDegree = 1 ∨ (minpoly ℚ y).natDegree = 2 := by omega
  rcases hq with h | h
  · have h1 := hxe z
    have h2 := hxe (y : ℂ)
    rw [h] at h1
    simp only [Finset.sum_range_one, pow_one, pow_zero, mul_one, Algebra.smul_def] at h1
    rw [hz] at h1
    have : z = -((minpoly ℚ y).coeff 0 : ℂ) := by
      have := h1; simp at this; linear_combination -this
    rw [this]; simp
  · have h1 := hxe z
    have h2 := hxe (y : ℂ)
    have hy' : aeval (y : ℂ) (minpoly ℚ y) = 0 := by
      have := aeval_algebraMap_apply ℂ y (minpoly ℚ y)
      rw [hqy, map_zero] at this
      exact this
    rw [h] at h1 h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, pow_zero,
      Algebra.smul_def, mul_one] at h1 h2
    rw [hz] at h1; rw [hy'] at h2
    have hb : ((algebraMap ℚ ℂ) ((minpoly ℚ y).coeff 1)) =
      ((((minpoly ℚ y).coeff 1 : ℚ) : ℝ) : ℂ) := by simp
    have hfac : (z - y) * (z + y + (((minpoly ℚ y).coeff 1 : ℚ) : ℂ)) = 0 := by
      simp only [eq_ratCast] at h1 h2
      linear_combination h2 - h1
    rcases mul_eq_zero.mp hfac with h3 | h3
    · have : z = y := sub_eq_zero.mp h3
      rw [this]; simp
    · have : z = -(y : ℂ) - (((minpoly ℚ y).coeff 1 : ℚ) : ℂ) := by linear_combination h3
      rw [this]; simp

/-- A rational number: the minimal polynomial is linear, so its roots are real. -/
lemma isIntegral_and_real_roots_minpoly_rat (q : ℚ) :
    IsIntegral ℚ (q : ℝ) ∧ ∀ z : ℂ, aeval z (minpoly ℚ (q : ℝ)) = 0 → z.im = 0 := by
  refine isIntegral_and_real_roots_minpoly_of_natDegree_le_two (P := X - C q) (X_sub_C_ne_zero q)
    (by rw [natDegree_X_sub_C]; norm_num) (by simp)

end Polynomial

namespace PricedGrammars

namespace TotallyRealShareVectorWitness

open Skeleton TotallyRealSolvedChargeWitness

/-- The charge of the share-vector witness on `mobiusGrammar k`: at the start rule `0`, `g₀` on
the terminal production and `g` on the `k + 1` productions `⟨S⟩`; at rule `1`, `t` on the two
terminal productions and `a i` on the `i`-th production `⟨S⟩`. -/
def normCharge {k : ℕ} (g₀ g t : ℚ) (a : Fin k → ℚ) : (mobiusGrammar k).ProdFun :=
  fun r p ↦ ((Fin.cases (if r = 0 then g₀ else t)
    (fun j ↦ if r = 0 then g else Fin.cases t a j) p : ℚ) : ℝ)

/-- The shares of the share-vector witness on `mobiusGrammar k`: at the start rule `0`, `a₀` on the
terminal production and `a₁` on each production `⟨S⟩`; at rule `1`, `n₀` on each terminal production
and `w i` on the `i`-th production `⟨S⟩`. It is
`PricedGrammars.TotallyRealShareVectorWitness.normCharge`, by definition. -/
def normShares {k : ℕ} (a₀ a₁ n₀ : ℚ) (w : Fin k → ℚ) : (mobiusGrammar k).ProdFun :=
  normCharge a₀ a₁ n₀ w

/-- The pricing operator of the share-vector witness at the start rule, at the charge
`normCharge g₀ g t a` and the shares `normShares a₀ a₁ n₀ w`. -/
lemma chargedPhiAtShares_normGrammar_zero {k : ℕ} (g₀ g t : ℚ) (a : Fin k → ℚ)
    (a₀ a₁ n₀ : ℚ) (w : Fin k → ℚ) (x : Fin 2 → ℝ) :
    (mobiusGrammar k).chargedPhiAtShares (normCharge g₀ g t a) (normShares a₀ a₁ n₀ w) x 0 =
      (k + 2) / (a₀ * (g₀ : ℝ)⁻¹ + (k + 1) * (a₁ * ((g : ℝ) + x 1)⁻¹)) := by
  simp only [chargedPhiAtShares, prodCharge, mobiusGrammar_n,
    sum_mobiusGrammar_production, Fin.sum_univ_two]
  simp [mobiusGrammar, normCharge, normShares]

/-- The pricing operator of the share-vector witness at rule `1`, at the charge
`normCharge g₀ g t a` and the shares `normShares a₀ a₁ n₀ w`. -/
lemma chargedPhiAtShares_normGrammar_one {k : ℕ} (g₀ g t : ℚ) (a : Fin k → ℚ)
    (a₀ a₁ n₀ : ℚ) (w : Fin k → ℚ) (x : Fin 2 → ℝ) :
    (mobiusGrammar k).chargedPhiAtShares (normCharge g₀ g t a) (normShares a₀ a₁ n₀ w) x 1 =
      (k + 2) / (2 * (n₀ * (t : ℝ)⁻¹) + ∑ i, (w i : ℝ) * ((a i : ℝ) + x 1)⁻¹) := by
  simp only [chargedPhiAtShares, prodCharge, mobiusGrammar_n,
    sum_mobiusGrammar_production, Fin.sum_univ_two]
  simp [mobiusGrammar, normCharge, normShares, Fin.sum_univ_succ, two_mul, add_assoc]

/-- At positive data the charge of the share-vector witness is positive. -/
lemma normCharge_pos {k : ℕ} {g₀ g t : ℚ} {a : Fin k → ℚ} (hg₀ : 0 < g₀) (hg : 0 < g)
    (ht : 0 < t) (ha : ∀ i, 0 < a i) :
    (mobiusGrammar k).IsPositiveCharge (normCharge g₀ g t a) := by
  intro R p
  change Fin (k + 2) at p
  induction p using Fin.cases with
  | zero => fin_cases R <;> exact Rat.cast_pos.2 (by simpa [normCharge] using ‹_›)
  | succ j =>
    fin_cases R
    · exact Rat.cast_pos.2 hg
    · induction j using Fin.cases with
      | zero => exact Rat.cast_pos.2 ht
      | succ i => exact Rat.cast_pos.2 (ha i)

/-- At positive data the shares of the share-vector witness are unnormalised shares. -/
lemma normShares_pos {k : ℕ} {a₀ a₁ n₀ : ℚ} {w : Fin k → ℚ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hn₀ : 0 < n₀) (hw : ∀ i, 0 < w i) :
    (mobiusGrammar k).IsUnnormalizedShares (normShares a₀ a₁ n₀ w) := by
  intro R p
  change Fin (k + 2) at p
  fin_cases R
  · induction p using Fin.cases with
    | zero => exact Rat.cast_pos.2 ha₀
    | succ j => exact Rat.cast_pos.2 ha₁
  · induction p using Fin.cases with
    | zero => exact Rat.cast_pos.2 hn₀
    | succ j =>
      induction j using Fin.cases with
      | zero => exact Rat.cast_pos.2 hn₀
      | succ i => exact Rat.cast_pos.2 (hw i)

/-- The shares of the share-vector witness sum to the number of productions at every rule when
`a₀ + (k + 1) a₁ = k + 2` and `2 n₀ + ∑ i, w i = k + 2`. -/
lemma isShareNormalized_normShares {k : ℕ} {a₀ a₁ n₀ : ℚ} {w : Fin k → ℚ}
    (h0 : a₀ + (k + 1) * a₁ = k + 2) (h1 : 2 * n₀ + ∑ i, w i = k + 2) :
    (mobiusGrammar k).IsShareNormalized (normShares a₀ a₁ n₀ w) := by
  intro R
  rw [mobiusGrammar_n, sum_mobiusGrammar_production]
  fin_cases R
  · have : ((a₀ + (k + 1) * a₁ : ℚ) : ℝ) = ((k + 2 : ℚ) : ℝ) := by rw [h0]
    push_cast at this
    simp [normShares, normCharge, mobiusGrammar]
    linarith
  · have : ((2 * n₀ + ∑ i, w i : ℚ) : ℝ) = ((k + 2 : ℚ) : ℝ) := by rw [h1]
    push_cast at this
    simp [normShares, normCharge, mobiusGrammar, Fin.sum_univ_succ]
    linarith

/-- **The solved charge of the share-vector witness.** At positive data, a pair `y, b > 0` solving
the pricing equations at the start and at rule `1` is the solved charge. -/
theorem chargedLfp_normGrammar {k : ℕ} {g₀ g t a₀ a₁ n₀ : ℚ} {a w : Fin k → ℚ}
    (hg₀ : 0 < g₀) (hg : 0 < g) (ht : 0 < t) (ha : ∀ i, 0 < a i) (ha₀ : 0 < a₀)
    (ha₁ : 0 < a₁) (hn₀ : 0 < n₀) (hw : ∀ i, 0 < w i) {y b : ℝ} (hy : 0 < y) (hb : 0 < b)
    (hR : (k + 2) / (a₀ * (g₀ : ℝ)⁻¹ + (k + 1) * (a₁ * ((g : ℝ) + b)⁻¹)) = y)
    (hS : (k + 2) / (2 * (n₀ * (t : ℝ)⁻¹) + ∑ i, (w i : ℝ) * ((a i : ℝ) + b)⁻¹) = b) :
    (mobiusGrammar k).chargedLfp (normCharge g₀ g t a) (normShares a₀ a₁ n₀ w) = ![y, b] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (normCharge_pos hg₀ hg ht ha)
    (normShares_pos ha₀ ha₁ hn₀ hw) ⟨fun R ↦ ?_, fun R ↦ ?_⟩
  · fin_cases R
    · exact hy.le
    · exact hb.le
  · fin_cases R
    · simpa [chargedPhiAtShares_normGrammar_zero] using hR
    · simpa [chargedPhiAtShares_normGrammar_one] using hS

/-- **Every positive totally real algebraic number is a solved charge at a rational share
vector.** If `y > 0` is algebraic over `ℚ` and every complex root of its minimal polynomial is
real, there is a two-rule skeleton, admissible at its start, a positive rational charge and a
rational share vector (positive shares summing to the number of productions at each rule) whose
solved charge at the start is `y`. -/
theorem exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal {y : ℝ}
    (hy : 0 < y) (hint : IsIntegral ℚ y)
    (hreal : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0) :
    ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y := by
  obtain ⟨p, q, z, hp, hpq, hz, hyz, k, c, β, w, hc, hβ, hw, hws, he⟩ :=
    Polynomial.exists_rat_mobius_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly hy hint hreal
  have hq : 0 < q := hp.trans hpq
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hk1 : (0 : ℚ) < k + 1 := by positivity
  have hk2 : (0 : ℚ) < k + 2 := by positivity
  set s0 : ℚ := 1 - ∑ i, w i with hs0
  have hs0pos : 0 < s0 := sub_pos.2 hws
  set lam : ℚ := q ^ 2 / (2 * (q - p)) with hlam
  have hlampos : 0 < lam := by positivity
  set g₀ : ℚ := q / 2 with hg₀
  set g : ℚ := q * p / (2 * (q - p)) with hg
  set t : ℚ := lam * (s0 / c) with ht
  set a : Fin k → ℚ := fun i ↦ lam * β i with ha
  set a₀ : ℚ := (k + 2) / 2 with ha₀
  set a₁ : ℚ := (k + 2) / (2 * (k + 1)) with ha₁
  set n₀ : ℚ := (k + 2) * s0 / 2 with hn₀
  set w' : Fin k → ℚ := fun i ↦ (k + 2) * w i with hw'
  have hg₀pos : 0 < g₀ := by positivity
  have hgpos : 0 < g := by positivity
  have htpos : 0 < t := by positivity
  have hapos : ∀ i, 0 < a i := fun i ↦ mul_pos hlampos (hβ i)
  have ha₀pos : 0 < a₀ := by positivity
  have ha₁pos : 0 < a₁ := by positivity
  have hn₀pos : 0 < n₀ := by positivity
  have hw'pos : ∀ i, 0 < w' i := fun i ↦ mul_pos hk2 (hw i)
  have h0 : a₀ + (k + 1) * a₁ = k + 2 := by
    rw [ha₀, ha₁]
    field_simp
    ring
  have h1 : 2 * n₀ + ∑ i, w' i = k + 2 := by
    rw [hw', ← Finset.mul_sum, hn₀, hs0]
    ring
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqpR : (0 : ℝ) < q - p := by exact_mod_cast hqp
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlampos
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hs0R : (0 : ℝ) < s0 := by exact_mod_cast hs0pos
  have hbpos : 0 < (lam : ℝ) * z := mul_pos hlamR hz
  have hR : (k + 2) / (a₀ * (g₀ : ℝ)⁻¹ + (k + 1) * (a₁ * ((g : ℝ) + lam * z)⁻¹)) = y := by
    rw [hyz]
    have h1 : (q : ℝ) * z + p ≠ 0 := by positivity
    have h2 : (p : ℝ) + q * z ≠ 0 := by positivity
    have h3 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hD : (a₀ : ℝ) * (g₀ : ℝ)⁻¹ + (k + 1) * (a₁ * ((g : ℝ) + lam * z)⁻¹) =
        (k + 2) * (z + 1) / (q * z + p) := by
      have hgl : (g : ℝ) + lam * z = q * (p + q * z) / (2 * (q - p)) := by
        rw [hg, hlam]
        push_cast
        field_simp
      rw [hgl, ha₀, ha₁, hg₀]
      push_cast
      field_simp
      ring
    rw [hD]
    field_simp
  have hS : (k + 2) / (2 * (n₀ * (t : ℝ)⁻¹) + ∑ i, (w' i : ℝ) * ((a i : ℝ) + lam * z)⁻¹) =
      lam * z := by
    have hterm : ∀ i, (w' i : ℝ) * ((a i : ℝ) + lam * z)⁻¹ =
        (k + 2) / lam * ((w i : ℝ) / (z + β i)) := fun i ↦ by
      have hβi : (0 : ℝ) < β i := by exact_mod_cast hβ i
      have : (a i : ℝ) + lam * z = lam * (z + β i) := by rw [ha]; push_cast; ring
      rw [this, hw']
      push_cast
      field_simp
    have hden : 2 * ((n₀ : ℝ) * (t : ℝ)⁻¹) + ∑ i, (w' i : ℝ) * ((a i : ℝ) + lam * z)⁻¹ =
        (k + 2) / lam * z⁻¹ := by
      have h2 : 2 * ((n₀ : ℝ) * (t : ℝ)⁻¹) = (k + 2) / lam * c := by
        rw [hn₀, ht]
        push_cast
        field_simp
      simp only [hterm]
      rw [← Finset.mul_sum, h2, ← mul_add, he]
    rw [hden]
    field_simp
  refine ⟨mobiusGrammar k, normCharge g₀ g t a, normShares a₀ a₁ n₀ w',
    ⟨mobiusGrammar_isPreconditioned k, mobiusGrammar_productive k,
      fun R _ p ↦ normCharge_pos hg₀pos hgpos htpos hapos R p⟩,
    normCharge_pos hg₀pos hgpos htpos hapos,
    ⟨normShares_pos ha₀pos ha₁pos hn₀pos hw'pos, isShareNormalized_normShares h0 h1⟩,
    fun _ _ ↦ ⟨_, rfl⟩, fun _ _ ↦ ⟨_, rfl⟩, ?_⟩
  rw [chargedLfp_normGrammar hg₀pos hgpos htpos hapos ha₀pos ha₁pos hn₀pos hw'pos hy hbpos hR hS]
  rfl

/-! ### One rule at a share vector, and the witness that two rules are needed -/

/-- The charge of the one-rule share-vector witness: `t` on the terminal production and `β i` on the
`i`-th production `⟨R⟩`. It is `PricedGrammars.TotallyRealSolvedChargeWitness.oneRuleShares`, by
definition. -/
def oneNormCharge {k : ℕ} (t : ℚ) (β : Fin k → ℚ) : (oneRuleGrammar k).ProdFun :=
  TotallyRealSolvedChargeWitness.oneRuleShares t β

/-- The pricing operator of the one-rule share-vector witness at the charge `oneNormCharge t β` and
the shares `oneRuleShares c w`. -/
lemma chargedPhiAtShares_oneNormGrammar {k : ℕ} (t : ℚ) (β : Fin k → ℚ) (c : ℚ)
    (w : Fin k → ℚ) (x : Fin 1 → ℝ) (R : Fin 1) :
    (oneRuleGrammar k).chargedPhiAtShares (oneNormCharge t β) (oneRuleShares c w) x R =
      (k + 1) / (c * (t : ℝ)⁻¹ + ∑ i, (w i : ℝ) * ((β i : ℝ) + x R)⁻¹) := by
  simp only [chargedPhiAtShares, prodCharge, oneRuleGrammar_n,
    sum_oneRuleGrammar_production, Fintype.sum_subsingleton _ R]
  simp [oneRuleGrammar, oneNormCharge, oneRuleShares]

/-- At positive data the charge of the one-rule share-vector witness is positive. -/
lemma oneNormCharge_pos {k : ℕ} {t : ℚ} {β : Fin k → ℚ} (ht : 0 < t) (hβ : ∀ i, 0 < β i) :
    (oneRuleGrammar k).IsPositiveCharge (oneNormCharge t β) := by
  intro R p
  change Fin (k + 1) at p
  induction p using Fin.cases with
  | zero => exact Rat.cast_pos.2 ht
  | succ i => exact Rat.cast_pos.2 (hβ i)

/-- **The one-rule witness at a share vector.** If `y > 0` is algebraic over `ℚ` and every
complex root of its minimal polynomial other than `y` is a negative real, there is a one-rule
skeleton, admissible, at a positive rational charge and a rational share vector (positive shares
summing to the number of productions) whose solved charge is `y`. -/
theorem exists_oneRule_isShareVector_chargedLfp_eq {y : ℝ} (hy : 0 < y) (hint : IsIntegral ℚ y)
    (hconj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y)) :
    ∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y := by
  obtain ⟨k, c, β, w, hc, hβ, hw, hws, he⟩ :=
    Polynomial.exists_rat_inv_eq_add_sum_div_add_sum_lt_one_of_minpoly hy hint hconj
  have hk : (0 : ℚ) < k + 1 := by positivity
  set s0 : ℚ := 1 - ∑ i, w i with hs0
  have hs0pos : 0 < s0 := sub_pos.2 hws
  set t : ℚ := s0 / c with ht
  have htpos : 0 < t := by positivity
  have hapos : (oneRuleGrammar k).IsPositiveCharge (oneNormCharge t β) :=
    oneNormCharge_pos htpos hβ
  have hpos : (oneRuleGrammar k).IsUnnormalizedShares
      (oneRuleShares ((k + 1) * s0) fun i ↦ (k + 1) * w i) :=
    oneRuleShares_pos (mul_pos hk hs0pos) fun i ↦ mul_pos hk (hw i)
  refine ⟨oneRuleGrammar k, oneNormCharge t β,
    oneRuleShares ((k + 1) * s0) fun i ↦ (k + 1) * w i,
    ⟨oneRuleGrammar_isPreconditioned k, oneRuleGrammar_productive k, fun R _ p ↦ hapos R p⟩,
    hapos, ⟨hpos, fun R ↦ ?_⟩, fun _ _ ↦ ⟨_, rfl⟩, fun _ _ ↦ ⟨_, rfl⟩, ?_⟩
  · rw [oneRuleGrammar_n, sum_oneRuleGrammar_production]
    have : ((((k : ℚ) + 1) * s0 + ∑ i, (k + 1) * w i : ℚ) : ℝ) = ((k + 1 : ℚ) : ℝ) := by
      rw [← Finset.mul_sum, hs0]
      congr 1
      ring
    push_cast at this
    change ((((k : ℚ) + 1) * s0 : ℚ) : ℝ) + ∑ i : Fin k, ((((k : ℚ) + 1) * w i : ℚ) : ℝ) =
      (k + 1 : ℕ)
    push_cast at this ⊢
    linarith
  · rw [ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint hapos hpos
      ⟨fun _ ↦ hy.le, fun R ↦ ?_⟩]
    rw [chargedPhiAtShares_oneNormGrammar]
    have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have hs0R : (s0 : ℝ) ≠ 0 := by exact_mod_cast hs0pos.ne'
    have hden : ((((k : ℚ) + 1) * s0 : ℚ) : ℝ) * (t : ℝ)⁻¹ +
        ∑ i, ((((k : ℚ) + 1) * w i : ℚ) : ℝ) * ((β i : ℝ) + y)⁻¹ = (k + 1) * y⁻¹ := by
      rw [he, mul_add, Finset.mul_sum]
      push_cast
      rw [ht]
      push_cast
      field_simp
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (β i : ℝ)])
    rw [hden]
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp

/-- **The one-rule column at share vectors, exactly.** A real `y` is the solved charge of an
admissible one-rule grammar at a positive rational charge and a rational share vector exactly
when `y > 0`, `y` is algebraic over `ℚ`, and every complex root of its minimal polynomial other
than `y` is a negative real: the same column as at unnormalised shares. -/
theorem exists_oneRule_isShareVector_chargedLfp_eq_iff {y : ℝ} :
    (∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ↔
    0 < y ∧ IsIntegral ℚ y ∧
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0 ∧ (z.re < 0 ∨ z = y) := by
  refine ⟨fun ⟨G, γ, m, hadm, hγ, hm, hγq, hmq, he⟩ ↦ ?_, fun ⟨hy, hint, hconj⟩ ↦
    exists_oneRule_isShareVector_chargedLfp_eq hy hint hconj⟩
  exact exists_oneRule_chargedLfp_eq_iff.1 ⟨G, γ, m, hadm, hγ, hm.1, hγq, hmq, he⟩

/-- The number `(3 + √5) / 2`. -/
def goldenSquare : ℝ := (3 + √5) / 2

lemma goldenSquare_pos : 0 < goldenSquare := by
  unfold goldenSquare
  positivity

lemma goldenSquare_root : goldenSquare ^ 2 - 3 * goldenSquare + 1 = 0 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold goldenSquare
  nlinarith

/-- The polynomial `X² - 3 X + 1` is irreducible over `ℚ`. -/
lemma irreducible_goldenPoly :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 : Polynomial ℚ) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
  · rw [Finset.mem_Icc]
    have : (Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 : Polynomial ℚ).natDegree = 2 := by
      compute_degree!
    omega
  · have h : r ^ 2 - 3 * r + 1 = 0 := by simpa using hr
    have h5 : ((2 * r - 3 : ℚ) : ℝ) ^ 2 = 5 := by
      have : (2 * r - 3) ^ 2 = 5 := by linear_combination 4 * h
      exact_mod_cast this
    have hs : √5 = |((2 * r - 3 : ℚ) : ℝ)| := by
      rw [← Real.sqrt_sq_eq_abs, h5]
    have hirr : Irrational (√5) := by
      have := Nat.Prime.irrational_sqrt Nat.prime_five
      simpa using this
    exact hirr ⟨|2 * r - 3|, by rw [hs]; push_cast; rfl⟩

lemma minpoly_goldenSquare :
    minpoly ℚ goldenSquare = Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
  refine (minpoly.eq_of_irreducible_of_monic irreducible_goldenPoly ?_ ?_).symm
  · have := goldenSquare_root
    simpa [sub_eq_add_neg] using this
  · monicity!

lemma isIntegral_goldenSquare : IsIntegral ℚ goldenSquare :=
  ⟨Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1, by monicity!, by
    have := goldenSquare_root
    simp [Polynomial.eval₂_eq_eval_map, sub_eq_add_neg]
    linarith⟩

/-- Every root in `ℂ` of the minimal polynomial of `(3 + √5) / 2` is real: it is `(3 ± √5) / 2`. -/
lemma im_eq_zero_goldenSquare (z : ℂ)
    (hz : Polynomial.aeval z (minpoly ℚ goldenSquare) = 0) : z.im = 0 := by
  rw [minpoly_goldenSquare] at hz
  have h : z ^ 2 - 3 * z + 1 = 0 := by simpa using hz
  have h5 : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfac : (z - ((3 + √5) / 2 : ℝ)) * (z - ((3 - √5) / 2 : ℝ)) = 0 := by
    push_cast
    linear_combination h - h5 / 4
  rcases mul_eq_zero.1 hfac with h1 | h1
  · rw [sub_eq_zero.1 h1]
    simp
  · rw [sub_eq_zero.1 h1]
    simp

/-- **Two rules are needed at share vectors.** The number `(3 + √5) / 2` is the solved charge of a
two-rule admissible skeleton at a positive rational charge and a rational share vector, and of no
admissible one-rule skeleton at any: its conjugate `(3 - √5) / 2` is positive. -/
theorem goldenSquare_two_rules_needed :
    (∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = goldenSquare) ∧
    ¬ ∃ (G : Skeleton (Fin 1)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsShareVector m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = goldenSquare := by
  refine ⟨exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal goldenSquare_pos
    isIntegral_goldenSquare im_eq_zero_goldenSquare, fun h ↦ ?_⟩
  obtain ⟨-, -, hconj⟩ := exists_oneRule_isShareVector_chargedLfp_eq_iff.1 h
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs3 : √5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  have hs0 : 0 < √5 := Real.sqrt_pos.2 (by norm_num)
  have hroot : Polynomial.aeval (((3 - √5) / 2 : ℝ) : ℂ) (minpoly ℚ goldenSquare) = 0 := by
    rw [minpoly_goldenSquare]
    have h5c : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
      rw [← Complex.ofReal_pow, h5]
      norm_num
    push_cast
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_one]
    simp only [eq_ratCast, Rat.cast_ofNat]
    linear_combination h5c / 4
  rcases (hconj _ hroot).2 with hneg | heq
  · simp only [Complex.ofReal_re] at hneg
    linarith
  · have := Complex.ofReal_injective heq
    unfold goldenSquare at this
    linarith

/-- **Three cases of a two-rule solved charge at a share vector**: every positive totally real
algebraic number, every positive real root of a nonzero rational polynomial of degree at most two,
and every positive rational is the solved charge at the start of an admissible two-rule skeleton at
a positive rational charge and a rational share vector. -/
theorem exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_three :
    (∀ y : ℝ, 0 < y → IsIntegral ℚ y →
      (∀ z : ℂ, Polynomial.aeval z (minpoly ℚ y) = 0 → z.im = 0) →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ∧
    (∀ P : Polynomial ℚ, P ≠ 0 → P.natDegree ≤ 2 → ∀ y : ℝ, 0 < y → Polynomial.aeval y P = 0 →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y) ∧
    (∀ q : ℚ, 0 < q →
      ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
        G.IsPositiveCharge γ ∧ G.IsShareVector m ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, γ R p = q) ∧
        (∀ (R : Fin 2) (p : G.Production R), ∃ q : ℚ, m R p = q) ∧
        G.chargedLfp γ m 0 = (q : ℝ)) := by
  refine ⟨fun _ hy hi hr =>
    exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal hy hi hr,
    fun P hP hd y hy hPy => ?_, fun q hq => ?_⟩
  · obtain ⟨hi, hr⟩ := Polynomial.isIntegral_and_real_roots_minpoly_of_natDegree_le_two hP hd hPy
    exact exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal hy hi hr
  · obtain ⟨hi, hr⟩ := Polynomial.isIntegral_and_real_roots_minpoly_rat q
    exact exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_of_totallyReal
      (by exact_mod_cast hq) hi hr

end TotallyRealShareVectorWitness

end PricedGrammars
