/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: every positive real root of a rational quadratic is a solved charge

The two-rule grammar

    R → a | ⟨S⟩              charges 1, 1     shares α, β
    S → a | ⟨S⟩⟨S⟩           charges 1, g     shares m₀, m₁

carries, at suitable positive rational `g, α, β, m₀, m₁`, any prescribed positive real root of a
quadratic with rational coefficients as its solved charge at `R`. The rule `S` alone gives the
positive root of `s² + σ s − π = 0` for every rational `σ` and every rational `π > 0` (a quadratic
whose two roots have opposite signs); the rule `R` applies to it the map
`s ↦ 2 / (α + β / (1 + s))`, which carries a number `s > 0` whose other root is negative to `y`
whatever the sign and the order of `y`'s other root. Every positive rational is the case of a
quadratic with a rational root.

At share vectors the same numbers are reached by
`TotallyRealShareVectorWitness.exists_isAdmissibleGrammar_isShareVector_chargedLfp_eq_three`, which
does not contain what is shown here: its grammar has two productions `S → a` with the same body, and
here the two productions of each rule have different bodies. The shares here are unnormalised.

## Main definitions

* `quadGrammar` — the skeleton above (rule `0` is `R`, rule `1` is `S`), `cost` field zero.
* `quadCharge g` — the charge `1, 1` at `R` and `1, g` at `S`.
* `quadShares α β m₀ m₁` — the shares `α, β` at `R` and `m₀, m₁` at `S`.

## Main results

* `chargedLfp_quadGrammar` — at a positive `g` and positive shares, a positive pair `(y, s)`
  solving the two pricing equations is the least fixed point.
* `quadGrammar_isAdmissibleGrammar` — the grammar is admissible at the start `R` and at every
  positive `g`.
* `exists_rat_quadCharge_quadShares_of_sum_mul` — a real `y > 0` with a second real number
  `y' ≠ y` such that `y + y'` and `y·y'` are rational is the value at `R` of the least fixed point
  at a positive rational `g` and positive rational shares.
* `exists_isAdmissibleGrammar_chargedLfp_eq_of_quadratic` — **every positive real root of a
  quadratic `a y² + b y + c` with rational coefficients and `a ≠ 0` is the solved charge at a rule
  of an admissible two-rule grammar at a positive rational charge and positive rational shares.**
* `exists_isAdmissibleGrammar_chargedLfp_eq_of_natDegree_le_two` — the same for every positive
  real root of a nonzero rational polynomial of degree at most two (degree at most two is
  complete).
* `exists_isAdmissibleGrammar_chargedLfp_eq_ratCast` — every positive rational is such a solved
  charge.
* `exists_quadGrammar_chargedLfp_eq_of_natDegree_le_two`,
  `exists_quadGrammar_chargedLfp_eq_ratCast` — the same values with the grammar named:
  `quadGrammar`, in which no two productions of a rule have the same body.

## Modeling decisions

* The shares are unnormalised (`IsUnnormalizedShares`: positive, with no sum constraint); the
  charge is positive. Rationality of the data is written `∀ R p, ∃ q : ℚ, γ R p = q`.
* "Admissible" is `Skeleton.IsAdmissibleGrammar` at the start `R`: every rule reached
  from `R`, productive, a positive charge on every active production.
* The solved charge at `R` is the value at `R` of `Skeleton.chargedLfp`, the least fixed point,
  which is here the unique nonnegative fixed point
  (`ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`).
* The choice of the data from `y` passes through the second root `y'` of the quadratic: where the
  two roots coincide, `y` is rational and the pair `(y, 0)` is used instead.

## Scope

* The converse (that a solved charge at rational data is algebraic) and every degree above two
  are not treated here.
* The data built here depend on `y`; no bound on their size is given here.
* Only unnormalised shares are treated here; whether the same values arise at share vectors
  (shares summing to the production count at each rule) is not treated here.

## Tags

witness, solved charge, quadratic irrational, algebraic number, pricing equation
-/

@[expose] public section

namespace PricedGrammars

namespace QuadraticSolvedChargeWitness

open Skeleton

/-! ### The arithmetic of the two rules -/

/-- **The rule `S` realises the positive root of a quadratic with roots of opposite signs.** If
`s > 0` solves `s² + σ s − π = 0` with `σ, π` rational and `π > 0`, then there are positive
rationals `g, m₀, m₁` with `2 / (m₀ + m₁ / (g + 2 s)) = s`. -/
theorem exists_rat_pricing_binary {s : ℝ} (hs : 0 < s) {σ π : ℚ} (hπ : 0 < π)
    (h : s ^ 2 + σ * s - π = 0) :
    ∃ g m₀ m₁ : ℚ, 0 < g ∧ 0 < m₀ ∧ 0 < m₁ ∧
      2 / ((m₀ : ℝ) + m₁ / (g + 2 * s)) = s := by
  set m₀ : ℚ := 1 / (1 + |σ| + π) with hm₀
  have hden : 0 < 1 + |σ| + π := by positivity
  have hm₀pos : 0 < m₀ := by positivity
  have hm₀mul : m₀ * (1 + |σ| + π) = 1 := by rw [hm₀]; field_simp
  have hσle : -|σ| ≤ σ := neg_abs_le σ
  have hm₁pos : 0 < 4 + 2 * m₀ * σ - π * m₀ ^ 2 := by
    have h1 : m₀ * |σ| ≤ 1 := by nlinarith [abs_nonneg σ]
    have h2 : m₀ * π ≤ 1 := by nlinarith [abs_nonneg σ]
    have h3 : m₀ ≤ 1 := by nlinarith [abs_nonneg σ]
    nlinarith [mul_le_mul_of_nonneg_left hσle hm₀pos.le]
  refine ⟨π * m₀, m₀, 4 + 2 * m₀ * σ - π * m₀ ^ 2, by positivity, hm₀pos, hm₁pos, ?_⟩
  have hg : (0 : ℝ) < (π : ℝ) * m₀ + 2 * s := by
    have : (0 : ℝ) < π := by exact_mod_cast hπ
    have : (0 : ℝ) < m₀ := by exact_mod_cast hm₀pos
    positivity
  have hm₁ : (0 : ℝ) < 4 + 2 * (m₀ : ℝ) * σ - π * (m₀ : ℝ) ^ 2 := by exact_mod_cast hm₁pos
  have hm₀' : (0 : ℝ) < m₀ := by exact_mod_cast hm₀pos
  push_cast
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination (-2 * (m₀ : ℝ)) * h

/-- **The rule `R` carries a root with a negative partner to `y`.** Let `y > 0` and `y'` be real
with `y + y'` and `y·y'` rational, and let `α, T` be rationals with `α < T`, `2 − α y > 0`,
`T y > 2` and `(T y' − 2)(2 − α y') < 0`. Then there is `s > 0` that solves `s² + σ s − π = 0` for
some rationals `σ` and `π > 0`, with `2 / (α + (T − α) / (1 + s)) = y`. -/
theorem exists_binary_root_of_mobius {y y' : ℝ} (hy : 0 < y) {p r : ℚ} (hp : y + y' = p)
    (hr : y * y' = r) {α T : ℚ} (hαT : α < T) (h₁ : 0 < 2 - α * y)
    (h₂ : 2 < T * y) (h₃ : (T * y' - 2) * (2 - α * y') < 0) :
    ∃ s : ℝ, 0 < s ∧ (∃ σ π : ℚ, 0 < π ∧ s ^ 2 + σ * s - π = 0) ∧
      2 / ((α : ℝ) + ((T - α : ℚ) : ℝ) / (1 + s)) = y := by
  have hd' : (2 : ℝ) - α * y' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h₃
    exact lt_irrefl _ h₃
  have hD : (4 - 2 * α * p + α ^ 2 * r : ℚ) ≠ 0 := by
    intro h0
    have : ((4 - 2 * α * p + α ^ 2 * r : ℚ) : ℝ) = (2 - α * y) * (2 - α * y') := by
      push_cast
      rw [← hp, ← hr]
      ring
    rw [h0, Rat.cast_zero] at this
    exact mul_ne_zero h₁.ne' hd' this.symm
  have h1ne : (2 : ℝ) - α * y ≠ 0 := h₁.ne'
  have hDR : ((2 : ℝ) - α * y) * (2 - α * y') ≠ 0 := mul_ne_zero h1ne hd'
  set s : ℝ := (T * y - 2) / (2 - α * y) with hs
  set s' : ℝ := (T * y' - 2) / (2 - α * y') with hs'
  have hspos : 0 < s := div_pos (by linarith) h₁
  have hprod : ((T ^ 2 * r - 2 * T * p + 4) / (4 - 2 * α * p + α ^ 2 * r) : ℚ) = s * s' := by
    rw [hs, hs', div_mul_div_comm]
    push_cast
    rw [← hp, ← hr, div_eq_div_iff (by convert hDR using 1; ring) hDR]
    ring
  have hsum : ((2 * T * p - 2 * α * T * r - 8 + 2 * α * p) / (4 - 2 * α * p + α ^ 2 * r) : ℚ)
      = s + s' := by
    rw [hs, hs', div_add_div _ _ h1ne hd']
    push_cast
    rw [← hp, ← hr, div_eq_div_iff (by convert hDR using 1; ring) hDR]
    ring
  refine ⟨s, hspos, ⟨-((2 * T * p - 2 * α * T * r - 8 + 2 * α * p) /
    (4 - 2 * α * p + α ^ 2 * r)), -((T ^ 2 * r - 2 * T * p + 4) / (4 - 2 * α * p + α ^ 2 * r)),
    ?_, ?_⟩, ?_⟩
  · have hneg : s * s' < 0 :=
      mul_neg_of_pos_of_neg hspos (by
        rcases lt_or_gt_of_ne hd' with hlt | hgt
        · exact div_neg_of_pos_of_neg (by nlinarith) hlt
        · exact div_neg_of_neg_of_pos (by nlinarith) hgt)
    have : ((T ^ 2 * r - 2 * T * p + 4) / (4 - 2 * α * p + α ^ 2 * r) : ℚ) < 0 := by
      exact_mod_cast hprod ▸ hneg
    linarith
  · rw [Rat.cast_neg, Rat.cast_neg, hsum, hprod]
    ring
  · have hβ : (0 : ℝ) < ((T - α : ℚ) : ℝ) := by exact_mod_cast sub_pos.2 hαT
    have h1s : (1 : ℝ) + s = ((T - α : ℚ) : ℝ) * y / (2 - α * y) := by
      rw [hs, one_add_div h1ne]
      push_cast
      ring
    have key : (α : ℝ) + ((T - α : ℚ) : ℝ) / (1 + s) = 2 / y := by
      rw [h1s, div_div_eq_mul_div, mul_div_mul_left _ _ hβ.ne']
      field_simp
      ring
    rw [key, div_div_cancel₀ two_ne_zero]

/-- **The parameters of the rule `R` exist.** For `y > 0` and every real `y' ≠ y` there are
rationals `0 < α < T` with `2 − α y > 0`, `T y > 2` and `(T y' − 2)(2 − α y') < 0`. -/
theorem exists_rat_mobius_params {y y' : ℝ} (hy : 0 < y) (hne : y' ≠ y) :
    ∃ α T : ℚ, 0 < α ∧ α < T ∧ 0 < 2 - α * y ∧ 2 < T * y ∧
      (T * y' - 2) * (2 - α * y') < 0 := by
  have h2y : 0 < 2 / y := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨T, hT, hT'⟩ : ∃ T : ℚ, 2 / y < T ∧ (0 < y' → (T : ℝ) < 2 / y') := by
      by_cases hy' : 0 < y'
      · obtain ⟨T, h1, h2⟩ := exists_rat_btwn
          (div_lt_div_of_pos_left two_pos hy' hlt)
        exact ⟨T, h1, fun _ => h2⟩
      · obtain ⟨T, h1⟩ := exists_rat_gt (2 / y)
        exact ⟨T, h1, fun h => absurd h hy'⟩
    obtain ⟨α, hα0, hαy⟩ := exists_rat_btwn h2y
    have hαy' : (α : ℝ) * y < 2 := by rwa [lt_div_iff₀ hy] at hαy
    have hTy : 2 < (T : ℝ) * y := by rwa [div_lt_iff₀ hy] at hT
    refine ⟨α, T, by exact_mod_cast hα0, by exact_mod_cast hαy.trans hT, by linarith, hTy, ?_⟩
    have hTpos : (0 : ℝ) < T := h2y.trans hT
    have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
    by_cases hy' : 0 < y'
    · have h1 : (T : ℝ) * y' < 2 := by
        have := hT' hy'
        rwa [lt_div_iff₀ hy'] at this
      have h2 : (α : ℝ) * y' < 2 := by nlinarith
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · push Not at hy'
      exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  · have hy' : 0 < y' := hy.trans hgt
    obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn (div_lt_div_of_pos_left two_pos hy hgt)
    obtain ⟨T, hT⟩ := exists_rat_gt (2 / y)
    have hα0 : (0 : ℝ) < α := (div_pos two_pos hy').trans hα1
    have hαy : (α : ℝ) * y < 2 := by rwa [lt_div_iff₀ hy] at hα2
    have hαy' : 2 < (α : ℝ) * y' := by rwa [div_lt_iff₀ hy'] at hα1
    have hTy : 2 < (T : ℝ) * y := by rwa [div_lt_iff₀ hy] at hT
    refine ⟨α, T, by exact_mod_cast hα0, by exact_mod_cast hα2.trans hT, by linarith, hTy, ?_⟩
    have hTpos : (0 : ℝ) < T := h2y.trans hT
    exact mul_neg_of_pos_of_neg (by nlinarith) (by linarith)

/-! ### The grammar -/

/-- The reference multiplicities of the witness: rule `0` is `R` with productions `a` and `⟨S⟩`;
rule `1` is `S` with productions `a` and `⟨S⟩⟨S⟩`. -/
def quadMult : Fin 2 → Fin 2 → Fin 2 → ℕ :=
  ![![![0, 0], ![0, 1]],
    ![![0, 0], ![0, 2]]]

/-- **The witness skeleton** `R → a | ⟨S⟩`, `S → a | ⟨S⟩⟨S⟩`, with the `cost` field zero. -/
def quadGrammar : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult := quadMult
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge of the witness: `1, 1` on the productions of `R` and `1, g` on those of `S`. -/
def quadCharge (g : ℝ) : ∀ R, quadGrammar.Production R → ℝ :=
  fun R p => (![![1, 1], ![1, g]] : Fin 2 → Fin 2 → ℝ) R p

/-- The shares of the witness: `α, β` on the productions of `R` and `m₀, m₁` on those of `S`. -/
def quadShares (α β m₀ m₁ : ℝ) : ∀ R, quadGrammar.Production R → ℝ :=
  fun R p => (![![α, β], ![m₀, m₁]] : Fin 2 → Fin 2 → ℝ) R p

/-- Every rule of the witness has two productions. -/
lemma quadGrammar_n (R : Fin 2) : quadGrammar.n R = 2 := rfl

/-- A total over the productions of a rule of the witness has two terms. -/
lemma sum_quadGrammar_production (R : Fin 2) (f : quadGrammar.Production R → ℝ) :
    ∑ p : quadGrammar.Production R, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two f

/-- The pricing operator of the witness at `R`, at its charge and shares. -/
lemma chargedPhiAtShares_quadGrammar_zero (g α β m₀ m₁ : ℝ) (x : Fin 2 → ℝ) :
    quadGrammar.chargedPhiAtShares (quadCharge g) (quadShares α β m₀ m₁) x 0 =
      2 / (α + β / (1 + x 1)) := by
  simp only [chargedPhiAtShares, prodCharge, quadGrammar_n, sum_quadGrammar_production,
    Fin.sum_univ_two]
  simp [quadGrammar, quadCharge, quadShares, quadMult, div_eq_mul_inv]

/-- The pricing operator of the witness at `S`, at its charge and shares. -/
lemma chargedPhiAtShares_quadGrammar_one (g α β m₀ m₁ : ℝ) (x : Fin 2 → ℝ) :
    quadGrammar.chargedPhiAtShares (quadCharge g) (quadShares α β m₀ m₁) x 1 =
      2 / (m₀ + m₁ / (g + 2 * x 1)) := by
  simp only [chargedPhiAtShares, prodCharge, quadGrammar_n, sum_quadGrammar_production,
    Fin.sum_univ_two]
  simp [quadGrammar, quadCharge, quadShares, quadMult, div_eq_mul_inv]

/-- Every rule of the witness is productive: its production `0` references nothing. -/
lemma quadGrammar_productive : quadGrammar.Productive := fun R =>
  IsProductive.step (show Fin 2 from 0) fun S h => by
    exfalso
    apply h
    fin_cases R <;> fin_cases S <;> rfl

/-- Every rule of the witness is reached from `R`. -/
lemma quadGrammar_isPreconditioned : quadGrammar.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl (show Fin 2 from 1) trivial
      (by decide)

/-- At `g > 0` the charge of the witness is positive. -/
lemma quadCharge_pos {g : ℝ} (hg : 0 < g) : quadGrammar.IsPositiveCharge (quadCharge g) := by
  intro R p
  change Fin 2 at p
  fin_cases R <;> fin_cases p <;> simp [quadCharge, hg]

/-- Positive `α, β, m₀, m₁` are unnormalised shares of the witness. -/
lemma quadShares_pos {α β m₀ m₁ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) :
    quadGrammar.IsUnnormalizedShares (quadShares α β m₀ m₁) := by
  intro R p
  change Fin 2 at p
  fin_cases R <;> fin_cases p <;> simp [quadShares, hα, hβ, hm₀, hm₁]

/-- **The witness is admissible** at the start `R` and every positive `g`. -/
theorem quadGrammar_isAdmissibleGrammar {g : ℝ} (hg : 0 < g) :
    quadGrammar.IsAdmissibleGrammar 0 (quadCharge g) :=
  ⟨quadGrammar_isPreconditioned, quadGrammar_productive,
    fun R _ p => quadCharge_pos hg R p⟩

/-- **The least fixed point of the witness.** At `g > 0` and positive shares, a pair `y, s > 0`
with `2 / (α + β / (1 + s)) = y` and `2 / (m₀ + m₁ / (g + 2 s)) = s` is the least fixed point:
its value is `y` at `R` and `s` at `S`. -/
theorem chargedLfp_quadGrammar {g α β m₀ m₁ y s : ℝ} (hg : 0 < g) (hα : 0 < α) (hβ : 0 < β)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hy : 0 < y) (hs : 0 < s)
    (hR : 2 / (α + β / (1 + s)) = y) (hS : 2 / (m₀ + m₁ / (g + 2 * s)) = s) :
    quadGrammar.chargedLfp (quadCharge g) (quadShares α β m₀ m₁) = ![y, s] := by
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (quadCharge_pos hg)
    (quadShares_pos hα hβ hm₀ hm₁) ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact hy.le
    · exact hs.le
  · fin_cases R
    · simpa [chargedPhiAtShares_quadGrammar_zero] using hR
    · simpa [chargedPhiAtShares_quadGrammar_one] using hS

/-- **A number with a rational sum and product against a second number is a solved charge.** Let
`y > 0` and `y' ≠ y` be real with `y + y'` and `y·y'` rational. Then at a positive rational `g`
and positive rational shares the least fixed point of the witness takes the value `y` at `R`. -/
theorem exists_rat_quadCharge_quadShares_of_sum_mul {y y' : ℝ} (hy : 0 < y) (hne : y' ≠ y)
    {p r : ℚ} (hp : y + y' = p) (hr : y * y' = r) :
    ∃ g α β m₀ m₁ : ℚ, 0 < g ∧ 0 < α ∧ 0 < β ∧ 0 < m₀ ∧ 0 < m₁ ∧
      quadGrammar.chargedLfp (quadCharge g) (quadShares α β m₀ m₁) 0 = y := by
  obtain ⟨α, T, hα, hαT, h₁, h₂, h₃⟩ := exists_rat_mobius_params hy hne
  obtain ⟨s, hs, ⟨σ, π, hπ, hσπ⟩, hR⟩ := exists_binary_root_of_mobius hy hp hr hαT h₁ h₂ h₃
  obtain ⟨g, m₀, m₁, hg, hm₀, hm₁, hS⟩ := exists_rat_pricing_binary hs hπ hσπ
  refine ⟨g, α, T - α, m₀, m₁, hg, hα, sub_pos.2 hαT, hm₀, hm₁, ?_⟩
  rw [chargedLfp_quadGrammar (by exact_mod_cast hg) (by exact_mod_cast hα)
    (by exact_mod_cast sub_pos.2 hαT) (by exact_mod_cast hm₀) (by exact_mod_cast hm₁) hy hs hR hS]
  rfl

/-! ### The grammar named: different bodies at every rule -/

/-- **A root of degree at most two on the grammar `quadGrammar`, whose bodies differ.** No two
productions of a rule of `quadGrammar` have the same references, and every positive real root of a
nonzero rational polynomial of degree at most two is its solved charge at `R` at a positive rational
charge and positive rational unnormalised shares. -/
theorem exists_quadGrammar_chargedLfp_eq_of_natDegree_le_two {y : ℝ} (hy : 0 < y)
    {P : Polynomial ℚ} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 2) (hroot : Polynomial.aeval y P = 0) :
    (∀ R, Function.Injective (quadGrammar.mult R)) ∧
      ∃ γ m : quadGrammar.ProdFun, quadGrammar.IsAdmissibleGrammar 0 γ ∧
        quadGrammar.IsPositiveCharge γ ∧ quadGrammar.IsUnnormalizedShares m ∧
        (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
        quadGrammar.chargedLfp γ m 0 = y := by
  have hinj : ∀ R, Function.Injective (quadGrammar.mult R) := fun R => by
    change Function.Injective (quadMult R)
    revert R
    decide
  have hint : IsIntegral ℚ y := IsAlgebraic.isIntegral ⟨P, hP, hroot⟩
  have h2 : (minpoly ℚ y).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ y hroot) hP).trans hdeg
  have key : ∃ y' : ℝ, y' ≠ y ∧ (∃ p : ℚ, y + y' = p) ∧ ∃ r : ℚ, y * y' = r := by
    by_cases h1 : (minpoly ℚ y).natDegree = 1
    · obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 h1
      rw [eq_ratCast] at hq
      exact ⟨0, hy.ne, ⟨q, by rw [hq, add_zero]⟩, 0, by simp⟩
    have hd : (minpoly ℚ y).natDegree = 2 := by
      have := minpoly.natDegree_pos hint
      omega
    set b := (minpoly ℚ y).coeff 1 with hb
    set c := (minpoly ℚ y).coeff 0 with hc
    have hquad : y ^ 2 + b * y + c = 0 := by
      have h := minpoly.aeval ℚ y
      have hlead : (minpoly ℚ y).coeff 2 = 1 := hd ▸ (minpoly.monic hint).coeff_natDegree
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd.le)] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Algebra.smul_def, eq_ratCast,
        ← hb, ← hc, hlead] at h
      push_cast at h
      linear_combination h
    refine ⟨-b - y, fun h => h1 ?_, ⟨-b, by push_cast; ring⟩, c, by linear_combination -hquad⟩
    refine minpoly.natDegree_eq_one_iff.2 ⟨-b / 2, ?_⟩
    rw [eq_ratCast]
    push_cast
    linarith
  obtain ⟨y', hne, ⟨p, hp⟩, r, hr⟩ := key
  obtain ⟨g, α, β, m₀, m₁, hg, hα, hβ, hm₀, hm₁, heq⟩ :=
    exists_rat_quadCharge_quadShares_of_sum_mul hy hne hp hr
  refine ⟨hinj, quadCharge g, quadShares α β m₀ m₁,
    quadGrammar_isAdmissibleGrammar (by exact_mod_cast hg), quadCharge_pos (by exact_mod_cast hg),
    quadShares_pos (by exact_mod_cast hα) (by exact_mod_cast hβ) (by exact_mod_cast hm₀)
      (by exact_mod_cast hm₁), fun R p => ?_, fun R p => ?_, heq⟩
  · change Fin 2 at p
    fin_cases R <;> fin_cases p
    exacts [⟨1, by simp [quadCharge]⟩, ⟨1, by simp [quadCharge]⟩, ⟨1, by simp [quadCharge]⟩,
      ⟨g, by simp [quadCharge]⟩]
  · change Fin 2 at p
    fin_cases R <;> fin_cases p
    exacts [⟨α, by simp [quadShares]⟩, ⟨β, by simp [quadShares]⟩, ⟨m₀, by simp [quadShares]⟩,
      ⟨m₁, by simp [quadShares]⟩]

/-- **A positive rational on the grammar `quadGrammar`, whose bodies differ**: every positive
rational is its solved charge at `R` at a positive rational charge and positive rational
unnormalised shares. -/
theorem exists_quadGrammar_chargedLfp_eq_ratCast {q : ℚ} (hq : 0 < q) :
    (∀ R, Function.Injective (quadGrammar.mult R)) ∧
      ∃ γ m : quadGrammar.ProdFun, quadGrammar.IsAdmissibleGrammar 0 γ ∧
        quadGrammar.IsPositiveCharge γ ∧ quadGrammar.IsUnnormalizedShares m ∧
        (∀ R p, ∃ q : ℚ, γ R p = q) ∧ (∀ R p, ∃ q : ℚ, m R p = q) ∧
        quadGrammar.chargedLfp γ m 0 = q :=
  exists_quadGrammar_chargedLfp_eq_of_natDegree_le_two (by exact_mod_cast hq)
    (Polynomial.X_sub_C_ne_zero q) ((Polynomial.natDegree_X_sub_C q).trans_le one_le_two)
    (by rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast, sub_self])

/-! ### The same values, the grammar not named -/

/-- **Degree at most two is complete.** Every positive real root of a nonzero polynomial of degree
at most two with rational coefficients is the solved charge at the start of an admissible
two-rule grammar at a positive rational charge and positive rational unnormalised shares. -/
theorem exists_isAdmissibleGrammar_chargedLfp_eq_of_natDegree_le_two {y : ℝ} (hy : 0 < y)
    {P : Polynomial ℚ} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 2) (hroot : Polynomial.aeval y P = 0) :
    ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsUnnormalizedShares m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y :=
  ⟨quadGrammar, (exists_quadGrammar_chargedLfp_eq_of_natDegree_le_two hy hP hdeg hroot).2⟩

/-- **Every positive real root of a rational quadratic is a solved charge.** If `y > 0` is a root
of `a y² + b y + c` with `a, b, c` rational and `a ≠ 0`, there is a two-rule grammar, admissible
at its start, with a positive rational charge and positive rational unnormalised shares, whose
least fixed point takes the value `y` at the start. -/
theorem exists_isAdmissibleGrammar_chargedLfp_eq_of_quadratic {y : ℝ} (hy : 0 < y) {a b c : ℚ}
    (ha : a ≠ 0) (hroot : (a : ℝ) * y ^ 2 + b * y + c = 0) :
    ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsUnnormalizedShares m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = y := by
  have h2 : (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c).natDegree = 2 := Polynomial.natDegree_quadratic ha
  refine exists_isAdmissibleGrammar_chargedLfp_eq_of_natDegree_le_two hy
    (Polynomial.ne_zero_of_natDegree_gt (n := 1) (by rw [h2]; exact one_lt_two)) h2.le ?_
  simpa using hroot

/-- **Every positive rational is a solved charge** of an admissible two-rule grammar at a positive
rational charge and positive rational unnormalised shares, at the start. -/
theorem exists_isAdmissibleGrammar_chargedLfp_eq_ratCast {q : ℚ} (hq : 0 < q) :
    ∃ (G : Skeleton (Fin 2)) (γ m : G.ProdFun), G.IsAdmissibleGrammar 0 γ ∧
      G.IsPositiveCharge γ ∧ G.IsUnnormalizedShares m ∧ (∀ R p, ∃ q : ℚ, γ R p = q) ∧
      (∀ R p, ∃ q : ℚ, m R p = q) ∧ G.chargedLfp γ m 0 = q :=
  ⟨quadGrammar, (exists_quadGrammar_chargedLfp_eq_ratCast hq).2⟩

end QuadraticSolvedChargeWitness

end PricedGrammars
