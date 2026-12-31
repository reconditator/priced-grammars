/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.RingTheory.SimpleRing.Principal
public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Algebra.Polynomial
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.FieldTheory.QuinticRadicals

/-!
# Witness: a solved charge that is not solvable by radicals

The two-rule grammar

    R → a | ⟨R⟩ | ⟨S⟩⟨S⟩        charges 1, 2, 3     shares 1, 1, 1
    S → b | ⟨R⟩ | ⟨S⟩           charges 3, 2, 1     shares 2, 2, 1

is productive, and carries a positive charge and positive shares, all integers. Its solved charge at
`R` (the value at `R` of the least fixed point of its pricing equation, and of every nonnegative
fixed point, by `ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint`) is a root of the quintic

    P(x) = 7x⁵ + 38x⁴ − 4x³ − 236x² − 138x + 270,

which is irreducible over `ℚ` (Eisenstein at `2`) and has exactly three distinct real roots, so
two non-real ones. Its Galois group is then the full symmetric group on five letters, which is
not solvable, and the solved charge at `R` is not solvable by radicals over `ℚ`.

## Main definitions

* `radicalsWitness`, `radicalsWitnessCharge`, `radicalsWitnessShares` — the grammar, its charge
  and its shares.
* `radicalsWitnessPoly` — the quintic `P` over `ℚ`; `radicalsWitnessPolyInt` — the same over `ℤ`;
  `radicalsWitnessPolyInv` — the quintic whose roots are `1 / (3x + 7)` at the roots `x` of `P`.

## Main results

* `aeval_radicalsWitnessPoly_of_isNonnegFixedPoint` — at every nonnegative fixed point `Γ` of the
  pricing equation of the witness, `P(Γ R) = 0`.
* `irreducible_radicalsWitnessPoly` — `P` is irreducible over `ℚ`.
* `card_rootSet_radicalsWitnessPoly` — `P` has exactly three distinct real roots and five
  distinct complex roots.
* `notMem_solvableByRad_of_isNonnegFixedPoint` — at every nonnegative fixed point `Γ`, neither
  `Γ R` (in `ℝ`) nor its image in `ℂ` lies in Mathlib's `solvableByRad ℚ`.
* `chargedLfp_notMem_solvableByRad` — the witness is productive, has a positive
  charge and positive shares, and the value at `R` of its least fixed point lies in neither
  `solvableByRad ℚ ℂ` nor `solvableByRad ℚ ℝ`.

## Modeling decisions

* Rule `0` is `R`, rule `1` is `S`; production `0` of each rule is its reference-free
  production, production `1` references `R` once, production `2` references `S` (twice at `R`,
  once at `S`). The `cost` field is zero: the charge is `radicalsWitnessCharge`.
* The quintic is the eliminant of the two pricing equations cleared of denominators: the equation
  at `R` is linear in the value at `S`, and substituting it into the equation at `S` (quadratic in
  that value) leaves `4·P` in the value at `R`.
* "Solvable by radicals" is Mathlib's `solvableByRad ℚ E`, stated for `E = ℂ` (the usual sense,
  complex radicals allowed) and for `E = ℝ`.
* The upper bound on the real roots passes through the quintic `41X⁵ + 365X⁴ + 3890X³ + 202X² −
  131X + 7`, whose third derivative has no real root; the lower bound is three sign changes of
  `P`, on `(-4, -3)`, `(0, 1)` and `(2, 3)`.

## Scope

* This module works one hand-built grammar; it states nothing about every admissible grammar
  beyond the existence this witness gives.
* The value at `S` is not treated here.
* Only the existence of one such grammar is shown here; which grammars have a solved charge
  solvable by radicals is not treated.

## Tags

witness, solvable by radicals, Abel–Ruffini, quintic, solved charge, pricing equation
-/

@[expose] public section

namespace PricedGrammars

namespace RadicalsWitness

open Polynomial Skeleton

/-- The reference multiplicities of the witness grammar: rule `0` is `R` with productions
`a`, `⟨R⟩`, `⟨S⟩⟨S⟩`; rule `1` is `S` with productions `b`, `⟨R⟩`, `⟨S⟩`. -/
def radicalsWitnessMult : Fin 2 → Fin 3 → Fin 2 → ℕ :=
  ![![![0, 0], ![1, 0], ![0, 2]],
    ![![0, 0], ![1, 0], ![0, 1]]]

/-- **The witness grammar** `R → a | ⟨R⟩ | ⟨S⟩⟨S⟩`, `S → b | ⟨R⟩ | ⟨S⟩`, with the `cost` field
zero. -/
def radicalsWitness : Skeleton (Fin 2) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult := radicalsWitnessMult
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge of the witness: `1, 2, 3` on the productions of `R` and `3, 2, 1` on those of
`S`. -/
def radicalsWitnessCharge : ∀ R, radicalsWitness.Production R → ℝ :=
  fun R p => (![![1, 2, 3], ![3, 2, 1]] : Fin 2 → Fin 3 → ℝ) R p

/-- The shares of the witness: `1, 1, 1` on the productions of `R` and `2, 2, 1` on those of
`S`. -/
def radicalsWitnessShares : ∀ R, radicalsWitness.Production R → ℝ :=
  fun R p => (![![1, 1, 1], ![2, 2, 1]] : Fin 2 → Fin 3 → ℝ) R p

/-- Naming a production of the witness by its index. -/
def radicalsWitnessE (R : Fin 2) (k : Fin 3) : radicalsWitness.Production R := k

/-- Every rule of the witness has three productions. -/
lemma radicalsWitness_n (R : Fin 2) : radicalsWitness.n R = 3 := rfl

/-- A total over the productions of a rule of the witness has three terms. -/
lemma sum_radicalsWitness_production (R : Fin 2) (f : radicalsWitness.Production R → ℝ) :
    ∑ p : radicalsWitness.Production R, f p =
      f (radicalsWitnessE R 0) + f (radicalsWitnessE R 1) + f (radicalsWitnessE R 2) :=
  Fin.sum_univ_three f

/-- The quintic `7X⁵ + 38X⁴ − 4X³ − 236X² − 138X + 270` over `ℚ`. -/
noncomputable def radicalsWitnessPoly : ℚ[X] :=
  C 7 * X ^ 5 + C 38 * X ^ 4 - C 4 * X ^ 3 - C 236 * X ^ 2 - C 138 * X + C 270

/-- The witness quintic evaluated at a real number. -/
lemma aeval_radicalsWitnessPoly (x : ℝ) :
    aeval x radicalsWitnessPoly =
      7 * x ^ 5 + 38 * x ^ 4 - 4 * x ^ 3 - 236 * x ^ 2 - 138 * x + 270 := by
  simp [radicalsWitnessPoly]

/-- The quintic of the witness with integer coefficients. -/
noncomputable def radicalsWitnessPolyInt : ℤ[X] :=
  C 7 * X ^ 5 + C 38 * X ^ 4 - C 4 * X ^ 3 - C 236 * X ^ 2 - C 138 * X + C 270

/-- The integer quintic maps to the witness quintic over `ℚ`. -/
lemma map_radicalsWitnessPolyInt :
    radicalsWitnessPolyInt.map (Int.castRingHom ℚ) = radicalsWitnessPoly := by
  simp only [radicalsWitnessPolyInt, radicalsWitnessPoly, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  norm_num

/-- The integer quintic has degree five. -/
lemma natDegree_radicalsWitnessPolyInt : radicalsWitnessPolyInt.natDegree = 5 := by
  unfold radicalsWitnessPolyInt
  compute_degree!

/-- The coefficients of the integer quintic. -/
lemma coeff_radicalsWitnessPolyInt :
    radicalsWitnessPolyInt.coeff 5 = 7 ∧ radicalsWitnessPolyInt.coeff 4 = 38 ∧
      radicalsWitnessPolyInt.coeff 3 = -4 ∧ radicalsWitnessPolyInt.coeff 2 = -236 ∧
      radicalsWitnessPolyInt.coeff 1 = -138 ∧ radicalsWitnessPolyInt.coeff 0 = 270 := by
  simp [radicalsWitnessPolyInt, coeff_X]

/-- The integer quintic is primitive: its coefficients `7` and `38` are coprime. -/
lemma isPrimitive_radicalsWitnessPolyInt : radicalsWitnessPolyInt.IsPrimitive := by
  obtain ⟨c5, c4, -, -, -, -⟩ := coeff_radicalsWitnessPolyInt
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h5 := hr 5
  have h4 := hr 4
  rw [c5] at h5
  rw [c4] at h4
  have h3 : r ∣ 38 - 5 * 7 := dvd_sub h4 (dvd_mul_of_dvd_right h5 5)
  have h1 : r ∣ 7 - 2 * (38 - 5 * 7) := dvd_sub h5 (dvd_mul_of_dvd_right h3 2)
  exact isUnit_of_dvd_one (by norm_num at h1; exact h1)

/-- The integer quintic is irreducible over `ℤ`, by Eisenstein's criterion at `2`. -/
theorem irreducible_radicalsWitnessPolyInt : Irreducible radicalsWitnessPolyInt := by
  have hdeg := natDegree_radicalsWitnessPolyInt
  have hne : radicalsWitnessPolyInt ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  obtain ⟨c5, c4, c3, c2, c1, c0⟩ := coeff_radicalsWitnessPolyInt
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
    ((Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two) ?_ ?_ ?_ ?_ ?_
  · rw [leadingCoeff, hdeg, c5, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [degree_eq_natDegree hne, hdeg] at hn
    have hn' : n < 5 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n
    · rw [c0]; decide
    · rw [c1]; decide
    · rw [c2]; decide
    · rw [c3]; decide
    · rw [c4]; decide
  · rw [degree_eq_natDegree hne, hdeg]
    decide
  · rw [c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide
  · exact isPrimitive_radicalsWitnessPolyInt

/-- **The witness quintic is irreducible over `ℚ`.** -/
theorem irreducible_radicalsWitnessPoly : Irreducible radicalsWitnessPoly := by
  rw [← map_radicalsWitnessPolyInt]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    isPrimitive_radicalsWitnessPolyInt).1 irreducible_radicalsWitnessPolyInt

/-- The witness quintic has degree five. -/
lemma natDegree_radicalsWitnessPoly : radicalsWitnessPoly.natDegree = 5 := by
  unfold radicalsWitnessPoly
  compute_degree!

/-- For `a ≤ b`, a root of the witness quintic strictly between `a` and `b` where it changes sign.
-/
lemma exists_root_mem_Ioo {a b : ℝ} (hab : a ≤ b)
    (hsign : aeval a radicalsWitnessPoly * aeval b radicalsWitnessPoly < 0) :
    ∃ r ∈ Set.Ioo a b, aeval r radicalsWitnessPoly = 0 := by
  have hc : ContinuousOn (fun x : ℝ => aeval x radicalsWitnessPoly) (Set.Icc a b) :=
    (Polynomial.continuous_aeval _).continuousOn
  rcases lt_or_gt_of_ne (show aeval a radicalsWitnessPoly ≠ 0 by
      intro h; rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign) with ha | ha
  · have hb : 0 < aeval b radicalsWitnessPoly := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo hab hc ⟨ha, hb⟩
  · have hb : aeval b radicalsWitnessPoly < 0 := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo' hab hc ⟨hb, ha⟩

/-- The quintic `41X⁵ + 365X⁴ + 3890X³ + 202X² − 131X + 7`, whose roots are the numbers
`1 / (3x + 7)` at the roots `x` of the witness quintic. -/
noncomputable def radicalsWitnessPolyInv : ℚ[X] :=
  C 41 * X ^ 5 + C 365 * X ^ 4 + C 3890 * X ^ 3 + C 202 * X ^ 2 - C 131 * X + C 7

/-- The roots of the two quintics correspond under `x ↦ 1 / (3x + 7)`: for `3x + 7 ≠ 0`,
`Q(1 / (3x + 7)) · (3x + 7)⁵ = 243 · P(x)` with `P` the witness quintic and `Q` the reciprocal one.
-/
lemma aeval_radicalsWitnessPolyInv (x : ℝ) (hx : 3 * x + 7 ≠ 0) :
    aeval (1 / (3 * x + 7)) radicalsWitnessPolyInv * (3 * x + 7) ^ 5 =
      243 * aeval x radicalsWitnessPoly := by
  rw [aeval_radicalsWitnessPoly]
  simp only [radicalsWitnessPolyInv, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_ofNat]
  field_simp
  ring

/-- The third derivative of `radicalsWitnessPolyInv` vanishes at no real number. -/
lemma aeval_iterate_derivative_radicalsWitnessPolyInv_ne_zero (v : ℝ) :
    aeval v (derivative^[3] radicalsWitnessPolyInv) ≠ 0 := by
  have h : aeval v (derivative^[3] radicalsWitnessPolyInv) = 2460 * v ^ 2 + 8760 * v + 23340 := by
    simp only [radicalsWitnessPolyInv, Function.iterate_succ_apply', Function.iterate_zero_apply,
      derivative_add, derivative_sub, derivative_C, derivative_mul, derivative_X_pow,
      derivative_X]
    simp
    ring
  rw [h]
  nlinarith [sq_nonneg (v + 2)]

/-- The witness quintic is not zero. -/
lemma radicalsWitnessPoly_ne_zero : radicalsWitnessPoly ≠ 0 :=
  irreducible_radicalsWitnessPoly.ne_zero

/-- **The witness quintic has exactly three distinct real roots and five distinct complex
roots**, so exactly two of its roots are not real. -/
theorem card_rootSet_radicalsWitnessPoly :
    Fintype.card (radicalsWitnessPoly.rootSet ℝ) = 3 ∧
      Fintype.card (radicalsWitnessPoly.rootSet ℂ) = 5 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · -- at most three: the roots inject into those of `radicalsWitnessPolyInv`
    have hinv : radicalsWitnessPolyInv ≠ 0 := by
      intro h
      have := aeval_iterate_derivative_radicalsWitnessPolyInv_ne_zero 0
      rw [h] at this
      simp at this
    have hroot : ∀ x ∈ radicalsWitnessPoly.rootSet ℝ,
        3 * x + 7 ≠ 0 ∧ 1 / (3 * x + 7) ∈ radicalsWitnessPolyInv.rootSet ℝ := by
      intro x hx
      rw [mem_rootSet] at hx
      have h7 : 3 * x + 7 ≠ 0 := by
        intro h
        have hx' : x = -7 / 3 := by linarith
        have := hx.2
        rw [aeval_radicalsWitnessPoly, hx'] at this
        norm_num at this
      refine ⟨h7, mem_rootSet.2 ⟨hinv, ?_⟩⟩
      have e := aeval_radicalsWitnessPolyInv x h7
      rw [hx.2, mul_zero] at e
      exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ h7)
    calc Fintype.card (radicalsWitnessPoly.rootSet ℝ)
        ≤ Fintype.card (radicalsWitnessPolyInv.rootSet ℝ) := by
          refine Fintype.card_le_of_injective
            (fun x => ⟨1 / (3 * x.1 + 7), (hroot x.1 x.2).2⟩) ?_
          intro x y hxy
          have hx := (hroot x.1 x.2).1
          have hy := (hroot y.1 y.2).1
          have e : 1 / (3 * x.1 + 7) = 1 / (3 * y.1 + 7) := congrArg Subtype.val hxy
          rw [div_eq_div_iff hx hy] at e
          exact Subtype.ext (by linarith)
      _ ≤ 3 := card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero _ 3
          aeval_iterate_derivative_radicalsWitnessPolyInv_ne_zero
  · -- at least three: sign changes on `(-4, -3)`, `(0, 1)`, `(2, 3)`
    obtain ⟨r₁, h₁, e₁⟩ := exists_root_mem_Ioo (a := -4) (b := -3) (by norm_num)
      (by rw [aeval_radicalsWitnessPoly, aeval_radicalsWitnessPoly]; norm_num)
    obtain ⟨r₂, h₂, e₂⟩ := exists_root_mem_Ioo (a := 0) (b := 1) (by norm_num)
      (by rw [aeval_radicalsWitnessPoly, aeval_radicalsWitnessPoly]; norm_num)
    obtain ⟨r₃, h₃, e₃⟩ := exists_root_mem_Ioo (a := 2) (b := 3) (by norm_num)
      (by rw [aeval_radicalsWitnessPoly, aeval_radicalsWitnessPoly]; norm_num)
    have hsub : ({r₁, r₂, r₃} : Set ℝ) ⊆ radicalsWitnessPoly.rootSet ℝ := by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact mem_rootSet.2 ⟨radicalsWitnessPoly_ne_zero, e₁⟩
      · exact mem_rootSet.2 ⟨radicalsWitnessPoly_ne_zero, e₂⟩
      · exact mem_rootSet.2 ⟨radicalsWitnessPoly_ne_zero, e₃⟩
    have h3 : ({r₁, r₂, r₃} : Set ℝ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
      · exact ne_of_lt (by linarith [h₂.2, h₃.1])
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_lt (by linarith [h₁.2, h₂.1]), ne_of_lt (by linarith [h₁.2, h₃.1])⟩
    rw [← h3, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · rw [card_rootSet_eq_natDegree irreducible_radicalsWitnessPoly.separable
      (IsAlgClosed.splits _), natDegree_radicalsWitnessPoly]

/-- At a nonnegative fixed point `Γ` of the pricing equation of the witness, the two equations
cleared of denominators. -/
lemma cleared_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares Γ) :
    (2 * Γ 0 ^ 2 - 12) * Γ 1 + (4 * Γ 0 ^ 2 + 2 * Γ 0 - 18) = 0 ∧
      (2 * Γ 0 + 10) * Γ 1 ^ 2 + (-4 * Γ 0 - 2) * Γ 1 + (-9 * Γ 0 - 18) = 0 := by
  obtain ⟨hnn, hfix⟩ := h
  have hx := hnn 0
  have hy := hnn 1
  have h0 : 3 / (1 + (2 + Γ 0)⁻¹ + (3 + 2 * Γ 1)⁻¹) = Γ 0 := by
    have e := hfix 0
    simp only [chargedPhiAtShares, prodCharge, radicalsWitness_n, sum_radicalsWitness_production,
      Fin.sum_univ_two] at e
    simpa [radicalsWitness, radicalsWitnessCharge, radicalsWitnessShares, radicalsWitnessMult,
      radicalsWitnessE] using e
  have h1 : 3 / (2 * 3⁻¹ + 2 * (2 + Γ 0)⁻¹ + (1 + Γ 1)⁻¹) = Γ 1 := by
    have e := hfix 1
    simp only [chargedPhiAtShares, prodCharge, radicalsWitness_n, sum_radicalsWitness_production,
      Fin.sum_univ_two] at e
    simpa [radicalsWitness, radicalsWitnessCharge, radicalsWitnessShares, radicalsWitnessMult,
      radicalsWitnessE] using e
  have ha : (0 : ℝ) < 2 + Γ 0 := by positivity
  have hb : (0 : ℝ) < 3 + 2 * Γ 1 := by positivity
  have hc : (0 : ℝ) < 1 + Γ 1 := by positivity
  rw [div_eq_iff (by positivity)] at h0 h1
  field_simp at h0 h1
  constructor
  · linear_combination -h0
  · linear_combination -h1

/-- **The solved charge at `R` is a root of the witness quintic.** At every nonnegative fixed
point of the pricing equation of the witness, the value at `R` is a root of
`radicalsWitnessPoly`. -/
theorem aeval_radicalsWitnessPoly_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares Γ) :
    aeval (Γ 0) radicalsWitnessPoly = 0 := by
  obtain ⟨hR, hS⟩ := cleared_of_isNonnegFixedPoint h
  rw [aeval_radicalsWitnessPoly]
  linear_combination (1 / 4 : ℝ) * ((2 * Γ 0 ^ 2 - 12) ^ 2 * hS -
    ((2 * Γ 0 + 10) * ((2 * Γ 0 ^ 2 - 12) * Γ 1 - (4 * Γ 0 ^ 2 + 2 * Γ 0 - 18)) +
      (-4 * Γ 0 - 2) * (2 * Γ 0 ^ 2 - 12)) * hR)

/-- Every rule of the witness is productive: its first production references nothing. -/
lemma radicalsWitness_productive : radicalsWitness.Productive := fun R =>
  IsProductive.step (radicalsWitnessE R 0) fun S h => by
    exfalso
    apply h
    fin_cases R <;> fin_cases S <;> rfl

/-- The charge of the witness is positive on every production. -/
lemma radicalsWitnessCharge_pos : radicalsWitness.IsPositiveCharge radicalsWitnessCharge := by
  intro R p
  change Fin 3 at p
  fin_cases R <;> fin_cases p <;> norm_num [radicalsWitnessCharge]

/-- The shares of the witness are positive on every production. -/
lemma radicalsWitnessShares_pos :
    radicalsWitness.IsUnnormalizedShares radicalsWitnessShares := by
  intro R p
  change Fin 3 at p
  fin_cases R <;> fin_cases p <;> norm_num [radicalsWitnessShares]

/-- **No solved charge of the witness is solvable by radicals at `R`.** At every nonnegative
fixed point of the pricing equation of the witness, the value at `R` is not solvable by
radicals over `ℚ`: neither as a complex number nor as a real number. -/
theorem notMem_solvableByRad_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : radicalsWitness.IsNonnegFixedPoint radicalsWitnessCharge radicalsWitnessShares Γ) :
    (Γ 0 : ℂ) ∉ solvableByRad ℚ ℂ ∧ Γ 0 ∉ solvableByRad ℚ ℝ := by
  have hx := aeval_radicalsWitnessPoly_of_isNonnegFixedPoint h
  obtain ⟨h3, -⟩ := card_rootSet_radicalsWitnessPoly
  have hxC : aeval (Γ 0 : ℂ) radicalsWitnessPoly = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx, map_zero]
  exact ⟨notMem_solvableByRad_of_natDegree_eq_five irreducible_radicalsWitnessPoly
      natDegree_radicalsWitnessPoly (by omega) (by omega) hxC,
    notMem_solvableByRad_of_natDegree_eq_five irreducible_radicalsWitnessPoly
      natDegree_radicalsWitnessPoly (by omega) (by omega) hx⟩

/-- **The solved charge of a productive grammar at a positive rational charge and positive rational
shares need not be solvable by radicals.** The witness is productive, and carries a positive charge
and positive shares, all of them integers; the value at `R` of its least fixed point (its solved
charge) is not solvable by radicals over `ℚ`, as a complex and as a real number. -/
theorem chargedLfp_notMem_solvableByRad :
    radicalsWitness.Productive ∧
      radicalsWitness.IsPositiveCharge radicalsWitnessCharge ∧
      radicalsWitness.IsUnnormalizedShares radicalsWitnessShares ∧
      (radicalsWitness.chargedLfp radicalsWitnessCharge radicalsWitnessShares 0 : ℂ) ∉
        solvableByRad ℚ ℂ ∧
      radicalsWitness.chargedLfp radicalsWitnessCharge radicalsWitnessShares 0 ∉
        solvableByRad ℚ ℝ :=
  ⟨radicalsWitness_productive, radicalsWitnessCharge_pos,
    radicalsWitnessShares_pos, notMem_solvableByRad_of_isNonnegFixedPoint
      (ChargedLfp.isNonnegFixedPoint_chargedLfp radicalsWitnessCharge_pos
        radicalsWitnessShares_pos radicalsWitness_productive)⟩

end RadicalsWitness

end PricedGrammars
