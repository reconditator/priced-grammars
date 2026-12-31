/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.AbelRuffini
public import Mathlib.RingTheory.SimpleRing.Principal
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Topology.Algebra.Polynomial
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.FieldTheory.QuinticRadicals

/-!
# Solved charges at equal shares that are not solvable by radicals

The two-rule skeleton `R → a | ⟨R⟩⟨S⟩`, `S → b | ⟨R⟩ | ⟨S⟩` at the equal shares `m ≡ 1` (a share
vector), with two integer charges:

* charges `(4, 1)`, `(2, 2, 2)`: the solved charge `α ≈ 5.798734…` at `R` is the unique positive
  root of `f(X) = X⁵ − 65X³ + 220X² − 1280`, irreducible over `ℚ` (Eisenstein at `5`) with exactly
  three real roots;
* every charge `1`: the solved charge `α ≈ 1.625509…` at `R` is the unique positive root of
  `g(X) = X⁵ + 3X⁴ − 9X³ − X² + 8X − 4`, irreducible over `ℚ` (by reduction modulo `7`)
  with exactly three real roots.

In both, a quintic irreducible over `ℚ` with two non-real roots has Galois group `S₅`, which is not
solvable, so neither solved charge is solvable by radicals.

## Main results

* `nonRadicalGrammar`, `nonRadicalCharge`, `unitCharge`, `nonRadicalShares` — the skeleton, the two
  charges and the equal shares.
* `nonRadical_admissible` — admissible at `R`, positive integer charge, integer share vector.
* `irreducible_nonRadicalPoly`, `card_rootSet_nonRadicalPoly`, `exists_unique_pos_root` — `f` is
  irreducible, has exactly three real roots, and exactly one positive root, in
  `(2899367/500000, 1159747/200000)`.
* `nonRadical_chargedLfp` — the solved charge at `R` is that root, the solved charge at `S` is
  `(8 + 3α − α²)/(α − 8) ∈ (3.7383, 3.7384)`, irrational.
* `nonRadical_notMem_solvableByRad`, `nonRadical_chargedLfp_notMem_solvableByRad` — neither solved
  charge is solvable by radicals over `ℚ`, as a real or a complex number.
* `irreducible_unitPoly`, `card_rootSet_unitPoly`, `exists_unique_pos_root_unit`,
  `unit_chargedLfp`, `unit_notMem_solvableByRad`, `unit_chargedLfp_notMem_solvableByRad` — the same
  for the all-charges-`1` grammar (`α ∈ (1625509/1000000, 162551/100000)`, `β = (2 − α²)/(α − 2)`).

## Modeling decisions

* Rule `0` is `R` and rule `1` is `S`; rule `r` has `2 + r` productions.
* The cleared equations at `(X, Y)` are `X² + XY − 3X − 8Y − 8 = 0` and
  `XY² − 2XY − 12X + 4Y² − 24 = 0` (charges `(4,1,2,2,2)`), and `X² + XY − 2Y − 2 = 0`,
  `XY² − XY − 3X + 2Y² − 3 = 0` (all charges `1`); eliminating `Y` gives the quintic times a
  polynomial multiple of the first equation.
* At most three real roots: the substitution `x ↦ 1/(x − a)` (`a = 2`, respectively `1/2`) takes the
  real roots injectively to those of a quintic whose third derivative has no real root.
* The solved charge at `S` is a rational function of `α`, and `α` is a root of a rational quadratic
  over it, so solvability of one gives solvability of the other.
* "Solvable by radicals" is Mathlib's `solvableByRad ℚ E`, for `E = ℝ` and `E = ℂ`.

## Scope

* Two hand-built grammars; nothing here covers other grammars, and the least number of rules
  is not treated in this module.
* Uniqueness is among nonnegative fixed points (the solved charge is the least one).

## Tags

witness, solvable by radicals, Abel–Ruffini, quintic, solved charge, equal shares
-/

@[expose] public section

namespace PricedGrammars

namespace NonRadical

open Polynomial Skeleton

/-- The reference multiplicities: production `1` of `R` is `⟨R⟩⟨S⟩`; productions `1`, `2` of `S`
are `⟨R⟩`, `⟨S⟩`. Arguments: rule, production, referenced rule. -/
def multNat : ℕ → ℕ → ℕ → ℕ
  | 0, 1, 0 => 1
  | 0, 1, 1 => 1
  | 1, 1, 0 => 1
  | 1, 2, 1 => 1
  | _, _, _ => 0

/-- **The grammar** `R → a | ⟨R⟩⟨S⟩`, `S → b | ⟨R⟩ | ⟨S⟩`, `cost` field zero. -/
def nonRadicalGrammar : Skeleton (Fin 2) where
  Production R := Fin (2 + R.val)
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := multNat R.val p.val S.val
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge `4, 1` on `R` and `2, 2, 2` on `S` of `nonRadicalGrammar`. -/
def nonRadicalCharge : nonRadicalGrammar.ProdFun :=
  fun R p => if R = 0 then (if p.val = 0 then 4 else 1) else 2

/-- The equal shares `m ≡ 1` of `nonRadicalGrammar`. -/
def nonRadicalShares : nonRadicalGrammar.ProdFun := fun _ _ => 1

lemma nonRadicalGrammar_n (R : Fin 2) : nonRadicalGrammar.n R = 2 + R.val := by
  simp only [Skeleton.n, nonRadicalGrammar]
  exact Fintype.card_fin _

/-- The quintic `X⁵ − 65X³ + 220X² − 1280` over `ℚ`. -/
noncomputable def nonRadicalPoly : ℚ[X] :=
  X ^ 5 - C 65 * X ^ 3 + C 220 * X ^ 2 - C 1280

lemma aeval_nonRadicalPoly (x : ℝ) :
    aeval x nonRadicalPoly = x ^ 5 - 65 * x ^ 3 + 220 * x ^ 2 - 1280 := by
  simp [nonRadicalPoly]

/-- The quintic `X⁵ − 65X³ + 220X² − 1280` over `ℤ`. -/
noncomputable def nonRadicalPolyInt : ℤ[X] :=
  X ^ 5 - C 65 * X ^ 3 + C 220 * X ^ 2 - C 1280

lemma map_nonRadicalPolyInt : nonRadicalPolyInt.map (Int.castRingHom ℚ) = nonRadicalPoly := by
  simp only [nonRadicalPolyInt, nonRadicalPoly, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  norm_num

lemma natDegree_nonRadicalPolyInt : nonRadicalPolyInt.natDegree = 5 := by
  unfold nonRadicalPolyInt
  compute_degree!

lemma coeff_nonRadicalPolyInt :
    nonRadicalPolyInt.coeff 5 = 1 ∧ nonRadicalPolyInt.coeff 4 = 0 ∧
      nonRadicalPolyInt.coeff 3 = -65 ∧ nonRadicalPolyInt.coeff 2 = 220 ∧
      nonRadicalPolyInt.coeff 1 = 0 ∧ nonRadicalPolyInt.coeff 0 = -1280 := by
  simp [nonRadicalPolyInt, coeff_X_pow]

lemma monic_nonRadicalPolyInt : nonRadicalPolyInt.Monic := by
  unfold nonRadicalPolyInt
  monicity!

/-- **The integer quintic `nonRadicalPolyInt` is irreducible**, by Eisenstein's criterion at `5`. -/
theorem irreducible_nonRadicalPolyInt : Irreducible nonRadicalPolyInt := by
  have hdeg := natDegree_nonRadicalPolyInt
  have hne : nonRadicalPolyInt ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact absurd hdeg (by norm_num)
  obtain ⟨c5, c4, c3, c2, c1, c0⟩ := coeff_nonRadicalPolyInt
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(5 : ℤ)})
    ((Ideal.span_singleton_prime (by norm_num)).2
      (Nat.prime_iff_prime_int.1 Nat.prime_five)) ?_ ?_ ?_ ?_
    monic_nonRadicalPolyInt.isPrimitive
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

/-- **The quintic `nonRadicalPoly` is irreducible over `ℚ`.** -/
theorem irreducible_nonRadicalPoly : Irreducible nonRadicalPoly := by
  rw [← map_nonRadicalPolyInt]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_nonRadicalPolyInt.isPrimitive).1 irreducible_nonRadicalPolyInt

lemma natDegree_nonRadicalPoly : nonRadicalPoly.natDegree = 5 := by
  unfold nonRadicalPoly
  compute_degree!

lemma nonRadicalPoly_ne_zero : nonRadicalPoly ≠ 0 := irreducible_nonRadicalPoly.ne_zero

/-- A root of the quintic `nonRadicalPoly` strictly between `a` and `b` where it changes sign. -/
lemma exists_root_mem_Ioo {a b : ℝ} (hab : a ≤ b)
    (hsign : aeval a nonRadicalPoly * aeval b nonRadicalPoly < 0) :
    ∃ r ∈ Set.Ioo a b, aeval r nonRadicalPoly = 0 := by
  have hc : ContinuousOn (fun x : ℝ => aeval x nonRadicalPoly) (Set.Icc a b) :=
    (Polynomial.continuous_aeval _).continuousOn
  rcases lt_or_gt_of_ne (show aeval a nonRadicalPoly ≠ 0 by
      intro h; rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign) with ha | ha
  · have hb : 0 < aeval b nonRadicalPoly := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo hab hc ⟨ha, hb⟩
  · have hb : aeval b nonRadicalPoly < 0 := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo' hab hc ⟨hb, ha⟩

/-- The quintic `−888t⁵ + 180t⁴ − 90t³ − 25t² + 10t + 1`, whose roots are `1 / (x − 2)` at the roots
`x` of the quintic `nonRadicalPoly`. -/
noncomputable def nonRadicalPolyInv : ℚ[X] :=
  - C 888 * X ^ 5 + C 180 * X ^ 4 - C 90 * X ^ 3 - C 25 * X ^ 2 + C 10 * X + C 1

lemma aeval_nonRadicalPolyInv (x : ℝ) (hx : x - 2 ≠ 0) :
    aeval (1 / (x - 2)) nonRadicalPolyInv * (x - 2) ^ 5 = aeval x nonRadicalPoly := by
  rw [aeval_nonRadicalPoly]
  simp only [nonRadicalPolyInv, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_ofNat, Rat.cast_one]
  field_simp
  ring

/-- The third derivative of `nonRadicalPolyInv` vanishes at no real number. -/
lemma aeval_iterate_derivative_nonRadicalPolyInv_ne_zero (v : ℝ) :
    aeval v (derivative^[3] nonRadicalPolyInv) ≠ 0 := by
  have h : aeval v (derivative^[3] nonRadicalPolyInv) = -53280 * v ^ 2 + 4320 * v - 540 := by
    simp only [nonRadicalPolyInv, Function.iterate_succ_apply', Function.iterate_zero_apply,
      derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_mul,
      derivative_X_pow, derivative_X]
    simp
    ring
  rw [h]
  nlinarith [sq_nonneg (v - 1 / 25)]

/-- **The quintic `nonRadicalPoly` has exactly three distinct real roots and five distinct complex
roots.** -/
theorem card_rootSet_nonRadicalPoly :
    Fintype.card (nonRadicalPoly.rootSet ℝ) = 3 ∧ Fintype.card (nonRadicalPoly.rootSet ℂ) = 5 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have hinv : nonRadicalPolyInv ≠ 0 := by
      intro h
      have := aeval_iterate_derivative_nonRadicalPolyInv_ne_zero 0
      rw [h] at this
      simp at this
    have hroot : ∀ x ∈ nonRadicalPoly.rootSet ℝ,
        x - 2 ≠ 0 ∧ 1 / (x - 2) ∈ nonRadicalPolyInv.rootSet ℝ := by
      intro x hx
      rw [mem_rootSet] at hx
      have h7 : x - 2 ≠ 0 := by
        intro h
        have hx' : x = 2 := by linarith
        have := hx.2
        rw [aeval_nonRadicalPoly, hx'] at this
        norm_num at this
      refine ⟨h7, mem_rootSet.2 ⟨hinv, ?_⟩⟩
      have e := aeval_nonRadicalPolyInv x h7
      rw [hx.2] at e
      exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ h7)
    calc Fintype.card (nonRadicalPoly.rootSet ℝ)
        ≤ Fintype.card (nonRadicalPolyInv.rootSet ℝ) := by
          refine Fintype.card_le_of_injective
            (fun x => ⟨1 / (x.1 - 2), (hroot x.1 x.2).2⟩) ?_
          intro x y hxy
          have hx := (hroot x.1 x.2).1
          have hy := (hroot y.1 y.2).1
          have e : 1 / (x.1 - 2) = 1 / (y.1 - 2) := congrArg Subtype.val hxy
          rw [div_eq_div_iff hx hy] at e
          exact Subtype.ext (by linarith)
      _ ≤ 3 := card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero _ 3
          aeval_iterate_derivative_nonRadicalPolyInv_ne_zero
  · obtain ⟨r₁, h₁, e₁⟩ := exists_root_mem_Ioo (a := -10) (b := -9) (by norm_num)
      (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
    obtain ⟨r₂, h₂, e₂⟩ := exists_root_mem_Ioo (a := -2) (b := -1) (by norm_num)
      (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
    obtain ⟨r₃, h₃, e₃⟩ := exists_root_mem_Ioo (a := 5) (b := 6) (by norm_num)
      (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
    have hsub : ({r₁, r₂, r₃} : Set ℝ) ⊆ nonRadicalPoly.rootSet ℝ := by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₁⟩
      · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₂⟩
      · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₃⟩
    have h3 : ({r₁, r₂, r₃} : Set ℝ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
      · exact ne_of_lt (by linarith [h₂.2, h₃.1])
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_lt (by linarith [h₁.2, h₂.1]), ne_of_lt (by linarith [h₁.2, h₃.1])⟩
    rw [← h3, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · rw [card_rootSet_eq_natDegree irreducible_nonRadicalPoly.separable
      (IsAlgClosed.splits _), natDegree_nonRadicalPoly]

/-- **The quintic `nonRadicalPoly` has exactly one positive root**, and it lies in
`(2899367/500000, 1159747/200000)`; every other real root is negative. -/
theorem exists_unique_pos_root :
    ∃ r : ℝ, 2899367 / 500000 < r ∧ r < 1159747 / 200000 ∧ aeval r nonRadicalPoly = 0 ∧
      ∀ x : ℝ, 0 < x → aeval x nonRadicalPoly = 0 → x = r := by
  obtain ⟨h3, -⟩ := card_rootSet_nonRadicalPoly
  obtain ⟨r₁, h₁, e₁⟩ := exists_root_mem_Ioo (a := -10) (b := -9) (by norm_num)
    (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
  obtain ⟨r₂, h₂, e₂⟩ := exists_root_mem_Ioo (a := -2) (b := -1) (by norm_num)
    (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
  obtain ⟨r₃, h₃, e₃⟩ := exists_root_mem_Ioo (a := 2899367 / 500000) (b := 1159747 / 200000)
    (by norm_num) (by rw [aeval_nonRadicalPoly, aeval_nonRadicalPoly]; norm_num)
  refine ⟨r₃, h₃.1, h₃.2, e₃, fun x hx hxr => ?_⟩
  by_contra hne
  have hsub : ({r₁, r₂, r₃, x} : Set ℝ) ⊆ nonRadicalPoly.rootSet ℝ := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₁⟩
    · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₂⟩
    · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, e₃⟩
    · exact mem_rootSet.2 ⟨nonRadicalPoly_ne_zero, hxr⟩
  have h4 : ({r₁, r₂, r₃, x} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact fun h => hne h.symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne_of_lt (by linarith [h₂.2, h₃.1]), ?_⟩
      intro h; linarith [h₂.2]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne_of_lt (by linarith [h₁.2, h₂.1]), ne_of_lt (by linarith [h₁.2, h₃.1]), ?_⟩
      intro h; linarith [h₁.2]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h4, Set.ncard_eq_toFinset_card', Set.toFinset_card, h3] at this
  omega

/-- A total over the two productions of `R` in `nonRadicalGrammar`. -/
lemma sum_production_zero (f : nonRadicalGrammar.Production 0 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := Fin.sum_univ_two f

/-- A total over the three productions of `S` in `nonRadicalGrammar`. -/
lemma sum_production_one (f : nonRadicalGrammar.Production 1 → ℝ) :
    ∑ p, f p = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := Fin.sum_univ_three f

/-- The two pricing equations of `nonRadicalGrammar` at a nonnegative fixed point at the charges
`(4, 1)`, `(2, 2, 2)` and equal shares, cleared. -/
lemma cleared_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint nonRadicalCharge nonRadicalShares Γ) :
    0 < Γ 0 ∧ 0 < Γ 1 ∧
    Γ 0 ^ 2 + Γ 0 * Γ 1 - 3 * Γ 0 - 8 * Γ 1 - 8 = 0 ∧
      Γ 0 * Γ 1 ^ 2 - 2 * Γ 0 * Γ 1 - 12 * Γ 0 + 4 * Γ 1 ^ 2 - 24 = 0 := by
  obtain ⟨hnn, hfix⟩ := h
  have hx := hnn 0
  have hy := hnn 1
  have h0 : 2 / (4⁻¹ + (1 + (Γ 0 + Γ 1))⁻¹) = Γ 0 := by
    have e := hfix 0
    simp only [chargedPhiAtShares, prodCharge, nonRadicalGrammar_n, sum_production_zero,
      Fin.sum_univ_two] at e
    simpa [nonRadicalGrammar, nonRadicalCharge, nonRadicalShares, multNat] using e
  have h1 : 3 / (2⁻¹ + (2 + Γ 0)⁻¹ + (2 + Γ 1)⁻¹) = Γ 1 := by
    have e := hfix 1
    simp only [chargedPhiAtShares, prodCharge, nonRadicalGrammar_n, sum_production_one,
      Fin.sum_univ_two] at e
    simpa [nonRadicalGrammar, nonRadicalCharge, nonRadicalShares, multNat] using e
  have ha : (0 : ℝ) < 1 + Γ 0 + Γ 1 := by positivity
  have hb : (0 : ℝ) < 2 + Γ 0 := by positivity
  have hc : (0 : ℝ) < 2 + Γ 1 := by positivity
  have hp0 : 0 < Γ 0 := by
    rw [← h0]; positivity
  have hp1 : 0 < Γ 1 := by
    rw [← h1]; positivity
  refine ⟨hp0, hp1, ?_, ?_⟩
  · rw [div_eq_iff (by positivity)] at h0
    field_simp at h0
    linear_combination -h0
  · rw [div_eq_iff (by positivity)] at h1
    field_simp at h1
    linear_combination -h1

/-- **The value at `R` of a nonnegative fixed point is a root of the quintic `nonRadicalPoly`.**
Here the fixed point is that of `nonRadicalGrammar` at the charges `(4, 1)`, `(2, 2, 2)` and equal
shares. -/
lemma aeval_nonRadicalPoly_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint nonRadicalCharge nonRadicalShares Γ) :
    aeval (Γ 0) nonRadicalPoly = 0 := by
  obtain ⟨-, -, hR, hS⟩ := cleared_of_isNonnegFixedPoint h
  rw [aeval_nonRadicalPoly]
  linear_combination ((Γ 0 - 8) ^ 2 * hS -
    ((Γ 0 + 4) * ((Γ 0 - 8) * Γ 1 - (Γ 0 ^ 2 - 3 * Γ 0 - 8)) - 2 * Γ 0 * (Γ 0 - 8)) * hR)

/-- Every rule of `nonRadicalGrammar` is productive: its first production references nothing. -/
lemma nonRadicalGrammar_productive : nonRadicalGrammar.Productive := fun R =>
  IsProductive.step (⟨0, by omega⟩ : nonRadicalGrammar.Production R) fun S h => by
    exfalso
    apply h
    fin_cases R <;> fin_cases S <;> rfl

/-- Every rule of `nonRadicalGrammar` is reached from `R`. -/
lemma nonRadicalGrammar_isPreconditioned : nonRadicalGrammar.IsPreconditioned 0 := by
  intro R
  fin_cases R
  · exact CountFlow.UsedReaches.refl
  · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl
      (show nonRadicalGrammar.Production 0 from ⟨1, by decide⟩) trivial (by decide)

/-- The charge `(4, 1)`, `(2, 2, 2)` of `nonRadicalGrammar` is positive on every production. -/
lemma nonRadicalCharge_pos : nonRadicalGrammar.IsPositiveCharge nonRadicalCharge := by
  intro R p
  unfold nonRadicalCharge
  split_ifs <;> norm_num

/-- The equal shares are positive and sum to the production count at every rule of
`nonRadicalGrammar`. -/
lemma nonRadicalShares_isShareVector : nonRadicalGrammar.IsShareVector nonRadicalShares := by
  refine ⟨fun R p => by simp [nonRadicalShares], fun R => ?_⟩
  simp [nonRadicalShares, Skeleton.n]

/-- **`nonRadicalGrammar` is admissible at `R`**, with the positive integer charge `(4, 1)`,
`(2, 2, 2)` and the equal shares as an integer share vector. -/
theorem nonRadical_admissible :
    nonRadicalGrammar.IsAdmissibleGrammar 0 nonRadicalCharge ∧
      nonRadicalGrammar.IsPositiveCharge nonRadicalCharge ∧
      nonRadicalGrammar.IsShareVector nonRadicalShares ∧
      (∀ R p, ∃ z : ℤ, nonRadicalCharge R p = z) ∧ (∀ R p, ∃ z : ℤ, nonRadicalShares R p = z) := by
  refine ⟨⟨nonRadicalGrammar_isPreconditioned, nonRadicalGrammar_productive,
    fun R _ p => nonRadicalCharge_pos R p⟩, nonRadicalCharge_pos, nonRadicalShares_isShareVector,
    fun R p => ?_, fun R p => ⟨1, by simp [nonRadicalShares]⟩⟩
  unfold nonRadicalCharge
  split_ifs
  · exact ⟨4, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

/-- **Quadratic over a solvable value.** A number `x` with `x² + (y − 3)x − 8y − 8 = 0` and `y`
solvable by radicals is solvable by radicals. -/
lemma mem_solvableByRad_of_quadratic {E : Type*} [Field E] [Algebra ℚ E] {x y : E}
    (h : x ^ 2 + (y - 3) * x - 8 * y - 8 = 0) (hy : y ∈ solvableByRad ℚ E) :
    x ∈ solvableByRad ℚ E := by
  have hu : (2 * x + y - 3) ^ 2 ∈ solvableByRad ℚ E := by
    have : (2 * x + y - 3) ^ 2 = (y - 3) ^ 2 + 4 * (8 * y + 8) := by linear_combination 4 * h
    rw [this]
    have h3 : (3 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 3
    have h8 : (8 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 8
    have h4 : (4 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 4
    exact add_mem (pow_mem (sub_mem hy h3) 2) (mul_mem h4 (add_mem (mul_mem h8 hy) h8))
  have hu' : 2 * x + y - 3 ∈ solvableByRad ℚ E := solvableByRad.rad_mem (n := 2) (by norm_num) hu
  have h3 : (3 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 3
  have h2 : (2 : E)⁻¹ ∈ solvableByRad ℚ E :=
    inv_mem (by exact_mod_cast (solvableByRad ℚ E).natCast_mem 2)
  have h20 : (2 : E) ≠ 0 := by
    have : algebraMap ℚ E 2 ≠ 0 := (_root_.map_ne_zero _).2 (by norm_num)
    simpa using this
  have : x = (2 : E)⁻¹ * ((2 * x + y - 3) - y + 3) := by
    field_simp
    ring_nf
  rw [this]
  exact mul_mem h2 (add_mem (sub_mem hu' hy) h3)

lemma monic_nonRadicalPoly : nonRadicalPoly.Monic := by
  unfold nonRadicalPoly
  monicity!

/-- **A root of the quintic `nonRadicalPoly` satisfies no relation `x² + (q − 3)x − 8q − 8 = 0` with
`q` rational.** If `α` is a root of the quintic, then `α² + (q − 3)α − 8q − 8 ≠ 0` for every
rational `q`. -/
lemma quadratic_ne_zero_of_aeval {x : ℝ} (hx : aeval x nonRadicalPoly = 0) (q : ℚ) :
    x ^ 2 + ((q : ℝ) - 3) * x - 8 * q - 8 ≠ 0 := by
  intro h
  set g : ℚ[X] := X ^ 2 + C (q - 3) * X - C (8 * q + 8) with hg
  have hgm : g.Monic := by rw [hg]; monicity!
  have hgx : aeval x g = 0 := by
    simp only [hg, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast
    linear_combination h
  have hmin : nonRadicalPoly = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic irreducible_nonRadicalPoly hx monic_nonRadicalPoly
  have hdvd : nonRadicalPoly ∣ g := by rw [hmin]; exact minpoly.dvd ℚ x hgx
  have h1 := natDegree_le_of_dvd hdvd hgm.ne_zero
  have h2 : g.natDegree ≤ 2 := by rw [hg]; compute_degree
  rw [natDegree_nonRadicalPoly] at h1
  omega

/-- **The solved charges of the grammar.** On `nonRadicalGrammar` at equal shares and the charges
`(4, 1)`, `(2, 2, 2)`, the solved charge `α` at `R` is the unique positive root of
`X⁵ − 65X³ + 220X² − 1280` (in `(2899367/500000, 1159747/200000)`), and the solved charge at `S` is
`(8 + 3α − α²)/(α − 8)`, an irrational number in `(3.7383, 3.7384)`. -/
theorem nonRadical_chargedLfp :
    let α := nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 0
    let β := nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 1
    aeval α nonRadicalPoly = 0 ∧ 2899367 / 500000 < α ∧ α < 1159747 / 200000 ∧
      (∀ x : ℝ, 0 < x → aeval x nonRadicalPoly = 0 → x = α) ∧
      β = (8 + 3 * α - α ^ 2) / (α - 8) ∧ 37383 / 10000 < β ∧ β < 37384 / 10000 ∧
      β ∉ Set.range ((↑) : ℚ → ℝ) := by
  intro α β
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp nonRadicalCharge_pos
    nonRadicalShares_isShareVector.1 nonRadicalGrammar_productive
  have hroot : aeval α nonRadicalPoly = 0 := aeval_nonRadicalPoly_of_isNonnegFixedPoint hfp
  obtain ⟨-, hβ0, hR, -⟩ := cleared_of_isNonnegFixedPoint hfp
  have hα0 : 0 < α := (cleared_of_isNonnegFixedPoint hfp).1
  obtain ⟨r, hr1, hr2, hrr, hrun⟩ := exists_unique_pos_root
  have hαr : α = r := hrun α hα0 hroot
  have hlo : 2899367 / 500000 < α := hαr ▸ hr1
  have hhi : α < 1159747 / 200000 := hαr ▸ hr2
  have h8 : α - 8 ≠ 0 := by intro h; linarith
  have hβ : β = (8 + 3 * α - α ^ 2) / (α - 8) := by
    rw [eq_div_iff h8]
    linear_combination hR
  have hβm : β * (8 - α) = α ^ 2 - 3 * α - 8 := by linear_combination -hR
  have h8' : 0 < 8 - α := by linarith
  refine ⟨hroot, hlo, hhi, fun x hx hxr => (hrun x hx hxr).trans hαr.symm, hβ, ?_, ?_, ?_⟩
  · by_contra hc
    replace hc := not_lt.1 hc
    nlinarith [mul_le_mul_of_nonneg_right hc h8'.le]
  · by_contra hc
    replace hc := not_lt.1 hc
    nlinarith [mul_le_mul_of_nonneg_right hc h8'.le]
  · rintro ⟨q, hq⟩
    apply quadratic_ne_zero_of_aeval hroot q
    rw [hq]
    linear_combination hR

/-- **Neither solved charge is solvable by radicals.** At every nonnegative fixed point of the
pricing equation of `nonRadicalGrammar` at the charges `(4, 1)`, `(2, 2, 2)` and equal shares, the
value at `R` and the value at `S` are not solvable by radicals over `ℚ`, as real numbers and as
complex numbers. -/
theorem nonRadical_notMem_solvableByRad {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint nonRadicalCharge nonRadicalShares Γ) :
    (Γ 0 ∉ solvableByRad ℚ ℝ ∧ (Γ 0 : ℂ) ∉ solvableByRad ℚ ℂ) ∧
      (Γ 1 ∉ solvableByRad ℚ ℝ ∧ (Γ 1 : ℂ) ∉ solvableByRad ℚ ℂ) := by
  have hx := aeval_nonRadicalPoly_of_isNonnegFixedPoint h
  obtain ⟨h3, -⟩ := card_rootSet_nonRadicalPoly
  obtain ⟨-, -, hR, -⟩ := cleared_of_isNonnegFixedPoint h
  have hxC : aeval (Γ 0 : ℂ) nonRadicalPoly = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx, map_zero]
  have hR' : Γ 0 ^ 2 + (Γ 1 - 3) * Γ 0 - 8 * Γ 1 - 8 = 0 := by linear_combination hR
  have hRC : (Γ 0 : ℂ) ^ 2 + ((Γ 1 : ℂ) - 3) * (Γ 0 : ℂ) - 8 * (Γ 1 : ℂ) - 8 = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) hR'
  have h0R := notMem_solvableByRad_of_natDegree_eq_five irreducible_nonRadicalPoly
    natDegree_nonRadicalPoly (by omega) (by omega) hx
  have h0C := notMem_solvableByRad_of_natDegree_eq_five irreducible_nonRadicalPoly
    natDegree_nonRadicalPoly (by omega) (by omega) hxC
  exact ⟨⟨h0R, h0C⟩, fun hy => h0R (mem_solvableByRad_of_quadratic hR' hy),
    fun hy => h0C (mem_solvableByRad_of_quadratic hRC hy)⟩

/-- **A solved charge at equal shares and integer charges, not solvable by radicals.** The
grammar `R → a | ⟨R⟩⟨S⟩`, `S → b | ⟨R⟩ | ⟨S⟩` with charges `(4, 1)`, `(2, 2, 2)` is admissible
at `R`, with equal shares; its solved charge at `R` is a root of the irreducible
quintic `X⁵ − 65X³ + 220X² − 1280`, and neither solved charge is solvable by radicals. -/
theorem nonRadical_chargedLfp_notMem_solvableByRad :
    nonRadicalGrammar.IsAdmissibleGrammar 0 nonRadicalCharge ∧
      nonRadicalGrammar.IsShareVector nonRadicalShares ∧
      (∀ R p, nonRadicalShares R p = 1) ∧ Irreducible nonRadicalPoly ∧
      Fintype.card (nonRadicalPoly.rootSet ℝ) = 3 ∧
      aeval (nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 0) nonRadicalPoly
        = 0 ∧
      (nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 0 ∉ solvableByRad ℚ ℝ ∧
        (nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 0 : ℂ) ∉
          solvableByRad ℚ ℂ) ∧
      (nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 1 ∉ solvableByRad ℚ ℝ ∧
        (nonRadicalGrammar.chargedLfp nonRadicalCharge nonRadicalShares 1 : ℂ) ∉
          solvableByRad ℚ ℂ) := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp nonRadicalCharge_pos
    nonRadicalShares_isShareVector.1 nonRadicalGrammar_productive
  exact ⟨nonRadical_admissible.1, nonRadicalShares_isShareVector, fun _ _ => rfl,
    irreducible_nonRadicalPoly, card_rootSet_nonRadicalPoly.1,
    aeval_nonRadicalPoly_of_isNonnegFixedPoint hfp, nonRadical_notMem_solvableByRad hfp⟩

/-! ### Irreducibility modulo `7` -/

/-- The primality of `7`, as a fact for the arithmetic of `ZMod 7`. -/
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩


/-- The unit-charge quintic over `ZMod 7`. -/
noncomputable def unitPoly7 : (ZMod 7)[X] :=
  X ^ 5 + C 3 * X ^ 4 - C 9 * X ^ 3 - C 1 * X ^ 2 + C 8 * X - C 4

lemma no_quad (a b c d e : ZMod 7) :
    ¬ (a + c = 3 ∧ b + a * c + d = -9 ∧ a * d + b * c + e = -1 ∧ a * e + b * d = 8 ∧
      b * e = -4) := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  obtain rfl : c = 3 - a := by linear_combination h1
  obtain rfl : d = -9 - b - a * (3 - a) := by linear_combination h2
  obtain rfl : e = -1 - a * (-9 - b - a * (3 - a)) - b * (3 - a) := by linear_combination h3
  clear h1 h2 h3
  revert a b
  decide +kernel

lemma no_lin (a c d e h : ZMod 7) :
    ¬ (c + a = 3 ∧ d + a * c = -9 ∧ e + a * d = -1 ∧ h + a * e = 8 ∧ a * h = -4) := by
  rintro ⟨h1, h2, h3, h4, h5⟩
  obtain rfl : c = 3 - a := by linear_combination h1
  obtain rfl : d = -9 - a * (3 - a) := by linear_combination h2
  obtain rfl : e = -1 - a * (-9 - a * (3 - a)) := by linear_combination h3
  obtain rfl : h = 8 - a * (-1 - a * (-9 - a * (3 - a))) := by linear_combination h4
  clear h1 h2 h3 h4
  revert a
  decide +kernel

lemma monic_eq_three {f : (ZMod 7)[X]} (hf : f.Monic) (h : f.natDegree = 3) :
    f = X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have := hf.as_sum
  rw [h] at this
  simp [Finset.sum_range_succ] at this
  exact this.trans (by ring)

lemma monic_eq_four {f : (ZMod 7)[X]} (hf : f.Monic) (h : f.natDegree = 4) :
    f = X ^ 4 + C (f.coeff 3) * X ^ 3 + C (f.coeff 2) * X ^ 2 + C (f.coeff 1) * X
      + C (f.coeff 0) := by
  have := hf.as_sum
  rw [h] at this
  simp [Finset.sum_range_succ] at this
  exact this.trans (by ring)

lemma monic_eq_two {f : (ZMod 7)[X]} (hf : f.Monic) (h : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  have := hf.as_sum
  rw [h] at this
  simp [Finset.sum_range_succ] at this
  exact this.trans (by ring)

lemma monic_eq_one {f : (ZMod 7)[X]} (hf : f.Monic) (h : f.natDegree = 1) :
    f = X + C (f.coeff 0) := by
  have := hf.as_sum
  rw [h] at this
  simp at this
  exact this.trans (by ring)

lemma quad_cubic (a b c d e : ZMod 7)
    (h : (X ^ 2 + C a * X + C b) * (X ^ 3 + C c * X ^ 2 + C d * X + C e) = unitPoly7) :
    a + c = 3 ∧ b + a * c + d = -9 ∧ a * d + b * c + e = -1 ∧ a * e + b * d = 8 ∧
      b * e = -4 := by
  have h4 := congrArg (fun p => p.coeff 4) h
  have h3 := congrArg (fun p => p.coeff 3) h
  have h2 := congrArg (fun p => p.coeff 2) h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Nat.reduceAdd, zero_add,
    Finset.HasAntidiagonal.antidiagonal_zero, Finset.map_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert,
    Finset.map_insert, coeff_add, coeff_X_pow, coeff_C, coeff_X, mul_ite, mul_one, mul_zero,
    Finset.mem_insert, Prod.mk.injEq, zero_ne_one, Nat.succ_ne_self, and_self,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, Finset.mem_singleton,
    OfNat.ofNat_ne_zero, or_self, not_false_eq_true, Finset.sum_insert, ↓reduceIte,
    Finset.sum_singleton, one_ne_zero, add_zero, OfNat.one_ne_ofNat, one_mul, zero_mul,
    unitPoly7, map_one, coeff_sub, sub_zero, zero_sub, sub_self] at h4 h3 h2 h1 h0
  exact ⟨h4, by linear_combination h3, by linear_combination h2, by linear_combination h1, h0⟩

lemma lin_quartic (a c d e h' : ZMod 7)
    (h : (X + C a) * (X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C h') = unitPoly7) :
    c + a = 3 ∧ d + a * c = -9 ∧ e + a * d = -1 ∧ h' + a * e = 8 ∧ a * h' = -4 := by
  have h4 := congrArg (fun p => p.coeff 4) h
  have h3 := congrArg (fun p => p.coeff 3) h
  have h2 := congrArg (fun p => p.coeff 2) h
  have h1 := congrArg (fun p => p.coeff 1) h
  have h0 := congrArg (fun p => p.coeff 0) h
  simp only [coeff_mul, Finset.Nat.antidiagonal_succ, Nat.reduceAdd, zero_add,
    Finset.HasAntidiagonal.antidiagonal_zero, Finset.map_singleton,
    Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Nat.succ_eq_add_one, Function.Embedding.refl_apply, Finset.cons_eq_insert,
    Finset.map_insert, coeff_add, coeff_X, coeff_C, coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.mem_insert, Prod.mk.injEq, zero_ne_one, Nat.succ_ne_self, and_self,
    OfNat.zero_ne_ofNat, Nat.reduceEqDiff, OfNat.ofNat_ne_one, Finset.mem_singleton,
    OfNat.ofNat_ne_zero, or_self, not_false_eq_true, Finset.sum_insert, one_ne_zero, ↓reduceIte,
    OfNat.one_ne_ofNat, Finset.sum_singleton, add_zero, one_mul, zero_mul, unitPoly7, map_one,
    coeff_sub, sub_zero, zero_sub, sub_self] at h4 h3 h2 h1 h0
  exact ⟨by linear_combination h4, by linear_combination h3, by linear_combination h2,
    by linear_combination h1, by linear_combination h0⟩

lemma monic_unitPoly7 : unitPoly7.Monic := by
  unfold unitPoly7
  monicity!

lemma natDegree_unitPoly7 : unitPoly7.natDegree = 5 := by
  unfold unitPoly7
  compute_degree!

/-- **The unit-charge quintic is irreducible over `ZMod 7`**: no monic factor of degree one or
two. -/
theorem irreducible_unitPoly7 : Irreducible unitPoly7 := by
  rw [monic_unitPoly7.irreducible_iff_natDegree']
  refine ⟨?_, fun f g hf hg hfg hdeg => ?_⟩
  · intro h
    have := natDegree_unitPoly7
    rw [h, natDegree_one] at this
    omega
  · have hsum : f.natDegree + g.natDegree = 5 := by
      rw [← hf.natDegree_mul hg, hfg, natDegree_unitPoly7]
    rw [natDegree_unitPoly7] at hdeg
    have hg12 : g.natDegree = 1 ∨ g.natDegree = 2 := by
      have := Finset.mem_Ioc.1 hdeg
      omega
    rcases hg12 with h1 | h2
    · have hf4 : f.natDegree = 4 := by omega
      rw [monic_eq_four hf hf4, monic_eq_one hg h1] at hfg
      rw [mul_comm] at hfg
      exact no_lin _ _ _ _ _ (lin_quartic _ _ _ _ _ hfg)
    · have hf3 : f.natDegree = 3 := by omega
      rw [monic_eq_three hf hf3, monic_eq_two hg h2] at hfg
      rw [mul_comm] at hfg
      exact no_quad _ _ _ _ _ (quad_cubic _ _ _ _ _ hfg)

/-! ### The unit-charge grammar -/

/-- The charge `1` on every production of `nonRadicalGrammar`. It is
`PricedGrammars.NonRadical.nonRadicalShares`, by definition. -/
def unitCharge : nonRadicalGrammar.ProdFun := nonRadicalShares

/-- The quintic `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4` over `ℚ`. -/
noncomputable def unitPoly : ℚ[X] :=
  X ^ 5 + C 3 * X ^ 4 - C 9 * X ^ 3 - C 1 * X ^ 2 + C 8 * X - C 4

lemma aeval_unitPoly (x : ℝ) :
    aeval x unitPoly = x ^ 5 + 3 * x ^ 4 - 9 * x ^ 3 - x ^ 2 + 8 * x - 4 := by
  simp [unitPoly]

/-- The unit-charge quintic `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4` over `ℤ`. -/
noncomputable def unitPolyInt : ℤ[X] :=
  X ^ 5 + C 3 * X ^ 4 - C 9 * X ^ 3 - C 1 * X ^ 2 + C 8 * X - C 4

lemma map_unitPolyInt : unitPolyInt.map (Int.castRingHom ℚ) = unitPoly := by
  simp only [unitPolyInt, unitPoly, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  norm_num

lemma map_unitPolyInt_zmod : unitPolyInt.map (Int.castRingHom (ZMod 7)) = unitPoly7 := by
  simp only [unitPolyInt, unitPoly7, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  norm_num

lemma monic_unitPolyInt : unitPolyInt.Monic := by
  unfold unitPolyInt
  monicity!

lemma monic_unitPoly : unitPoly.Monic := by
  unfold unitPoly
  monicity!

lemma natDegree_unitPoly : unitPoly.natDegree = 5 := by
  unfold unitPoly
  compute_degree!

/-- **The unit-charge quintic is irreducible over `ℚ`**, by reduction modulo `7`. -/
theorem irreducible_unitPoly : Irreducible unitPoly := by
  have hint : Irreducible unitPolyInt :=
    monic_unitPolyInt.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) _ (by
      rw [map_unitPolyInt_zmod]; exact irreducible_unitPoly7)
  rw [← map_unitPolyInt]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    monic_unitPolyInt.isPrimitive).1 hint

lemma unitPoly_ne_zero : unitPoly ≠ 0 := irreducible_unitPoly.ne_zero

/-- A root of the unit-charge quintic strictly between `a` and `b` where it changes sign. -/
lemma exists_unit_root_mem_Ioo {a b : ℝ} (hab : a ≤ b)
    (hsign : aeval a unitPoly * aeval b unitPoly < 0) :
    ∃ r ∈ Set.Ioo a b, aeval r unitPoly = 0 := by
  have hc : ContinuousOn (fun x : ℝ => aeval x unitPoly) (Set.Icc a b) :=
    (Polynomial.continuous_aeval _).continuousOn
  rcases lt_or_gt_of_ne (show aeval a unitPoly ≠ 0 by
      intro h; rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign) with ha | ha
  · have hb : 0 < aeval b unitPoly := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo hab hc ⟨ha, hb⟩
  · have hb : aeval b unitPoly < 0 := by
      by_contra hb; nlinarith [not_lt.1 hb]
    exact intermediate_value_Ioo' hab hc ⟨hb, ha⟩

/-- The quintic `−37t⁵ + 66t⁴ − 280t³ − 16t² + 176t + 32`, whose roots are `1 / (x − 1/2)` at the
roots `x` of the unit-charge quintic. -/
noncomputable def unitPolyInv : ℚ[X] :=
  - C 37 * X ^ 5 + C 66 * X ^ 4 - C 280 * X ^ 3 - C 16 * X ^ 2 + C 176 * X + C 32

lemma aeval_unitPolyInv_aux (u : ℝ) (hu : u ≠ 0) :
    aeval (1 / u) unitPolyInv * u ^ 5 = 32 * aeval (u + 1 / 2) unitPoly := by
  rw [aeval_unitPoly]
  simp only [unitPolyInv, map_add, map_sub, map_neg, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, Rat.cast_ofNat]
  field_simp
  ring

lemma aeval_unitPolyInv (x : ℝ) (hx : x - 1 / 2 ≠ 0) :
    aeval (1 / (x - 1 / 2)) unitPolyInv * (x - 1 / 2) ^ 5 = 32 * aeval x unitPoly := by
  have := aeval_unitPolyInv_aux (x - 1 / 2) hx
  rwa [show x - 1 / 2 + 1 / 2 = x by ring] at this

lemma aeval_iterate_derivative_unitPolyInv_ne_zero (v : ℝ) :
    aeval v (derivative^[3] unitPolyInv) ≠ 0 := by
  have h : aeval v (derivative^[3] unitPolyInv) = -2220 * v ^ 2 + 1584 * v - 1680 := by
    simp only [unitPolyInv, Function.iterate_succ_apply', Function.iterate_zero_apply,
      derivative_add, derivative_sub, derivative_neg, derivative_C, derivative_mul,
      derivative_X_pow, derivative_X]
    simp
    ring
  rw [h]
  nlinarith [sq_nonneg (v - 1584 / 4440)]

/-- **The unit-charge quintic has exactly three distinct real roots** (and five complex). -/
theorem card_rootSet_unitPoly :
    Fintype.card (unitPoly.rootSet ℝ) = 3 ∧ Fintype.card (unitPoly.rootSet ℂ) = 5 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have hinv : unitPolyInv ≠ 0 := by
      intro h
      have := aeval_iterate_derivative_unitPolyInv_ne_zero 0
      rw [h] at this
      simp at this
    have hroot : ∀ x ∈ unitPoly.rootSet ℝ,
        x - 1 / 2 ≠ 0 ∧ 1 / (x - 1 / 2) ∈ unitPolyInv.rootSet ℝ := by
      intro x hx
      rw [mem_rootSet] at hx
      have h7 : x - 1 / 2 ≠ 0 := by
        intro h
        have hx' : x = 1 / 2 := by linarith
        have := hx.2
        rw [aeval_unitPoly, hx'] at this
        norm_num at this
      refine ⟨h7, mem_rootSet.2 ⟨hinv, ?_⟩⟩
      have e := aeval_unitPolyInv x h7
      rw [hx.2] at e
      have e' : aeval (1 / (x - 1 / 2)) unitPolyInv * (x - 1 / 2) ^ 5 = 0 := by rw [e, mul_zero]
      exact (mul_eq_zero.1 e').resolve_right (pow_ne_zero _ h7)
    calc Fintype.card (unitPoly.rootSet ℝ)
        ≤ Fintype.card (unitPolyInv.rootSet ℝ) := by
          refine Fintype.card_le_of_injective
            (fun x => ⟨1 / (x.1 - 1 / 2), (hroot x.1 x.2).2⟩) ?_
          intro x y hxy
          have hx := (hroot x.1 x.2).1
          have hy := (hroot y.1 y.2).1
          have e : 1 / (x.1 - 1 / 2) = 1 / (y.1 - 1 / 2) := congrArg Subtype.val hxy
          rw [div_eq_div_iff hx hy] at e
          exact Subtype.ext (by linarith)
      _ ≤ 3 := card_rootSet_le_of_forall_aeval_iterate_derivative_ne_zero _ 3
          aeval_iterate_derivative_unitPolyInv_ne_zero
  · obtain ⟨r₁, h₁, e₁⟩ := exists_unit_root_mem_Ioo (a := -5) (b := -4) (by norm_num)
      (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
    obtain ⟨r₂, h₂, e₂⟩ := exists_unit_root_mem_Ioo (a := -2) (b := -1) (by norm_num)
      (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
    obtain ⟨r₃, h₃, e₃⟩ := exists_unit_root_mem_Ioo (a := 1) (b := 2) (by norm_num)
      (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
    have hsub : ({r₁, r₂, r₃} : Set ℝ) ⊆ unitPoly.rootSet ℝ := by
      intro r hr
      rcases hr with rfl | rfl | rfl
      · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₁⟩
      · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₂⟩
      · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₃⟩
    have h3 : ({r₁, r₂, r₃} : Set ℝ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
      · exact ne_of_lt (by linarith [h₂.2, h₃.1])
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ne_of_lt (by linarith [h₁.2, h₂.1]), ne_of_lt (by linarith [h₁.2, h₃.1])⟩
    rw [← h3, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  · rw [card_rootSet_eq_natDegree irreducible_unitPoly.separable
      (IsAlgClosed.splits _), natDegree_unitPoly]

/-- **The unit-charge quintic has exactly one positive root**, in
`(1625509/1000000, 162551/100000)`. -/
theorem exists_unique_pos_root_unit :
    ∃ r : ℝ, 1625509 / 1000000 < r ∧ r < 162551 / 100000 ∧ aeval r unitPoly = 0 ∧
      ∀ x : ℝ, 0 < x → aeval x unitPoly = 0 → x = r := by
  obtain ⟨h3, -⟩ := card_rootSet_unitPoly
  obtain ⟨r₁, h₁, e₁⟩ := exists_unit_root_mem_Ioo (a := -5) (b := -4) (by norm_num)
    (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
  obtain ⟨r₂, h₂, e₂⟩ := exists_unit_root_mem_Ioo (a := -2) (b := -1) (by norm_num)
    (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
  obtain ⟨r₃, h₃, e₃⟩ := exists_unit_root_mem_Ioo (a := 1625509 / 1000000) (b := 162551 / 100000)
    (by norm_num) (by rw [aeval_unitPoly, aeval_unitPoly]; norm_num)
  refine ⟨r₃, h₃.1, h₃.2, e₃, fun x hx hxr => ?_⟩
  by_contra hne
  have hsub : ({r₁, r₂, r₃, x} : Set ℝ) ⊆ unitPoly.rootSet ℝ := by
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₁⟩
    · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₂⟩
    · exact mem_rootSet.2 ⟨unitPoly_ne_zero, e₃⟩
    · exact mem_rootSet.2 ⟨unitPoly_ne_zero, hxr⟩
  have h4 : ({r₁, r₂, r₃, x} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · exact fun h => hne h.symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne_of_lt (by linarith [h₂.2, h₃.1]), ?_⟩
      intro h; linarith [h₂.2]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨ne_of_lt (by linarith [h₁.2, h₂.1]), ne_of_lt (by linarith [h₁.2, h₃.1]), ?_⟩
      intro h; linarith [h₁.2]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [h4, Set.ncard_eq_toFinset_card', Set.toFinset_card, h3] at this
  omega

/-- The two pricing equations of `nonRadicalGrammar` at a nonnegative fixed point at the unit charge
and equal shares, cleared. -/
lemma cleared_unit_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint unitCharge nonRadicalShares Γ) :
    0 < Γ 0 ∧ 0 < Γ 1 ∧
    Γ 0 ^ 2 + Γ 0 * Γ 1 - 2 * Γ 1 - 2 = 0 ∧
      Γ 0 * Γ 1 ^ 2 - Γ 0 * Γ 1 - 3 * Γ 0 + 2 * Γ 1 ^ 2 - 3 = 0 := by
  obtain ⟨hnn, hfix⟩ := h
  have hx := hnn 0
  have hy := hnn 1
  have h0 : 2 / (1 + (1 + (Γ 0 + Γ 1))⁻¹) = Γ 0 := by
    have e := hfix 0
    simp only [chargedPhiAtShares, prodCharge, nonRadicalGrammar_n, sum_production_zero,
      Fin.sum_univ_two] at e
    simpa [nonRadicalGrammar, unitCharge, nonRadicalShares, multNat] using e
  have h1 : 3 / (1 + (1 + Γ 0)⁻¹ + (1 + Γ 1)⁻¹) = Γ 1 := by
    have e := hfix 1
    simp only [chargedPhiAtShares, prodCharge, nonRadicalGrammar_n, sum_production_one,
      Fin.sum_univ_two] at e
    simpa [nonRadicalGrammar, unitCharge, nonRadicalShares, multNat] using e
  have ha : (0 : ℝ) < 1 + (Γ 0 + Γ 1) := by positivity
  have hb : (0 : ℝ) < 1 + Γ 0 := by positivity
  have hc : (0 : ℝ) < 1 + Γ 1 := by positivity
  have hp0 : 0 < Γ 0 := by
    rw [← h0]; positivity
  have hp1 : 0 < Γ 1 := by
    rw [← h1]; positivity
  refine ⟨hp0, hp1, ?_, ?_⟩
  · rw [div_eq_iff (by positivity)] at h0
    field_simp at h0
    linear_combination -h0
  · rw [div_eq_iff (by positivity)] at h1
    field_simp at h1
    linear_combination -h1

lemma aeval_unitPoly_of_isNonnegFixedPoint {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint unitCharge nonRadicalShares Γ) :
    aeval (Γ 0) unitPoly = 0 := by
  obtain ⟨-, -, hR, hS⟩ := cleared_unit_of_isNonnegFixedPoint h
  rw [aeval_unitPoly]
  linear_combination ((Γ 0 - 2) ^ 2 * hS -
    ((Γ 0 + 2) * ((Γ 0 - 2) * Γ 1 - (Γ 0 ^ 2 - 2)) - Γ 0 * (Γ 0 - 2)) * hR)

/-- The charge `1` is positive on every production. -/
lemma unitCharge_pos : nonRadicalGrammar.IsPositiveCharge unitCharge := fun _ _ => one_pos

/-- **Quadratic over a solvable value, unit charge.** A number `x` with `x² + yx − 2y − 2 = 0`
and `y` solvable by radicals is solvable by radicals. -/
lemma mem_solvableByRad_of_quadratic_unit {E : Type*} [Field E] [Algebra ℚ E] {x y : E}
    (h : x ^ 2 + y * x - 2 * y - 2 = 0) (hy : y ∈ solvableByRad ℚ E) :
    x ∈ solvableByRad ℚ E := by
  have hu : (2 * x + y) ^ 2 ∈ solvableByRad ℚ E := by
    have : (2 * x + y) ^ 2 = y ^ 2 + 4 * (2 * y + 2) := by linear_combination 4 * h
    rw [this]
    have h2 : (2 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 2
    have h4 : (4 : E) ∈ solvableByRad ℚ E := by exact_mod_cast (solvableByRad ℚ E).natCast_mem 4
    exact add_mem (pow_mem hy 2) (mul_mem h4 (add_mem (mul_mem h2 hy) h2))
  have hu' : 2 * x + y ∈ solvableByRad ℚ E := solvableByRad.rad_mem (n := 2) (by norm_num) hu
  have h20 : (2 : E) ≠ 0 := by
    have : algebraMap ℚ E 2 ≠ 0 := (_root_.map_ne_zero _).2 (by norm_num)
    simpa using this
  have h2 : (2 : E)⁻¹ ∈ solvableByRad ℚ E :=
    inv_mem (by exact_mod_cast (solvableByRad ℚ E).natCast_mem 2)
  have : x = (2 : E)⁻¹ * ((2 * x + y) - y) := by
    field_simp
    ring_nf
  rw [this]
  exact mul_mem h2 (sub_mem hu' hy)

/-- If `α` is a root of the unit-charge quintic, `α² + qα − 2q − 2 ≠ 0` for every rational `q`. -/
lemma quadratic_unit_ne_zero_of_aeval {x : ℝ} (hx : aeval x unitPoly = 0) (q : ℚ) :
    x ^ 2 + (q : ℝ) * x - 2 * q - 2 ≠ 0 := by
  intro h
  set g : ℚ[X] := X ^ 2 + C q * X - C (2 * q + 2) with hg
  have hgm : g.Monic := by rw [hg]; monicity!
  have hgx : aeval x g = 0 := by
    simp only [hg, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    push_cast
    linear_combination h
  have hmin : unitPoly = minpoly ℚ x :=
    minpoly.eq_of_irreducible_of_monic irreducible_unitPoly hx monic_unitPoly
  have hdvd : unitPoly ∣ g := by rw [hmin]; exact minpoly.dvd ℚ x hgx
  have h1 := natDegree_le_of_dvd hdvd hgm.ne_zero
  have h2 : g.natDegree ≤ 2 := by rw [hg]; compute_degree
  rw [natDegree_unitPoly] at h1
  omega

/-- **The solved charges of `nonRadicalGrammar` at the unit charge and equal shares.** The solved
charge `α` at `R` is the unique positive root of `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4` (in
`(1625509/1000000, 162551/100000)`), and the solved charge at `S` is `(2 − α²)/(α − 2)`, irrational.
-/
theorem unit_chargedLfp :
    let α := nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 0
    let β := nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 1
    aeval α unitPoly = 0 ∧ 1625509 / 1000000 < α ∧ α < 162551 / 100000 ∧
      (∀ x : ℝ, 0 < x → aeval x unitPoly = 0 → x = α) ∧
      β = (2 - α ^ 2) / (α - 2) ∧ β ∉ Set.range ((↑) : ℚ → ℝ) := by
  intro α β
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp unitCharge_pos
    nonRadicalShares_isShareVector.1 nonRadicalGrammar_productive
  have hroot : aeval α unitPoly = 0 := aeval_unitPoly_of_isNonnegFixedPoint hfp
  obtain ⟨hα0, -, hR, -⟩ := cleared_unit_of_isNonnegFixedPoint hfp
  obtain ⟨r, hr1, hr2, -, hrun⟩ := exists_unique_pos_root_unit
  have hαr : α = r := hrun α hα0 hroot
  have hhi : α < 162551 / 100000 := hαr ▸ hr2
  have h2 : α - 2 ≠ 0 := by intro h; linarith
  refine ⟨hroot, hαr ▸ hr1, hhi, fun x hx hxr => (hrun x hx hxr).trans hαr.symm, ?_, ?_⟩
  · rw [eq_div_iff h2]
    linear_combination hR
  · rintro ⟨q, hq⟩
    apply quadratic_unit_ne_zero_of_aeval hroot q
    rw [hq]
    linear_combination hR

/-- **Neither solved charge of `nonRadicalGrammar` at the unit charge is solvable by radicals.** The
values are those of any nonnegative fixed point at equal shares. -/
theorem unit_notMem_solvableByRad {Γ : Fin 2 → ℝ}
    (h : nonRadicalGrammar.IsNonnegFixedPoint unitCharge nonRadicalShares Γ) :
    (Γ 0 ∉ solvableByRad ℚ ℝ ∧ (Γ 0 : ℂ) ∉ solvableByRad ℚ ℂ) ∧
      (Γ 1 ∉ solvableByRad ℚ ℝ ∧ (Γ 1 : ℂ) ∉ solvableByRad ℚ ℂ) := by
  have hx := aeval_unitPoly_of_isNonnegFixedPoint h
  obtain ⟨h3, -⟩ := card_rootSet_unitPoly
  obtain ⟨-, -, hR, -⟩ := cleared_unit_of_isNonnegFixedPoint h
  have hxC : aeval (Γ 0 : ℂ) unitPoly = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hx, map_zero]
  have hR' : Γ 0 ^ 2 + Γ 1 * Γ 0 - 2 * Γ 1 - 2 = 0 := by linear_combination hR
  have hRC : (Γ 0 : ℂ) ^ 2 + (Γ 1 : ℂ) * (Γ 0 : ℂ) - 2 * (Γ 1 : ℂ) - 2 = 0 := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) hR'
  have h0R := notMem_solvableByRad_of_natDegree_eq_five irreducible_unitPoly
    natDegree_unitPoly (by omega) (by omega) hx
  have h0C := notMem_solvableByRad_of_natDegree_eq_five irreducible_unitPoly
    natDegree_unitPoly (by omega) (by omega) hxC
  exact ⟨⟨h0R, h0C⟩, fun hy => h0R (mem_solvableByRad_of_quadratic_unit hR' hy),
    fun hy => h0C (mem_solvableByRad_of_quadratic_unit hRC hy)⟩

/-- **A solved charge at equal shares and all charges `1`, not solvable by radicals.**
`nonRadicalGrammar` with every charge `1` is admissible at `R`; its solved charge at `R` is a root
of the irreducible quintic `X⁵ + 3X⁴ − 9X³ − X² + 8X − 4`, and neither solved charge is solvable by
radicals. -/
theorem unit_chargedLfp_notMem_solvableByRad :
    nonRadicalGrammar.IsAdmissibleGrammar 0 unitCharge ∧
      nonRadicalGrammar.IsShareVector nonRadicalShares ∧ (∀ R p, unitCharge R p = 1) ∧
      Irreducible unitPoly ∧ Fintype.card (unitPoly.rootSet ℝ) = 3 ∧
      aeval (nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 0) unitPoly = 0 ∧
      (nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 0 ∉ solvableByRad ℚ ℝ ∧
        (nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 0 : ℂ) ∉ solvableByRad ℚ ℂ) ∧
      (nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 1 ∉ solvableByRad ℚ ℝ ∧
        (nonRadicalGrammar.chargedLfp unitCharge nonRadicalShares 1 : ℂ) ∉
          solvableByRad ℚ ℂ) := by
  have hfp := ChargedLfp.isNonnegFixedPoint_chargedLfp unitCharge_pos
    nonRadicalShares_isShareVector.1 nonRadicalGrammar_productive
  exact ⟨⟨nonRadicalGrammar_isPreconditioned, nonRadicalGrammar_productive,
    fun R _ p => unitCharge_pos R p⟩, nonRadicalShares_isShareVector, fun _ _ => rfl,
    irreducible_unitPoly, card_rootSet_unitPoly.1,
    aeval_unitPoly_of_isNonnegFixedPoint hfp, unit_notMem_solvableByRad hfp⟩

end NonRadical

end PricedGrammars
