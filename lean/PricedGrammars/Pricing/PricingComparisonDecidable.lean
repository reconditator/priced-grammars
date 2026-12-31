/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.RatPolynomialCode
public import PricedGrammars.Pricing.PricingCode
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.List.GetD
import PricedGrammars.Classical.Computability.RealAlgebraicZeroSearch
import PricedGrammars.Classical.FieldTheory.BracketedRoot
import PricedGrammars.Pricing.ProductiveSupport

/-!
# Comparisons of solved charges and output probabilities are decided at rational data

At a finite grammar with a positive rational charge and nonnegative rational shares of productive
support, the solved charges and the output probabilities are real algebraic numbers, the one
solution of a system of polynomial equations with rational coefficients. Whether a polynomial with
rational coefficients is at most zero at these numbers is therefore decided, ties included: one
machine takes the data and the polynomial and always answers. Two searches run side by side, one
for the slack `t` with `g + t² = 0` and one for `g - t² = 0` with `t ≠ 0`, each with the pricing
equations; exactly one of them stops.

## Main definitions

* `PricingCode.reading` — the assignment of the variables: `X (2 i)` is read as the solved charge of
  rule `i`, and `X (2 k + 1)`, at `k` the number `Nat.pair i p`, as the output probability of
  production `p` of rule `i`.
* `PricingCode.system` — the pricing equations as coded polynomials, with the square roots of the
  solved charges and the output probabilities as the unknowns.

## Main results

* `PricingCode.forall_mem_system_iff` — an assignment solves the coded system exactly when it gives
  square roots of the solved charges and the output probabilities.
* `PricingCode.computablePred_aeval_reading_nonpos` — whether a rational polynomial in the solved
  charges and the output probabilities is at most zero is decided.
* `PricingCode.computablePred_aeval_reading_neg_and_eq_zero` — so is whether it is negative, and
  whether it is zero.
* `PricingCode.computablePred_chargedLfp_le` — whether a solved charge is at most a rational number
  is decided.
* `PricingCode.computablePred_chart_le` — whether an output probability is at most a rational number
  is decided.
* `PricingCode.computablePred_chart_le_chart` — whether one output probability is at most another
  is decided.

## Modeling decisions

* "Decided" is Mathlib's `ComputablePred` over all codes. The predicates carry their hypotheses: at
  a code with an empty rule, a charge that is not positive, or shares whose support is not
  productive, and at a rule or production number past the end of the lists, the answer is "no".
* The polynomial is part of the input, read through its code `RatPolyCode`; a variable that names no
  rule and no production is read as `0`.
* The square roots are unknowns of the system so that nonnegativity of the solved charges is a
  polynomial condition.

## Scope

* No bound on the running time is stated. The proof runs an unbounded search.
* Rational data only, on a finite grammar.

## Tags

decidable, pricing, solved charge, output probability, comparison, real algebraic number
-/

@[expose] public section

noncomputable section

namespace PricedGrammars

namespace PricingCode

open LawCode

/-! ### The assignment and the system -/

/-- The value given to the variable `X k`: the solved charge of rule `k / 2` at an even `k`, and at
an odd `k` the output probability of the rule and the production whose numbers are paired in
`k / 2`. A number of no rule or no production gives `0`. -/
def reading (c : PricingCode) (h : NoEmptyRow c.1) (k : ℕ) : ℝ :=
  if k % 2 = 0 then c.solvedChargeAt h (k / 2)
  else c.outputAt h (k / 2).unpair.1 (k / 2).unpair.2

/-- The even variables read the solved charges. -/
@[simp]
theorem reading_two_mul (c : PricingCode) (h : NoEmptyRow c.1) (i : ℕ) :
    c.reading h (2 * i) = c.solvedChargeAt h i := by
  simp [reading]

/-- The odd variables read the output probabilities. -/
@[simp]
theorem reading_two_mul_pair_add_one (c : PricingCode) (h : NoEmptyRow c.1) (i p : ℕ) :
    c.reading h (2 * Nat.pair i p + 1) = c.outputAt h i p := by
  have h1 : (2 * Nat.pair i p + 1) % 2 = 1 := by omega
  have h2 : (2 * Nat.pair i p + 1) / 2 = Nat.pair i p := by omega
  simp [reading, h1, h2]

/-- The code of the rational number a pair names. -/
def pairCode (t : ℕ × ℕ) : SignedFracCode := (t.1, 0, t.2)

/-- The code of a pair names the number of the pair. -/
@[simp]
theorem toRat_pairCode (t : ℕ × ℕ) : (pairCode t).toRat = prob t := by
  simp [pairCode, SignedFracCode.toRat, prob]

/-- The references and the share pair of production `p` of rule `i`, and `([], (0, 0))` when there
is no such production. -/
def entryAt (c : PricingCode) (i p : ℕ) : List ℕ × (ℕ × ℕ) := (c.1.row i).getD p ([], (0, 0))

/-- The coded equation `n·γ_p·w + Σ_j n·c_p(j)·w·s_j² - m_p·s_i² = 0` of production `p` of rule `i`:
the unknown `s_j` is `X (3 j)`, the unknown `w` is `X (3 k + 1)` at `k = Nat.pair i p`, and `n` is
the number of productions of the rule. Here `γ_p` and `m_p` are the charge and the share of the
production, and `c_p(j)` counts its references to rule `j`. -/
def outputEquation (c : PricingCode) (i p : ℕ) : RatPolyCode :=
  ((pairCode (c.entryAt i p).2).neg, [3 * i, 3 * i]) ::
    ((SignedFracCode.ofNat (c.1.row i).length).mul (pairCode (c.chargePair i p)),
      [3 * Nat.pair i p + 1]) ::
    (List.range c.1.length).map fun j ↦
      (SignedFracCode.ofNat ((c.1.row i).length * (c.entryAt i p).1.count j),
        [3 * Nat.pair i p + 1, 3 * j, 3 * j])

/-- The coded equation `Σ_p w_p - 1 = 0` of rule `i`. Here `w_p` is the unknown `X (3 k + 1)` at
`k = Nat.pair i p`. -/
def sumEquation (c : PricingCode) (i : ℕ) : RatPolyCode :=
  ((SignedFracCode.ofNat 1).neg, []) ::
    (List.range (c.1.row i).length).map fun p ↦ (SignedFracCode.ofNat 1, [3 * Nat.pair i p + 1])

/-- **The pricing equations as coded polynomials.** -/
def system (c : PricingCode) : List RatPolyCode :=
  (List.range c.1.length).flatMap fun i ↦
    c.sumEquation i :: (List.range (c.1.row i).length).map (c.outputEquation i)

/-- A sum along the list of the first `n` numbers is the sum over `Fin n`. -/
theorem sum_map_range (n : ℕ) (f : ℕ → ℝ) : ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The value of the equation of a production. -/
theorem aeval_outputEquation (c : PricingCode) (i p : ℕ) (z : ℕ → ℝ) :
    MvPolynomial.aeval z (c.outputEquation i p).toMvPolynomial =
      z (3 * Nat.pair i p + 1) * (((c.1.row i).length : ℝ) * ((prob (c.chargePair i p) : ℝ) +
        ∑ j : Fin c.1.length, ((c.entryAt i p).1.count (j : ℕ) : ℝ) * z (3 * j) ^ 2)) -
      (prob (c.entryAt i p).2 : ℝ) * z (3 * i) ^ 2 := by
  rw [RatPolyCode.aeval_toMvPolynomial, outputEquation]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, sum_map_range,
    SignedFracCode.toRat_neg, SignedFracCode.toRat_mul, SignedFracCode.toRat_ofNat, toRat_pairCode,
    List.prod_cons, List.prod_nil, List.map_nil, eq_ratCast, Rat.cast_neg, Rat.cast_mul,
    Rat.cast_natCast, Nat.cast_mul, mul_one]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have : ∀ j : Fin c.1.length, ((c.1.row i).length : ℝ) * ((c.entryAt i p).1.count (j : ℕ) : ℝ) *
      (z (3 * Nat.pair i p + 1) * (z (3 * j) * z (3 * j))) =
      z (3 * Nat.pair i p + 1) * (((c.1.row i).length : ℝ) *
        (((c.entryAt i p).1.count (j : ℕ) : ℝ) * z (3 * j) ^ 2)) := fun j ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ this j]
  ring

/-- The value of the equation of a rule. -/
theorem aeval_sumEquation (c : PricingCode) (i : ℕ) (z : ℕ → ℝ) :
    MvPolynomial.aeval z (c.sumEquation i).toMvPolynomial =
      ∑ p : Fin (c.1.row i).length, z (3 * Nat.pair i p + 1) - 1 := by
  rw [RatPolyCode.aeval_toMvPolynomial, sumEquation]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, sum_map_range,
    SignedFracCode.toRat_neg, SignedFracCode.toRat_ofNat, List.map_nil, List.prod_cons,
    List.prod_nil, eq_ratCast, Rat.cast_neg, Rat.cast_one, Nat.cast_one, mul_one, one_mul]
  ring

/-- **The coded system is solved exactly by square roots of the solved charges, with the pricing
output.** On a code whose charge is positive and whose shares have a productive support, an
assignment `z` of the unknowns solves every equation of the system exactly when `z (3 i)²` is the
solved charge of every rule `i` and `z (3 k + 1)`, at `k = Nat.pair i p`, is the output probability
of every production. -/
theorem forall_mem_system_iff (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) (z : ℕ → ℝ) :
    (∀ f ∈ c.system, MvPolynomial.aeval z f.toMvPolynomial = 0) ↔
      (∀ i < c.1.length, z (3 * i) ^ 2 = c.solvedChargeAt h i) ∧
        ∀ i < c.1.length, ∀ p < (c.1.row i).length,
          z (3 * Nat.pair i p + 1) = c.outputAt h i p := by
  have hm0 : ∀ i p, 0 ≤ c.shares h i p := fun i p ↦ Rat.cast_nonneg.2 (prob_nonneg _)
  have key := hm.eq_chargedLfp_and_eq_chart_iff hγ hm0
    (x := fun i : Fin c.1.length ↦ z (3 * (i : ℕ)) ^ 2) (fun i ↦ sq_nonneg _)
    (w := fun i p ↦ z (3 * Nat.pair i (Fin.val (n := (c.1.row i).length) p) + 1))
  have hentry : ∀ (i : Fin c.1.length) (p : Fin (c.1.row i).length),
      c.entryAt i p = (c.1.row i).get p := fun i p ↦ by
    rw [entryAt, List.getD_eq_getElem _ _ p.2]
    rfl
  have hn : ∀ i : Fin c.1.length, (skeleton c.1 h).n i = (c.1.row i).length := fun i ↦
    Fintype.card_fin _
  have h1 : (∀ f ∈ c.system, MvPolynomial.aeval z f.toMvPolynomial = 0) ↔
      (∀ i (p : (skeleton c.1 h).Production i),
        z (3 * Nat.pair i (Fin.val (n := (c.1.row i).length) p) + 1) *
          (((skeleton c.1 h).n i : ℝ) * (skeleton c.1 h).prodCharge (c.charge h)
            (fun i : Fin c.1.length ↦ z (3 * (i : ℕ)) ^ 2) p) =
          c.shares h i p * z (3 * (i : ℕ)) ^ 2) ∧
        ∀ i : Fin c.1.length, ∑ p : (skeleton c.1 h).Production i,
          z (3 * Nat.pair i (Fin.val (n := (c.1.row i).length) p) + 1) = 1 := by
    simp only [system, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map]
    constructor
    · intro H
      refine ⟨fun i p ↦ ?_, fun i ↦ ?_⟩
      · have h2 := H _ ⟨i, i.2, Or.inr ⟨_, Fin.is_lt (n := (c.1.row i).length) p, rfl⟩⟩
        rw [aeval_outputEquation, sub_eq_zero, hentry i p] at h2
        rw [hn i]
        exact h2
      · have h2 := H _ ⟨i, i.2, Or.inl rfl⟩
        rw [aeval_sumEquation, sub_eq_zero] at h2
        exact h2
    · rintro ⟨H1, H2⟩ f ⟨i, hi, rfl | ⟨p, hp, rfl⟩⟩
      · rw [aeval_sumEquation, sub_eq_zero]
        exact H2 ⟨i, hi⟩
      · rw [aeval_outputEquation, sub_eq_zero]
        have h2 := H1 ⟨i, hi⟩ ⟨p, hp⟩
        rw [hn ⟨i, hi⟩] at h2
        rw [hentry ⟨i, hi⟩ ⟨p, hp⟩]
        exact h2
  rw [h1, key, funext_iff]
  refine and_congr ?_ ?_
  · exact ⟨fun H i hi ↦ by rw [solvedChargeAt, dif_pos hi]; exact H ⟨i, hi⟩,
      fun H i ↦ by have := H i i.2; rwa [solvedChargeAt, dif_pos i.2] at this⟩
  · constructor
    · intro H i hi p hp
      rw [outputAt, dif_pos hi, dif_pos hp]
      exact congrFun (congrFun H ⟨i, hi⟩) ⟨p, hp⟩
    · intro H
      funext i p
      have := H i i.2 _ (Fin.is_lt (n := (c.1.row i).length) p)
      rwa [outputAt, dif_pos i.2, dif_pos (Fin.is_lt (n := (c.1.row i).length) p)] at this

/-! ### The two searches -/

/-- The unknowns whose product stands for the variable `X k` of a polynomial in the solved charges
and the output probabilities: the square of a root of a solved charge, an output probability, or
the unknown `X 8`, which is set to `0`, when `k` names nothing. -/
def unknowns (c : PricingCode) (k : ℕ) : List ℕ :=
  if k % 2 = 0 then (if k / 2 < c.1.length then [3 * (k / 2), 3 * (k / 2)] else [8])
  else if (k / 2).unpair.1 < c.1.length ∧ (k / 2).unpair.2 < (c.1.row (k / 2).unpair.1).length then
    [3 * (k / 2) + 1] else [8]

/-- The polynomial rewritten in the unknowns of the system. -/
def rewritten (c : PricingCode) (g : RatPolyCode) : RatPolyCode :=
  g.map fun t ↦ (t.1, t.2.flatMap c.unknowns)

/-- The system of the search that stops when the polynomial is at most zero. -/
def nonposSystem (c : PricingCode) (g : RatPolyCode) : List RatPolyCode :=
  ((SignedFracCode.ofNat 1, [2, 2]) :: c.rewritten g) :: [(SignedFracCode.ofNat 1, [8])] :: c.system

/-- The system of the search that stops when the polynomial is positive. -/
def posSystem (c : PricingCode) (g : RatPolyCode) : List RatPolyCode :=
  (((SignedFracCode.ofNat 1).neg, [2, 2]) :: c.rewritten g) ::
    [((SignedFracCode.ofNat 1).neg, []), (SignedFracCode.ofNat 1, [5, 2])] ::
      [(SignedFracCode.ofNat 1, [8])] :: c.system

/-- At an assignment that gives square roots of the solved charges and the output probabilities, and
`0` to `X 8`, the rewritten polynomial has the value of the polynomial at the solved charges and the
output probabilities. -/
theorem aeval_rewritten (c : PricingCode) (h : NoEmptyRow c.1) (g : RatPolyCode) {z : ℕ → ℝ}
    (h8 : z 8 = 0) (hs : ∀ i < c.1.length, z (3 * i) ^ 2 = c.solvedChargeAt h i)
    (hw : ∀ i < c.1.length, ∀ p < (c.1.row i).length,
      z (3 * Nat.pair i p + 1) = c.outputAt h i p) :
    MvPolynomial.aeval z (c.rewritten g).toMvPolynomial =
      MvPolynomial.aeval (c.reading h) g.toMvPolynomial := by
  have hk : ∀ k, ((c.unknowns k).map z).prod = c.reading h k := fun k ↦ by
    unfold unknowns reading
    split_ifs with h1 h2 h2
    · simp [← hs _ h2, sq]
    · simp [h8, solvedChargeAt, h2]
    · have := hw _ h2.1 _ h2.2
      rw [Nat.pair_unpair] at this
      simp [this]
    · rw [not_and_or] at h2
      rcases h2 with h2 | h2 <;> simp [h8, outputAt, h2]
  rw [RatPolyCode.aeval_toMvPolynomial, RatPolyCode.aeval_toMvPolynomial, rewritten, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  induction t.2 with
  | nil => rfl
  | cons k l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, hk, ih, List.map_cons,
      List.prod_cons]

/-- The solved charge and the pricing output at the numbers of the rules and the productions are
algebraic. The solved charges are also nonnegative. Here the code has no empty row, the charge is
positive and every rule has a derivation within the support of the shares. -/
theorem isAlgebraic_solvedChargeAt_and_outputAt (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) :
    (∀ i, IsAlgebraic ℚ (c.solvedChargeAt h i) ∧ 0 ≤ c.solvedChargeAt h i) ∧
      ∀ i p, IsAlgebraic ℚ (c.outputAt h i p) := by
  have hm0 : ∀ i p, 0 ≤ c.shares h i p := fun i p ↦ Rat.cast_nonneg.2 (prob_nonneg _)
  constructor
  · intro i
    unfold solvedChargeAt
    split_ifs with hi
    · exact ⟨hm.isAlgebraic_chargedLfp_of_rat hγ hm0 (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩) _,
        (hm.isNonnegFixedPoint_chargedLfp hγ hm0).1 _⟩
    · exact ⟨isAlgebraic_zero, le_rfl⟩
  · intro i p
    unfold outputAt
    split_ifs
    · exact hm.isAlgebraic_chart_of_rat hγ hm0 (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩) _ _
    · exact isAlgebraic_zero
    · exact isAlgebraic_zero

/-- **A solution of the system with two more prescribed unknowns.** On a code whose charge is
positive and whose shares have a productive support there is an assignment of algebraic numbers that
solves the system, is `0` at `X 8`, and takes prescribed algebraic values at `X 2` and `X 5`.

Kept, though the proof does not read it: that `i` and `p` number a rule and a production of the
code. The system has an equation for these only; at other numbers the code names no solved charge
and no output probability. -/
theorem exists_solution (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) {t v : ℝ} (ht : IsAlgebraic ℚ t)
    (hv : IsAlgebraic ℚ v) : ∃ z : ℕ → ℝ, (∀ k, IsAlgebraic ℚ (z k)) ∧ z 2 = t ∧ z 5 = v ∧
      z 8 = 0 ∧ (∀ i < c.1.length, z (3 * i) ^ 2 = c.solvedChargeAt h i) ∧
        ∀ i < c.1.length, ∀ p < (c.1.row i).length,
          z (3 * Nat.pair i p + 1) = c.outputAt h i p := by
  obtain ⟨hs, hw⟩ := c.isAlgebraic_solvedChargeAt_and_outputAt h hγ hm
  refine ⟨fun k ↦ if k % 3 = 0 then √(c.solvedChargeAt h (k / 3)) else if k % 3 = 1 then
    c.outputAt h (k / 3).unpair.1 (k / 3).unpair.2 else if k = 2 then t else if k = 5 then v else 0,
    fun k ↦ ?_, by simp, by simp, by simp, fun i _ ↦ ?_, fun i _ p _ ↦ ?_⟩
  · beta_reduce
    split_ifs
    · exact (hs _).1.sqrt (hs _).2
    · exact hw _ _
    · exact ht
    · exact hv
    · exact isAlgebraic_zero
  · have h1 : 3 * i % 3 = 0 := by omega
    have h2 : 3 * i / 3 = i := by omega
    simp only [h1, h2, if_true]
    exact Real.sq_sqrt (hs i).2
  · have h1 : (3 * Nat.pair i p + 1) % 3 = 1 := by omega
    have h2 : (3 * Nat.pair i p + 1) / 3 = Nat.pair i p := by omega
    simp [h1, h2]

/-- The value of a rational polynomial at the solved charges and the output probabilities is
algebraic. Here the code has no empty row, the charge is positive and every rule has a derivation
within the support of the shares. -/
theorem isAlgebraic_aeval_reading (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) (g : RatPolyCode) :
    IsAlgebraic ℚ (MvPolynomial.aeval (c.reading h) g.toMvPolynomial) := by
  obtain ⟨hs, hw⟩ := c.isAlgebraic_solvedChargeAt_and_outputAt h hγ hm
  induction g.toMvPolynomial using MvPolynomial.induction_on with
  | C a => simpa using isAlgebraic_algebraMap (A := ℝ) a
  | add P Q hP hQ => rw [map_add]; exact hP.add hQ
  | mul_X P k hP =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine hP.mul ?_
    unfold reading
    split_ifs
    · exact (hs _).1
    · exact hw _ _

/-- **The system of the first search has a solution in algebraic numbers exactly when the polynomial
is at most zero** at the solved charges and the output probabilities. Here the code has no empty
row, the charge is positive and every rule has a derivation within the support of the shares. -/
theorem exists_zero_nonposSystem_iff (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) (g : RatPolyCode) :
    (∃ z : ℕ → ℝ, (∀ k, IsAlgebraic ℚ (z k)) ∧
      ∀ f ∈ c.nonposSystem g, MvPolynomial.aeval z f.toMvPolynomial = 0) ↔
        MvPolynomial.aeval (c.reading h) g.toMvPolynomial ≤ 0 := by
  simp only [nonposSystem, List.forall_mem_cons, RatPolyCode.toMvPolynomial_cons, map_add]
  constructor
  · rintro ⟨z, -, h1, h2, h3⟩
    obtain ⟨hs, hw⟩ := (c.forall_mem_system_iff h hγ hm z).1 h3
    have h8 : z 8 = 0 := by simpa using h2
    rw [c.aeval_rewritten h g h8 hs hw] at h1
    simp only [SignedFracCode.toRat_ofNat, Nat.cast_one, map_one, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, one_mul, map_mul, MvPolynomial.aeval_X] at h1
    nlinarith [mul_self_nonneg (z 2)]
  · intro hg
    have halg := c.isAlgebraic_aeval_reading h hγ hm g
    obtain ⟨z, hz, h2, -, h8, hs, hw⟩ := c.exists_solution h hγ hm
      (halg.neg.sqrt (neg_nonneg.2 hg)) (isAlgebraic_zero (R := ℚ))
    refine ⟨z, hz, ?_, by simp [h8], (c.forall_mem_system_iff h hγ hm z).2 ⟨hs, hw⟩⟩
    rw [c.aeval_rewritten h g h8 hs hw]
    simp [h2, Real.mul_self_sqrt (neg_nonneg.2 hg)]

/-- **The system of the second search has a solution in algebraic numbers exactly when the
polynomial is positive** at the solved charges and the output probabilities. Here the code has no
empty row, the charge is positive and every rule has a derivation within the support of the
shares. -/
theorem exists_zero_posSystem_iff (c : PricingCode) (h : NoEmptyRow c.1)
    (hγ : (skeleton c.1 h).IsPositiveCharge (c.charge h))
    (hm : (skeleton c.1 h).HasProductiveSupport (c.shares h)) (g : RatPolyCode) :
    (∃ z : ℕ → ℝ, (∀ k, IsAlgebraic ℚ (z k)) ∧
      ∀ f ∈ c.posSystem g, MvPolynomial.aeval z f.toMvPolynomial = 0) ↔
        0 < MvPolynomial.aeval (c.reading h) g.toMvPolynomial := by
  simp only [posSystem, List.forall_mem_cons, RatPolyCode.toMvPolynomial_cons, map_add]
  constructor
  · rintro ⟨z, -, h1, h2, h3, h4⟩
    obtain ⟨hs, hw⟩ := (c.forall_mem_system_iff h hγ hm z).1 h4
    have h8 : z 8 = 0 := by simpa using h3
    rw [c.aeval_rewritten h g h8 hs hw] at h1
    simp only [SignedFracCode.toRat_neg, SignedFracCode.toRat_ofNat, Nat.cast_one, map_one, map_neg,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, neg_mul, one_mul,
      map_mul, MvPolynomial.aeval_X, RatPolyCode.toMvPolynomial_nil, map_zero, add_zero] at h1 h2
    have h0 : z 2 ≠ 0 := fun h0 ↦ by simp [h0] at h2
    nlinarith [mul_self_pos.2 h0]
  · intro hg
    have hr := (c.isAlgebraic_aeval_reading h hγ hm g).sqrt hg.le
    obtain ⟨z, hz, h2, h5, h8, hs, hw⟩ := c.exists_solution h hγ hm hr hr.inv
    refine ⟨z, hz, ?_, ?_, by simp [h8], (c.forall_mem_system_iff h hγ hm z).2 ⟨hs, hw⟩⟩
    · rw [c.aeval_rewritten h g h8 hs hw]
      simp [h2, Real.mul_self_sqrt hg.le]
    · simp [h2, h5, inv_mul_cancel₀ (Real.sqrt_pos.2 hg).ne']

/-! ### The systems are primitive recursive in the code and the polynomial -/

section Primrec

open Primrec

/-- The number of the output probability of a rule and a production is primitive recursive. -/
theorem primrec₂_outputIndex : Primrec₂ fun i p : ℕ ↦ 3 * Nat.pair i p + 1 :=
  succ.comp (nat_mul.comp (const 3) Primrec₂.natPair)

/-- The code of a pair is primitive recursive. -/
theorem primrec_pairCode : Primrec pairCode := fst.pair ((const 0).pair snd)

/-- The references and the share pair of a production are primitive recursive in the code and the
numbers of the rule and the production. -/
theorem primrec_entryAt : Primrec fun x : PricingCode × ℕ × ℕ ↦ x.1.entryAt x.2.1 x.2.2 :=
  (list_getD ([], (0, 0))).comp (primrec₂_row.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)

/-- The equation of a production is primitive recursive. -/
theorem primrec_outputEquation :
    Primrec fun x : PricingCode × ℕ × ℕ ↦ x.1.outputEquation x.2.1 x.2.2 := by
  have hi : Primrec fun x : PricingCode × ℕ × ℕ ↦ x.2.1 := fst.comp snd
  have hs : Primrec fun i : ℕ ↦ 3 * i := nat_mul.comp (const 3) Primrec.id
  have hw : Primrec fun x : PricingCode × ℕ × ℕ ↦ 3 * Nat.pair x.2.1 x.2.2 + 1 :=
    primrec₂_outputIndex.comp hi (snd.comp snd)
  have hn : Primrec fun x : PricingCode × ℕ × ℕ ↦ (x.1.1.row x.2.1).length :=
    list_length.comp (primrec₂_row.comp (fst.comp fst) hi)
  have h1 : Primrec fun x : PricingCode × ℕ × ℕ ↦
      ((pairCode (x.1.entryAt x.2.1 x.2.2).2).neg, [3 * x.2.1, 3 * x.2.1]) :=
    (SignedFracCode.primrec_neg.comp (primrec_pairCode.comp (snd.comp primrec_entryAt))).pair
      (list_cons.comp (hs.comp hi) (list_cons.comp (hs.comp hi) (const [])))
  have h2 : Primrec fun x : PricingCode × ℕ × ℕ ↦
      ((SignedFracCode.ofNat (x.1.1.row x.2.1).length).mul (pairCode (x.1.chargePair x.2.1 x.2.2)),
        [3 * Nat.pair x.2.1 x.2.2 + 1]) :=
    (SignedFracCode.primrec₂_mul.comp (SignedFracCode.primrec_ofNat.comp hn)
      (primrec_pairCode.comp primrec_chargePair)).pair (list_cons.comp hw (const []))
  have h3 : Primrec₂ fun (x : PricingCode × ℕ × ℕ) (j : ℕ) ↦
      (SignedFracCode.ofNat ((x.1.1.row x.2.1).length * (x.1.entryAt x.2.1 x.2.2).1.count j),
        [3 * Nat.pair x.2.1 x.2.2 + 1, 3 * j, 3 * j]) :=
    (SignedFracCode.primrec_ofNat.comp (nat_mul.comp (hn.comp fst)
      (primrec₂_count.comp (fst.comp (primrec_entryAt.comp fst)) snd))).pair
        (list_cons.comp (hw.comp fst) (list_cons.comp (hs.comp snd)
          (list_cons.comp (hs.comp snd) (const []))))
  exact list_cons.comp h1 (list_cons.comp h2
    (list_map (list_range.comp (list_length.comp (fst.comp fst))) h3))

/-- The equation of a rule is primitive recursive. -/
theorem primrec₂_sumEquation : Primrec₂ sumEquation := by
  have h : Primrec₂ fun (x : PricingCode × ℕ) (p : ℕ) ↦
      (SignedFracCode.ofNat 1, [3 * Nat.pair x.2 p + 1]) :=
    (const (SignedFracCode.ofNat 1)).pair
      (list_cons.comp (primrec₂_outputIndex.comp (snd.comp fst) snd) (const []))
  exact list_cons.comp (const ((SignedFracCode.ofNat 1).neg, []))
    (list_map (list_range.comp (list_length.comp (primrec₂_row.comp (fst.comp fst) snd))) h)

/-- **The system is primitive recursive in the code.** -/
theorem primrec_system : Primrec system := by
  have h1 : Primrec₂ fun (x : PricingCode × ℕ) (p : ℕ) ↦ x.1.outputEquation x.2 p :=
    primrec_outputEquation.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have h2 : Primrec₂ fun (c : PricingCode) (i : ℕ) ↦
      c.sumEquation i :: (List.range (c.1.row i).length).map (c.outputEquation i) :=
    list_cons.comp (primrec₂_sumEquation.comp fst snd)
      (list_map (list_range.comp (list_length.comp (primrec₂_row.comp (fst.comp fst) snd))) h1)
  exact list_flatMap (list_range.comp (list_length.comp fst)) h2

/-- The unknowns that stand for a variable are primitive recursive. -/
theorem primrec₂_unknowns : Primrec₂ unknowns := by
  have hk : Primrec fun x : PricingCode × ℕ ↦ x.2 / 2 := nat_div.comp snd (const 2)
  have hs : Primrec fun x : PricingCode × ℕ ↦ 3 * (x.2 / 2) := nat_mul.comp (const 3) hk
  have hu : Primrec fun x : PricingCode × ℕ ↦ (x.2 / 2).unpair := unpair.comp hk
  have hl : Primrec fun x : PricingCode × ℕ ↦ x.1.1.length := list_length.comp (fst.comp fst)
  exact Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (Primrec.ite (nat_lt.comp hk hl) (list_cons.comp hs (list_cons.comp hs (const []))) (const [8]))
    (Primrec.ite ((nat_lt.comp (fst.comp hu) hl).and (nat_lt.comp (snd.comp hu)
      (list_length.comp (primrec₂_row.comp (fst.comp fst) (fst.comp hu)))))
      (list_cons.comp (succ.comp hs) (const [])) (const [8]))

/-- The rewritten polynomial is primitive recursive. -/
theorem primrec₂_rewritten : Primrec₂ rewritten := by
  have h1 : Primrec₂ fun (x : (PricingCode × RatPolyCode) × (SignedFracCode × List ℕ)) (k : ℕ) ↦
      x.1.1.unknowns k := primrec₂_unknowns.comp (fst.comp (fst.comp fst)) snd
  have h2 : Primrec₂ fun (x : PricingCode × RatPolyCode) (t : SignedFracCode × List ℕ) ↦
      (t.1, t.2.flatMap x.1.unknowns) :=
    (fst.comp snd).pair (list_flatMap (snd.comp snd) h1)
  exact list_map snd h2

/-- The system of the first search is primitive recursive. -/
theorem primrec₂_nonposSystem : Primrec₂ nonposSystem :=
  list_cons.comp (list_cons.comp (const (SignedFracCode.ofNat 1, [2, 2])) primrec₂_rewritten)
    (list_cons.comp (const [(SignedFracCode.ofNat 1, [8])]) (primrec_system.comp fst))

/-- The system of the second search is primitive recursive. -/
theorem primrec₂_posSystem : Primrec₂ posSystem :=
  list_cons.comp (list_cons.comp (const ((SignedFracCode.ofNat 1).neg, [2, 2])) primrec₂_rewritten)
    (list_cons.comp (const [((SignedFracCode.ofNat 1).neg, []), (SignedFracCode.ofNat 1, [5, 2])])
      (list_cons.comp (const [(SignedFracCode.ofNat 1, [8])]) (primrec_system.comp fst)))

end Primrec

/-! ### The decisions -/

/-- **Comparisons at rational data are decided.** The pairs of a code and a coded rational
polynomial such that every rule of the code has a production, the charge is positive, the shares
have a productive support, and the polynomial is at most zero at the solved charges and the output
probabilities, form a computable predicate. -/
theorem computablePred_aeval_reading_nonpos :
    ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial ≤ 0 := by
  classical
  have hcheck : PrimrecPred fun x : PricingCode × RatPolyCode ↦ x.1.DataCheck :=
    primrecPred_dataCheck.comp Primrec.fst
  have hzero : ∀ {F : PricingCode × RatPolyCode → List RatPolyCode}, Primrec F →
      REPred fun x ↦ ∃ z : ℕ → ℝ, (∀ k, IsAlgebraic ℚ (z k)) ∧
        ∀ f ∈ F x, MvPolynomial.aeval z f.toMvPolynomial = 0 := fun hF ↦
    Partrec.comp RatPolyCode.rePred_exists_isAlgebraic_zero hF.to_comp
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · refine (hzero (Primrec.ite hcheck primrec₂_nonposSystem
      (Primrec.const [[(SignedFracCode.ofNat 1, [])]]))).of_eq fun x ↦ ?_
    by_cases hx : x.1.DataCheck
    · obtain ⟨h, hγ, hm⟩ := x.1.dataCheck_iff.1 hx
      rw [if_pos hx, x.1.exists_zero_nonposSystem_iff h hγ hm]
      exact ⟨fun H ↦ ⟨h, ⟨hγ, hm⟩, H⟩, fun ⟨_, _, H⟩ ↦ H⟩
    · rw [if_neg hx]
      refine iff_of_false ?_ fun ⟨h, ⟨hγ, hm⟩, _⟩ ↦ hx (x.1.dataCheck_iff.2 ⟨h, hγ, hm⟩)
      rintro ⟨z, -, hz⟩
      simpa using hz _ List.mem_cons_self
  · refine (hzero (Primrec.ite hcheck primrec₂_posSystem (Primrec.const []))).of_eq fun x ↦ ?_
    by_cases hx : x.1.DataCheck
    · obtain ⟨h, hγ, hm⟩ := x.1.dataCheck_iff.1 hx
      rw [if_pos hx, x.1.exists_zero_posSystem_iff h hγ hm]
      exact ⟨fun H ⟨_, _, H'⟩ ↦ absurd H' (not_le.2 H),
        fun H ↦ not_le.1 fun H' ↦ H ⟨h, ⟨hγ, hm⟩, H'⟩⟩
    · rw [if_neg hx]
      exact iff_of_true ⟨0, fun _ ↦ isAlgebraic_zero, by simp⟩
        fun ⟨h, ⟨hγ, hm⟩, _⟩ ↦ hx (x.1.dataCheck_iff.2 ⟨h, hγ, hm⟩)

/-- **Strict inequality and equality at rational data are decided**: at the data of
`computablePred_aeval_reading_nonpos`, whether the polynomial is negative, and whether it is zero,
at the solved charges and the output probabilities. The data are a code and a coded rational
polynomial, and what is decided includes that every rule of the code has a production, that the
charge is positive and that the shares have a productive support. -/
theorem computablePred_aeval_reading_neg_and_eq_zero :
    (ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial < 0) ∧
    ComputablePred fun x : PricingCode × RatPolyCode ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial = 0 := by
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 computablePred_aeval_reading_nonpos
  let N : PricingCode × RatPolyCode → PricingCode × RatPolyCode := fun x ↦
    (x.1, x.2.map fun t ↦ (t.1.neg, t.2))
  have hN : Computable N := (Primrec.fst.pair (Primrec.list_map Primrec.snd
    ((SignedFracCode.primrec_neg.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)).to₂)).to_comp
  have hval : ∀ (g : RatPolyCode) (z : ℕ → ℝ),
      MvPolynomial.aeval z (RatPolyCode.toMvPolynomial (g.map fun t ↦ (t.1.neg, t.2))) =
        -MvPolynomial.aeval z g.toMvPolynomial := fun g z ↦ by
    induction g with
    | nil => simp
    | cons t g ih =>
      rw [List.map_cons, RatPolyCode.toMvPolynomial_cons, RatPolyCode.toMvPolynomial_cons, map_add,
        ih, map_add, neg_add, SignedFracCode.toRat_neg, MvPolynomial.C_neg, neg_mul, map_neg]
  have e1 := fun x ↦ iff_of_eq (congrFun hfe x)
  have e2 : ∀ x : PricingCode × RatPolyCode, (∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        0 ≤ MvPolynomial.aeval (x.1.reading h) x.2.toMvPolynomial) ↔ f (N x) = true := fun x ↦ by
    rw [← iff_of_eq (congrFun hfe (N x))]
    exact exists_congr fun h ↦ and_congr_right fun _ ↦ by rw [hval, neg_nonpos]
  constructor
  · refine ComputablePred.computable_iff.2 ⟨fun x ↦ f x && !f (N x),
      Primrec.and.to_comp.comp hf (Primrec.not.to_comp.comp (hf.comp hN)), ?_⟩
    funext x
    have hb : ((f x && !f (N x)) = true) ↔ f x = true ∧ ¬f (N x) = true := by simp
    rw [hb, ← e2 x, ← e1 x]
    exact propext ⟨fun ⟨h, hd, H⟩ ↦ ⟨⟨h, hd, H.le⟩, fun ⟨_, _, H'⟩ ↦ absurd H (not_lt.2 H')⟩,
      fun ⟨⟨h, hd, _⟩, H'⟩ ↦ ⟨h, hd, not_le.1 fun H ↦ H' ⟨h, hd, H⟩⟩⟩
  · refine ComputablePred.computable_iff.2 ⟨fun x ↦ f x && f (N x),
      Primrec.and.to_comp.comp hf (hf.comp hN), ?_⟩
    funext x
    rw [Bool.and_eq_true, ← e2 x, ← e1 x]
    exact propext ⟨fun ⟨h, hd, H⟩ ↦ ⟨⟨h, hd, H.le⟩, h, hd, H.ge⟩,
      fun ⟨⟨h, hd, H⟩, _, _, H'⟩ ↦ ⟨h, hd, le_antisymm H H'⟩⟩

/-- **Comparisons read off a code are decided.** Where the code and the coded polynomial are
primitive recursive in the input, and `r` is a primitive recursive condition on it, it is decided
whether every rule of the code has a production, the charge is positive, the shares have a
productive support, the polynomial is at most zero at the solved charges and the output
probabilities, and `r` holds. -/
theorem computablePred_aeval_reading_nonpos_and {α : Type*} [Primcodable α]
    {F : α → PricingCode × RatPolyCode} (hF : Primrec F) {r : α → Prop} (hr : PrimrecPred r) :
    ComputablePred fun x : α ↦ (∃ h : NoEmptyRow (F x).1.1,
      ((skeleton (F x).1.1 h).IsPositiveCharge ((F x).1.charge h) ∧
        (skeleton (F x).1.1 h).HasProductiveSupport ((F x).1.shares h)) ∧
        MvPolynomial.aeval ((F x).1.reading h) (F x).2.toMvPolynomial ≤ 0) ∧ r x := by
  obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.1 computablePred_aeval_reading_nonpos
  obtain ⟨_, hr⟩ := hr
  refine ComputablePred.computable_iff.2 ⟨fun x ↦ f (F x) && decide (r x),
    Primrec.and.to_comp.comp (hf.comp hF.to_comp) hr.to_comp, ?_⟩
  funext x
  simpa using fun _ ↦ iff_of_eq (congrFun hfe (F x))

/-- **Whether a solved charge is at most a rational number is decided**: the triples of a code, a
rule number and a coded rational number such that every rule of the code has a production, the
charge is positive, the shares have a productive support, the number is the number of a rule, and
the solved charge of the rule is at most the rational number, form a computable predicate. -/
theorem computablePred_chargedLfp_le :
    ComputablePred fun x : PricingCode × ℕ × SignedFracCode ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        ∃ hi : x.2.1 < x.1.1.length,
          (skeleton x.1.1 h).chargedLfp (x.1.charge h) (x.1.shares h) ⟨x.2.1, hi⟩ ≤
            x.2.2.toRat := by
  open Primrec in
  have hF : Primrec fun x : PricingCode × ℕ × SignedFracCode ↦
      ((x.1, [(SignedFracCode.ofNat 1, [2 * x.2.1]), (x.2.2.neg, [])]) :
        PricingCode × RatPolyCode) :=
    fst.pair (list_cons.comp ((const _).pair (list_cons.comp (nat_mul.comp (const 2)
      (fst.comp snd)) (const []))) (list_cons.comp
        ((SignedFracCode.primrec_neg.comp (snd.comp snd)).pair (const [])) (const [])))
  open Primrec in
  have hi : PrimrecPred fun x : PricingCode × ℕ × SignedFracCode ↦ x.2.1 < x.1.1.length :=
    nat_lt.comp (fst.comp snd) (list_length.comp (fst.comp fst))
  refine (computablePred_aeval_reading_nonpos_and hF hi).of_eq fun x ↦ ?_
  have key : ∀ (h : NoEmptyRow x.1.1) (hi : x.2.1 < x.1.1.length),
      MvPolynomial.aeval (x.1.reading h) (RatPolyCode.toMvPolynomial
        [(SignedFracCode.ofNat 1, [2 * x.2.1]), (x.2.2.neg, [])]) =
        (skeleton x.1.1 h).chargedLfp (x.1.charge h) (x.1.shares h) ⟨x.2.1, hi⟩ -
          x.2.2.toRat := fun h hi ↦ by
    simp [solvedChargeAt, hi, sub_eq_add_neg]
  constructor
  · rintro ⟨⟨h, hd, H⟩, hi⟩
    exact ⟨h, hd, hi, sub_nonpos.1 (key h hi ▸ H)⟩
  · rintro ⟨h, hd, hi, H⟩
    exact ⟨⟨h, hd, (key h hi).trans_le (sub_nonpos.2 H)⟩, hi⟩

/-- **Whether an output probability is at most a rational number is decided**: the quadruples of a
code, a rule number, a production number and a coded rational number such that every rule of the
code has a production, the charge is positive, the shares have a productive support, the numbers
are those of a rule and of one of its productions, and the output probability of the production is
at most the rational number, form a computable predicate. -/
theorem computablePred_chart_le :
    ComputablePred fun x : PricingCode × (ℕ × ℕ) × SignedFracCode ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        ∃ (hi : x.2.1.1 < x.1.1.length) (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length),
          (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩ ⟨x.2.1.2, hp⟩ ≤
            x.2.2.toRat := by
  open Primrec in
  have hF : Primrec fun x : PricingCode × (ℕ × ℕ) × SignedFracCode ↦
      ((x.1, [(SignedFracCode.ofNat 1, [2 * Nat.pair x.2.1.1 x.2.1.2 + 1]), (x.2.2.neg, [])]) :
        PricingCode × RatPolyCode) :=
    fst.pair (list_cons.comp ((const _).pair (list_cons.comp (succ.comp (nat_mul.comp (const 2)
      (Primrec₂.natPair.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))))) (const [])))
        (list_cons.comp ((SignedFracCode.primrec_neg.comp (snd.comp snd)).pair (const []))
          (const [])))
  open Primrec in
  have hi : PrimrecPred fun x : PricingCode × (ℕ × ℕ) × SignedFracCode ↦
      x.2.1.1 < x.1.1.length ∧ x.2.1.2 < (x.1.1.row x.2.1.1).length :=
    (nat_lt.comp (fst.comp (fst.comp snd)) (list_length.comp (fst.comp fst))).and
      (nat_lt.comp (snd.comp (fst.comp snd)) (list_length.comp
        (primrec₂_row.comp (fst.comp fst) (fst.comp (fst.comp snd)))))
  refine (computablePred_aeval_reading_nonpos_and hF hi).of_eq fun x ↦ ?_
  have key : ∀ (h : NoEmptyRow x.1.1) (hi : x.2.1.1 < x.1.1.length)
      (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length),
      MvPolynomial.aeval (x.1.reading h) (RatPolyCode.toMvPolynomial
        [(SignedFracCode.ofNat 1, [2 * Nat.pair x.2.1.1 x.2.1.2 + 1]), (x.2.2.neg, [])]) =
        (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩ ⟨x.2.1.2, hp⟩ -
          x.2.2.toRat := fun h hi hp ↦ by
    simp [outputAt, hi, hp, sub_eq_add_neg]
  constructor
  · rintro ⟨⟨h, hd, H⟩, hi, hp⟩
    exact ⟨h, hd, hi, hp, sub_nonpos.1 (key h hi hp ▸ H)⟩
  · rintro ⟨h, hd, hi, hp, H⟩
    exact ⟨⟨h, hd, (key h hi hp).trans_le (sub_nonpos.2 H)⟩, hi, hp⟩

/-- **Whether one output probability is at most another is decided**: the triples of a code and two
pairs of a rule number and a production number such that every rule of the code has a production,
the charge is positive, the shares have a productive support, the numbers are those of two
productions, and the output probability of the first is at most that of the second, form a
computable predicate. -/
theorem computablePred_chart_le_chart :
    ComputablePred fun x : PricingCode × (ℕ × ℕ) × (ℕ × ℕ) ↦ ∃ h : NoEmptyRow x.1.1,
      ((skeleton x.1.1 h).IsPositiveCharge (x.1.charge h) ∧
        (skeleton x.1.1 h).HasProductiveSupport (x.1.shares h)) ∧
        ∃ (hi : x.2.1.1 < x.1.1.length) (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length)
          (hj : x.2.2.1 < x.1.1.length) (hq : x.2.2.2 < (x.1.1.row x.2.2.1).length),
          (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩ ⟨x.2.1.2, hp⟩ ≤
            (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.2.1, hj⟩
              ⟨x.2.2.2, hq⟩ := by
  open Primrec in
  have hidx : ∀ {u : PricingCode × (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ}, Primrec u →
      Primrec fun x ↦ [2 * Nat.pair (u x).1 (u x).2 + 1] := fun hu ↦
    list_cons.comp (succ.comp (nat_mul.comp (const 2)
      (Primrec₂.natPair.comp (fst.comp hu) (snd.comp hu)))) (const [])
  open Primrec in
  have hF : Primrec fun x : PricingCode × (ℕ × ℕ) × (ℕ × ℕ) ↦
      ((x.1, [(SignedFracCode.ofNat 1, [2 * Nat.pair x.2.1.1 x.2.1.2 + 1]),
        ((SignedFracCode.ofNat 1).neg, [2 * Nat.pair x.2.2.1 x.2.2.2 + 1])]) :
        PricingCode × RatPolyCode) :=
    fst.pair (list_cons.comp ((const _).pair (hidx (fst.comp snd)))
      (list_cons.comp ((const _).pair (hidx (snd.comp snd))) (const [])))
  open Primrec in
  have hr : ∀ {u : PricingCode × (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ}, Primrec u →
      PrimrecPred fun x ↦ (u x).1 < x.1.1.length ∧ (u x).2 < (x.1.1.row (u x).1).length := fun hu ↦
    (nat_lt.comp (fst.comp hu) (list_length.comp (fst.comp fst))).and
      (nat_lt.comp (snd.comp hu) (list_length.comp (primrec₂_row.comp (fst.comp fst)
        (fst.comp hu))))
  open Primrec in
  have hi := (hr (fst.comp snd)).and (hr (snd.comp snd))
  refine (computablePred_aeval_reading_nonpos_and hF hi).of_eq fun x ↦ ?_
  have key : ∀ (h : NoEmptyRow x.1.1) (hi : x.2.1.1 < x.1.1.length)
      (hp : x.2.1.2 < (x.1.1.row x.2.1.1).length) (hj : x.2.2.1 < x.1.1.length)
      (hq : x.2.2.2 < (x.1.1.row x.2.2.1).length),
      MvPolynomial.aeval (x.1.reading h) (RatPolyCode.toMvPolynomial
        [(SignedFracCode.ofNat 1, [2 * Nat.pair x.2.1.1 x.2.1.2 + 1]),
          ((SignedFracCode.ofNat 1).neg, [2 * Nat.pair x.2.2.1 x.2.2.2 + 1])]) =
        (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.1.1, hi⟩ ⟨x.2.1.2, hp⟩ -
          (skeleton x.1.1 h).chart (x.1.charge h) (x.1.shares h) ⟨x.2.2.1, hj⟩ ⟨x.2.2.2, hq⟩ :=
    fun h hi hp hj hq ↦ by
      simp [outputAt, hi, hp, hj, hq, sub_eq_add_neg]
  constructor
  · rintro ⟨⟨h, hd, H⟩, ⟨hi, hp⟩, hj, hq⟩
    exact ⟨h, hd, hi, hp, hj, hq, sub_nonpos.1 (key h hi hp hj hq ▸ H)⟩
  · rintro ⟨h, hd, hi, hp, hj, hq, H⟩
    exact ⟨⟨h, hd, (key h hi hp hj hq).trans_le (sub_nonpos.2 H)⟩, ⟨hi, hp⟩, hj, hq⟩

end PricingCode

end PricedGrammars
