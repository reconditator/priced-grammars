/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Rat.BigOperators
import PricedGrammars.Classical.Convex.SubstochasticDriftAlternative

/-!
# A drift inequality with rational data: natural-number certificates for and against a solution

For a finite matrix `A = K / t` with natural numbers `K` and row denominators `t > 0`, row sums at
most one, and `d = (P - B) / t` with natural numbers `P` and `B`, the system `d + A f ≤ f` in a
real vector `f` has a solution iff finitely many natural numbers satisfy linear inequalities with
coefficients from `K`, `t`, `P`, `B`, and it has no solution iff finitely many natural numbers
satisfy another such system. The same holds for the strict system `d + A f < f`. So either answer
has a finite certificate that is checked by additions, multiplications and comparisons of natural
numbers.

## Main results

* `DriftAlternative.exists_le_iff_exists_nat`, `DriftAlternative.not_exists_le_iff_exists_nat` —
  the weak system and its negation.
* `DriftAlternative.exists_lt_iff_exists_nat`, `DriftAlternative.not_exists_lt_iff_exists_nat` —
  the strict system and its negation.

## Modeling decisions

* The two parts `P` and `B` of the numerator of `d` are kept apart, so that no subtraction of
  natural numbers occurs in a certificate.
* A solution can be taken nonnegative because the row sums are at most one: adding a constant to
  `f` keeps the inequality.

## Scope

* No bound on the size of a certificate is stated.

## Tags

theorem of the alternative, certificate, rational linear inequalities, substochastic matrix
-/

@[expose] public section

namespace DriftAlternative

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Finitely many nonnegative rationals have a common positive natural multiple. -/
theorem exists_nat_mul_eq [Finite ι] (g : ι → ℚ) (hg : ∀ i, 0 ≤ g i) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : ι → ℕ, ∀ i, (u i : ℚ) = N * g i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨∏ i, (g i).den, Finset.prod_pos fun i _ => (g i).den_pos,
    fun i => (∏ j ∈ Finset.univ.erase i, (g j).den) * (g i).num.toNat, fun i => ?_⟩
  have h1 : (((g i).num.toNat : ℕ) : ℚ) = (g i).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hg i))
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, Nat.cast_mul, h1, mul_assoc,
    mul_comm ((g i).den : ℚ), Rat.mul_den_eq_num]

variable {K : ι → ι → ℕ} {t P B : ι → ℕ}

/-- The system at a quotient of natural vectors, cleared of denominators. Here the row denominator
`t i` and the denominator `d` are positive. -/
theorem div_add_sum_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {i : ι} (ht : 0 < t i) {d : ℕ}
    (hd : 0 < d) (a : ι → ℕ) :
    ((P i : 𝕜) - B i) / t i + ∑ j, (K i j : 𝕜) / t i * ((a j : 𝕜) / d) =
      (((d * P i + ∑ j, K i j * a j : ℕ) : 𝕜) - ((d * B i : ℕ) : 𝕜)) / (t i * d) := by
  have ht' : (t i : 𝕜) ≠ 0 := by exact_mod_cast ht.ne'
  have hd' : (d : 𝕜) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ∑ j, (K i j : 𝕜) / t i * ((a j : 𝕜) / d) = (∑ j, (K i j : 𝕜) * a j) / (t i * d) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [h]
  push_cast
  field_simp
  ring

/-- Adding a constant `c ≥ 0` to a vector keeps `d + A f - f` from growing when the rows of `A` sum
to at most one. Here every row denominator is positive. -/
theorem sum_mul_add_const_le (ht : ∀ i, 0 < t i) (hK : ∀ i, ∑ j, K i j ≤ t i) (f : ι → ℚ) {c : ℚ}
    (hc : 0 ≤ c) (i : ι) :
    ∑ j, (K i j : ℚ) / t i * (f j + c) ≤ ∑ j, (K i j : ℚ) / t i * f j + c := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have h : (∑ j, (K i j : ℚ)) / t i ≤ 1 := by
    rw [div_le_one (by exact_mod_cast ht i)]
    exact_mod_cast hK i
  have := mul_le_mul_of_nonneg_right h hc
  linarith

/-- A rational solution shifted to be nonnegative and scaled to natural numbers: for every rational
vector `f` there are a natural vector `a` and `d > 0` with the left side of
`(P - B)/t + (K/t) f ≤ f` minus its right side at most as large at `a/d` as at `f`. Here every row
denominator `t i` is positive and every row of `K` sums to at most `t i`. -/
theorem exists_nat_of_rat (ht : ∀ i, 0 < t i) (hK : ∀ i, ∑ j, K i j ≤ t i) (f : ι → ℚ) :
    ∃ (a : ι → ℕ) (d : ℕ), 0 < d ∧ ∀ i,
      ((((d * P i + ∑ j, K i j * a j : ℕ) : ℚ) - ((d * B i : ℕ) : ℚ)) / (t i * d) -
        (a i : ℚ) / d ≤ ((P i : ℚ) - B i) / t i + ∑ j, (K i j : ℚ) / t i * f j - f i) := by
  have hc : 0 ≤ ∑ i, |f i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨d, hd, a, ha⟩ := exists_nat_mul_eq (fun i => f i + ∑ i, |f i|) fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := neg_abs_le (f i)
    linarith
  refine ⟨a, d, hd, fun i => ?_⟩
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha' : ∀ i, (a i : ℚ) / d = f i + ∑ i, |f i| := fun i => by
    rw [ha i, mul_div_cancel_left₀ _ hd']
  rw [← div_add_sum_eq (ht i) hd a]
  simp only [ha']
  have := sum_mul_add_const_le ht hK f hc i
  linarith

/-- The invariant row vector `z = t u` of a natural vector `u` with `u K = t u`. Here every row
denominator is positive. -/
theorem invariant_of_nat {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (ht : ∀ i, 0 < t i) {u : ι → ℕ}
    (hu : ∀ j, ∑ i, u i * K i j = t j * u j) :
    (∀ j, ∑ i, ((t i : 𝕜) * u i) * ((K i j : 𝕜) / t i) = t j * u j) ∧
      ∑ i, ((t i : 𝕜) * u i) * (((P i : 𝕜) - B i) / t i) =
        ((∑ i, u i * P i : ℕ) : 𝕜) - ((∑ i, u i * B i : ℕ) : 𝕜) := by
  have ht' : ∀ i, (t i : 𝕜) ≠ 0 := fun i => by exact_mod_cast (ht i).ne'
  constructor
  · intro j
    have h : ((∑ i, u i * K i j : ℕ) : 𝕜) = ((t j * u j : ℕ) : 𝕜) := by rw [hu j]
    push_cast at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by have := ht' i; field_simp
  · push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := ht' i; field_simp

/-- A rational invariant row vector scaled to natural numbers. Here every row denominator is
positive and the row vector is nonnegative. -/
theorem exists_nat_of_invariant (ht : ∀ i, 0 < t i) {z : ι → ℚ} (hz : ∀ i, 0 ≤ z i)
    (hzA : ∀ j, ∑ i, z i * ((K i j : ℚ) / t i) = z j) :
    ∃ N : ℕ, 0 < N ∧ ∃ u : ι → ℕ, (∀ i, (N : ℚ) * z i = t i * u i) ∧
      ∀ j, ∑ i, u i * K i j = t j * u j := by
  have ht' : ∀ i, (t i : ℚ) ≠ 0 := fun i => by exact_mod_cast (ht i).ne'
  obtain ⟨N, hN, u, hu⟩ := exists_nat_mul_eq (fun i => z i / t i) fun i =>
    div_nonneg (hz i) (Nat.cast_nonneg _)
  have h1 : ∀ i, (N : ℚ) * z i = t i * u i := fun i => by
    rw [hu i]; have := ht' i; field_simp
  refine ⟨N, hN, u, h1, fun j => ?_⟩
  have h2 : ((∑ i, u i * K i j : ℕ) : ℚ) = ((t j * u j : ℕ) : ℚ) := by
    push_cast
    rw [← h1 j, ← hzA j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i]; ring
  exact_mod_cast h2

/-- **A certificate for the weak system**: `(P - B)/t + (K/t) f ≤ f` has a real solution iff some
natural vector `a` and `d > 0` have `d P + K a ≤ t a + d B`. Here every row denominator `t i` is
positive and every row of `K` sums to at most `t i`. -/
theorem exists_le_iff_exists_nat (ht : ∀ i, 0 < t i) (hK : ∀ i, ∑ j, K i j ≤ t i) :
    (∃ f : ι → ℝ, ∀ i, ((P i : ℝ) - B i) / t i + ∑ j, (K i j : ℝ) / t i * f j ≤ f i) ↔
      ∃ (a : ι → ℕ) (d : ℕ), 0 < d ∧ ∀ i, d * P i + ∑ j, K i j * a j ≤ t i * a i + d * B i := by
  constructor
  · rintro ⟨f, hf⟩
    rcases exists_le_or_exists_invariant (fun i j => (K i j : ℚ) / t i)
      (fun i => ((P i : ℚ) - B i) / t i) with ⟨g, hg⟩ | ⟨z, hz, hzA, hzd⟩
    · obtain ⟨a, d, hd, h⟩ := exists_nat_of_rat (P := P) (B := B) ht hK g
      refine ⟨a, d, hd, fun i => ?_⟩
      have h1 := (h i).trans (sub_nonpos.2 (hg i))
      have hd' : (0 : ℚ) < d := by exact_mod_cast hd
      have ht' : (0 : ℚ) < t i := by exact_mod_cast ht i
      rw [sub_nonpos, div_le_iff₀ (by positivity)] at h1
      have h2 : (a i : ℚ) / d * (t i * d) = t i * a i := by field_simp
      rw [h2, sub_le_iff_le_add] at h1
      exact_mod_cast h1
    · refine absurd ⟨fun i => (z i : ℝ), fun i => Rat.cast_nonneg.2 (hz i), fun j => ?_, ?_⟩
        (not_exists_invariant_of_le hf)
      · have h := congrArg (Rat.cast (K := ℝ)) (hzA j)
        push_cast at h
        exact h
      · have h := (Rat.cast_lt (K := ℝ)).2 hzd
        push_cast at h
        exact h
  · rintro ⟨a, d, hd, h⟩
    refine ⟨fun i => (a i : ℝ) / d, fun i => ?_⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have ht' : (0 : ℝ) < t i := by exact_mod_cast ht i
    rw [div_add_sum_eq (ht i) hd a, div_le_iff₀ (by positivity)]
    have h2 : (a i : ℝ) / d * (t i * d) = t i * a i := by field_simp
    rw [h2, sub_le_iff_le_add]
    exact_mod_cast h i

/-- **A certificate against the weak system**: `(P - B)/t + (K/t) f ≤ f` has no real solution iff
some natural vector `u` has `u K = t u` and `u · B < u · P`. Here every row denominator `t i` is
positive. -/
theorem not_exists_le_iff_exists_nat (ht : ∀ i, 0 < t i) :
    (¬ ∃ f : ι → ℝ, ∀ i, ((P i : ℝ) - B i) / t i + ∑ j, (K i j : ℝ) / t i * f j ≤ f i) ↔
      ∃ u : ι → ℕ, (∀ j, ∑ i, u i * K i j = t j * u j) ∧ ∑ i, u i * B i < ∑ i, u i * P i := by
  constructor
  · intro hno
    rcases exists_le_or_exists_invariant (fun i j => (K i j : ℚ) / t i)
      (fun i => ((P i : ℚ) - B i) / t i) with ⟨g, hg⟩ | ⟨z, hz, hzA, hzd⟩
    · exact absurd ⟨fun i => (g i : ℝ), fun i => by
        have h := (Rat.cast_le (K := ℝ)).2 (hg i)
        push_cast at h
        exact h⟩ hno
    · obtain ⟨N, hN, u, hu, huK⟩ := exists_nat_of_invariant ht hz hzA
      refine ⟨u, huK, ?_⟩
      have h1 := (invariant_of_nat (𝕜 := ℚ) (P := P) (B := B) ht huK).2
      simp only [← hu, mul_assoc, ← Finset.mul_sum] at h1
      have h2 : (0 : ℚ) < N * ∑ i, z i * (((P i : ℚ) - B i) / t i) :=
        mul_pos (by exact_mod_cast hN) hzd
      rw [h1, sub_pos] at h2
      exact_mod_cast h2
  · rintro ⟨u, huK, hu⟩ ⟨f, hf⟩
    obtain ⟨h1, h2⟩ := invariant_of_nat (𝕜 := ℝ) (P := P) (B := B) ht huK
    refine not_exists_invariant_of_le hf ⟨fun i => (t i : ℝ) * u i, fun i => by positivity, h1, ?_⟩
    rw [h2, sub_pos]
    exact_mod_cast hu

/-- **A certificate for the strict system**: `(P - B)/t + (K/t) f < f` has a real solution iff some
natural vector `a` and `d > 0` have `d P + K a < t a + d B` at every index. Here every row
denominator `t i` is positive and every row of `K` sums to at most `t i`. -/
theorem exists_lt_iff_exists_nat (ht : ∀ i, 0 < t i) (hK : ∀ i, ∑ j, K i j ≤ t i) :
    (∃ f : ι → ℝ, ∀ i, ((P i : ℝ) - B i) / t i + ∑ j, (K i j : ℝ) / t i * f j < f i) ↔
      ∃ (a : ι → ℕ) (d : ℕ), 0 < d ∧ ∀ i, d * P i + ∑ j, K i j * a j < t i * a i + d * B i := by
  constructor
  · rintro ⟨f, hf⟩
    rcases exists_lt_or_exists_invariant (fun i j => (K i j : ℚ) / t i)
      (fun i => ((P i : ℚ) - B i) / t i) with ⟨g, hg⟩ | ⟨z, hz, hz0, hzA, hzd⟩
    · obtain ⟨a, d, hd, h⟩ := exists_nat_of_rat (P := P) (B := B) ht hK g
      refine ⟨a, d, hd, fun i => ?_⟩
      have h1 := (h i).trans_lt (sub_neg.2 (hg i))
      have hd' : (0 : ℚ) < d := by exact_mod_cast hd
      have ht' : (0 : ℚ) < t i := by exact_mod_cast ht i
      rw [sub_neg, div_lt_iff₀ (by positivity)] at h1
      have h2 : (a i : ℚ) / d * (t i * d) = t i * a i := by field_simp
      rw [h2, sub_lt_iff_lt_add] at h1
      exact_mod_cast h1
    · refine absurd ⟨fun i => (z i : ℝ), fun i => Rat.cast_nonneg.2 (hz i), fun h0 => hz0 ?_,
        fun j => ?_, ?_⟩ (not_exists_invariant_of_lt hf)
      · funext i
        exact Rat.cast_eq_zero.1 (congrFun h0 i)
      · have h := congrArg (Rat.cast (K := ℝ)) (hzA j)
        push_cast at h
        exact h
      · have h := (Rat.cast_le (K := ℝ)).2 hzd
        push_cast at h
        exact h
  · rintro ⟨a, d, hd, h⟩
    refine ⟨fun i => (a i : ℝ) / d, fun i => ?_⟩
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have ht' : (0 : ℝ) < t i := by exact_mod_cast ht i
    rw [div_add_sum_eq (ht i) hd a, div_lt_iff₀ (by positivity)]
    have h2 : (a i : ℝ) / d * (t i * d) = t i * a i := by field_simp
    rw [h2, sub_lt_iff_lt_add]
    exact_mod_cast h i

/-- **A certificate against the strict system**: `(P - B)/t + (K/t) f < f` has no real solution iff
some nonzero natural vector `u` has `u K = t u` and `u · B ≤ u · P`. Here every row denominator
`t i` is positive. -/
theorem not_exists_lt_iff_exists_nat (ht : ∀ i, 0 < t i) :
    (¬ ∃ f : ι → ℝ, ∀ i, ((P i : ℝ) - B i) / t i + ∑ j, (K i j : ℝ) / t i * f j < f i) ↔
      ∃ u : ι → ℕ, (∃ i, u i ≠ 0) ∧ (∀ j, ∑ i, u i * K i j = t j * u j) ∧
        ∑ i, u i * B i ≤ ∑ i, u i * P i := by
  constructor
  · intro hno
    rcases exists_lt_or_exists_invariant (fun i j => (K i j : ℚ) / t i)
      (fun i => ((P i : ℚ) - B i) / t i) with ⟨g, hg⟩ | ⟨z, hz, hz0, hzA, hzd⟩
    · exact absurd ⟨fun i => (g i : ℝ), fun i => by
        have h := (Rat.cast_lt (K := ℝ)).2 (hg i)
        push_cast at h
        exact h⟩ hno
    · obtain ⟨N, hN, u, hu, huK⟩ := exists_nat_of_invariant ht hz hzA
      refine ⟨u, ?_, huK, ?_⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
        refine ⟨i, fun h => ?_⟩
        have h1 := hu i
        rw [h, Nat.cast_zero, mul_zero, mul_eq_zero] at h1
        exact h1.elim (fun h => hN.ne' (by exact_mod_cast h)) hi
      · have h1 := (invariant_of_nat (𝕜 := ℚ) (P := P) (B := B) ht huK).2
        simp only [← hu, mul_assoc, ← Finset.mul_sum] at h1
        have h2 : (0 : ℚ) ≤ N * ∑ i, z i * (((P i : ℚ) - B i) / t i) :=
          mul_nonneg (Nat.cast_nonneg _) hzd
        rw [h1, sub_nonneg] at h2
        exact_mod_cast h2
  · rintro ⟨u, ⟨k, hk⟩, huK, hu⟩ ⟨f, hf⟩
    obtain ⟨h1, h2⟩ := invariant_of_nat (𝕜 := ℝ) (P := P) (B := B) ht huK
    refine not_exists_invariant_of_lt hf ⟨fun i => (t i : ℝ) * u i, fun i => by positivity,
      fun h0 => ?_, h1, ?_⟩
    · have h3 := congrFun h0 k
      simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h3
      exact h3.elim (ht k).ne' hk
    · rw [h2, sub_nonneg]
      exact_mod_cast hu

end DriftAlternative

end
