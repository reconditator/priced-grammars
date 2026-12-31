/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# A weighted series of analytic functions that is not analytic

The third difference `f(3s) - 3f(2s) + 3f(s) - f(0)` of a function analytic at zero is at most a
multiple of `s³`. For functions `φ_N`, each analytic at zero, with values in `[0, V_N]`,
`V_N = 1/(1 + 4N²)`, near `V_N` at `31/N` and `93/N` and at most `4V_N/5` at zero, the third
difference at `s = 31/N` is at least `V_N/16`, a multiple of `s²`. So along indices that grow fast
enough the series `∑ⱼ 2^{-(j+1)} φ_{N_j}` is not analytic at zero.

## Main definitions

* `thirdDifference` — the third difference of a real function from zero.

## Main results

* `AnalyticAt.exists_abs_thirdDifference_le` — the third difference of an analytic function.
* `exists_not_analyticAt_tsum` — indices along which the series is not analytic at zero.

## Modeling decisions

* The indices are chosen by recursion, each large against the constants of the functions before it.

## Scope

The indices are shown to exist and are not computed.

## Tags

third difference, real-analytic, series of functions, lacunary sequence
-/

@[expose] public section

noncomputable section

open Filter Topology

/-- **The third difference from zero** `f(3s) - 3f(2s) + 3f(s) - f(0)`. -/
def thirdDifference (f : ℝ → ℝ) (s : ℝ) : ℝ := f (3 * s) - 3 * f (2 * s) + 3 * f s - f 0

/-- **The third difference of an analytic function** is at most a multiple of `s³` at small `s > 0`.
-/
theorem AnalyticAt.exists_abs_thirdDifference_le {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → |thirdDifference f s| ≤ C * s ^ 3 := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨c, hc⟩ := (hp.isBigO_sub_partialSum_pow 3).bound
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hc
  have hq : ∃ a b d : ℝ, ∀ y, p.partialSum 3 y = a + b * y + d * y ^ 2 := by
    refine ⟨p.coeff 0, p.coeff 1, p.coeff 2, fun y => ?_⟩
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    ring
  obtain ⟨a, b, d, hq⟩ := hq
  have hr : ∀ y : ℝ, 0 ≤ y → y < ε → |f y - (a + b * y + d * y ^ 2)| ≤ |c| * y ^ 3 := by
    intro y hy hyε
    have h1 := h (y := y) (by simpa [abs_of_nonneg hy] using hyε)
    rw [zero_add, hq, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy,
      abs_of_nonneg (pow_nonneg hy 3)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg hy 3))
  refine ⟨54 * |c|, by positivity, ε / 3, by positivity, fun s hs hsδ => ?_⟩
  have h0 := abs_le.1 (hr 0 le_rfl hε)
  have h1 := abs_le.1 (hr s hs.le (by linarith))
  have h2 := abs_le.1 (hr (2 * s) (by linarith) (by linarith))
  have h3 := abs_le.1 (hr (3 * s) (by linarith) (by linarith))
  have hcs : 0 ≤ |c| * s ^ 3 := by positivity
  rw [thirdDifference, abs_le]
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The value `1/(1 + 4N²)`. -/
def gapValue (N : ℕ) : ℝ := 1 / (1 + 4 * (N : ℝ) ^ 2)

theorem gapValue_pos (N : ℕ) : 0 < gapValue N := by unfold gapValue; positivity

theorem gapValue_le_one (N : ℕ) : gapValue N ≤ 1 := by
  unfold gapValue
  rw [div_le_one (by positivity)]
  nlinarith [sq_nonneg (N : ℝ)]

/-- Indices growing fast against the constants `S` of the indices before them. -/
def gapIndex (S : ℕ → ℝ) : ℕ → ℕ
  | 0 => 100
  | j + 1 => 16 * 2 ^ (j + 2) * gapIndex S j +
      ⌈2 ^ (j + 2) * 3723875 * (S (gapIndex S j) + (j + 1))⌉₊

theorem gapIndex_le_succ (S : ℕ → ℝ) (j : ℕ) :
    16 * 2 ^ (j + 2) * gapIndex S j ≤ gapIndex S (j + 1) := Nat.le_add_right _ _

theorem monotone_gapIndex (S : ℕ → ℝ) : Monotone (gapIndex S) :=
  monotone_nat_of_le_succ fun j => (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (gapIndex_le_succ S j)

theorem hundred_le_gapIndex (S : ℕ → ℝ) (j : ℕ) : 100 ≤ gapIndex S j :=
  monotone_gapIndex S (Nat.zero_le j)

/-- **Indices along which the weighted series is not analytic.** If every `φ N` is analytic at zero
and, for `N ≥ 100`, takes values in `[0, V_N]` on `(-1, 1)`, `V_N = 1/(1 + 4N²)`, is at least
`31V_N/32` at `31/N` and at `93/N`, and at most `4V_N/5` at zero, there are indices `N_j ≥ 100` with
`∑ⱼ 2^{-(j+1)} φ_{N_j}` not analytic at zero. -/
theorem exists_not_analyticAt_tsum {φ : ℕ → ℝ → ℝ} (ha : ∀ N, AnalyticAt ℝ (φ N) 0)
    (h0 : ∀ N, 100 ≤ N → ∀ t, |t| < 1 → 0 ≤ φ N t)
    (h1 : ∀ N, 100 ≤ N → ∀ t, |t| < 1 → φ N t ≤ gapValue N)
    (h2 : ∀ N, 100 ≤ N → 31 / 32 * gapValue N ≤ φ N (31 / N))
    (h3 : ∀ N, 100 ≤ N → 31 / 32 * gapValue N ≤ φ N (3 * (31 / N)))
    (h4 : ∀ N, 100 ≤ N → φ N 0 ≤ 4 / 5 * gapValue N) :
    ∃ N : ℕ → ℕ, (∀ j, 100 ≤ N j) ∧
      ¬ AnalyticAt ℝ (fun t => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * φ (N j) t) 0 := by
  choose C hC0 δ hδ hC using fun N => (ha N).exists_abs_thirdDifference_le
  set S : ℕ → ℝ := fun M => ∑ N ∈ Finset.range (M + 1), (C N + 1 / δ N) with hS
  have hterm : ∀ N, 0 ≤ C N + 1 / δ N := fun N => add_nonneg (hC0 N) (one_div_pos.2 (hδ N)).le
  have hSle : ∀ {N M : ℕ}, N ≤ M → C N + 1 / δ N ≤ S M := fun {N M} h =>
    Finset.single_le_sum (f := fun N => C N + 1 / δ N) (fun N _ => hterm N)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  have hS0 : ∀ M, 0 ≤ S M := fun M => Finset.sum_nonneg fun N _ => hterm N
  set N := gapIndex S
  have hN : ∀ j, 100 ≤ N j := hundred_le_gapIndex S
  refine ⟨N, hN, fun hF => ?_⟩
  obtain ⟨D, hD0, ε, hε, hD⟩ := hF.exists_abs_thirdDifference_le
  obtain ⟨j, hj⟩ := exists_nat_gt (D + 1 / ε)
  have hεi : 0 < 1 / ε := one_div_pos.2 hε
  set n := N (j + 1) with hn
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hN (j + 1)
  have hnpos : (0 : ℝ) < n := by linarith
  set s : ℝ := 31 / n with hs
  have hspos : 0 < s := by positivity
  have hs3 : 3 * s < 1 := by
    rw [hs, ← mul_div_assoc, div_lt_one hnpos]
    linarith
  set P : ℝ := 2 ^ (j + 2) with hP
  have hP4 : 4 ≤ P := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnlow : P * 3723875 * (S (N j) + (j + 1)) ≤ n := by
    have h : P * 3723875 * (S (N j) + (j + 1)) ≤
        (⌈2 ^ (j + 2) * 3723875 * (S (gapIndex S j) + (j + 1))⌉₊ : ℝ) := Nat.le_ceil _
    exact h.trans (Nat.cast_le.2 (Nat.le_add_left _ _))
  have hSj := hS0 (N j)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hslt : ∀ {d : ℝ}, 0 < d → 1 / d ≤ S (N j) + (j + 1) → s < d := fun {d} hd h => by
    have h5 : 32 * (1 / d) ≤ n := by
      refine le_trans ?_ hnlow
      have : 0 < 1 / d := one_div_pos.2 hd
      nlinarith [mul_le_mul hP4 h this.le (by linarith)]
    rw [hs, div_lt_iff₀ hnpos]
    have h6 : 32 ≤ d * n := by
      have := mul_le_mul_of_nonneg_left h5 hd.le
      rwa [mul_comm (32 : ℝ), ← mul_assoc, mul_one_div_cancel hd.ne', one_mul] at this
    linarith
  set v := gapValue n with hv
  have hvpos : 0 < v := gapValue_pos n
  set q : ℝ := 1 / P with hq
  have hqpos : 0 < q := by positivity
  have habs : ∀ {c : ℝ}, 0 ≤ c → c ≤ 3 → |c * s| < 1 := fun {c} hc hc3 => by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hb0 : ∀ i {c : ℝ}, 0 ≤ c → c ≤ 3 → 0 ≤ φ (N i) (c * s) := fun i {c} hc hc3 =>
    h0 _ (hN i) _ (habs hc hc3)
  have hb1 : ∀ i {c : ℝ}, 0 ≤ c → c ≤ 3 → φ (N i) (c * s) ≤ gapValue (N i) := fun i {c} hc hc3 =>
    h1 _ (hN i) _ (habs hc hc3)
  -- the third differences of the terms
  have hlow : ∀ i, -(S (N j) * s ^ 3) - q * v / 50 + (if i = j + 1 then v / 16 else 0) ≤
      thirdDifference (φ (N i)) s := by
    intro i
    have hSs : 0 ≤ S (N j) * s ^ 3 := by positivity
    have hqv : 0 ≤ q * v / 50 := by positivity
    have e0 : φ (N i) 0 = φ (N i) (0 * s) := by rw [zero_mul]
    have e1 : φ (N i) s = φ (N i) (1 * s) := by rw [one_mul]
    rcases lt_trichotomy i (j + 1) with h | h | h
    · rw [if_neg h.ne, add_zero]
      have hle : N i ≤ N j := monotone_gapIndex S (Nat.lt_succ_iff.1 h)
      have h5 := hSle hle
      have h6 := hC (N i) s hspos (hslt (hδ _) (by linarith [hC0 (N i)]))
      have h7 : C (N i) * s ^ 3 ≤ S (N j) * s ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith [one_div_pos.2 (hδ (N i))]) (by positivity)
      linarith [(abs_le.1 h6).1]
    · subst h
      rw [if_pos rfl, thirdDifference]
      have k1 := h2 _ (hN (j + 1))
      have k2 := h3 _ (hN (j + 1))
      have k3 := h4 _ (hN (j + 1))
      have k4 := hb1 (j + 1) (c := 2) (by norm_num) (by norm_num)
      change 31 / 32 * v ≤ φ n s at k1
      change 31 / 32 * v ≤ φ n (3 * s) at k2
      change φ n 0 ≤ 4 / 5 * v at k3
      change φ n (2 * s) ≤ v at k4
      change _ ≤ φ n (3 * s) - 3 * φ n (2 * s) + 3 * φ n s - φ n 0
      linarith
    · rw [if_neg h.ne', add_zero]
      have hle : 16 * 2 ^ (j + 3) * n ≤ N i :=
        (gapIndex_le_succ S (j + 1)).trans (monotone_gapIndex S h)
      have hle' : 32 * P * n ≤ (N i : ℝ) := by
        have : ((16 * 2 ^ (j + 3) * n : ℕ) : ℝ) ≤ N i := by exact_mod_cast hle
        push_cast at this
        rw [hP]
        calc 32 * 2 ^ (j + 2) * (n : ℝ) = 16 * 2 ^ (j + 3) * n := by ring
          _ ≤ _ := this
      have hvi : gapValue (N i) ≤ q * v / 200 := by
        have h5 : q * v / 200 = 1 / (200 * P * (1 + 4 * (n : ℝ) ^ 2)) := by
          rw [hq, hv, gapValue]
          field_simp
        rw [h5, gapValue]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h6 : (32 * P * n) ^ 2 ≤ (N i : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
        have h7 : P ≤ P ^ 2 := by nlinarith
        have h8 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul h7 h8 (by norm_num) (by positivity),
          mul_le_mul_of_nonneg_right h7 (sq_nonneg (n : ℝ))]
      have k1 := hb0 i (c := 3) (by norm_num) le_rfl
      have k2 := hb0 i (c := 1) (by norm_num) (by norm_num)
      have k3 := hb1 i (c := 0) le_rfl (by norm_num)
      have k4 := hb1 i (c := 2) (by norm_num) (by norm_num)
      rw [thirdDifference, e0, e1]
      linarith
  -- the series
  have hgeo : HasSum (fun i : ℕ => (1 / 2 : ℝ) ^ (i + 1)) 1 := by
    have := hasSum_geometric_two.mul_left (1 / 2 : ℝ)
    simpa [pow_succ, mul_comm] using this
  have hsum : ∀ {c : ℝ}, 0 ≤ c → c ≤ 3 →
      Summable fun i => (1 / 2 : ℝ) ^ (i + 1) * φ (N i) (c * s) := fun {c} hc hc3 =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (hb0 i hc hc3))
      (fun i => mul_le_of_le_one_right (by positivity)
        ((hb1 i hc hc3).trans (gapValue_le_one _))) hgeo.summable
  have s0 := hsum (c := 0) le_rfl (by norm_num)
  have s1 := hsum (c := 1) (by norm_num) (by norm_num)
  have s2 := hsum (c := 2) (by norm_num) (by norm_num)
  have s3 := hsum (c := 3) (by norm_num) le_rfl
  rw [zero_mul] at s0
  rw [one_mul] at s1
  have hT : HasSum (fun i => (1 / 2 : ℝ) ^ (i + 1) * thirdDifference (φ (N i)) s)
      (thirdDifference (fun t => ∑' j, (1 / 2 : ℝ) ^ (j + 1) * φ (N j) t) s) := by
    have h5 := ((s3.hasSum.sub (s2.hasSum.mul_left 3)).add (s1.hasSum.mul_left 3)).sub s0.hasSum
    refine h5.congr_fun fun i => ?_
    unfold thirdDifference
    ring
  have hqj : (1 / 2 : ℝ) ^ (j + 1 + 1) = q := by rw [hq, hP, one_div_pow]
  have hB : HasSum (fun i => (1 / 2 : ℝ) ^ (i + 1) *
      (-(S (N j) * s ^ 3) - q * v / 50 + (if i = j + 1 then v / 16 else 0)))
      (1 * (-(S (N j) * s ^ 3) - q * v / 50) + q * (v / 16)) := by
    simp_rw [mul_add]
    refine (hgeo.mul_right _).add ?_
    rw [← hqj]
    refine (hasSum_ite_eq (j + 1) ((1 / 2 : ℝ) ^ (j + 1 + 1) * (v / 16))).congr_fun fun i => ?_
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  have hfin := hasSum_le (fun i => mul_le_mul_of_nonneg_left (hlow i) (by positivity)) hB hT
  have hDs := (abs_le.1 (hD s hspos (hslt hε (by linarith)))).2
  have hkey : q * v / 25 ≤ (S (N j) + D) * s ^ 3 := by nlinarith [mul_pos hqpos hvpos]
  have hv5 : 1 / (5 * (n : ℝ) ^ 2) ≤ v := by
    rw [hv, gapValue]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  have h9 : q / (125 * (n : ℝ) ^ 2) ≤ (S (N j) + D) * (29791 / (n : ℝ) ^ 3) := by
    calc q / (125 * (n : ℝ) ^ 2) = q * (1 / (5 * (n : ℝ) ^ 2)) / 25 := by field_simp; norm_num
      _ ≤ q * v / 25 := by gcongr
      _ ≤ _ := hkey
      _ = _ := by rw [hs, div_pow]; norm_num
  have h10 : (n : ℝ) ≤ P * 3723875 * (S (N j) + D) := by
    rw [hq, ← mul_div_assoc, div_div, div_le_div_iff₀ (by positivity) (by positivity)] at h9
    have h11 : (n : ℝ) ^ 2 * n ≤ (n : ℝ) ^ 2 * (P * 3723875 * (S (N j) + D)) := by
      nlinarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have h12 : P * 3723875 * (S (N j) + D) < P * 3723875 * (S (N j) + (j + 1)) := by
    gcongr
    linarith
  linarith
