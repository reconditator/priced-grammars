/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealUnionBound

/-!
# Bounds for products of numbers in `[0, 1]`: strict union bound, segment, superlinearity

For numbers in `[0, 1]` and a finitely supported multiplicity `b : ι →₀ ℕ`, this module gives
bounds on `Π_i t i ^ b i` that complement the union bound
`1 ≤ Π_i t i ^ b i + Σ_i b i · (1 − t i)` (`Finsupp.one_le_prod_pow_add_tsum`):
* it is strict as soon as `b` counts at least two indices, all with `t i < 1`;
* the union bound for two functions: `Π x ^ b + Π y ^ b − 1 ≤ Π (x + y − 1) ^ b`;
* convexity along the segment from the all-ones point:
  `Π_i ((1 − c) + c · y i) ^ b i ≤ (1 − c) + c · Π_i y i ^ b i` for `c ≤ 1`;
* superlinearity beyond a pair `r ≤ g`: with `z = g + ε (g − r)`,
  `(1 + ε) Π g ^ b ≤ Π z ^ b + ε Π r ^ b`;
* continuity of the product along decreasing sequences.

## Main results

* `Finsupp.one_lt_prod_pow_add_tsum` — `1 < Π_i t i ^ b i + Σ' i, b i · (1 − t i)` when
  `t ≤ 1`, `t i < 1` on the support of `b` and the total multiplicity of `b` is at least two.
* `Finsupp.prod_pow_add_tsub_one_le` — for `x, y ≤ 1`,
  `Π x ^ b + Π y ^ b − 1 ≤ Π (x + y − 1) ^ b` (truncated subtractions).
* `Finsupp.prod_pow_segment_le` — `Π_i ((1 − c) + c · y i) ^ b i ≤ (1 − c) + c · Π_i y i ^ b i`
  for `c ≤ 1`, `y ≤ 1`.
* `Finsupp.prod_pow_superlinear` — for `r ≤ g ≤ 1`, `ε ≤ 1` and `z = g + ε (g − r)`,
  `(1 + ε) Π g ^ b ≤ Π z ^ b + ε Π r ^ b`.
* `Finsupp.prod_pow_iInf_of_antitone` — a finite product of powers commutes with the infimum
  of an antitone sequence of functions with values at most one.

## Modeling decisions

* Values live in `[0, ∞]` and are at most one, so `1 − a` is the exact complement and a
  truncated subtraction `x + y − 1` is the positive part; the two-factor inequalities are
  checked on the real numbers after lifting.

## Scope

* Only these inequalities are given; no equality case is characterised, and every bound needs
  its factors at most one (the superlinear bound only finiteness of the factors in its two-factor
  form `ENNReal.superlinear_mul`).

## Tags

union bound, product, convexity, segment, superlinear, ENNReal
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-- Two factors below one: `P < t · P + (1 − t)` for `t < 1`, `P < 1`. -/
theorem lt_mul_add_tsub {t P : ℝ≥0∞} (ht : t < 1) (hP : P < 1) : P < t * P + (1 - t) := by
  lift t to ℝ≥0 using ne_top_of_lt ht
  lift P to ℝ≥0 using ne_top_of_lt hP
  have ht' : t < 1 := by exact_mod_cast ht
  have hP' : P < 1 := by exact_mod_cast hP
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_sub ht'.le, NNReal.coe_one]
  have h1 : (t : ℝ) < 1 := by exact_mod_cast ht'
  have h2 : (P : ℝ) < 1 := by exact_mod_cast hP'
  nlinarith [_root_.mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- The segment bound for two factors: for `c, P, x ≤ 1`,
`((1 − c) + c · P) · ((1 − c) + c · x) ≤ (1 − c) + c · (P · x)`. -/
theorem segment_mul_le {c P x : ℝ≥0∞} (hc : c ≤ 1) (hP : P ≤ 1) (hx : x ≤ 1) :
    ((1 - c) + c * P) * ((1 - c) + c * x) ≤ (1 - c) + c * (P * x) := by
  lift c to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hc
  lift P to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hP
  lift x to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hx
  have hc' : c ≤ 1 := by exact_mod_cast hc
  have hP' : (P : ℝ) ≤ 1 := by exact_mod_cast hP
  have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
  rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
  simp only [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
    NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hc', NNReal.coe_one]
  have hc'' : (c : ℝ) ≤ 1 := by exact_mod_cast hc'
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_nonneg (mul_nonneg hc0 (sub_nonneg.2 hc'')) (mul_nonneg (sub_nonneg.2 hP')
    (sub_nonneg.2 hx'))]

/-- The segment bound for a power: `((1 − c) + c · y) ^ k ≤ (1 − c) + c · y ^ k` for
`c, y ≤ 1`. -/
theorem segment_pow_le {c y : ℝ≥0∞} (hc : c ≤ 1) (hy : y ≤ 1) (k : ℕ) :
    ((1 - c) + c * y) ^ k ≤ (1 - c) + c * y ^ k := by
  induction k with
  | zero => simp [tsub_add_cancel_of_le hc]
  | succ k ih =>
    calc ((1 - c) + c * y) ^ (k + 1) = ((1 - c) + c * y) ^ k * ((1 - c) + c * y) := pow_succ _ _
      _ ≤ ((1 - c) + c * y ^ k) * ((1 - c) + c * y) := mul_le_mul' ih le_rfl
      _ ≤ (1 - c) + c * (y ^ k * y) := segment_mul_le hc (pow_le_one₀ zero_le hy) hy
      _ = (1 - c) + c * y ^ (k + 1) := by rw [pow_succ]

/-- **Superlinearity beyond the segment, for two factors**: if `A₀ ≤ A₁`, `B₀ ≤ B₁` and
`(1 + ε) A₁ ≤ A_ε + ε A₀`, `(1 + ε) B₁ ≤ B_ε + ε B₀` (all finite), then
`(1 + ε) A₁ B₁ ≤ A_ε B_ε + ε A₀ B₀`. -/
theorem superlinear_mul {ε A₀ A₁ Aε B₀ B₁ Bε : ℝ≥0∞} (hε : ε ≠ ⊤) (hA₁ : A₁ ≠ ⊤)
    (hAε : Aε ≠ ⊤) (hB₁ : B₁ ≠ ⊤) (hBε : Bε ≠ ⊤) (hA : A₀ ≤ A₁) (hB : B₀ ≤ B₁)
    (hA' : (1 + ε) * A₁ ≤ Aε + ε * A₀) (hB' : (1 + ε) * B₁ ≤ Bε + ε * B₀) :
    (1 + ε) * (A₁ * B₁) ≤ Aε * Bε + ε * (A₀ * B₀) := by
  have hA₀ : A₀ ≠ ⊤ := ne_top_of_le_ne_top hA₁ hA
  have hB₀ : B₀ ≠ ⊤ := ne_top_of_le_ne_top hB₁ hB
  lift ε to ℝ≥0 using hε
  lift A₀ to ℝ≥0 using hA₀
  lift A₁ to ℝ≥0 using hA₁
  lift Aε to ℝ≥0 using hAε
  lift B₀ to ℝ≥0 using hB₀
  lift B₁ to ℝ≥0 using hB₁
  lift Bε to ℝ≥0 using hBε
  simp only [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one] at hA hB hA' hB' ⊢
  have e0 : (0 : ℝ) ≤ ε := ε.2
  have a0 : (0 : ℝ) ≤ A₀ := A₀.2
  have b0 : (0 : ℝ) ≤ B₀ := B₀.2
  have b1 : (0 : ℝ) ≤ B₁ := B₁.2
  have hX : (0 : ℝ) ≤ (A₁ : ℝ) + ε * (A₁ - A₀) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 (show (A₁ : ℝ) + ε * (A₁ - A₀) ≤ Aε by linarith))
      (show (0 : ℝ) ≤ Bε by exact Bε.2),
    mul_nonneg hX (sub_nonneg.2 (show (B₁ : ℝ) + ε * (B₁ - B₀) ≤ Bε by linarith)),
    mul_nonneg e0 (mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)),
    mul_nonneg (mul_nonneg e0 e0) (mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB))]

/-- Superlinearity beyond the segment, for a power: for `r ≤ g ≤ 1` and `ε ≤ 1`,
`(1 + ε) g ^ k ≤ (g + ε (g − r)) ^ k + ε r ^ k`. -/
theorem superlinear_pow {ε r g : ℝ≥0∞} (hε : ε ≤ 1) (hrg : r ≤ g) (hg : g ≤ 1) (k : ℕ) :
    (1 + ε) * g ^ k ≤ (g + ε * (g - r)) ^ k + ε * r ^ k := by
  have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hε
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top one_ne_top hg
  have hzt : g + ε * (g - r) ≠ ⊤ :=
    add_ne_top.2 ⟨hgt, mul_ne_top hεt (ne_top_of_le_ne_top hgt tsub_le_self)⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ]
    refine superlinear_mul hεt (pow_ne_top hgt) (pow_ne_top hzt) hgt hzt
      (pow_le_pow_left' hrg k) hrg ih ?_
    rw [add_assoc, ← mul_add, tsub_add_cancel_of_le hrg, add_mul, one_mul]

/-- **A union bound for two factors**: for `X, Y, a, b ≤ 1`,
`X a + Y b − 1 ≤ (X + Y − 1)(a + b − 1)` (truncated subtractions). -/
theorem mul_add_mul_tsub_one_le {X Y a b : ℝ≥0∞} (hX : X ≤ 1) (hY : Y ≤ 1) (ha : a ≤ 1)
    (hb : b ≤ 1) : X * a + Y * b - 1 ≤ (X + Y - 1) * (a + b - 1) := by
  by_cases hXY : X + Y ≤ 1
  · refine (tsub_eq_zero_of_le ?_).trans_le zero_le
    exact (add_le_add (mul_le_of_le_one_right' ha) (mul_le_of_le_one_right' hb)).trans hXY
  by_cases hab : a + b ≤ 1
  · refine (tsub_eq_zero_of_le ?_).trans_le zero_le
    exact (add_le_add (mul_le_of_le_one_left' hX) (mul_le_of_le_one_left' hY)).trans hab
  rw [not_le] at hXY hab
  lift X to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hX
  lift Y to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hY
  lift a to ℝ≥0 using ne_top_of_le_ne_top one_ne_top ha
  lift b to ℝ≥0 using ne_top_of_le_ne_top one_ne_top hb
  rw [← ENNReal.coe_add] at hXY hab
  rw [← ENNReal.coe_one, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_sub,
    ← ENNReal.coe_sub, ← ENNReal.coe_mul] at *
  refine tsub_le_iff_right.2 ?_
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  have hXY' : (1 : ℝ≥0) ≤ X + Y := by exact_mod_cast hXY.le
  have hab' : (1 : ℝ≥0) ≤ a + b := by exact_mod_cast hab.le
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hXY', NNReal.coe_sub hab',
    NNReal.coe_one]
  have hX' : (X : ℝ) ≤ 1 := by exact_mod_cast hX
  have hY' : (Y : ℝ) ≤ 1 := by exact_mod_cast hY
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ 1 := by exact_mod_cast hb
  nlinarith [mul_nonneg (sub_nonneg.2 hX') (sub_nonneg.2 hb'),
    mul_nonneg (sub_nonneg.2 hY') (sub_nonneg.2 ha')]

end ENNReal

namespace Finsupp

variable {ι : Type*}

/-- **The segment bound for a product**: for `c ≤ 1` and `y ≤ 1`,
`Π_i ((1 − c) + c · y i) ^ b i ≤ (1 − c) + c · Π_i y i ^ b i`. -/
theorem prod_pow_segment_le (b : ι →₀ ℕ) {y : ι → ℝ≥0∞} (hy : y ≤ 1) {c : ℝ≥0∞} (hc : c ≤ 1) :
    (b.prod fun i k => ((1 - c) + c * y i) ^ k) ≤ (1 - c) + c * b.prod fun i k => y i ^ k := by
  classical
  simp only [Finsupp.prod]
  induction b.support using Finset.induction_on with
  | empty => simp [tsub_add_cancel_of_le hc]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    calc ((1 - c) + c * y a) ^ b a * ∏ i ∈ s, ((1 - c) + c * y i) ^ b i
        ≤ ((1 - c) + c * y a ^ b a) * ((1 - c) + c * ∏ i ∈ s, y i ^ b i) :=
          mul_le_mul' (ENNReal.segment_pow_le hc (hy a) _) ih
      _ ≤ (1 - c) + c * (y a ^ b a * ∏ i ∈ s, y i ^ b i) :=
          ENNReal.segment_mul_le hc (pow_le_one₀ zero_le (hy a))
            (Finset.prod_le_one' fun i _ => pow_le_one₀ zero_le (hy i))

/-- **The strict union bound**: if `t ≤ 1`, `t i < 1` at every index counted by `b`, and `b` counts
at least two indices (with multiplicity), then `1 < Π_i t i ^ b i + Σ' i, b i · (1 − t i)`. -/
theorem one_lt_prod_pow_add_tsum (b : ι →₀ ℕ) {t : ι → ℝ≥0∞} (ht : t ≤ 1)
    (hdeg : 2 ≤ b.degree) (hlt : ∀ i ∈ b.support, t i < 1) :
    1 < (b.prod fun i k => t i ^ k) + ∑' i, (b i : ℝ≥0∞) * (1 - t i) := by
  classical
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hdeg
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.2 hb0
  set b' := b - Finsupp.single i₁ 1 with hb'def
  have hb : b = b' + Finsupp.single i₁ 1 := by
    ext i
    simp only [hb'def, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases h : i = i₁
    · subst h
      have : 1 ≤ b i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi₁)
      simp only [Finsupp.single_eq_same]
      omega
    · simp [Finsupp.single_eq_of_ne h]
  have hdeg' : 1 ≤ b'.degree := by
    have h := congrArg Finsupp.degree hb
    rw [map_add, Finsupp.degree_single] at h
    omega
  have hb'0 : b' ≠ 0 := by
    rintro h
    rw [h] at hdeg'
    simp at hdeg'
  obtain ⟨i₂, hi₂⟩ := Finsupp.support_nonempty_iff.2 hb'0
  have hsub : ∀ i ∈ b'.support, i ∈ b.support := fun i hi => by
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [hb, Finsupp.add_apply]
    omega
  set P := b'.prod fun i k => t i ^ k with hPdef
  set Sm := ∑' i, (b' i : ℝ≥0∞) * (1 - t i) with hSmdef
  have hprod : (b.prod fun i k => t i ^ k) = P * t i₁ := by
    rw [hb, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    congr 1
    simp [Finsupp.prod_single_index]
  have hsum : ∑' i, (b i : ℝ≥0∞) * (1 - t i) = Sm + (1 - t i₁) := by
    have hterm : ∀ i, (b i : ℝ≥0∞) * (1 - t i) =
        (b' i : ℝ≥0∞) * (1 - t i) + if i = i₁ then (1 - t i₁ : ℝ≥0∞) else 0 := fun i => by
      rw [hb, Finsupp.add_apply, Nat.cast_add, add_mul]
      by_cases h : i = i₁
      · subst h
        simp
      · simp [Finsupp.single_eq_of_ne h, h]
    rw [tsum_congr hterm, ENNReal.tsum_add, tsum_ite_eq]
  have hP : P < 1 := by
    rw [hPdef, Finsupp.prod, ← Finset.mul_prod_erase _ _ hi₂]
    calc t i₂ ^ b' i₂ * ∏ i ∈ b'.support.erase i₂, t i ^ b' i ≤ t i₂ ^ b' i₂ :=
          mul_le_of_le_one_right' (Finset.prod_le_one' fun i _ => pow_le_one₀ zero_le (ht i))
      _ < 1 := pow_lt_one₀ zero_le (hlt i₂ (hsub i₂ hi₂)) (Finsupp.mem_support_iff.1 hi₂)
  have hkey := ENNReal.lt_mul_add_tsub (hlt i₁ hi₁) hP
  have h1 := one_le_prod_pow_add_tsum b' ht
  rw [hprod, hsum]
  by_cases htop : Sm = ⊤
  · rw [htop]
    simp
  calc (1 : ℝ≥0∞) ≤ P + Sm := h1
    _ < t i₁ * P + (1 - t i₁) + Sm := ENNReal.add_lt_add_right htop hkey
    _ = P * t i₁ + (Sm + (1 - t i₁)) := by ring

/-- **Superlinearity beyond the segment, for a product**: for `r ≤ g ≤ 1` and `ε ≤ 1`, with
`z i = g i + ε (g i − r i)`, `(1 + ε) Π_i g i ^ b i ≤ Π_i z i ^ b i + ε Π_i r i ^ b i`. -/
theorem prod_pow_superlinear (b : ι →₀ ℕ) {r g : ι → ℝ≥0∞} (hrg : r ≤ g) (hg : g ≤ 1)
    {ε : ℝ≥0∞} (hε : ε ≤ 1) :
    (1 + ε) * (b.prod fun i k => g i ^ k) ≤
      (b.prod fun i k => (g i + ε * (g i - r i)) ^ k) + ε * b.prod fun i k => r i ^ k := by
  classical
  have hεt : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have hgt : ∀ i, g i ≠ ⊤ := fun i => ne_top_of_le_ne_top ENNReal.one_ne_top (hg i)
  have hzt : ∀ i, g i + ε * (g i - r i) ≠ ⊤ := fun i => ENNReal.add_ne_top.2
    ⟨hgt i, ENNReal.mul_ne_top hεt (ne_top_of_le_ne_top (hgt i) tsub_le_self)⟩
  simp only [Finsupp.prod]
  induction b.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ENNReal.superlinear_mul hεt (ENNReal.pow_ne_top (hgt a)) (ENNReal.pow_ne_top (hzt a))
      (ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top (hgt i))
      (ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top (hzt i))
      (pow_le_pow_left' (hrg a) _) (Finset.prod_le_prod' fun i _ => pow_le_pow_left' (hrg i) _)
      (ENNReal.superlinear_pow hε (hrg a) (hg a) _) ih

/-- **A union bound for products**: for `x, y ≤ 1`,
`Π_i x i ^ b i + Π_i y i ^ b i − 1 ≤ Π_i (x i + y i − 1) ^ b i` (truncated subtractions). -/
theorem prod_pow_add_tsub_one_le (b : ι →₀ ℕ) {x y : ι → ℝ≥0∞} (hx : x ≤ 1) (hy : y ≤ 1) :
    (b.prod fun i k => x i ^ k) + (b.prod fun i k => y i ^ k) - 1 ≤
      b.prod fun i k => (x i + y i - 1) ^ k := by
  classical
  have hpow : ∀ (i : ι) (k : ℕ), x i ^ k + y i ^ k - 1 ≤ (x i + y i - 1) ^ k := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ]
      exact (ENNReal.mul_add_mul_tsub_one_le (pow_le_one₀ zero_le (hx i))
        (pow_le_one₀ zero_le (hy i)) (hx i) (hy i)).trans (mul_le_mul' ih le_rfl)
  simp only [Finsupp.prod]
  induction b.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact (ENNReal.mul_add_mul_tsub_one_le (pow_le_one₀ zero_le (hx a))
      (pow_le_one₀ zero_le (hy a)) (Finset.prod_le_one' fun i _ => pow_le_one₀ zero_le (hx i))
      (Finset.prod_le_one' fun i _ => pow_le_one₀ zero_le (hy i))).trans
      (mul_le_mul' (hpow a _) ih)

/-- A finite product of powers commutes with the infimum of an antitone sequence of functions with
values at most one. -/
theorem prod_pow_iInf_of_antitone (b : ι →₀ ℕ) {x : ℕ → ι → ℝ≥0∞} (hx : Antitone x)
    (h1 : ∀ n, x n ≤ 1) :
    (b.prod fun S k => (⨅ n, x n S) ^ k) = ⨅ n, b.prod fun S k => x n S ^ k := by
  have hanti : Antitone fun n => b.prod fun S k => x n S ^ k := fun m n hmn => by
    simp only [Finsupp.prod]
    exact Finset.prod_le_prod' fun S _ => pow_le_pow_left' (hx hmn S) _
  refine tendsto_nhds_unique ?_ (tendsto_atTop_iInf hanti)
  simp only [Finsupp.prod]
  refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun S _ => ?_) (fun S _ => ?_)
  · have hS : Antitone fun n => x n S := fun m n hmn => hx hmn S
    exact ENNReal.Tendsto.pow (tendsto_atTop_iInf hS)
  · exact ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((iInf_le (fun n => x n S) 0).trans (h1 0 S)))

end Finsupp
