/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapContract
public import PricedGrammars.Witness.ThreeSizesSweepWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.Classical.InformationTheory.BoundedDensityRatio
import PricedGrammars.Classical.InformationTheory.LogSumInequality
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Sweep.Ramp.GeometricClockStages
import PricedGrammars.Sweep.Ramp.RampRepeatStrength
import PricedGrammars.Sweep.Ramp.SizeCapNestingFinite
import PricedGrammars.Sweep.Ramp.StageLevelReadings

/-!
# The three-size grammars: the relative entropy falls when the frontier rises

On the grammar with one derivation of size `1`, one of size `2` and `L` of size `k + 3`, take a base
that all but forbids the first, splits the rest evenly between the second and the third size, and
spreads the third size evenly. Under a coarse tolerance stage `0` stops at the frontier `2`, where
the sizes `2` and `k + 3` share one factor. To thin the one derivation of size `2` it must thin the
long ones too, and sends the mass to the derivation the base all but forbids, at a high relative
entropy. At stage `1` no law with that tie meets the budget; the frontier rises, the long
derivations take the mass, and the relative entropy falls by more than `1`.

## Main results

* `ThreeSizesEntropyFallWitness.discreteRelEntropy_stageLaws_one_add_one_lt` — the statement above,
  at every ratio cap, for every `L ≥ 10⁶`, every `k ≥ 1` and every tolerance from some value on.

## Modeling decisions

* The argument is made on any outcomes of three sizes, and applied to the derivations.
* The base is given by its rows; it is, at every positive charge, the chart image of a share vector.

## Scope

* A hand-built family of grammars with one budget and coarse tolerances: a witness that, at positive
  finite strengths, the relative entropy of the stage laws can fall where the frontier rises. The
  tolerance from which it holds is not computed.

## Tags

witness, sweep, frontier, relative entropy, tolerance
-/

@[expose] public section

open MeasureTheory PricedGrammars.Occupancy PricedGrammars.Ramp ClassInvariantLaw

open scoped ENNReal NNReal

namespace PricedGrammars.ThreeSizesEntropyFallWitness

open ThreeSizesSweepWitness

/-! ### The relative entropy at stage `0` -/

/-- **Relative entropy at least `1.65`** between a two-point law of masses `q`, `1 − q` and one of
masses `p`, `1 − p`, where `0.07 ≤ q < 1` and `0 < p ≤ 10⁻¹²`. -/
lemma le_relEntropy_of_rare {q p : ℝ} (h0 : 7 / 100 ≤ q) (h1 : q < 1) (hp : 0 < p)
    (hp1 : p ≤ 1 / 10 ^ 12) :
    165 / 100 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have key : ∀ {x r c : ℝ}, 0 < x → 0 < r → 0 < c →
      x * Real.log c + x - r * c ≤ x * Real.log (x / r) := by
    intro x r c hx hr hc
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx (mul_pos hr hc))
    have h2 : x / r = c * (x / (r * c)) := by field_simp
    rw [h2, Real.log_mul hc.ne' (div_pos hx (mul_pos hr hc)).ne']
    have h3 := mul_le_mul_of_nonneg_left h1 hx.le
    have h4 : x * (1 - (x / (r * c))⁻¹) = x - r * c := by field_simp
    linarith
  have l2 := Real.log_two_gt_d9
  have k1 := key (x := q) (r := p) (c := 2 ^ 36) (by linarith) hp (by norm_num)
  have k2 := key (x := 1 - q) (r := 1 - p) (c := 93 / 100) (by linarith) (by linarith)
    (by norm_num)
  have e2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 93 / 100)
  rw [Real.log_pow] at k1
  push_cast at k1
  have m1 : q * (36 * (693 / 1000)) ≤ q * (36 * Real.log 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m2 := mul_le_mul_of_nonneg_left e2 (by linarith : 0 ≤ 1 - q)
  norm_num at m2 k1 hp1
  linarith

/-! ### Numbers -/

lemma expectedRepeats_zero_zero (x : ℝ) : expectedRepeats x 0 0 = 3 * x ^ 2 - x ^ 3 := by
  rw [expectedRepeats]; ring

/-- At positive masses `a`, `b`, `c` with `c ≤ 1`, `a + 2b = 1` and a positive number `L`: if the
expected repeats of three draws at mass `a`, at mass `b` and, `L` times, at mass `c` add up to at
most `0.54`, then `b` is at most `0.465`. At the tied law of stage `0`, `b` is the mass of the
outcome of size `2`. -/
lemma tied_mass_le {a b c L : ℝ} (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1)
    (hsum : a + 2 * b = 1)
    (h : expectedRepeats a 0 0 + expectedRepeats b 0 0 + L * expectedRepeats c 0 0 ≤ 54 / 100) :
    b ≤ 465 / 1000 := by
  have h1 := expectedRepeats_nonneg (a := a) (b := 0) (c := 0) ha.le (by linarith)
    le_rfl zero_le_one le_rfl zero_le_one
  have h3 := mul_nonneg hL.le (expectedRepeats_nonneg (a := c) (b := 0) (c := 0) hc.le hc1 le_rfl
    zero_le_one le_rfl zero_le_one)
  by_contra hcon
  have hcon := not_le.1 hcon
  have h4 : b ≤ 1 / 2 := by linarith
  have h2 : expectedRepeats b 0 0 ≤ 54 / 100 := by linarith
  rw [expectedRepeats_zero_zero] at h2
  nlinarith [mul_nonneg (sub_nonneg.2 hcon.le) (sub_nonneg.2 hcon.le),
    mul_nonneg (sq_nonneg b) (sub_nonneg.2 h4)]

/-- The law that leaves the rare outcome its base mass, keeps `(1 − p)/8` on the outcome of size `2`
and spreads the rest repeats at stage `1` strictly within the budget. Here `L ≥ 10⁶`,
`0 < p ≤ 10⁻⁶`, and the masses `a`, `b`, `c` of stage `0` at the sizes `1`, `2` and beyond are
positive with `a + 2b = 1`, `b = L·c` and expected repeats at most `0.54`. -/
lemma spread_expectedRepeats_lt {a b c L p : ℝ} (hL : 10 ^ 6 ≤ L) (hp0 : 0 < p)
    (hp1 : p ≤ 1 / 10 ^ 6)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + 2 * b = 1) (hbc : b = L * c)
    (h : expectedRepeats a 0 0 + expectedRepeats b 0 0 + L * expectedRepeats c 0 0 ≤ 54 / 100) :
    expectedRepeats a p 0 + expectedRepeats b ((1 - p) / 8) 0 +
      L * expectedRepeats c (7 * (1 - p) / (8 * L)) 0 <
      162 / 100 := by
  norm_num at hp1
  have hL0 : 0 < L := by linarith
  have hup : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      expectedRepeats a b 0 ≤ expectedRepeats a 0 0 + 6 * b := by
    intro a b ha ha1 hb hb1
    have e1 : (1 - b) ^ 6 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have e2 : 0 ≤ (1 - a) ^ 3 := pow_nonneg (by linarith) 3
    have e3 := mul_le_mul_of_nonneg_left e1 e2
    rw [expectedRepeats, expectedRepeats]
    norm_num
    linarith
  have h5 := hup (a := a) (b := p) ha.le (by linarith) hp0.le (by linarith)
  have h6 := hup (a := b) (b := (1 - p) / 8) hb.le (by linarith) (by linarith) (by linarith)
  have hq : 7 * (1 - p) / (8 * L) = 7 * (1 - p) / 8 / L := by field_simp
  rw [hq]
  set d := 7 * (1 - p) / 8 with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 7 / 8 := by rw [hd]; linarith
  have hcb : c = b / L := by rw [hbc]; field_simp
  rw [hcb] at h ⊢
  have hb1 : b / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have hdL : d / L ≤ 1 := by rw [div_le_one hL0]; linarith
  have h7 := (expectedRepeats_mem (a := b / L) (b := d / L) (c := 0) (by positivity) hb1
    (by positivity) hdL le_rfl zero_le_one).2
  have h8 : L * expectedRepeats (b / L) (d / L) 0 ≤ 1 / 100 := by
    refine (mul_le_mul_of_nonneg_left h7 hL0.le).trans ?_
    have e1 : L * (3 * (b / L) ^ 2 + 18 * (b / L) * (d / L) + 15 * (d / L) ^ 2 +
        48 * (b / L) * 0 + 96 * (d / L) * 0 + 120 * 0 ^ 2) =
          (3 * b ^ 2 + 18 * (b * d) + 15 * d ^ 2) / L := by
      field_simp; ring
    rw [e1, div_le_iff₀ hL0]
    have e2 : b ^ 2 ≤ 1 := by nlinarith
    have e3 : d ^ 2 ≤ 1 := by nlinarith
    have e4 : b * d ≤ 1 := by nlinarith
    norm_num at hL
    linarith
  have h9 : 0 ≤ L * expectedRepeats (b / L) 0 0 := mul_nonneg hL0.le
    (expectedRepeats_nonneg (by positivity) hb1 le_rfl zero_le_one le_rfl zero_le_one)
  linarith

/-! ### The two stages -/

section Stages

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T] {sz : T → ℕ}
  {L s : ℕ}

/-- **The base masses** `p`, `(1 − p)/2` and `(1 − p)/(2L)` at the sizes `1`, `2` and beyond; the
third is taken at every size but `1` and `2`, and is `0` at `L = 0`. -/
noncomputable def baseMass (L : ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then p else if n = 2 then (1 - p) / 2 else (1 - p) / (2 * L)

lemma baseMass_one (L : ℕ) (p : ℝ) : baseMass L p 1 = p := if_pos rfl

lemma baseMass_two (L : ℕ) (p : ℝ) : baseMass L p 2 = (1 - p) / 2 := by
  rw [baseMass, if_neg (by norm_num), if_pos rfl]

lemma baseMass_of_three_le (p : ℝ) (hs : 3 ≤ s) : baseMass L p s = (1 - p) / (2 * L) := by
  rw [baseMass, if_neg (by omega), if_neg (by omega)]

lemma baseMass_pos {p : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    0 < baseMass L p n := by
  have h1 : 0 < 1 - p := by linarith
  have h2 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [baseMass]
  split_ifs <;> positivity

/-- **A member is tied at the sizes `2` and `s`**: at a level `J ≤ 2` it gives each outcome a
positive mass depending on its size alone, and the outcome of size `2` has the mass of all the long
ones together. Here there is one outcome of size `1`, one of size `2` and `L` of size `s ≥ 3`, and
the base has the masses `baseMass L p` with `0 < p < 1` and `L > 0`. -/
lemma exists_tied_mass (h : IsThreeSize sz 1 1 L s) (hL : 0 < L) (P : ProbabilityMeasure T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = baseMass L p (sz τ)) {J : ℕ} (hJ : J ≤ 2)
    {Q : Measure T} [IsProbabilityMeasure Q]
    (hQ : IsMember (P : Measure T) (truncatedSize sz J) Q) :
    ∃ v : ℕ → ℝ, (∀ n, 0 < v n) ∧ (∀ τ, (Q {τ}).toReal = v (sz τ)) ∧ v 2 = L * v s ∧
      v 1 + 2 * v 2 = 1 ∧ v s ≤ 1 := by
  obtain ⟨v, hv0, hv, hv2⟩ := h.exists_mass (P : Measure T) (baseMass_pos hL hp0 hp1) hP hQ
  have h1 := hv2 hJ
  rw [baseMass_two, baseMass_of_three_le p h.three_le] at h1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 : v 2 = L * v s := by
    have h3 : (1 - p) ≠ 0 := by linarith
    field_simp at h1
    linarith
  have h3 := h.sum_mass Q hv
  push_cast at h3
  have h4 := hv0 1
  have h5 := hv0 s
  refine ⟨v, hv0, hv, h2, by linarith, by nlinarith⟩

/-- **A member at the level `2`, with masses by size, meets stage `0`'s budget strictly.** Here
there is one outcome of size `1`, one of size `2` and `L` of size `s ≥ 3`, and the base has the
masses `baseMass L p` with `0 < p < 1` and `L ≥ 10⁶`. -/
lemma exists_tied_lt (h : IsThreeSize sz 1 1 L s) (hL : 10 ^ 6 ≤ L) (P : ProbabilityMeasure T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = baseMass L p (sz τ)) :
    ∃ Q : Measure T, IsProbabilityMeasure Q ∧
      IsMember (P : Measure T) (truncatedSize sz ((2 : ℕ) : ℕ∞)) Q ∧
      ∃ v : ℕ → ℝ, (∀ τ, (Q {τ}).toReal = v (sz τ)) ∧
        expectedRepeats (v 1) 0 0 + expectedRepeats (v 2) 0 0 +
          L * expectedRepeats (v s) 0 0 < 54 / 100 := by
  have hs3 := h.three_le
  have hLr : (1000000 : ℝ) ≤ L := by exact_mod_cast (by simpa using hL : 1000000 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hp' : (1 - p) ≠ 0 := by linarith
  set f : ℕ → ℝ := fun n => if n ≤ 1 then 18 / 100 / p else 82 / 100 / (1 - p) with hf
  have e1 : baseMass L p 1 * f 1 = 18 / 100 := by
    simp only [hf]; rw [if_pos le_rfl, baseMass_one]; field_simp
  have e2 : baseMass L p 2 * f 2 = 41 / 100 := by
    simp only [hf]; rw [if_neg (by norm_num), baseMass_two]; field_simp; norm_num
  have e3 : baseMass L p s * f s = 41 / 100 / L := by
    simp only [hf]; rw [if_neg (by omega), baseMass_of_three_le p hs3]; field_simp; norm_num
  obtain ⟨Q, hQp, hQm, hQ⟩ := exists_isMember_truncatedSize_of_hasSum (P : Measure T) sz 2
    (f := f) (fun n => by
      have : 0 < 1 - p := by linarith
      simp only [hf]
      split_ifs <;> positivity)
    (fun n hn => by simp only [hf]; rw [if_neg (by omega), if_neg (by omega)])
    (by
      have h1 := hasSum_fintype fun τ => ((P : Measure T) {τ}).toReal * f (sz τ)
      rw [Finset.sum_congr rfl fun τ _ => by rw [hP τ],
        h.sum_eq fun n => baseMass L p n * f n, e1, e2, e3] at h1
      convert h1 using 1
      push_cast
      field_simp
      norm_num)
  refine ⟨Q, hQp, hQm, fun n => baseMass L p n * f n, fun τ => by rw [hQ, hP], ?_⟩
  simp only [e1, e2, e3]
  have h4 : (L : ℝ) * expectedRepeats (41 / 100 / L) 0 0 ≤ 1 / 1000 := by
    rw [expectedRepeats_zero_zero]
    have e4 : (0 : ℝ) ≤ (41 / 100 / L) ^ 3 := by positivity
    have e5 : (L : ℝ) * (3 * (41 / 100 / L) ^ 2) = 3 * (41 / 100) ^ 2 / L := by field_simp
    have e6 : (3 : ℝ) * (41 / 100) ^ 2 / L ≤ 1 / 1000 := by
      rw [div_le_iff₀ hL0]; norm_num; linarith
    nlinarith [mul_nonneg hL0.le e4]
  have h1 : expectedRepeats (18 / 100) 0 0 + expectedRepeats (41 / 100) 0 0 ≤ 527 / 1000 := by
    norm_num [expectedRepeats]
  linarith

/-- **The law spread over the long outcomes has relative entropy at most `0.6`.** It has the masses
`p`, `(1 − p)/8` and `7(1 − p)/(8L)` at the three sizes. Here there is one outcome of size `1`, one
of size `2` and `L` of size `s ≥ 3`, and the base has the masses `baseMass L p` with `0 < p < 1` and
`L > 0`. -/
lemma relEntropy_spread_le (h : IsThreeSize sz 1 1 L s) (hL : 0 < L) (P : ProbabilityMeasure T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = baseMass L p (sz τ)) (Q : Measure T)
    [IsProbabilityMeasure Q] (hQ : ∀ τ, (Q {τ}).toReal =
      if sz τ = 1 then p else if sz τ = 2 then (1 - p) / 8 else 7 * (1 - p) / (8 * L)) :
    InformationTheory.discreteRelEntropy Q (P : Measure T) ≤ ENNReal.ofReal (6 / 10) := by
  have hs3 := h.three_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  refine InformationTheory.discreteRelEntropy_le_of_le_mul_exp (P : Measure T) Q fun τ => ?_
  have hexp : (7 / 4 : ℝ) ≤ Real.exp (6 / 10) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 10)
    norm_num at this ⊢
    linarith
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (measure_ne_top _ _))).1 ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hP τ, hQ τ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hexp (baseMass_pos hL hp0 hp1 _).le)
  rcases h.cases τ with h' | h' | h' <;> rw [h']
  · rw [if_pos rfl, baseMass_one]; linarith
  · rw [if_neg (by norm_num), if_pos rfl, baseMass_two]; linarith
  · rw [if_neg (by omega), if_neg (by omega), baseMass_of_three_le p hs3]
    refine le_of_eq ?_
    field_simp
    ring

/-- **The tied law of stage `0` has relative entropy at least `1.65`.** Here there is one outcome of
size `1`, one of size `2` and `L` of size `s ≥ 3`, and the base has the masses `baseMass L p` with
`0 < p ≤ 10⁻¹²` and `L > 0`; the tied law has positive masses `u` by size with `u 2 = L·u s`,
`u 1 + 2·u 2 = 1` and `u 2 ≤ 0.465`. -/
lemma le_relEntropy_tied (h : IsThreeSize sz 1 1 L s) (hL : 0 < L) (P : ProbabilityMeasure T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 10 ^ 12)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = baseMass L p (sz τ)) (Q : Measure T)
    [IsProbabilityMeasure Q] {u : ℕ → ℝ} (hu0 : ∀ n, 0 < u n)
    (hu : ∀ τ, (Q {τ}).toReal = u (sz τ)) (hu2 : u 2 = L * u s) (husum : u 1 + 2 * u 2 = 1)
    (hu2le : u 2 ≤ 465 / 1000) :
    InformationTheory.discreteRelEntropy Q (P : Measure T) ≠ ⊤ ∧ 165 / 100 ≤
      (InformationTheory.discreteRelEntropy Q (P : Measure T)).toReal := by
  have hp1' : p < 1 := hp1.trans_lt (by norm_num)
  have hP0 : ∀ τ, (P : Measure T) {τ} ≠ 0 := fun τ h0 => by
    have := hP τ
    rw [h0, ENNReal.toReal_zero] at this
    exact (baseMass_pos hL hp0 hp1' _).ne this
  have hne0 := InformationTheory.discreteRelEntropy_ne_top_of_finite (P : Measure T) hP0 Q
  refine ⟨hne0, ?_⟩
  have h1 := (InformationTheory.toReal_discreteRelEntropy_eq_tsum _ _ hne0).2
  rw [h1, tsum_fintype, Finset.sum_congr rfl fun τ _ => by rw [hu τ, hP τ],
    h.sum_eq fun n => u n * Real.log (u n / baseMass L p n), baseMass_one, baseMass_two,
    baseMass_of_three_le p h.three_le]
  have h2 := le_relEntropy_of_rare (q := u 1) (p := p) (by linarith) (by linarith [hu0 2]) hp0
    hp1
  have e1 : u 2 / ((1 - p) / 2) = (1 - u 1) / (1 - p) := by
    rw [div_div_eq_mul_div]; congr 1; linarith
  have e2 : u s / ((1 - p) / (2 * L)) = (1 - u 1) / (1 - p) := by
    rw [div_div_eq_mul_div]; congr 1; linarith
  rw [e1, e2]
  have e3 : u 1 * Real.log (u 1 / p) + (1 - u 1) * Real.log ((1 - u 1) / (1 - p)) =
      ((1 : ℕ) : ℝ) * (u 1 * Real.log (u 1 / p)) +
        ((1 : ℕ) : ℝ) * (u 2 * Real.log ((1 - u 1) / (1 - p))) +
          L * (u s * Real.log ((1 - u 1) / (1 - p))) := by
    rw [← mul_assoc (L : ℝ), ← hu2]
    generalize Real.log ((1 - u 1) / (1 - p)) = X
    push_cast
    linear_combination -X * husum
  rw [← e3]
  exact h2

/-- **Two stages on three sizes: the relative entropy falls where the frontier rises.** From some
tolerance on, the strengths of the stages `0` and `1` are positive and finite, the frontier is `2`
at stage `0` and larger at stage `1`, and the relative entropy from the base falls by more than `1`.
Here there is one outcome of size `1` and base mass `0 < p ≤ 10⁻¹²`, one of size `2` and mass
`(1 − p)/2`, and `L ≥ 10⁶` of size `s ≥ 3` sharing the mass `(1 − p)/2` evenly; the stages run under
the exact measure, with the budget `9/50`, the geometric clock from `1` and any ratio cap. -/
theorem stages_entropy_fall (h : IsThreeSize sz 1 1 L s) (hL : 10 ^ 6 ≤ L)
    (P : ProbabilityMeasure T) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 10 ^ 12)
    (hP : ∀ τ, ((P : Measure T) {τ}).toReal = baseMass L p (sz τ))
    (C : CappedRamp.RatioCap.{0} T) {δ : ℝ} (hδ : δ = 9 / 50) {N : ℕ → ℕ}
    (hNdef : N = StageClock.geometricCheckpoints 1) :
    ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ η, η₀ ≤ η → ∀ law : ℕ → ProbabilityMeasure T,
      law = CappedRamp.stageLaws C P sz exactMeasure δ η N →
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 0 ≠ 0 ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 0 ≠ ⊤ ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 1 ≠ 0 ∧
      CappedRamp.stageStrength C P sz exactMeasure δ η N law 1 ≠ ⊤ ∧
      CappedRamp.stageFrontier C P sz exactMeasure δ η N law 0 = 2 ∧
      2 < CappedRamp.stageFrontier C P sz exactMeasure δ η N law 1 ∧
      InformationTheory.discreteRelEntropy (law 1 : Measure T) (P : Measure T) + 1 <
        InformationTheory.discreteRelEntropy (law 0 : Measure T) (P : Measure T) := by
  classical
  have hs3 := h.three_le
  have hLn : 0 < L := by omega
  have hLr : (10 ^ 6 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hLn
  have hp6 : p ≤ 1 / 10 ^ 6 := hp1.trans (by norm_num)
  have hp6' := hp6
  norm_num at hp6'
  have hp' : p < 1 := by linarith
  have hm0 := fun n => baseMass_pos hLn hp0 hp' n
  have hP0 : ∀ τ, (P : Measure T) {τ} ≠ 0 := fun τ h0 => by
    have := hP τ
    rw [h0, ENNReal.toReal_zero] at this
    exact (hm0 _).ne this
  have hsz1 : ∀ τ, 1 ≤ sz τ := fun τ => by rcases h.cases τ with h' | h' | h' <;> omega
  obtain ⟨hd0, hd1, -⟩ := StageClock.stageDrawCount_geometricCheckpoints_one
  rw [← hNdef] at hd0 hd1
  -- stage `0`, whose history is empty whatever the laws
  set F := StageClock.earlierStages N (fun _ => P) 0 with hFdef
  have hF0 : ∀ law : ℕ → ProbabilityMeasure T, StageClock.earlierStages N law 0 = F := fun law => by
    rw [hFdef]
    unfold StageClock.earlierStages
    congr 1
    funext i
    exact i.elim0
  have hFp := fun k (_ : k ∈ (StageClock.earlierStages N (fun _ => P) 0).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N (fun _ => P) 0 k
  rw [← hFdef] at hFp
  have hr0 : ∀ (Q : Measure T) [IsProbabilityMeasure Q] (v : ℕ → ℝ),
      (∀ τ, (Q {τ}).toReal = v (sz τ)) → 3 * exactMeasure.reading F Q 3 =
        expectedRepeats (v 1) 0 0 + expectedRepeats (v 2) 0 0 + L * expectedRepeats (v s) 0 0 := by
    intro Q _ v hv
    have := h.reading_zero (fun _ => P) Q hv
    rw [← hNdef, ← hFdef] at this
    push_cast at this
    linarith
  have hfin0 : leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ ≠ ⊤ := by
    obtain ⟨Q, hQp, hQm, v, hv, hlt⟩ := exists_tied_lt h hL P hp0 hp' hP
    refine leastStrength_ne_top_of_lt P sz _ exactMeasure hFp (by norm_num) hQm
      (InformationTheory.discreteRelEntropy_ne_top_of_finite _ hP0 Q) ?_
    have hr := hr0 Q v hv
    rw [hδ]
    linarith
  have ht0 : CappedRamp.sharpTailBound C P sz exactMeasure F 3
      (leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ).toNNReal 2 ≠ ⊤ :=
    CappedRamp.sharpTailBound_ne_top C fun i _ => i.elim0
  have hbase0 : ¬ exactMeasure.reading F (P : Measure T) 3 ≤ δ := by
    intro hle
    have h1 := tied_mass_le hL0 (hm0 1) (hm0 2) (hm0 s) (by
        rw [baseMass_of_three_le p hs3, div_le_one (by positivity)]; linarith) (by
        rw [baseMass_one, baseMass_two]; ring) (by
        rw [← hr0 (P : Measure T) _ hP]; rw [hδ] at hle; linarith)
    rw [baseMass_two] at h1
    linarith
  refine ⟨max 0 (CappedRamp.stageGap C P sz exactMeasure F 3
      (leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ).toNNReal 2
      (CappedRamp.sharpTailBound C P sz exactMeasure F 3
        (leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ).toNNReal 2).toReal),
    le_max_left _ _, fun η hη law hlaw => ?_⟩
  have hη0 : 0 ≤ η := (le_max_left _ _).trans hη
  have hgap := (le_max_right _ _).trans hη
  have hF := hF0 law
  have hopt0 := leastStrength_optimal P sz ((2 : ℕ) : ℕ∞) exactMeasure hFp (m := 3) (by norm_num)
    hfin0 rfl
  have hq0 : CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η F 3 2 :=
    ⟨by norm_num, ⟨_, hopt0.1, hopt0.2.1⟩, hfin0, ht0, hgap⟩
  have hJ0 : CappedRamp.stageFrontier C P sz exactMeasure δ η N law 0 = 2 := by
    unfold CappedRamp.stageFrontier
    rw [hd0, hF]
    refine CappedRamp.truncationLevel_eq_of_isQualifyingLevel _ _ _ _ _ _ _ _ _ hq0
      fun J hJ hq => ?_
    interval_cases J
    · exact absurd hq.1 (by norm_num)
    · obtain ⟨Q, hQ, hQδ⟩ := hq.2.1
      rw [eq_of_isMember_truncatedSize_one hsz1 hQ] at hQδ
      exact hbase0 hQδ
  have hE0 : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 0) (StageClock.stageDrawCount N (N (0 + 1)) 0) J := by
    rw [hd0, hF]; exact ⟨2, hq0⟩
  have hstr0 : CappedRamp.stageStrength C P sz exactMeasure δ η N law 0 =
      leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ := by
    unfold CappedRamp.stageStrength
    rw [hd0, hF, hJ0]
  have hlaw0 : law 0 = truncatedProjection P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3
      (leastStrength P sz ((2 : ℕ) : ℕ∞) exactMeasure F 3 δ).toNNReal := by
    have h1 := CappedRamp.stageLaws_eq_of_exists C P sz exactMeasure (δ := δ) (η := η) (N := N) 0
      (by rw [← hlaw]; exact hE0)
    rw [← hlaw, hd0, hF, hJ0, hstr0] at h1
    exact h1
  rw [← hlaw0] at hopt0
  -- the law of stage `0`
  obtain ⟨u, hu0, hu, hu2, husum, hus1⟩ := exists_tied_mass h hLn P hp0 hp' hP le_rfl hopt0.1
  have hread0 : expectedRepeats (u 1) 0 0 + expectedRepeats (u 2) 0 0 +
      L * expectedRepeats (u s) 0 0 ≤ 54 / 100 := by
    rw [← hr0 (law 0 : Measure T) u hu]
    have := hopt0.2.1
    rw [hδ] at this
    linarith
  have hu2le := tied_mass_le hL0 (hu0 1) (hu0 2) (hu0 s) hus1 husum hread0
  -- stage `1`
  have hF1 := fun i (_ : i ∈ (StageClock.earlierStages N law 1).stages) =>
    RepeatPenalty.isProbabilityMeasure_earlierStages_law N law 1 i
  have hr1 : ∀ (Q : Measure T) [IsProbabilityMeasure Q] (v : ℕ → ℝ),
      (∀ τ, (Q {τ}).toReal = v (sz τ)) →
        9 * exactMeasure.reading (StageClock.earlierStages N law 1) Q 6 =
          expectedRepeats (u 1) (v 1) 0 + expectedRepeats (u 2) (v 2) 0 +
            L * expectedRepeats (u s) (v s) 0 := by
    intro Q _ v hv
    have := h.reading_one law hu Q hv
    rw [← hNdef] at this
    push_cast at this
    linarith
  have hlow : ∀ J : ℕ, J ≤ 2 → ¬ IsBudgetAttainable (P : Measure T) sz J exactMeasure
      (StageClock.earlierStages N law 1) 6 δ := by
    rintro J hJ ⟨Q, hQ, hQδ⟩
    have hQp := hQ.isProbabilityMeasure
    obtain ⟨v, hv0, hv, hv2, hvsum, hvs⟩ := exists_tied_mass h hLn P hp0 hp' hP hJ hQ
    have h1 := hits_sub_one_le_expectedRepeats (a := u 1) (b := v 1) (c := 0) (by linarith [hu0 2])
      (by linarith [hv0 2]) zero_le_one
    have h2 := hits_sub_one_le_expectedRepeats (a := u 2) (b := v 2) (c := 0) (by linarith [hu0 1])
      (by linarith [hv0 1]) zero_le_one
    have h3 := mul_nonneg hL0.le (expectedRepeats_nonneg (a := u s) (b := v s) (c := 0) (hu0 s).le
        hus1
      (hv0 s).le hvs le_rfl zero_le_one)
    have h4 := hr1 Q v hv
    rw [hδ] at hQδ
    linarith [hv0 1]
  -- the law that spares the outcome of size `2` and spreads the rest over the long ones
  obtain ⟨Q, hQp, hQm, hQ⟩ := h.exists_isMember (P : Measure T) hm0 hP (a := p)
    (b := (1 - p) / 8) (c := 7 * (1 - p) / (8 * L)) hp0 (by linarith)
    (div_pos (by linarith) (by positivity)) (by push_cast; field_simp; ring)
  have hQlt : exactMeasure.reading (StageClock.earlierStages N law 1) Q 6 < δ := by
    have h4 := hr1 Q (fun n => if n = 1 then p else if n = 2 then (1 - p) / 8 else
      7 * (1 - p) / (8 * L)) hQ
    simp only [if_true, if_neg (show ¬ (2 : ℕ) = 1 by norm_num), if_neg (show ¬ s = 1 by omega),
      if_neg (show ¬ s = 2 by omega)] at h4
    have h5 := spread_expectedRepeats_lt hLr hp0 hp6 (hu0 1) (hu0 2) (hu0 s) husum hu2 hread0
    rw [hδ]
    linarith
  have hE1 : ∃ J, CappedRamp.IsQualifyingLevel C P sz exactMeasure δ η
      (StageClock.earlierStages N law 1) 6 J :=
    CappedRamp.exists_isQualifyingLevel_of_isMember_lt C P hP0 sz exactMeasure hF1
      (by norm_num) hη0 (hQm 3 le_rfl).of_truncatedSize hQlt
  set J₁ := CappedRamp.truncationLevel C P sz exactMeasure δ η
    (StageClock.earlierStages N law 1) 6 with hJ₁
  have hfr1 : CappedRamp.stageFrontier C P sz exactMeasure δ η N law 1 = J₁ := by
    unfold CappedRamp.stageFrontier
    rw [hd1]
  have hstr1 : CappedRamp.stageStrength C P sz exactMeasure δ η N law 1 =
      leastStrength P sz J₁ exactMeasure (StageClock.earlierStages N law 1) 6 δ := by
    unfold CappedRamp.stageStrength
    rw [hd1, hfr1]
  have hq1 := (CappedRamp.truncationLevel_spec C P sz exactMeasure δ η _ _ hE1).1
  rw [← hJ₁] at hq1
  have hJ1 : 2 < J₁ := by
    by_contra hcon
    exact hlow _ (not_lt.1 hcon) hq1.2.1
  have hlaw1 : law 1 = truncatedProjection P sz J₁ exactMeasure (StageClock.earlierStages N law 1) 6
      (leastStrength P sz J₁ exactMeasure (StageClock.earlierStages N law 1) 6 δ).toNNReal := by
    have h1 := CappedRamp.stageLaws_eq_of_exists C P sz exactMeasure (δ := δ) (η := η) (N := N) 1
      (by rw [← hlaw, hd1]; exact hE1)
    rw [← hlaw, hd1, hfr1, hstr1] at h1
    exact h1
  have hopt1 := leastStrength_optimal P sz J₁ exactMeasure hF1 (m := 6) (by norm_num)
    hq1.2.2.1 rfl
  rw [← hlaw1] at hopt1
  -- the two relative entropies
  have hK1 := ((hopt1.2.2 Q (hQm _ hJ1) hQlt.le).1).trans
    (relEntropy_spread_le h hLn P hp0 hp' hP Q hQ)
  obtain ⟨hne0, hK0⟩ := le_relEntropy_tied h hLn P hp0 hp1 hP (law 0 : Measure T) hu0 hu hu2 husum
    hu2le
  refine ⟨fun h0 => ?_, hstr0 ▸ hfin0, fun h0 => ?_, hstr1 ▸ hq1.2.2.1, hJ0, hfr1 ▸ hJ1, ?_⟩
  · rw [hstr0] at h0
    exact hbase0 ((leastStrength_eq_zero_iff P sz _ exactMeasure hFp (by norm_num)).1 h0)
  · rw [hstr1] at h0
    exact hlow 2 le_rfl ⟨P, isMember_self _ _,
      (leastStrength_eq_zero_iff P sz _ exactMeasure hF1 (by norm_num)).1 h0⟩
  · refine (add_le_add_left hK1 1).trans_lt ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hne0]
    linarith

end Stages

/-! ### The grammar -/

open Skeleton DerivationLaw

/-- **The relative entropy of the stage laws falls where the frontier rises**, on the grammars
`s → ⟨T⟩ | a`, `T → ⟨U⟩ | b`, `U → c₁⟨W⟩ᵏ | … | c_L⟨W⟩ᵏ`, `W → w` with `L ≥ 10⁶` and `k ≥ 1`, which
are productive with every rule reachable. Every proper law with the rows `(1 − p, p)` at `s`,
`0 < p ≤ 10⁻¹²`, `(1/2, 1/2)` at `T` and the even row at `U` is strictly positive, subcritical and,
at every positive charge, the chart image of a share vector. For the sweep from it, at every ratio
cap, under the exact measure, with the budget `9/50`, the geometric clock from `1` and every
tolerance from some value on: the strengths of the stages `0` and `1` are positive and finite, the
frontier is `2` at stage `0` and larger at stage `1`, and the relative entropy from the base falls
from stage `0` to stage `1` by more than `1`. -/
theorem discreteRelEntropy_stageLaws_one_add_one_lt (L k : ℕ) [NeZero L] (hL : 10 ^ 6 ≤ L)
    (hk : k ≠ 0) :
    (skeleton 1 1 L k).Productive ∧ (skeleton 1 1 L k).IsPreconditioned 0 ∧
    ∀ (p : ℝ), 0 < p → p ≤ 1 / 10 ^ 12 →
    ∀ (P : (skeleton 1 1 L k).ProdFun) (hPp : (skeleton 1 1 L k).IsProperLaw P),
      P 0 = ![1 - p, p] → P 1 = ![1 / 2, 1 / 2] → (∀ j, P 2 j = 1 / L) →
      (skeleton 1 1 L k).IsPositiveLaw P ∧ (skeleton 1 1 L k).IsSubcriticalLaw P ∧
      (∀ γ : (skeleton 1 1 L k).ProdFun, (skeleton 1 1 L k).IsPositiveCharge γ →
        ∃ m : (skeleton 1 1 L k).ProdFun, (skeleton 1 1 L k).IsShareVector m ∧
          (skeleton 1 1 L k).chart γ m = P) ∧
      ∀ Pm : ProbabilityMeasure ((skeleton 1 1 L k).Derivation 0),
        (Pm : Measure ((skeleton 1 1 L k).Derivation 0)) =
          (skeleton 1 1 L k).derivationMeasure P hPp 0 →
        ∀ C : CappedRamp.RatioCap.{0} ((skeleton 1 1 L k).Derivation 0),
        ∃ η₀ : ℝ, 0 ≤ η₀ ∧ ∀ η, η₀ ≤ η →
          let N := StageClock.geometricCheckpoints 1
          let law := CappedRamp.stageLaws C Pm nodeCount exactMeasure (9 / 50) η N
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 0 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 0 ≠ ⊤ ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 1 ≠ 0 ∧
          CappedRamp.stageStrength C Pm nodeCount exactMeasure (9 / 50) η N law 1 ≠ ⊤ ∧
          CappedRamp.stageFrontier C Pm nodeCount exactMeasure (9 / 50) η N law 0 = 2 ∧
          2 < CappedRamp.stageFrontier C Pm nodeCount exactMeasure (9 / 50) η N law 1 ∧
          InformationTheory.discreteRelEntropy
              (law 1 : Measure ((skeleton 1 1 L k).Derivation 0))
              (Pm : Measure ((skeleton 1 1 L k).Derivation 0)) + 1 <
            InformationTheory.discreteRelEntropy
              (law 0 : Measure ((skeleton 1 1 L k).Derivation 0))
              (Pm : Measure ((skeleton 1 1 L k).Derivation 0)) := by
  have hadm := admissible (K := 1) (M := 1) (L := L) hk
  refine ⟨hadm.1, hadm.2, fun p hp0 hp1 P hPp h0 h1 h2 => ?_⟩
  have hp' : p < 1 := hp1.trans_lt (by norm_num)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_neZero L)
  have e00 : P 0 (startProd 0) = 1 - p := by rw [h0]; rfl
  have e01 : ∀ i : Fin 1, P 0 (startProd i.succ) = p := fun i => by
    rw [Subsingleton.elim i 0, h0]; rfl
  have e10 : P 1 (midProd 0) = 1 / 2 := by rw [h1]; rfl
  have e11 : ∀ i : Fin 1, P 1 (midProd i.succ) = 1 / 2 := fun i => by
    rw [Subsingleton.elim i 0, h1]; rfl
  have e3 : P 3 wordProd = 1 := by
    have h := hPp.2 3
    rwa [Fintype.sum_eq_single wordProd fun q hq => absurd (eq_wordProd q) hq] at h
  have hsub := isSubcriticalLaw_of_isProperLaw hPp
  have hpos : (skeleton 1 1 L k).IsPositiveLaw P := fun R q => by
    fin_cases R
    · obtain rfl | ⟨i, rfl⟩ := eq_startProd q
      · exact e00.symm ▸ (by linarith)
      · exact (e01 i).symm ▸ hp0
    · obtain rfl | ⟨i, rfl⟩ := eq_midProd q
      · exact e10.symm ▸ (by norm_num)
      · exact (e11 i).symm ▸ (by norm_num)
    · exact (h2 q).symm ▸ (by positivity)
    · obtain rfl := eq_wordProd q
      exact e3.symm ▸ one_pos
  refine ⟨hpos, hsub, fun γ hγ => ⟨(skeleton 1 1 L k).chartInv γ P,
    ChargedChartBijection.isShareVector_chartInv hγ hPp hpos hsub,
    ChargedChartBijection.chart_chartInv hγ hPp hpos hsub⟩, fun Pm hPm C => ?_⟩
  have : Fintype ((skeleton 1 1 L k).Derivation 0) := Fintype.ofFinite _
  have hmass : ∀ τ, ((Pm : Measure ((skeleton 1 1 L k).Derivation 0)) {τ}).toReal =
      baseMass L p (nodeCount τ) := fun τ => by
    obtain ⟨c, rfl⟩ := bijective_deriv.2 τ
    rw [hPm, RootConditioning.derivationMeasure_singleton _ _ hsub,
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hPp.1 _), prob_deriv P e3, nodeCount_deriv]
    rcases c with i | i | j
    · simp only [Sum.elim_inl]
      rw [e01, baseMass_one]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      rw [e00, e11, baseMass_two]
      ring
    · simp only [Sum.elim_inr]
      rw [e00, e10, h2, baseMass_of_three_le p (by omega)]
      field_simp
  obtain ⟨η₀, hη0, h⟩ := stages_entropy_fall (isThreeSize_nodeCount (k := k) one_pos one_pos) hL Pm
    hp0 hp1 hmass C rfl rfl
  exact ⟨η₀, hη0, fun η hη => h η hη _ rfl⟩

end PricedGrammars.ThreeSizesEntropyFallWitness
