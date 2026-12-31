/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern

/-!
# One-counter witnesses: productivity in the unbounded case, and an unattained `mp_min`

Two one-counter patterns with one rule per level and boundary `n_∂ = 1`.

* **The doubling climb** `R_0 → a`, `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩` (`n ≥ 1`). It has no interior
  terminal production, but no interior rule is productive; no interior production has all its
  shifts negative, and at every share profile the share series `shr(𝔷) = 1/(2𝔷)` has no root in
  `[1, ∞)`. So the productivity hypothesis of
  `OneCounterPattern.oneCounter_pricing_of_no_interior_terminal` cannot be dropped from its last
  two conclusions.
* **The halving descent** `R_0 → a`, `R_n → ⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_n⟩` (`n ≥ 1`). At rows
  `(1/2, 1/2)` its interior mean is `mp(𝔷) = 1/𝔷 + 1/2`, whose infimum over `[1, ∞)` is `1/2`
  and is not attained: `mp_min` is an infimum, not a minimum.

## Main definitions

* `OneCounterPattern.OneCounterWitness.climb` — the doubling climb.
* `OneCounterPattern.OneCounterWitness.descent` — the halving descent.

## Main results

* `OneCounterPattern.OneCounterWitness.climb_witness` — no interior terminal production, no
  productive interior rule, no interior production with all shifts negative, and no root of
  `shr` in `[1, ∞)` at any share profile.
* `OneCounterPattern.OneCounterWitness.descent_interiorMeanMin` — at rows `1/2`,
  `mp_min = 1/2` and `mp(𝔷) > 1/2` at every `𝔷 ≥ 1`.

## Modeling decisions

* The index type within a level is `Unit`; every production type is `Unit` or `Bool`. The rows `1/2`
  of the descent are read as a row function at every production (`mp` reads only the interior rows).

## Scope

* Witnesses only: two patterns, values as stated.

## Tags

witness, one-counter pattern, productive, share series, interior mean
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterWitness

open CountableSkeleton

/-- **The doubling climb** `R_0 → a`, `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩` (`n ≥ 1`): boundary `1`, one
rule per level, one production per rule. -/
abbrev climb : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Unit
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := 0
  interiorMult _ _ := Finsupp.single (1, ()) 2
  neg_nBd_le_shift _ _ y hy := by
    rw [Finsupp.single_apply_ne_zero] at hy
    rw [hy.1]
    norm_num

/-- No interior rule of the doubling climb is productive. -/
theorem climb_not_isProductive {R : ℕ × Unit} (hR : 1 ≤ R.1) :
    ¬ (oneCounter climb).IsProductive R := by
  intro h
  induction h with
  | @step R p _ ih =>
    obtain ⟨n, u⟩ := R
    obtain ⟨s, hs⟩ := p
    have hn : 1 ≤ n := hR
    rcases s with b | q
    · have : n < 1 := hs.mp rfl
      omega
    · refine ih (n + 1, ()) ?_ (by simp)
      change climb.interiorMultAt n q (n + 1, ()) ≠ 0
      simp

/-- **The doubling climb as a witness**: it has no interior terminal production, no interior rule
is productive, no interior production has all its shifts negative, and at every share profile the
share series has no root in `[1, ∞)`.

Kept, though the proof does not read it: that the production is no terminal production, in the
clause on negative shifts. What is denied is the claim that some production has a reference and only
negative shifts, and the claim is written out whole. -/
theorem climb_witness :
    (∀ φ (p : climb.InteriorProduction φ), climb.interiorMult φ p ≠ 0) ∧
    (∀ n, 1 ≤ n → ¬ (oneCounter climb).IsProductive (n, ())) ∧
    (¬ ∃ (φ : Unit) (p : climb.InteriorProduction φ), climb.interiorMult φ p ≠ 0 ∧
      ∀ y, climb.interiorMult φ p y ≠ 0 → y.1 < 0) ∧
    ∀ sp : ∀ R, (oneCounter climb).Production R → ℝ≥0∞, (oneCounter climb).IsShareProfile sp →
      ∀ z : ℝ, 1 ≤ z → climb.shareHarmonic sp () z ≠ 1 := by
  refine ⟨fun _ _ => by simp, fun n hn => climb_not_isProductive hn, ?_, ?_⟩
  · rintro ⟨_, _, _, hneg⟩
    have := hneg (1, ()) (by simp)
    omega
  · intro sp hsp z hz h
    have hz0 : 0 < z := zero_lt_one.trans_le hz
    have hs : climb.interiorRow sp () () ≤ 1 := by
      have := hsp.2 (climb.nBd, ())
      rw [shareScale] at this
      exact this ▸ ENNReal.le_tsum (climb.interiorProd le_rfl ())
    have hsr : (climb.interiorRow sp () ()).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hs)
    have hshp : climb.shiftPolynomial (φ := ()) () z = 2 * z := by
      simp [shiftPolynomial]
    have : climb.shareHarmonic sp () z = (climb.interiorRow sp () ()).toReal / (2 * z) := by
      rw [shareHarmonic, Fintype.sum_unique, ← hshp]
    rw [this, div_eq_iff (by positivity)] at h
    nlinarith

/-- **The halving descent** `R_0 → a`, `R_n → ⟨R_{n−1}⟩⟨R_{n−1}⟩ | ⟨R_n⟩` (`n ≥ 1`): boundary `1`,
one rule per level; interior production `true` is the descent, `false` the stay. -/
abbrev descent : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Bool
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := 0
  interiorMult _ b := Bool.rec (Finsupp.single (0, ()) 1) (Finsupp.single (-1, ()) 2) b
  neg_nBd_le_shift _ b y hy := by
    cases b
    · rw [Finsupp.single_apply_ne_zero] at hy
      rw [hy.1]
      norm_num
    · rw [Finsupp.single_apply_ne_zero] at hy
      rw [hy.1]
      norm_num

/-- The rows `1/2` at every production. -/
def halfRows : ∀ R, (oneCounter descent).Production R → ℝ≥0∞ := fun _ _ => 2⁻¹

theorem descent_interiorMean (z : ℝ) :
    descent.interiorMean halfRows () z = z⁻¹ + 2⁻¹ := by
  have h1 : descent.shiftPolynomial (φ := ()) true z = 2 * z⁻¹ := by
    simp [shiftPolynomial]
  have h0 : descent.shiftPolynomial (φ := ()) false z = 1 := by
    simp [shiftPolynomial]
  rw [interiorMean, Fintype.sum_bool, h1, h0]
  simp only [interiorRow, halfRows, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **The infimum `mp_min` need not be attained**: on the halving descent at rows `1/2`,
`mp_min = 1/2` while `mp(𝔷) = 1/𝔷 + 1/2 > 1/2` at every `𝔷 ≥ 1`. -/
theorem descent_interiorMeanMin :
    descent.interiorMeanMin halfRows () = 2⁻¹ ∧
      ∀ z : ℝ, 1 ≤ z → 2⁻¹ < descent.interiorMean halfRows () z := by
  have hgt : ∀ z : ℝ, 1 ≤ z → 2⁻¹ < descent.interiorMean halfRows () z := fun z hz => by
    rw [descent_interiorMean]
    have : 0 < z⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hz)
    linarith
  refine ⟨le_antisymm ?_ (descent.le_interiorMeanMin halfRows () fun z hz => (hgt z hz).le),
    hgt⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hz : 1 ≤ max 1 (2 / ε) := le_max_left _ _
  refine (descent.interiorMeanMin_le halfRows () hz).trans_lt ?_
  rw [descent_interiorMean]
  have h2 : 2 / ε ≤ max 1 (2 / ε) := le_max_right _ _
  have hpos : 0 < max 1 (2 / ε) := zero_lt_one.trans_le hz
  have : (max 1 (2 / ε))⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ hpos (by positivity), inv_div]
    exact h2
  linarith

end OneCounterWitness

end OneCounterPattern

end PricedGrammars

end
