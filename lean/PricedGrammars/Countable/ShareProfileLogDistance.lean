/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.BoundedChargeProfiles

/-!
# The uniform metric on share profiles

The *uniform metric* on share profiles of a countable skeleton is
`d(sp, sp') = sup_p |ln(sp'_p / sp_p)|`, the supremum over all productions. This module defines it
on all share functions with values in `[0, ∞]`, shows that it is an extended metric, reads a ball
of radius `tol` as the lower bound `sp'_p ≥ e^{−tol} sp_p` at every production, and concludes that
the bounded-charge profiles are open in it under a charge floor.

## Main definitions

* `PricedGrammars.logRatioDist` — `|ln(b/a)|` between two numbers of `[0, ∞]`, with `0` and `∞`
  at distance `∞` from every other number.
* `PricedGrammars.CountableSkeleton.shareLogDist` — `sup_p |ln(sp'_p / sp_p)|`.

## Main results

* `PricedGrammars.CountableSkeleton.shareLogDist_self`, `shareLogDist_comm`,
  `shareLogDist_eq_zero_iff`, `shareLogDist_triangle` — `shareLogDist` is an extended metric on the
  share functions.
* `PricedGrammars.CountableSkeleton.shareLogDist_eq_iSup_of_isShareProfile` — on two share
  profiles it is `⨆ R p, |ln(sp'_p / sp_p)|` with real logarithms.
* `PricedGrammars.CountableSkeleton.ofReal_exp_neg_mul_le_of_shareLogDist_le` — at `tol ≥ 0`,
  `d(sp, sp') ≤ tol` gives `e^{−tol}·sp_p ≤ sp'_p` at every production.
* `PricedGrammars.CountableSkeleton.exists_pos_forall_shareLogDist_le_mem_boundedChargeProfiles` —
  under a charge floor, every bounded-charge profile has a `tol > 0` whose closed ball in the
  uniform metric, among the profiles, lies in the bounded-charge profiles: they are open in the
  uniform metric.

## Modeling decisions

* **Edge values.** The distance is defined at every pair of share functions with values in
  `[0, ∞]`. Production by production, equal values are at distance `0`; distinct values one of
  which is `0` or `∞` are at distance `∞` (the limit of `|ln(b/a)|` as either value tends to `0` or
  `∞` with the other fixed); otherwise the distance is `|ln(b/a)|` on the real values. On profiles
  every share is positive and finite, so only the last case occurs there
  (`shareLogDist_eq_iSup_of_isShareProfile`).
* **Values in `[0, ∞]`.** The supremum over infinitely many productions may be `∞`; the distance
  is read in `[0, ∞]`, as an extended metric. A real radius `tol` enters as `ENNReal.ofReal tol`.

## Scope

* No topology or `EMetricSpace` instance is installed on the share functions; the metric
  properties are stated as lemmas, and the openness of the bounded-charge profiles is stated as
  a ball about each member.
* The openness rests on `exists_pos_forall_mem_boundedChargeProfiles_of_le_mul` and has its
  charge-floor hypothesis.

## Tags

countable skeleton, share profile, uniform metric, log ratio, bounded-charge profiles
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

/-- **The log-ratio distance** between two numbers `a, b ∈ [0, ∞]`: `|ln(b/a)|` when both are
positive and finite, `0` when they are equal, and `∞` when they differ and one of them is `0` or
`∞`. -/
def logRatioDist (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = b then 0
  else if a = 0 ∨ a = ⊤ ∨ b = 0 ∨ b = ⊤ then ⊤
  else ENNReal.ofReal |Real.log (b.toReal / a.toReal)|

theorem logRatioDist_self (a : ℝ≥0∞) : logRatioDist a a = 0 := by
  simp [logRatioDist]

theorem logRatioDist_of_ne {a b : ℝ≥0∞} (h : a ≠ b) (hab : a = 0 ∨ a = ⊤ ∨ b = 0 ∨ b = ⊤) :
    logRatioDist a b = ⊤ := by
  simp [logRatioDist, h, hab]

/-- On positive finite numbers the log-ratio distance is `|ln b − ln a|`. -/
theorem logRatioDist_of_pos {a b : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (hb0 : b ≠ 0)
    (hbt : b ≠ ⊤) :
    logRatioDist a b = ENNReal.ofReal |Real.log b.toReal - Real.log a.toReal| := by
  have ha : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hb : 0 < b.toReal := ENNReal.toReal_pos hb0 hbt
  unfold logRatioDist
  split_ifs with h h'
  · subst h; simp
  · exfalso; rcases h' with h' | h' | h' | h' <;> contradiction
  · rw [Real.log_div hb.ne' ha.ne']

theorem logRatioDist_comm (a b : ℝ≥0∞) : logRatioDist a b = logRatioDist b a := by
  by_cases h : a = b
  · rw [h]
  by_cases hab : a = 0 ∨ a = ⊤ ∨ b = 0 ∨ b = ⊤
  · rw [logRatioDist_of_ne h hab, logRatioDist_of_ne (Ne.symm h) (by tauto)]
  push Not at hab
  obtain ⟨ha0, hat, hb0, hbt⟩ := hab
  rw [logRatioDist_of_pos ha0 hat hb0 hbt, logRatioDist_of_pos hb0 hbt ha0 hat, abs_sub_comm]

theorem logRatioDist_eq_zero_iff {a b : ℝ≥0∞} : logRatioDist a b = 0 ↔ a = b := by
  refine ⟨fun h0 => ?_, fun h => h ▸ logRatioDist_self a⟩
  by_contra h
  by_cases hab : a = 0 ∨ a = ⊤ ∨ b = 0 ∨ b = ⊤
  · rw [logRatioDist_of_ne h hab] at h0
    exact ENNReal.top_ne_zero h0
  push Not at hab
  obtain ⟨ha0, hat, hb0, hbt⟩ := hab
  rw [logRatioDist_of_pos ha0 hat hb0 hbt, ENNReal.ofReal_eq_zero] at h0
  have hlog : Real.log b.toReal = Real.log a.toReal := by
    have := abs_nonneg (Real.log b.toReal - Real.log a.toReal)
    linarith [abs_eq_zero.mp (le_antisymm h0 this), sub_eq_zero.mp
      (abs_eq_zero.mp (le_antisymm h0 this))]
  have hr : b.toReal = a.toReal :=
    Real.log_injOn_pos (ENNReal.toReal_pos hb0 hbt) (ENNReal.toReal_pos ha0 hat) hlog
  exact h ((ENNReal.toReal_eq_toReal_iff' hat hbt).mp hr.symm)

theorem logRatioDist_triangle (a b c : ℝ≥0∞) :
    logRatioDist a c ≤ logRatioDist a b + logRatioDist b c := by
  by_cases hac : a = c
  · rw [hac, logRatioDist_self]; exact zero_le
  by_cases he : a = 0 ∨ a = ⊤ ∨ c = 0 ∨ c = ⊤
  · rw [logRatioDist_of_ne hac he]
    by_cases hab : a = b
    · subst hab; rw [logRatioDist_of_ne hac he]; simp
    by_cases hbc : b = c
    · subst hbc; rw [logRatioDist_of_ne hab he]; simp
    rcases he with h | h | h | h
    · rw [logRatioDist_of_ne hab (Or.inl h)]; simp
    · rw [logRatioDist_of_ne hab (Or.inr (Or.inl h))]; simp
    · rw [logRatioDist_of_ne hbc (Or.inr (Or.inr (Or.inl h)))]; simp
    · rw [logRatioDist_of_ne hbc (Or.inr (Or.inr (Or.inr h)))]; simp
  push Not at he
  obtain ⟨ha0, hat, hc0, hct⟩ := he
  by_cases hb : b = 0 ∨ b = ⊤
  · have hab : a ≠ b := by rintro rfl; rcases hb with h | h <;> contradiction
    rw [logRatioDist_of_ne hab (by tauto)]; simp
  push Not at hb
  obtain ⟨hb0, hbt⟩ := hb
  rw [logRatioDist_of_pos ha0 hat hc0 hct, logRatioDist_of_pos ha0 hat hb0 hbt,
    logRatioDist_of_pos hb0 hbt hc0 hct, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc |Real.log c.toReal - Real.log a.toReal|
      = |(Real.log b.toReal - Real.log a.toReal) + (Real.log c.toReal - Real.log b.toReal)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _

/-- **The lower bound of a log-ratio ball**: at `tol ≥ 0`, `logRatioDist a b ≤ tol` gives
`e^{−tol}·a ≤ b`. -/
theorem ofReal_exp_neg_mul_le_of_logRatioDist_le {a b : ℝ≥0∞} {tol : ℝ} (htol : 0 ≤ tol)
    (h : logRatioDist a b ≤ ENNReal.ofReal tol) : ENNReal.ofReal (Real.exp (-tol)) * a ≤ b := by
  have hle1 : ENNReal.ofReal (Real.exp (-tol)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith))
  by_cases hab : a = b
  · subst hab; exact mul_le_of_le_one_left' hle1
  by_cases he : a = 0 ∨ a = ⊤ ∨ b = 0 ∨ b = ⊤
  · rw [logRatioDist_of_ne hab he] at h
    exact absurd (top_le_iff.mp h) ENNReal.ofReal_ne_top
  push Not at he
  obtain ⟨ha0, hat, hb0, hbt⟩ := he
  rw [logRatioDist_of_pos ha0 hat hb0 hbt, ENNReal.ofReal_le_ofReal_iff htol] at h
  have ha : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hb : 0 < b.toReal := ENNReal.toReal_pos hb0 hbt
  have hlog : Real.log (Real.exp (-tol) * a.toReal) ≤ Real.log b.toReal := by
    rw [Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp]
    linarith [neg_abs_le (Real.log b.toReal - Real.log a.toReal)]
  have hr : Real.exp (-tol) * a.toReal ≤ b.toReal :=
    (Real.log_le_log_iff (mul_pos (Real.exp_pos _) ha) hb).mp hlog
  rw [← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_toReal hbt,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hr

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The uniform metric on share profiles**: `d(sp, sp') = sup_p |ln(sp'_p / sp_p)|`, the supremum
over all productions of all rules of the log-ratio distance of the two shares. -/
def shareLogDist (sp sp' : ∀ R, G.Production R → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R, ⨆ p : G.Production R, logRatioDist (sp R p) (sp' R p)

variable {G}

theorem shareLogDist_apply (sp sp' : ∀ R, G.Production R → ℝ≥0∞) :
    G.shareLogDist sp sp' = ⨆ R, ⨆ p : G.Production R, logRatioDist (sp R p) (sp' R p) := rfl

/-- **The uniform metric vanishes on equal share functions**: `d(sp, sp) = 0` for every share
function `sp`. -/
theorem shareLogDist_self (sp : ∀ R, G.Production R → ℝ≥0∞) : G.shareLogDist sp sp = 0 := by
  simp [shareLogDist, logRatioDist_self]

/-- **The uniform metric is symmetric**: `d(sp, sp') = d(sp', sp)` for all share functions `sp` and
`sp'`. -/
theorem shareLogDist_comm (sp sp' : ∀ R, G.Production R → ℝ≥0∞) :
    G.shareLogDist sp sp' = G.shareLogDist sp' sp := by
  simp only [shareLogDist, logRatioDist_comm (sp _ _)]

/-- **The uniform metric separates share functions**: `d(sp, sp') = 0` exactly when the share
functions `sp` and `sp'` are equal. -/
theorem shareLogDist_eq_zero_iff {sp sp' : ∀ R, G.Production R → ℝ≥0∞} :
    G.shareLogDist sp sp' = 0 ↔ sp = sp' := by
  simp only [shareLogDist, ENNReal.iSup_eq_zero, logRatioDist_eq_zero_iff]
  exact ⟨fun h => funext fun R => funext (h R), fun h R p => h ▸ rfl⟩

/-- **The triangle inequality for the uniform metric**: `d(sp, sp'') ≤ d(sp, sp') + d(sp', sp'')`
for all share functions `sp`, `sp'` and `sp''`. -/
theorem shareLogDist_triangle (sp sp' sp'' : ∀ R, G.Production R → ℝ≥0∞) :
    G.shareLogDist sp sp'' ≤ G.shareLogDist sp sp' + G.shareLogDist sp' sp'' :=
  iSup₂_le fun R p => (logRatioDist_triangle _ _ _).trans
    (add_le_add (le_iSup₂ (f := fun R (p : G.Production R) => logRatioDist (sp R p) (sp' R p))
      R p) (le_iSup₂ (f := fun R (p : G.Production R) => logRatioDist (sp' R p) (sp'' R p)) R p))

/-- **On profiles the uniform metric is the supremum of the real log ratios**:
`d(sp, sp') = ⨆ R p, |ln(sp'_p / sp_p)|`. -/
theorem shareLogDist_eq_iSup_of_isShareProfile {sp sp' : ∀ R, G.Production R → ℝ≥0∞}
    (hsp : G.IsShareProfile sp) (hsp' : G.IsShareProfile sp') :
    G.shareLogDist sp sp' =
      ⨆ R, ⨆ p : G.Production R,
        ENNReal.ofReal |Real.log ((sp' R p).toReal / (sp R p).toReal)| := by
  refine iSup_congr fun R => iSup_congr fun p => ?_
  obtain ⟨h0, ht⟩ := hsp.1 R p
  obtain ⟨h0', ht'⟩ := hsp'.1 R p
  rw [logRatioDist_of_pos h0.ne' ht h0'.ne' ht',
    Real.log_div (ENNReal.toReal_pos h0'.ne' ht').ne' (ENNReal.toReal_pos h0.ne' ht).ne']

/-- **A ball of the uniform metric bounds the shares below**: at `tol ≥ 0`,
`d(sp, sp') ≤ tol` gives `sp'_p ≥ e^{−tol}·sp_p` at every production. -/
theorem ofReal_exp_neg_mul_le_of_shareLogDist_le {sp sp' : ∀ R, G.Production R → ℝ≥0∞} {tol : ℝ}
    (htol : 0 ≤ tol) (h : G.shareLogDist sp sp' ≤ ENNReal.ofReal tol) (R : V)
    (p : G.Production R) : ENNReal.ofReal (Real.exp (-tol)) * sp R p ≤ sp' R p :=
  ofReal_exp_neg_mul_le_of_logRatioDist_le htol
    ((le_iSup₂ (f := fun R (p : G.Production R) => logRatioDist (sp R p) (sp' R p)) R p).trans h)

/-- **The bounded-charge profiles are open in the uniform metric**: under a charge floor, every
bounded-charge profile `sp` has a `tol > 0` such that every profile `sp'` with
`d(sp, sp') ≤ tol` is a bounded-charge profile. -/
theorem exists_pos_forall_shareLogDist_le_mem_boundedChargeProfiles
    {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : sp ∈ G.boundedChargeProfiles γ) :
    ∃ tol : ℝ, 0 < tol ∧ ∀ sp' : ∀ R, G.Production R → ℝ≥0∞, G.IsShareProfile sp' →
      G.shareLogDist sp sp' ≤ ENNReal.ofReal tol → sp' ∈ G.boundedChargeProfiles γ := by
  obtain ⟨tol, htol, h⟩ := exists_pos_forall_mem_boundedChargeProfiles_of_le_mul hfl hsp
  exact ⟨tol, htol, fun sp' hsp' hd =>
    h sp' hsp' (ofReal_exp_neg_mul_le_of_shareLogDist_le htol.le hd)⟩

end CountableSkeleton

end PricedGrammars
