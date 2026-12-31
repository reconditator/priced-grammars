/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import PricedGrammars.Classical.Probability.TiltedStratumCounting
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The probability-typical window, counted from below

Fix a finite stratum `T` with a strictly positive mass table `p : T → ℝ`, an
exponent `β ≥ 0` and a rate `lam`. The **window** at slack `δ > 0` and stratum
index `n` is

    `band p ((lam - δ)·n) ((lam + δ)·n) = {τ : e^{-(lam+δ)n} ≤ p τ ≤ e^{-(lam-δ)n}}`,

written through the information statistic `logStat p τ = -log (p τ)` so that it
is literally the central band of the graded counting argument.

This file proves, under graded estimates supplied as hypotheses, that the window's
cardinality is at least `(1/2)·e^{n(gapValue - βδ - ε)}`, where

    `gapValue = Pbeta + β·lam`

is built from the graded growth rate `Pbeta` at `β` and the slope `-lam` there, and that
differentiability of the growth rate supplies the two smallness brackets of that bound; the
smallness inequalities themselves follow for small `ε` and large `n`, which is not proved here.

## Main definitions

* `band` — the probability-typical window `{τ : a ≤ -log (p τ) ≤ b}`.
* `bandCard` — the number of atoms it contains.

## Main results

* `Band.card_ge` — **lower bound**: for `p > 0` on a nonempty finite `T`, `β ≥ 0`, `n > 0`,
  `δ > 0`, shifts `t, u > 0`, a lower graded estimate at `β`, upper graded estimates at `β - t`
  and `β + u`, and the two smallness inequalities `hsmallU`, `hsmallL`, the window holds at least
  `(1/2)·e^{n(Pbeta + β·lam - β·δ - ε)}` atoms. Route: the two Chernoff tails of the tilted law
  `tiltMass p β` are each at most `1/4`, so that law puts mass at least `1/2` on the window.
* `exists_slack_of_hasDerivAt` — if a real function `Pfun` has derivative `-lam` at `β`, for `δ > 0`
  some shift `t > 0` makes both smallness brackets at most `-tδ/2`.

## Modeling decisions

* The stratum `T` is an abstract finite type and `p : T → ℝ` an arbitrary strictly positive
  function on it; `p` is not required to sum to `1`, so the atom mass here is the value `p τ`,
  and the window is defined through the information statistic `logStat p τ = -log (p τ)` so
  that it is the central band of the graded counting argument of
  `PricedGrammars.Classical.Probability.TiltedStratumCounting`.
* The graded sum `gradedSum p β = Σ (p τ)^β` and the growth rate enter only as real numbers
  bounding it: `Pbeta`, `Pdown`, `Pup` in the lower bound, a function `Pfun` in the slack
  lemma. Nothing is assumed about why those estimates hold; `gapValue = Pbeta + β·lam` is
  notation in the docstrings, not a declared object.
* The lower bound uses the tilted law `tiltMass p β`, which is computed from `p` by a power and
  normalisation as an analysis device.

## Scope

* Only a lower bound on the window count is proved here; no upper bound, no two-sided
  estimate and no limit of `log #window / n` is stated. The bound is exponential-order, with
  the explicit prefactor `1/2`.
* The lower bound is conditional on the graded estimates and the smallness
  inequalities supplied as hypotheses; only the smallness brackets are derived
  (`exists_slack_of_hasDerivAt`), and only from differentiability of `Pfun` at `β`.
* The lower bound assumes `β ≥ 0`, `p > 0` and `T` nonempty.
* The statements are per stratum, at a fixed index `n`; no asymptotic statement along a
  sequence of strata is made, and the module does not prove the graded estimates themselves.

## References

* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Ann. Math. Statist. 23 (1952), 493–507.
* A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer, 1998.

## Tags

large deviations, typical set, Chernoff bound, counting, graded growth rate
-/

@[expose] public section

open Filter Set

open scoped Topology BigOperators

open ProbabilityTheory.QuasiPower

namespace Finset

variable {T : Type*} [Fintype T]

/-! ### The window -/

/-- **The probability-typical window** `{τ : a ≤ -log (p τ) ≤ b}`, i.e. for `p > 0` the atoms of
mass between `e^{-b}` and `e^{-a}`. -/
noncomputable def band (p : T → ℝ) (a b : ℝ) : Finset T :=
  Finset.univ.filter fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b

/-- The number of atoms in the window. -/
noncomputable def bandCard (p : T → ℝ) (a b : ℝ) : ℕ := (band p a b).card

/-- The window, unfolded: the atoms whose information statistic lies in `[a, b]`. -/
theorem band_def (p : T → ℝ) (a b : ℝ) :
    band p a b = Finset.univ.filter fun τ => a ≤ logStat p τ ∧ logStat p τ ≤ b := rfl

/-- The window count, unfolded: the cardinality of the window. -/
theorem bandCard_def (p : T → ℝ) (a b : ℝ) : bandCard p a b = (band p a b).card := rfl

/-- Membership in the window is the two-sided bound on the information statistic. -/
theorem Band.mem_iff {p : T → ℝ} {a b : ℝ} {τ : T} :
    τ ∈ band p a b ↔ a ≤ logStat p τ ∧ logStat p τ ≤ b := by
  simp [band]

/-- Every window atom has mass at least `e^{-b}`, for `p > 0`. -/
theorem Band.exp_neg_le_of_mem {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ) {a b : ℝ} {τ : T}
    (hτ : τ ∈ band p a b) : Real.exp (-b) ≤ p τ := by
  have hb : logStat p τ ≤ b := (Band.mem_iff.1 hτ).2
  have hlog : -b ≤ Real.log (p τ) := by
    simp only [logStat] at hb; linarith
  calc Real.exp (-b) ≤ Real.exp (Real.log (p τ)) := Real.exp_le_exp.2 hlog
    _ = p τ := Real.exp_log (hp0 τ)

/-! ### The lower bound -/

/-- **The window has at least `(1/2)·e^{n(gapValue - βδ - ε)}` atoms.**

The hypotheses are the graded estimates at the three exponents `β`, `β - t`, `β + u`, and the two
smallness inequalities that make the Chernoff tails at most `1/4` each under the tilted law
`tiltMass p β`. No convexity and no differentiability is assumed here; `exists_slack_of_hasDerivAt`
supplies only the smallness brackets from differentiability, not the smallness inequalities
themselves. Here `gapValue = Pbeta + β·lam`, the table `p` is strictly positive on a nonempty `T`,
`β ≥ 0`, and `t`, `u`, `n`, `δ` are positive. -/
theorem Band.card_ge [Nonempty T] {p : T → ℝ} (hp0 : ∀ τ, 0 < p τ)
    {β lam δ ε n Pbeta Pdown Pup t u : ℝ}
    (hβ : 0 ≤ β) (ht : 0 < t) (hu : 0 < u) (hn : 0 < n) (hδ : 0 < δ)
    (hSlow : Real.exp (n * (Pbeta - ε)) ≤ gradedSum p β)
    (hSdown : gradedSum p (β - t) ≤ Real.exp (n * (Pdown + ε)))
    (hSup : gradedSum p (β + u) ≤ Real.exp (n * (Pup + ε)))
    (hsmallU : Real.exp (n * (Pdown - Pbeta - t * (lam + δ) + 2 * ε)) ≤ 1 / 4)
    (hsmallL : Real.exp (n * (Pup - Pbeta + u * (lam - δ) + 2 * ε)) ≤ 1 / 4) :
    (1 / 2 : ℝ) * Real.exp (n * (Pbeta + β * lam - β * δ - ε))
      ≤ (bandCard p ((lam - δ) * n) ((lam + δ) * n) : ℝ) := by
  set a := (lam - δ) * n with hadef
  set b := (lam + δ) * n with hbdef
  have hSpos : 0 < gradedSum p β := gradedSum_pos hp0 β
  -- the two ratio bounds
  have hratioU : gradedSum p (β - t) / gradedSum p β
      ≤ Real.exp (n * (Pdown + ε) - n * (Pbeta - ε)) := by
    rw [div_le_iff₀ hSpos]
    calc gradedSum p (β - t) ≤ Real.exp (n * (Pdown + ε)) := hSdown
      _ = Real.exp (n * (Pdown + ε) - n * (Pbeta - ε)) * Real.exp (n * (Pbeta - ε)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (n * (Pdown + ε) - n * (Pbeta - ε)) * gradedSum p β :=
          mul_le_mul_of_nonneg_left hSlow (Real.exp_pos _).le
  have hratioL : gradedSum p (β + u) / gradedSum p β
      ≤ Real.exp (n * (Pup + ε) - n * (Pbeta - ε)) := by
    rw [div_le_iff₀ hSpos]
    calc gradedSum p (β + u) ≤ Real.exp (n * (Pup + ε)) := hSup
      _ = Real.exp (n * (Pup + ε) - n * (Pbeta - ε)) * Real.exp (n * (Pbeta - ε)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (n * (Pup + ε) - n * (Pbeta - ε)) * gradedSum p β :=
          mul_le_mul_of_nonneg_left hSlow (Real.exp_pos _).le
  -- the upper tail
  have hU4 : (Finset.univ.filter fun τ => b ≤ logStat p τ).sum (tiltMass p β)
      ≤ 1 / 4 := by
    refine le_trans (upperTail_chernoff hp0 β b t ht) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hratioU (Real.exp_pos _).le) ?_
    refine le_trans (le_of_eq ?_) hsmallU
    rw [← Real.exp_add]; congr 1; rw [hbdef]; ring
  -- the lower tail
  have hL4 : (Finset.univ.filter fun τ => logStat p τ ≤ a).sum (tiltMass p β)
      ≤ 1 / 4 := by
    refine le_trans (lowerTail_chernoff hp0 β a u hu) ?_
    refine le_trans (mul_le_mul_of_nonneg_left hratioL (Real.exp_pos _).le) ?_
    refine le_trans (le_of_eq ?_) hsmallL
    rw [← Real.exp_add]; congr 1; rw [hadef]; ring
  have hab : a < b := by
    rw [hadef, hbdef]; exact mul_lt_mul_of_pos_right (by linarith) hn
  have hband : (1 / 2 : ℝ) ≤ (band p a b).sum (tiltMass p β) := by
    rw [band_def]
    exact bandMass_ge_half hp0 hSpos hab hU4 hL4
  have hmB : ∀ τ ∈ band p a b, a ≤ logStat p τ := fun τ hτ => (Band.mem_iff.1 hτ).1
  have hcount : (1 / 2 : ℝ) * gradedSum p β * Real.exp (β * a) ≤ ((band p a b).card : ℝ) :=
    card_ge_of_mass hp0 hβ hSpos hband hmB
  rw [bandCard_def]
  refine le_trans ?_ hcount
  have hstep : Real.exp (n * (Pbeta + β * lam - β * δ - ε))
      = Real.exp (n * (Pbeta - ε)) * Real.exp (β * a) := by
    rw [← Real.exp_add, hadef]; congr 1; ring
  rw [hstep, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hSlow (Real.exp_pos _).le) (by norm_num)

/-! ### The smallness inequalities, from differentiability alone -/

/-- **Differentiability supplies the two smallness brackets.** If the growth rate `Pfun` has
derivative `-lam` at `β` and `δ > 0`, then for some shift `t > 0` both

    `Pfun(β-t) - Pfun(β) - t(lam+δ) ≤ -tδ/2`,
    `Pfun(β+t) - Pfun(β) + t(lam-δ) ≤ -tδ/2`.

In this module it is the only statement that assumes differentiability; it
chooses the two Chernoff exponents. -/
theorem exists_slack_of_hasDerivAt {Pfun : ℝ → ℝ} {β lam δ : ℝ}
    (hP : HasDerivAt Pfun (-lam) β) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧
      Pfun (β - t) - Pfun β - t * (lam + δ) ≤ -(t * δ / 2) ∧
      Pfun (β + t) - Pfun β + t * (lam - δ) ≤ -(t * δ / 2) := by
  have hslope : Tendsto (slope Pfun β) (𝓝[≠] β) (𝓝 (-lam)) :=
    hasDerivAt_iff_tendsto_slope.1 hP
  have hev : ∀ᶠ y in 𝓝[≠] β, slope Pfun β y ∈ Set.Ioo (-lam - δ / 2) (-lam + δ / 2) :=
    hslope (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  have hrpos : (0 : ℝ) < r / 2 := by linarith
  have hrne : (r / 2 : ℝ) ≠ 0 := ne_of_gt hrpos
  refine ⟨r / 2, hrpos, ?_, ?_⟩
  · have hne : (β - r / 2) ∈ ({β} : Set ℝ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; linarith
    have hd : dist (β - r / 2) β < r := by
      rw [Real.dist_eq, show β - r / 2 - β = -(r / 2) by ring, abs_neg,
        abs_of_pos hrpos]
      linarith
    have hs := hball hd hne
    have hAc : Pfun (β - r / 2) - Pfun β = slope Pfun β (β - r / 2) * (-(r / 2)) := by
      rw [slope_def_field, show β - r / 2 - β = -(r / 2) by ring]
      field_simp
    rw [hAc]
    nlinarith [hs.1, hrpos]
  · have hne : (β + r / 2) ∈ ({β} : Set ℝ)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; linarith
    have hd : dist (β + r / 2) β < r := by
      rw [Real.dist_eq, show β + r / 2 - β = r / 2 by ring, abs_of_pos hrpos]
      linarith
    have hs := hball hd hne
    have hAc : Pfun (β + r / 2) - Pfun β = slope Pfun β (β + r / 2) * (r / 2) := by
      rw [slope_def_field, show β + r / 2 - β = r / 2 by ring]
      field_simp
    rw [hAc]
    nlinarith [hs.2, hrpos]

end Finset
