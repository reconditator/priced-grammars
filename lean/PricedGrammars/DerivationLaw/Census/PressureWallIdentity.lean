/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Data.EReal.Operations
public import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup
import PricedGrammars.DerivationLaw.Census.GradedCensusStratum
import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem

/-!
# The growth rate of the census bounds where the size gauge is finite

A law on a skeleton carries two apparently unrelated summaries of the same derivations.
The **graded census** `S_n` collects the total weight of the derivations applying exactly `n`
productions, and the exponential growth rate of that sequence is the law's pressure at grade one,
`𝒫(1)`. The **size gauge** `mgf L z R = ∑_w derivMass w · z ^ nodeCount w` prices a derivation by
a
multiplier raised to its size.

The gauge is the generating function of the census, so the census growth rate locates the radius
at which the gauge stops being finite. This file proves that reading in both directions at a
single rule: below the radius, `log z < -𝒫(1)`, the gauge is finite
(`mgf_ne_top_of_log_lt_neg_gradedPressure_one`), and above it, `-𝒫(1) < log z`, the gauge is
infinite (`mgf_eq_top_of_neg_gradedPressure_one_lt_log`). Both hold with no hypothesis whatever
on the law, and neither says anything *at* the radius, where the census' borderline growth rate
is genuinely undecided.

## Standing assumptions

A finite rule set, a skeleton `G` on it, an offspring law `L`, and a rule `R`. No new
definitions are introduced.

## Main results

* `DerivationLaw.gradedPressure_one_le_zero` — the census growth rate at grade one is never
  positive, the strata being under the total derivation mass; `gradedPressure_one_ne_top` — it is
  never `⊤`.
* `DerivationLaw.expGrowthSup_gradedSum_one_mul_pow` — a geometric factor shifts the census'
  growth rate by the logarithm of its ratio.
* `DerivationLaw.mgf_ne_top_of_log_lt_neg_gradedPressure_one`,
  `DerivationLaw.mgf_eq_top_of_neg_gradedPressure_one_lt_log` — **the two sides of the
  radius**, with no hypothesis on the law.
* `DerivationLaw.isLUB_neg_gradedPressure_one` — the two sides together: where some
  multiplier above one keeps the gauge finite at a rule, minus the census growth rate at grade one
  is the exact least upper bound, in `EReal`, of the exponents `t > 0` at which the gauge at `e^t`
  is finite there.

## Modeling decisions

* **No radius of convergence is defined.** The series is `ℝ≥0∞`-valued and every family is
  summable there, so "radius" is carried entirely by the two one-sided implications and the least
  upper bound. Nothing is asserted at the radius itself.
* **The growth rate is read in `EReal` throughout**, so the degenerate growth rates `⊥` and `⊤`
  are part of the statements rather than excluded by hypothesis.

## Scope

* Every statement is at a single rule. Nothing here passes from finiteness of the gauge at `R` to
  finiteness throughout the downward closure of `R`, and no critical multiplier over a closure is
  identified with the census growth rate.
* Nothing is proved at the critical multiplier itself. Whether the gauge is finite there is not
  decided.
* Only the size is treated; no claim is made about the boundary of any other per-production
  statistic.
* The least-upper-bound statement needs some multiplier above one at which the gauge is finite;
  that hypothesis is taken from the caller.
* The growth rate at grades other than one is not related to any boundary here.

## Tags

skeleton, graded census, pressure, generating function, radius of convergence,
size gauge
-/

@[expose] public section

open scoped ENNReal

namespace PricedGrammars

namespace DerivationLaw

open GradedCensusStratum

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The census at grade one, and the geometric shift of its growth rate -/

/-- **The census growth rate at grade one is never positive.** Every grade's census is under the
total derivation mass, which is at most one, so the strata are bounded and a bounded sequence
cannot grow exponentially. -/
theorem gradedPressure_one_le_zero (L : ProperLaw G) (R : V) : gradedPressure L 1 R ≤ 0 := by
  have hle : (fun n : ℕ => gradedSum L 1 n R) ≤ fun _ : ℕ => (1 : ℝ≥0∞) := fun n =>
    (gradedSum_one_le_mass L n R).trans (mass_le_one L R)
  calc gradedPressure L 1 R ≤ ExpGrowth.expGrowthSup (fun _ : ℕ => (1 : ℝ≥0∞)) :=
        ExpGrowth.expGrowthSup_monotone hle
    _ = 0 := ExpGrowth.expGrowthSup_const one_ne_zero ENNReal.one_ne_top

/-- The census growth rate at grade one is finite above. -/
theorem gradedPressure_one_ne_top (L : ProperLaw G) (R : V) : gradedPressure L 1 R ≠ ⊤ :=
  ((gradedPressure_one_le_zero L R).trans_lt (by simp)).ne

/-- **A geometric factor shifts the census' growth rate by the logarithm of its ratio.** Pricing
the derivations of grade `n` by `z ^ n` multiplies the census by a geometric sequence, and a
geometric sequence contributes exactly `log z` to an exponential growth rate. The multiplier is
assumed neither `0` nor `⊤` so that `log z` is a finite shift rather than an indeterminate
sum. -/
theorem expGrowthSup_gradedSum_one_mul_pow (L : ProperLaw G) {z : ℝ≥0∞} (hz0 : z ≠ 0)
    (hztop : z ≠ ⊤) (R : V) :
    ExpGrowth.expGrowthSup (fun n : ℕ => gradedSum L 1 n R * z ^ n)
      = ENNReal.log z + gradedPressure L 1 R := by
  have hlogbot : ENNReal.log z ≠ ⊥ := by simp [hz0]
  have hlogtop : ENNReal.log z ≠ ⊤ := by simp [hztop]
  have hgp : gradedPressure L 1 R = ExpGrowth.expGrowthSup (fun n : ℕ => gradedSum L 1 n R) := rfl
  have hpowSup : ExpGrowth.expGrowthSup (fun n : ℕ => z ^ n) = ENNReal.log z :=
    ExpGrowth.expGrowthSup_pow
  have hpowInf : ExpGrowth.expGrowthInf (fun n : ℕ => z ^ n) = ENNReal.log z :=
    ExpGrowth.expGrowthInf_pow
  have hfun : (fun n : ℕ => gradedSum L 1 n R * z ^ n)
      = (fun n : ℕ => z ^ n) * (fun n : ℕ => gradedSum L 1 n R) := by
    funext n
    exact mul_comm _ _
  rw [hfun]
  refine le_antisymm ?_ ?_
  · refine (ExpGrowth.expGrowthSup_mul_le (Or.inl (by rw [hpowSup]; exact hlogbot))
      (Or.inl (by rw [hpowSup]; exact hlogtop))).trans_eq ?_
    rw [hpowSup, hgp]
  · have h := ExpGrowth.le_expGrowthSup_mul' (u := fun n : ℕ => z ^ n)
      (v := fun n : ℕ => gradedSum L 1 n R)
    rwa [hpowInf, ← hgp] at h

/-! ### The two sides of the radius -/

/-- **Below the radius the size gauge is finite.** A multiplier whose logarithm is strictly
below minus the census growth rate makes the census series decay geometrically, and a
geometrically decaying series of finite terms has a finite total. No hypothesis is placed on the
law: the multiplier's own bound already forces it to be finite, and at the vanishing multiplier
the gauge is under the untilted total mass. -/
theorem mgf_ne_top_of_log_lt_neg_gradedPressure_one (L : ProperLaw G) {z : ℝ≥0∞} {R : V}
    (h : ENNReal.log z < -gradedPressure L 1 R) : mgf L z R ≠ ⊤ := by
  have hztop : z ≠ ⊤ := by
    intro hz
    rw [hz, ENNReal.log_top] at h
    exact absurd h (not_lt.2 le_top)
  have hmassne : mass L R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one L R)
  by_cases hz0 : z = 0
  · subst hz0
    refine ne_top_of_le_ne_top ?_ (DerivationLaw.mgf_mono L (zero_le_one (α := ℝ≥0∞)) R)
    rw [mgf_one]
    exact hmassne
  have hlogtop : ENNReal.log z ≠ ⊤ := by simp [hztop]
  have hkey : ENNReal.log z + gradedPressure L 1 R < 0 :=
    (EReal.lt_sub_iff_add_lt (Or.inr hlogtop) (Or.inl (gradedPressure_one_ne_top L R))).1
      (by rwa [zero_sub])
  have hfun : (fun n : ℕ => censusCoeff L 1 n R * z ^ n)
      = fun n : ℕ => gradedSum L 1 n R * z ^ n := by
    funext n
    rw [gradedSum_eq_censusCoeff]
  rw [mgf_eq_tsum_censusCoeff]
  refine ExpGrowth.tsum_ne_top_of_expGrowthSup_neg (fun n => ?_) ?_
  · refine ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top hztop)
    rw [← gradedSum_eq_censusCoeff]
    exact ne_top_of_le_ne_top hmassne (gradedSum_one_le_mass L n R)
  · rw [hfun, expGrowthSup_gradedSum_one_mul_pow L hz0 hztop R]
    exact hkey

/-- **Above the radius the size gauge is infinite.** A multiplier whose logarithm is strictly
above minus the census growth rate makes the census series grow geometrically, and a
geometrically growing series of nonnegative terms has an infinite total. The multiplier need not
be finite: the estimate is run at a finite multiplier strictly between the radius and `z`, and
the gauge is monotone in its multiplier. -/
theorem mgf_eq_top_of_neg_gradedPressure_one_lt_log (L : ProperLaw G) {z : ℝ≥0∞} {R : V}
    (h : -gradedPressure L 1 R < ENNReal.log z) : mgf L z R = ⊤ := by
  have hnebot : -gradedPressure L 1 R ≠ ⊥ := by
    simp [EReal.neg_eq_bot_iff, gradedPressure_one_ne_top L R]
  obtain ⟨a, ha1, ha2⟩ := exists_between h
  have habot : a ≠ ⊥ := ((bot_lt_iff_ne_bot.2 hnebot).trans ha1).ne'
  have hatop : a ≠ ⊤ := (ha2.trans_le le_top).ne
  have hlogw : ENNReal.log (EReal.exp a) = a := EReal.log_exp a
  have hw0 : EReal.exp a ≠ 0 := by simp [habot]
  have hwtop : EReal.exp a ≠ ⊤ := by simp [hatop]
  have hwz : EReal.exp a ≤ z := (ENNReal.log_lt_log_iff.1 (by rw [hlogw]; exact ha2)).le
  have hkey : 0 < ENNReal.log (EReal.exp a) + gradedPressure L 1 R :=
    (EReal.sub_lt_iff (Or.inr (by simp)) (Or.inr (by simp))).1
      (by rw [zero_sub, hlogw]; exact ha1)
  have hfun : (fun n : ℕ => censusCoeff L 1 n R * EReal.exp a ^ n)
      = fun n : ℕ => gradedSum L 1 n R * EReal.exp a ^ n := by
    funext n
    rw [gradedSum_eq_censusCoeff]
  have hcore : mgf L (EReal.exp a) R = ⊤ := by
    rw [mgf_eq_tsum_censusCoeff]
    refine ExpGrowth.tsum_eq_top_of_expGrowthSup_pos ?_
    rw [hfun, expGrowthSup_gradedSum_one_mul_pow L hw0 hwtop R]
    exact hkey
  exact top_le_iff.1 (hcore.ge.trans (DerivationLaw.mgf_mono L hwz R))

/-! ### The abscissa of a size gauge -/

/-- The logarithm of `e^t` read in `ℝ≥0∞` is `t` read in `EReal`. -/
lemma log_ofReal_exp (t : ℝ) : (ENNReal.ofReal (Real.exp t)).log = (t : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos t), Real.log_exp]

/-- **The abscissa of the size gauge.** If some multiplier above one keeps the size gauge of a
law finite at a rule, then minus the graded pressure at grade one is the exact least upper bound,
in `EReal`, of the exponents `t > 0` at which the gauge is finite there. -/
theorem isLUB_neg_gradedPressure_one (L : DerivationLaw.ProperLaw G) (s : V)
    (hex : ∃ t : ℝ, 0 < t ∧ DerivationLaw.mgf L (ENNReal.ofReal (Real.exp t)) s ≠ ⊤) :
    IsLUB ((fun t : ℝ => (t : EReal)) ''
        {t : ℝ | 0 < t ∧ DerivationLaw.mgf L (ENNReal.ofReal (Real.exp t)) s ≠ ⊤})
      (-DerivationLaw.gradedPressure L 1 s) := by
  have hbelow : ∀ t : ℝ, (t : EReal) < -DerivationLaw.gradedPressure L 1 s →
      DerivationLaw.mgf L (ENNReal.ofReal (Real.exp t)) s ≠ ⊤ := fun t ht =>
    DerivationLaw.mgf_ne_top_of_log_lt_neg_gradedPressure_one L
      (by rw [log_ofReal_exp t]; exact ht)
  have habove : ∀ t : ℝ, DerivationLaw.mgf L (ENNReal.ofReal (Real.exp t)) s ≠ ⊤ →
      (t : EReal) ≤ -DerivationLaw.gradedPressure L 1 s := by
    intro t ht
    by_contra hlt
    exact ht (DerivationLaw.mgf_eq_top_of_neg_gradedPressure_one_lt_log L
      (by rw [log_ofReal_exp t]; exact not_le.1 hlt))
  obtain ⟨t₀, ht₀, hfin₀⟩ := hex
  have hpos : (0 : EReal) < -DerivationLaw.gradedPressure L 1 s :=
    lt_of_lt_of_le (by exact_mod_cast ht₀) (habove t₀ hfin₀)
  constructor
  · rintro x ⟨t, ⟨-, htfin⟩, rfl⟩
    exact habove t htfin
  · intro u hu
    by_contra hcu
    obtain ⟨t, hmt, htc⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt (not_le.1 hcu) hpos)
    have htpos : 0 < t := by
      have h0 : ((0 : ℝ) : EReal) < (t : EReal) := lt_of_le_of_lt (le_max_right u 0) hmt
      exact_mod_cast h0
    have hle : (t : EReal) ≤ u := hu ⟨t, ⟨htpos, hbelow t htc⟩, rfl⟩
    exact absurd (hle.trans (le_max_left u 0)) (not_le.2 hmt)

end DerivationLaw

end PricedGrammars
