/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.DiversityRenyiOrder
import PricedGrammars.DerivationLaw.Entropy.LadderVarentropy

/-!
# The ladder of effective counts is antitone in its order

The rung of order `k` of a law on the complete derivations from a rule is
`eff_k = (Σ_τ P(τ)^k)^{1/(1-k)}`, with the value at order one supplied separately by the
diversity `diversity` (through `DerivationLaw.renyiOrder`). This file proves that the family
descends: for real orders `1 ≤ k ≤ k'`, `eff_{k'} ≤ eff_k` — for every subcritical law
strictly above order one, and, at a proper subcritical assignment under the hypotheses of the
varentropy calculus, down to order one.

Two steps. Strictly above order one the statement is log-convexity of `β ↦ Σ_τ P(τ)^β` read
along the chord from exponent one, where the total is the mass and hence one; that is
Hoelder's inequality. The step down to order one is not a termwise one: the rungs above one
are antitone, and their limit as the order descends to one is the order-one rung, so no rung
above one exceeds it. That limit is supplied by the varentropy calculus
(`PricedGrammars.DerivationLaw.Entropy.LadderVarentropy`).

Together with the far end of the ladder the chain `eff_∞ ≤ eff_2 ≤ eff_1` is closed.

## Main results

* `DerivationLaw.derivMass_rpow_le_rpow_mul_rpow` — the graded mass of a law is
  log-convex in its exponent, at positive exponents.
* `DerivationLaw.derivMass_rpow_le_of_le_of_one_lt` — the chord step, for `1 < k ≤ k'`.
* `DerivationLaw.renyiDiversity_antitone_of_one_lt` — the ladder of a subcritical law is
  antitone strictly above order one.
* `DerivationLaw.renyiOrder_le_ofReal_diversity`,
  `DerivationLaw.log_toReal_renyiOrder_le_log_diversity` — every rung strictly above order
  one is at most the order-one rung.
* `DerivationLaw.renyiOrder_antitone_of_one_le` — the ordering at every pair of orders at or
  above one.
* `DerivationLaw.minEntropyDiversity_le_renyiOrder_two_le_renyiOrder_one` — the chain
  end to end.
* `LadderVarentropy.renyiOrder_two_eq_renyiOrder_one_iff` — the collision rung equals the
  order-one rung exactly when the law gives every derivation from the rule the same weight.
* `DerivationLaw.renyiOrder_ne_top_of_one_lt`, `DerivationLaw.renyiOrder_ne_zero_of_one_lt`,
  `LadderVarentropy.renyiOrder_ne_zero_and_ne_top` — the rungs are positive and finite above one,
  and at every order `k ≠ 1` with `1 - η ≤ k`, for a subcritical law with nonzero weight on every
  derivation (the last also takes a finite graded mass at `1 - η`; no spectral-radius or `0 < η`
  hypothesis).

The results reaching order one (`renyiOrder_le_ofReal_diversity`, the collision and chain
results, `renyiOrder_antitone_of_one_le`, `renyiOrder_two_eq_renyiOrder_one_iff`) assume an
assignment with nonnegative rows summing to one at every rule, mean matrix of spectral
radius below one, nonzero weight on every derivation from the rule, and a finite graded mass
at some exponent `1 - η` with `η > 0`.

## Modeling decisions

* **The law** is either an arbitrary subcritical offspring law `L` (the statements strictly
  above order one, over `renyiDiversity` and `derivMass`) or the derivation law
  `ResidualLedger.lawOf G Q` of a real assignment `Q` (the statements reaching order one,
  over `renyiOrder`). Masses and rungs are in `ℝ≥0∞`, where `⊤` is an admissible value of a
  power sum over a possibly infinite derivation type.
* **Order one.** Every statement about the family at order one is made over
  `DerivationLaw.renyiOrder`, whose value there is `ENNReal.ofReal` of the diversity, or over
  the diversity directly. The raw rung `renyiDiversity` at order one is the constant `1`,
  because the defining exponent `1/(1-k)` evaluates to `0`, and nothing is asserted about it.
* `derivMass_rpow_le_rpow_mul_rpow` is the extended-nonnegative, countable twin of
  `ConvexPressure.gradedSum_le_rpow_mul`, which states the same inequality for a finite
  real-valued graded sum. The two carriers differ, and no instantiation of either statement to the
  other is proved here.
* **The hypotheses at order one** are those of the varentropy calculus: nonzero weight on
  every derivation, and one exponent below one at which the graded mass is finite. The second
  places the order-one point inside the domain where the family is continuous.

## Scope

* Monotonicity is proved only for orders at or above one; no monotonicity is claimed for
  orders in `[0, 1)` (below one only positivity and finiteness, on `[1 - η, 1)`, by
  `LadderVarentropy.renyiOrder_ne_zero_and_ne_top`).
* The comparison with the order-one rung carries the varentropy hypotheses (nonzero weight on
  every derivation, finite graded mass at some exponent below one, spectral radius below one);
  whether they can be weakened is not addressed here.
* The ordering is non-strict; strictness is characterised here only between the collision
  and order-one rungs (`renyiOrder_two_eq_renyiOrder_one_iff`).

## Tags

branching process, complete derivation, effective number, Renyi entropy, log-convexity,
Hoelder inequality, monotone
-/

@[expose] public section

open MeasureTheory Filter Set

open scoped BigOperators ENNReal Topology

open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace DerivationLaw

open GradedMass LadderVarentropy

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Log-convexity of the graded mass in its exponent -/

omit [DecidableEq V] in
/-- **The graded mass is log-convex in the exponent.** At a convex combination of two
exponents the total is bounded by the same convex combination, multiplicatively, of the two
totals, by Hoelder's inequality at the conjugate pair `1/a`, `1/b`.

This is the countable, extended-nonnegative twin of the finite real-valued statement
`ConvexPressure.gradedSum_le_rpow_mul`: the same inequality about a different carrier, over a
possibly infinite index and with `⊤` an admissible value on either side. Both exponents are
strictly positive. -/
theorem derivMass_rpow_le_rpow_mul_rpow (L : ProperLaw G)
    {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (R : V) :
    GradedMass.derivMass L (a * x + b * y) R ≤ (GradedMass.derivMass L x R) ^ a
        * (GradedMass.derivMass L y R) ^ b := by
  have ha1 : a < 1 := by linarith
  have hpq : (1 / a).HolderConjugate (1 / b) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ ha]; linarith
    · rw [one_div, inv_inv, one_div, inv_inv]; linarith
  have hsplit : ∀ w : G.Derivation R,
      (DerivationLaw.derivMass L w) ^ (a * x + b * y)
        = ((fun v : G.Derivation R => (DerivationLaw.derivMass L v) ^ (a * x))
            * fun v : G.Derivation R => (DerivationLaw.derivMass L v) ^ (b * y)) w := by
    intro w
    by_cases h0 : DerivationLaw.derivMass L w = 0
    · simp only [Pi.mul_apply, h0]
      rw [ENNReal.zero_rpow_of_pos (by positivity), ENNReal.zero_rpow_of_pos (by positivity),
        zero_mul]
    · have hwt : DerivationLaw.derivMass L w ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (weight_le_one L w)
      simpa using ENNReal.rpow_add (a * x) (b * y) h0 hwt
  have hfold : ∀ (c t : ℝ), 0 < c →
      ∀ w : G.Derivation R, ((DerivationLaw.derivMass L w) ^ (c * t)) ^ (1 / c)
          = (DerivationLaw.derivMass L w) ^ t := by
    intro c t hc w
    rw [← ENNReal.rpow_mul]
    congr 1
    field_simp
  have hmeas : ∀ t : ℝ, AEMeasurable (fun w : G.Derivation R => (DerivationLaw.derivMass L w) ^ t)
      (Measure.count : Measure (G.Derivation R)) := fun _ => Measurable.of_discrete.aemeasurable
  have hkey := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure (G.Derivation R))
    hpq (hmeas (a * x)) (hmeas (b * y))
  rw [lintegral_count, lintegral_count, lintegral_count] at hkey
  rw [GradedMass.derivMass, tsum_congr hsplit]
  refine hkey.trans (le_of_eq ?_)
  rw [tsum_congr (hfold a x ha), tsum_congr (hfold b y hb), ← GradedMass.derivMass,
      ← GradedMass.derivMass,
    one_div_one_div, one_div_one_div]

/-! ### The ladder is antitone in its order -/

/-- **The chord step.** For orders strictly above one the normalised total `(Σ_τ P(τ)^k)^{1/(k-1)}`
is non-decreasing in `k`. Log-convexity is applied on the chord from exponent one — where the total
is the mass, hence one — to the larger exponent, which is what turns a two-point inequality into
monotonicity of the normalised total. Here `L` is subcritical. -/
theorem derivMass_rpow_le_of_le_of_one_lt (L : ProperLaw G) (hsub : IsSubcritical L)
    {k k' : ℝ} (hk : 1 < k) (hkk' : k ≤ k') (R : V) :
    (GradedMass.derivMass L k R) ^ (1 / (k - 1)) ≤ (GradedMass.derivMass L k' R) ^ (1 / (k' - 1))
        := by
  rcases eq_or_lt_of_le hkk' with rfl | hlt
  · exact le_rfl
  · have hk1 : (0 : ℝ) < k - 1 := by linarith
    have hk'1 : (0 : ℝ) < k' - 1 := by linarith
    have ha : 0 < (k' - k) / (k' - 1) := div_pos (by linarith) hk'1
    have hb : 0 < (k - 1) / (k' - 1) := by positivity
    have hab : (k' - k) / (k' - 1) + (k - 1) / (k' - 1) = 1 := by field_simp; ring
    have hmix : (k' - k) / (k' - 1) * 1 + (k - 1) / (k' - 1) * k' = k := by
      field_simp
      ring
    have h1 := derivMass_rpow_le_rpow_mul_rpow L (x := 1) (y := k')
      (a := (k' - k) / (k' - 1)) (b := (k - 1) / (k' - 1)) one_pos (by linarith) ha hb hab R
    rw [hmix, derivMass_one_eq_mass, mass_eq_one L hsub, ENNReal.one_rpow, one_mul] at h1
    calc (GradedMass.derivMass L k R) ^ (1 / (k - 1))
        ≤ ((GradedMass.derivMass L k' R) ^ ((k - 1) / (k' - 1))) ^ (1 / (k - 1)) :=
          ENNReal.rpow_le_rpow h1 (by positivity)
      _ = (GradedMass.derivMass L k' R) ^ (1 / (k' - 1)) := by
          rw [← ENNReal.rpow_mul]
          congr 1
          field_simp

/-- **The ladder of effective counts is antitone in its order, strictly above one.** Nothing is
asserted at order one, where the defining exponent `1/(1-k)` is not a real number. Here `L` is
subcritical. -/
theorem renyiDiversity_antitone_of_one_lt (L : ProperLaw G) (hsub : IsSubcritical L)
    {k k' : ℝ} (hk : 1 < k) (hkk' : k ≤ k') (R : V) :
    renyiDiversity L k' R ≤ renyiDiversity L k R := by
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hk'1 : (0 : ℝ) < k' - 1 := by linarith
  have hne1 : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1
  have hne1' : (1 : ℝ) - k ≠ 0 := by intro h; linarith [sub_eq_zero.1 h]
  have hne2 : (k' : ℝ) - 1 ≠ 0 := ne_of_gt hk'1
  have hne2' : (1 : ℝ) - k' ≠ 0 := by intro h; linarith [sub_eq_zero.1 h]
  have e1 : (1 : ℝ) / (1 - k) = -(1 / (k - 1)) := by field_simp; ring
  have e2 : (1 : ℝ) / (1 - k') = -(1 / (k' - 1)) := by field_simp; ring
  rw [renyiDiversity, renyiDiversity, e1, e2, ENNReal.rpow_neg, ENNReal.rpow_neg,
    ENNReal.inv_le_inv]
  exact derivMass_rpow_le_of_le_of_one_lt L hsub hk hkk' R

/-- A power of a base that is neither null nor infinite is finite. -/
private theorem rpow_ne_top' {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) (y : ℝ) : x ^ y ≠ ⊤ := by
  simp [ENNReal.rpow_eq_top_iff, h0, ht]

/-- A power of a base that is neither null nor infinite is not null. -/
private theorem rpow_ne_zero' {x : ℝ≥0∞} (h0 : x ≠ 0) (ht : x ≠ ⊤) (y : ℝ) : x ^ y ≠ 0 := by
  simp [ENNReal.rpow_eq_zero_iff, h0, ht]

/-- Strictly above order one the rung is finite. Here `Q` is subcritical and every derivation from
`R` has nonzero mass. -/
theorem renyiOrder_ne_top_of_one_lt (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {k : ℝ} (hk : 1 < k) : renyiOrder G Q k R ≠ ⊤ := by
  rw [renyiOrder_of_ne_one G Q (ne_of_gt hk), renyiDiversity]
  exact rpow_ne_top' (LadderVarentropy.derivMass_pos _ hsub hpos k).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one _ hsub hk.le R)) _

/-- Strictly above order one the rung is not null. Here `Q` is subcritical and every derivation from
`R` has nonzero mass. -/
theorem renyiOrder_ne_zero_of_one_lt (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hsub : IsSubcritical (ResidualLedger.lawOf G Q)) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {k : ℝ} (hk : 1 < k) : renyiOrder G Q k R ≠ 0 := by
  rw [renyiOrder_of_ne_one G Q (ne_of_gt hk), renyiDiversity]
  exact rpow_ne_zero' (LadderVarentropy.derivMass_pos _ hsub hpos k).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (derivMass_le_one _ hsub hk.le R)) _

/-! ### The end at order one -/

/-- **Every rung strictly above order one is at most the order-one rung**, in logarithms. The
argument is the ladder's own shape: the rungs strictly above one are antitone, and their limit as
the order descends to one is the order-one rung, so no rung above one can exceed it; the limit is
supplied by the varentropy calculus. Here `Q` is proper and subcritical, every derivation from `R`
has positive probability, and the graded mass of the law at some order `1 − η` with `η > 0` is
finite. -/
theorem log_toReal_renyiOrder_le_log_diversity (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤)
    {k : ℝ} (hk : 1 < k) :
    Real.log (renyiOrder G Q k R).toReal ≤ Real.log (diversity G Q R) := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  have hlim :=
    (LadderVarentropy.tendsto_log_renyiOrder_one G Q hQnn hQnorm hrho hpos hη hlo).mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Set.Ioi (1 : ℝ)) (t := {(1 : ℝ)}ᶜ)
        (fun x hx => ne_of_gt (Set.mem_Ioi.1 hx)))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hk)] with t ht ht2
  have ht1 : (1 : ℝ) < t := ht
  have hle : renyiOrder G Q k R ≤ renyiOrder G Q t R := by
    rw [renyiOrder_of_ne_one G Q (ne_of_gt hk), renyiOrder_of_ne_one G Q (ne_of_gt ht1)]
    exact renyiDiversity_antitone_of_one_lt _ hsub ht1 (le_of_lt ht2) R
  refine Real.log_le_log ?_ ?_
  · exact ENNReal.toReal_pos (renyiOrder_ne_zero_of_one_lt G Q hsub hpos hk)
      (renyiOrder_ne_top_of_one_lt G Q hsub hpos hk)
  · exact ENNReal.toReal_mono (renyiOrder_ne_top_of_one_lt G Q hsub hpos ht1) hle

/-- **Every rung strictly above order one is at most the order-one rung**, at proper subcritical
rows under which every derivation from `R` has positive mass and the powered sum at some order below
one is finite. -/
theorem renyiOrder_le_ofReal_diversity (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤)
    {k : ℝ} (hk : 1 < k) :
    renyiOrder G Q k R ≤ ENNReal.ofReal (diversity G Q R) := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  rw [ENNReal.le_ofReal_iff_toReal_le (renyiOrder_ne_top_of_one_lt G Q hsub hpos hk)
    (diversity_pos G Q R).le]
  refine (Real.log_le_log_iff ?_ (diversity_pos G Q R)).1
    (log_toReal_renyiOrder_le_log_diversity G Q hQnn hQnorm hrho hpos hη hlo hk)
  exact ENNReal.toReal_pos (renyiOrder_ne_zero_of_one_lt G Q hsub hpos hk)
    (renyiOrder_ne_top_of_one_lt G Q hsub hpos hk)

/-- **The ladder is antitone at every pair of orders at or above one**, the end at order one
included. Here `Q` is proper and subcritical, every derivation from `R` has positive probability,
and the graded mass of the law at some order `1 − η` with `η > 0` is finite. -/
theorem renyiOrder_antitone_of_one_le (G : Skeleton V) (Q : ∀ R : V, G.Production R → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤)
    {k k' : ℝ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    renyiOrder G Q k' R ≤ renyiOrder G Q k R := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  rcases hk.eq_or_lt with h1 | hk1
  · subst h1
    rcases hkk'.eq_or_lt with h2 | hk'1
    · rw [← h2]
    · rw [renyiOrder_one]
      exact renyiOrder_le_ofReal_diversity G Q hQnn hQnorm hrho hpos hη hlo hk'1
  · rw [renyiOrder_of_ne_one G Q (ne_of_gt hk1),
      renyiOrder_of_ne_one G Q (ne_of_gt (lt_of_lt_of_le hk1 hkk'))]
    exact renyiDiversity_antitone_of_one_lt _ hsub hk1 hkk' R

/-- **The chain, end to end**: the far end never exceeds the collision rung, and the collision rung
never exceeds the order-one rung. Here `Q` is proper and subcritical, every derivation from `R` has
positive probability, and the graded mass of the law at some order `1 − η` with `η > 0` is finite.
-/
theorem minEntropyDiversity_le_renyiOrder_two_le_renyiOrder_one (G : Skeleton V)
    (Q : ∀ R : V, G.Production R → ℝ) (hQnn : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p)
    (hQnorm : ∀ R : V, ∑ p : G.Production R, Q R p = 1)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) {R : V}
    (hpos : ∀ w : G.Derivation R, DerivationLaw.derivMass (ResidualLedger.lawOf G Q) w ≠ 0)
    {η : ℝ} (hη : 0 < η) (hlo : GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 - η) R ≠ ⊤) :
    minEntropyDiversity (ResidualLedger.lawOf G Q) R ≤ renyiOrder G Q 2 R
      ∧ renyiOrder G Q 2 R ≤ renyiOrder G Q 1 R :=
  ⟨minEntropyDiversity_le_renyiOrder_two Q R,
    renyiOrder_antitone_of_one_le G Q hQnn hQnorm hrho hpos hη hlo le_rfl one_le_two⟩

end DerivationLaw

open PricedGrammars.LadderVarentropy in
open MeasureTheory Filter Set ProbabilityTheory in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
/-- **At every order `k ≠ 1` with `1 - η ≤ k` the rung is a positive finite number.** Here `Q` is
subcritical, every derivation from `R` has nonzero mass, and the masses of the derivations from `R`,
each raised to the power `1 - η`, have a finite sum. -/
theorem LadderVarentropy.renyiOrder_ne_zero_and_ne_top {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (Q : (R : V) → G.Production R → ℝ)
    (hsub : PricedGrammars.DerivationLaw.IsSubcritical
      (PricedGrammars.ResidualLedger.lawOf G Q))
    {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass
        (PricedGrammars.ResidualLedger.lawOf G Q) w ≠ (0 : ENNReal))
    {η : ℝ}
    (hlo : PricedGrammars.GradedMass.derivMass
      (PricedGrammars.ResidualLedger.lawOf G Q) ((1 : ℝ) - η) R ≠ ⊤)
    {k : ℝ} (hk : k ≠ (1 : ℝ)) (hkw : (1 : ℝ) - η ≤ k) :
    PricedGrammars.DerivationLaw.renyiOrder G Q k R ≠ (0 : ENNReal) ∧
    PricedGrammars.DerivationLaw.renyiOrder G Q k R ≠ ⊤ := by
  have hm0 : GradedMass.derivMass (ResidualLedger.lawOf G Q) k R ≠ 0 :=
    (derivMass_pos (ResidualLedger.lawOf G Q) hsub hpos k).ne'
  have hmt : GradedMass.derivMass (ResidualLedger.lawOf G Q) k R ≠ ⊤ :=
    derivMass_ne_top_of_le _ hkw hlo
  rw [renyiOrder_of_ne_one G Q hk R, DerivationLaw.renyiDiversity]
  constructor
  · rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hm0 h
    · exact hmt h
  · rw [Ne, ENNReal.rpow_eq_top_iff]
    rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact hm0 h
    · exact hmt h

open PricedGrammars.LadderVarentropy in
open MeasureTheory Filter Set ProbabilityTheory in
open Skeleton GradedMass DerivationLaw MostProbableDerivation ProgenyAnalytic in
/-- **The collision rung equals the order-one rung exactly at a law that gives every derivation from
the rule the same weight.** Here the rows `Q` are nonnegative and sum to one at every rule, their
mean matrix has spectral radius below one, every derivation from the rule `R` has nonzero weight,
and the graded mass at some order `1 − η` with `η > 0` is finite. -/
theorem LadderVarentropy.renyiOrder_two_eq_renyiOrder_one_iff {V : Type*} [Fintype V]
    [DecidableEq V] (G : PricedGrammars.Skeleton V) (Q : (R : V) → G.Production R
        → ℝ)
    (hQnn : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p)
    (hQnorm : ∀ (R : V), ∑ p, Q R p = (1 : ℝ))
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < (1 : ENNReal)) {R : V}
    (hpos : ∀ (w : G.Derivation R),
      PricedGrammars.DerivationLaw.derivMass
        (PricedGrammars.ResidualLedger.lawOf G Q) w ≠ (0 : ENNReal))
    {η : ℝ} (hη : (0 : ℝ) < η)
    (hlo : PricedGrammars.GradedMass.derivMass
      (PricedGrammars.ResidualLedger.lawOf G Q) ((1 : ℝ) - η) R ≠ ⊤) :
    PricedGrammars.DerivationLaw.renyiOrder G Q (2 : ℝ) R =
    PricedGrammars.DerivationLaw.renyiOrder G Q (1 : ℝ) R ↔ ∀ (w w' : G.Derivation R),
    PricedGrammars.DerivationLaw.derivMass (PricedGrammars.ResidualLedger.lawOf
    G Q) w = PricedGrammars.DerivationLaw.derivMass
    (PricedGrammars.ResidualLedger.lawOf G Q) w' := by
  have hsub : IsSubcritical (ResidualLedger.lawOf G Q) :=
    ScoreRay.isSubcritical_lawOf hQnn hQnorm hrho
  have hfin : GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 + 1) R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (derivMass_le_one (ResidualLedger.lawOf G Q) hsub (by norm_num) R)
  have hmgfval : ProbabilityTheory.mgf (logMass (ResidualLedger.lawOf G Q))
      (derivLaw (ResidualLedger.lawOf G Q) hsub R) 1
      = (GradedMass.derivMass (ResidualLedger.lawOf G Q) (1 + 1) R).toReal :=
    mgf_logMass (ResidualLedger.lawOf G Q) hsub hpos hfin
  have hmgfpos : 0 < ProbabilityTheory.mgf (logMass (ResidualLedger.lawOf G Q))
      (derivLaw (ResidualLedger.lawOf G Q) hsub R) 1 := by
    rw [hmgfval]
    exact toReal_derivMass_pos (ResidualLedger.lawOf G Q) hsub hpos hfin
  have hfin2 : GradedMass.derivMass (ResidualLedger.lawOf G Q) 2 R ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (derivMass_le_one (ResidualLedger.lawOf G Q) hsub (by norm_num) R)
  have hlog2 : Real.log (renyiOrder G Q 2 R).toReal
      = -ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
          (derivLaw (ResidualLedger.lawOf G Q) hsub R) 1 := by
    rw [log_toReal_renyiOrder_of_ne_one G Q hsub hpos (by norm_num) hfin2]
    norm_num
  have hlog1 : Real.log (renyiOrder G Q 1 R).toReal
      = -∫ w, logMass (ResidualLedger.lawOf G Q) w
          ∂(derivLaw (ResidualLedger.lawOf G Q) hsub R) := by
    rw [log_toReal_renyiOrder_one G Q hQnn hQnorm hrho,
      integral_logMass_eq_neg_toReal_treeEntropy (ResidualLedger.lawOf G Q) hsub hpos hη hlo,
      neg_neg]
  have h2ne : renyiOrder G Q 2 R ≠ 0 :=
    renyiOrder_ne_zero_of_one_lt G Q hsub hpos (by norm_num)
  have h2top : renyiOrder G Q 2 R ≠ ⊤ :=
    renyiOrder_ne_top_of_one_lt G Q hsub hpos (by norm_num)
  have h1ne : renyiOrder G Q 1 R ≠ 0 := by
    rw [renyiOrder_one G Q R]
    exact (ENNReal.ofReal_pos.2 (diversity_pos G Q R)).ne'
  have h1top : renyiOrder G Q 1 R ≠ ⊤ := by
    rw [renyiOrder_one G Q R]; exact ENNReal.ofReal_ne_top
  rw [← exp_integral_logMass_eq_mgf_iff (ResidualLedger.lawOf G Q) hsub hpos hη hlo]
  constructor
  · intro heq
    have hlogs : Real.log (renyiOrder G Q 2 R).toReal = Real.log (renyiOrder G Q 1 R).toReal := by
      rw [heq]
    rw [hlog2, hlog1, neg_inj] at hlogs
    rw [← hlogs, ProbabilityTheory.cgf, Real.exp_log hmgfpos]
  · intro heq
    have hcgf : ProbabilityTheory.cgf (logMass (ResidualLedger.lawOf G Q))
        (derivLaw (ResidualLedger.lawOf G Q) hsub R) 1
        = ∫ w, logMass (ResidualLedger.lawOf G Q) w
            ∂(derivLaw (ResidualLedger.lawOf G Q) hsub R) := by
      rw [ProbabilityTheory.cgf, ← heq, Real.log_exp]
    have hlogs : Real.log (renyiOrder G Q 2 R).toReal = Real.log (renyiOrder G Q 1 R).toReal := by
      rw [hlog2, hlog1, hcgf]
    have h2pos : 0 < (renyiOrder G Q 2 R).toReal := ENNReal.toReal_pos h2ne h2top
    have h1pos : 0 < (renyiOrder G Q 1 R).toReal := ENNReal.toReal_pos h1ne h1top
    have : (renyiOrder G Q 2 R).toReal = (renyiOrder G Q 1 R).toReal :=
      Real.log_injOn_pos (Set.mem_Ioi.2 h2pos) (Set.mem_Ioi.2 h1pos) hlogs
    rw [← ENNReal.ofReal_toReal h2top, ← ENNReal.ofReal_toReal h1top, this]

end PricedGrammars
