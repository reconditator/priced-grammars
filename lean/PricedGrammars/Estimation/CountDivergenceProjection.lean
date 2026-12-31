/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import PricedGrammars.Classical.Probability.KarlinOccupancy
import PricedGrammars.DerivationLaw.Divergence.RowKL
import PricedGrammars.DerivationLaw.Divergence.VisitWeightedLedger
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.AnchoredCountSystem
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.StructureChange.ChangeDivergenceReading

/-!
# The count function: the relative entropy of derivation laws, its convexity, and the bound on the
  divergence of every law

The count function of rows `P` at a vector `N` on productions is
`𝒦_P(N) = Σ_R Σ_{p∈R} N(p)·ln(N(p)/(N(R)·P(p|R)))` (`Skeleton.countDivergence`). The module
establishes three things about it.

* **It is the relative entropy of a context-free law.** For proper subcritical rows `Q` (zeros
  allowed) and proper, strictly positive, subcritical rows `P` on a skeleton, the relative
  entropy on the derivations from `s` of the law of `Q` against the law of `P` is the count
  function of `P` at the expected uses of the law of `Q`: `KL_s(P_Q ‖ P_P) = 𝒦_P(t^Q_s)`,
  `t^Q_s(p) = v^Q_s(R)·Q(p|R)`, where `v^Q_s` is the visitation of `Q` from `s`; the expected uses
  are the expected production counts of the law of `Q`.
* **It is convex.** For rows `P` strictly positive on every production, `𝒦_P` is convex on the
  nonnegative vectors on productions, and at an admissible grammar with start `s` it is strictly
  convex on the vectors that are strictly positive at every production and conserve flow with root
  mass `𝟙_s`. Both rest on the two-point log-sum inequality, the joint convexity of
  `(u, v) ↦ u·ln(u/v)`, and strictness rests on the fact that a strictly positive anchored flow is
  determined by its count rows `N(p)/N(R)`.
* **It bounds the divergence of every law.** Let `P` be proper, strictly positive, subcritical
  rows and `ν` any probability law on the derivations from `s` — context-free or not — whose
  expected production uses `t^ν_s` are finite. Then `ofReal 𝒦_P(t^ν_s) ≤ KL_s(ν ‖ P_P)`. The gap is
  explicit: for any proper rows `Q` reading the uses (`t^ν_s(p) = t^ν_s(R)·Q(p|R)`, the count
  ratios wherever `t^ν_s(R) > 0`),
  `KL_s(ν ‖ P_P) = KL(ν ‖ likelihoods of Q) + 𝒦_P(t^ν_s) + (1 − Σ_τ P_Q(τ))`, so equality forces `ν`
  to give every derivation its likelihood under `Q`. A finite divergence from a subcritical law, or
  finite expected uses, force finite expected size.

## Main results

### The relative entropy of a context-free law

* `Skeleton.expectedCountsUnder_derivationMeasure` — at proper subcritical rows `Q`, the
  expected production counts of the law of `Q` from `s` are `v^Q_s(R)·Q(p|R)`;
* `Skeleton.countDivergence_lawUses_eq` — at proper rows `Q` and any nonnegative `v` on the rules,
  the count function of `P` at `v(R)·Q(p|R)` is the weighted sum of row divergences
  `Σ_R v(R)·KL_R(Q ‖ P)`;
* `Skeleton.discreteRelEntropy_derivationMeasure_eq_countDivergence` — at proper
  subcritical `Q` and proper, strictly positive, subcritical `P`,
  `KL_s(P_Q ‖ P_P) = ofReal 𝒦_P(t^Q_s)`;
* `Skeleton.discreteRelEntropy_shareLaw_eq_countDivergence` — its pricing instance: at an
  admissible grammar with start `s` and charge `γ`, a share vector `m`, any arm, and a base law
  priced at a positive charge `γb`, a share vector `mb` and any arm,
  `KL_s(P_{γ,m} ‖ P⁰) = ofReal 𝒦_{P⁰}(t^m_s)`;
* `Skeleton.discreteRelEntropy_shareLaw_ne_top` — at two share vectors, each at its own admissible
  charge and arm, that relative entropy is finite.

### Convexity

* `Skeleton.mul_log_div_add_le` — the two-point log-sum inequality on pairs `u, v ≥ 0` with
  `v = 0 → u = 0`, at weights `a, b ≥ 0` with `a + b = 1`;
* `Skeleton.mul_log_div_add_lt` — its strict form at `u ≥ 0`, `v > 0`, weights `a, b > 0` and
  distinct ratios `u₁/v₁ ≠ u₂/v₂`;
* `Skeleton.convexOn_countDivergence` — at rows strictly positive on every production, `𝒦_P`
  is convex on the nonnegative vectors;
* `Skeleton.strictConvexOn_countDivergence` — at an admissible grammar with start `s` and rows
  strictly positive on every production, `𝒦_P` is strictly convex on the strictly positive vectors
  conserving flow with root mass `𝟙_s`.

### The bound on the divergence of every law

* `Skeleton.discreteRelEntropy_eq_add_countDivergence` — for a probability law `ν` with finite
  expected uses and proper, strictly positive, subcritical rows `P`, the split
  `KL_s(ν ‖ P_P) = KL(ν ‖ likelihoods of Q) + 𝒦_P(t^ν_s) + (1 − Σ_τ P_Q(τ))` at count rows `Q`;
* `Skeleton.ofReal_countDivergence_le_discreteRelEntropy` — the lower bound
  `ofReal 𝒦_P(t^ν_s) ≤ KL_s(ν ‖ P_P)`, for every probability law `ν` with finite expected uses and
  the same rows `P`;
* `Skeleton.measure_singleton_eq_of_discreteRelEntropy_eq`,
  `Skeleton.eq_derivationMeasure_of_discreteRelEntropy_eq` — its equality case: `ν` gives
  every derivation its likelihood under any count rows `Q`, and is the law of `Q` when `Q` is
  subcritical;
* `Skeleton.exists_isProperLaw_eq_ruleMass_mul` — every nonnegative count vector has proper
  count rows;
* `Skeleton.hasFiniteMeanSize_of_lintegral_ne_top`,
  `Skeleton.hasFiniteMeanSize_of_usesMeetCountConditions`,
  `Skeleton.hasFiniteMeanSize_of_discreteRelEntropy_ne_top` — finite expected uses, uses
  meeting count conditions, or a finite divergence from the law of proper subcritical rows give
  finite expected size;
* `Skeleton.tsum_ofReal_prob_le_one`, `Skeleton.hasSum_toReal_mul_useCount` — the
  likelihoods of proper rows have total mass at most one; expected uses as a sum over derivations;
* `Skeleton.poweredSum_ne_top_of_discoveryExponent_lt` — for proper rows the powered sum is
  finite at every order above the discovery exponent `Skeleton.discoveryExponent`.

## Modeling decisions

* The count function is the real-valued `Skeleton.countDivergence`, with `0·ln 0 = 0`; at
  nonnegative vectors and strictly positive rows its junk case does not arise.
* The relative entropy is `InformationTheory.discreteRelEntropy`, the `[0, ∞]`-valued sum of
  the integrand `InformationTheory.klTerm`, so identities with the count function are read through
  `ENNReal.ofReal`. The divergence from the likelihoods of rows `Q` that may not be subcritical is
  written with `InformationTheory.discDiv` on `ENNReal.ofReal (τ.prob Q)`. The split is the general
  one of `InformationTheory.tsum_klTerm_eq_add` (module `DataProcessing`) read at the likelihoods
  of `P` and of `Q`.
* A law on derivations is any measure `ν` on `Der(s)` (a probability measure where stated); its
  expected uses are the lower integrals of `derivProductionCount`, read as reals through
  `Skeleton.expectedCountsUnder` once they are finite.
* The expected uses of rows `Q` are written `fun R p => treeLawVisitation Q s R * Q R p`; for the
  drawn rows of a share vector this is `Skeleton.drawnUses` by definition.
* The base law of the pricing instance only needs a positive charge: admissibility at `γ` gives the
  grammar clauses (every rule reachable from `s`, every rule productive), and a positive
  charge is active.
* The rows `P` of the convexity statements enter only through their positivity: the statements
  hold for any strictly positive rows, in particular for the drawn rows of a share vector at a
  positive charge.
* The count rows are a statistic, not a new object: any proper `Q` with
  `t^ν_s(p) = t^ν_s(R)·Q(p|R)` is admitted, and one always exists
  (`exists_isProperLaw_eq_ruleMass_mul`); the count rows `N(p)/N(R)` of a vector are used only to
  compare two vectors. They are computed from the uses; they are not the pricing output of a
  charge and a share vector.

## Scope

* The identity for a context-free law needs `P` strictly positive and both laws subcritical; `Q`
  may vanish on productions.
* Convexity is proved only at rows strictly positive on every production. Strict convexity is
  proved only on the strictly positive vectors conserving flow with root mass `𝟙_s`, at an
  admissible grammar (where such vectors are anchored); on vectors with zeros the count function
  can be affine along a segment
  (`CountConditionsTrap.not_strictConvexOn_countDivergence_of_conservesFlow`, in
  `Witness/CountConditionsTrapWitness`), and it is strictly convex on the anchored ones
  (`Skeleton.strictConvexOn_countDivergence_of_isAnchored`, in `CountConditionsClosest`).
* For an arbitrary law the comparison rows `P` must be proper, strictly positive and subcritical.
  The lower bound and its equality case need finite expected uses of `ν`. The equality case
  identifies `ν` with a law on derivations only when the count rows are subcritical; otherwise it
  says that `ν` charges every derivation with the likelihood of the count rows.
* Nothing here concerns minimisers, or count conditions beyond the finiteness reading.

## Tags

relative entropy, M-projection, count function, expected uses, tree-law visitation, derivation law,
Pythagorean identity, log-sum inequality, joint convexity, strict convexity, flow

-/

@[expose] public section
section LawRelativeEntropy

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected counts of a derivation law.** At proper subcritical rows `Q`, the expected
production counts of the law of `Q` from `s` are the tree-law visitation times the row. -/
theorem expectedCountsUnder_derivationMeasure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (s : V) :
    G.expectedCountsUnder (G.derivationMeasure Q hQ s) =
      fun R p => G.treeLawVisitation Q s R * Q R p := by
  funext R p
  rw [expectedCountsUnder_apply]
  have hc : ∀ τ : G.Derivation s, DerivationLaw.derivProductionCount G p τ =
      ((Derivation.useCount ⟨R, p⟩ τ : ℕ) : ℝ≥0∞) := fun τ =>
    (VisitationNeumann.useCount_cast p τ).symm
  simp only [hc]
  rw [VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p, ← treeLawVisitation_eq,
    ENNReal.toReal_ofReal (mul_nonneg (treeLawVisitation_nonneg hQ.1 s R) (hQ.1 R p))]

omit [DecidableEq V] in
/-- **The count function at visits times rows.** For proper rows `Q`, any rows `P` and any
nonnegative `v` on the rules, the count function of `P` at `v(R)·Q(p|R)` is the sum over the rules
of `v(R)` times the divergence of the row of `Q` from the row of `P`. -/
theorem countDivergence_lawUses_eq {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (P : G.ProdFun)
    {v : V → ℝ} (hv : ∀ R, 0 ≤ v R) :
    G.countDivergence P (fun R p => v R * Q R p) = ∑ R, v R * VisitKL.rowKL G Q P R := by
  rw [countDivergence_eq]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [VisitKL.rowKL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases (hv R).eq_or_lt with h0 | hpos
  · simp [← h0]
  have hmass : G.ruleMass (fun R p => v R * Q R p) R = v R := by
    rw [ruleMass_apply, ← Finset.mul_sum, hQ.2 R, mul_one]
  rw [hmass, mul_div_mul_left _ _ hpos.ne', mul_assoc]

/-- **The count function is the relative entropy of derivation laws.** At proper subcritical
rows `Q` (zeros allowed) and proper, strictly positive, subcritical rows `P`, the relative entropy
on `Der(s)` of the law of `Q` against the law of `P` is the count function of `P` at the expected
uses `v^Q_s(R)·Q(p|R)` of the law of `Q`. -/
theorem discreteRelEntropy_derivationMeasure_eq_countDivergence {Q P : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V) :
    InformationTheory.discreteRelEntropy (G.derivationMeasure Q hQ s)
        (G.derivationMeasure P hP s) =
      ENNReal.ofReal (G.countDivergence P (fun R p => G.treeLawVisitation Q s R * Q R p)) := by
  rw [InformationTheory.discreteRelEntropy_eq,
    (discDiv_derivationMeasure_eq_ofReal hQ hsub hP hPpos hPsub s).1,
    treeDivergence_eq_sum_treeLawVisitation hQ hsub hPpos s,
    countDivergence_lawUses_eq hQ P (treeLawVisitation_nonneg hQ.1 s)]

/-- **The pricing instance.** At an admissible grammar with start `s` and charge `γ`, a share vector
`m` on either arm, and the base law `P⁰` priced at a positive charge `γb` and a share vector `mb` on
either arm: the relative entropy on `Der(s)` of the law at `(γ, m)` against `P⁰` is the count
function of `P⁰` at the expected uses `t^m_s` of the former,
`KL_s(P_{γ,m} ‖ P⁰) = ofReal 𝒦_{P⁰}(t^m_s)`. -/
theorem discreteRelEntropy_shareLaw_eq_countDivergence {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut cutb : Bool) {m γb mb : G.ProdFun}
    (hm : G.IsShareVector m) (hγb : G.IsPositiveCharge γb) (hmb : G.IsShareVector mb) :
    InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cutb γb mb s) =
      ENNReal.ofReal (G.countDivergence (G.drawnChart cutb γb mb) (G.drawnUses cut γ m s)) := by
  have hadmb : G.IsAdmissibleGrammar s γb :=
    ⟨hadm.preconditioned, hadm.productive, hγb.isActiveCharge s⟩
  obtain ⟨hQ, -, hQsub⟩ := drawnChart_safe hadm cut hm
  obtain ⟨hP, hPpos, hPsub⟩ := drawnChart_safe hadmb cutb hmb
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ, G.shareLaw_of_isProperLaw cutb γb mb s hP,
    discreteRelEntropy_derivationMeasure_eq_countDivergence hQ hQsub hP hPpos hPsub s]
  rfl

/-- **Two share vectors have finite divergence**: the priced laws from `s` at two share vectors,
each at its own admissible charge and arm, have a finite relative entropy. -/
theorem discreteRelEntropy_shareLaw_ne_top {s : V} {γ γ' m m' : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hadm' : G.IsAdmissibleGrammar s γ') (cut cut' : Bool)
    (hm : G.IsShareVector m) (hm' : G.IsShareVector m') :
    InformationTheory.discreteRelEntropy (G.shareLaw cut γ m s) (G.shareLaw cut' γ' m' s) ≠ ⊤ := by
  rw [discreteRelEntropy_shareLaw_eq_countDivergence hadm cut cut' hm hadm'.charge_pos hm']
  exact ENNReal.ofReal_ne_top

end Skeleton

end PricedGrammars

end LawRelativeEntropy

section CountConvexity

open scoped ENNReal
open Matrix

namespace PricedGrammars

namespace Skeleton

/-- **The two-point log-sum inequality** (joint convexity of `(u, v) ↦ u·ln(u/v)`), on pairs
`u, v ≥ 0` with `v = 0 → u = 0`, at weights `a, b ≥ 0` with `a + b = 1`. -/
theorem mul_log_div_add_le {u₁ u₂ v₁ v₂ a b : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) (h₁ : v₁ = 0 → u₁ = 0) (h₂ : v₂ = 0 → u₂ = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) ≤
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp
  rcases hv₁.eq_or_lt with hv₁0 | hv₁0
  · rw [← hv₁0, h₁ hv₁0.symm]
    simp only [mul_zero, zero_add, zero_div, Real.log_zero]
    rw [mul_div_mul_left _ _ hb0.ne', mul_assoc]
  rcases hv₂.eq_or_lt with hv₂0 | hv₂0
  · rw [← hv₂0, h₂ hv₂0.symm]
    simp only [mul_zero, add_zero, zero_div, Real.log_zero]
    rw [mul_div_mul_left _ _ ha0.ne', mul_assoc]
  set v := a * v₁ + b * v₂ with hv
  have hvpos : 0 < v := by positivity
  have key := Real.convexOn_mul_log.2 (Set.mem_Ici.2 (div_nonneg hu₁ hv₁0.le))
    (Set.mem_Ici.2 (div_nonneg hu₂ hv₂0.le)) (div_nonneg (mul_nonneg ha hv₁0.le) hvpos.le)
    (div_nonneg (mul_nonneg hb hv₂0.le) hvpos.le)
    (by rw [← add_div, ← hv, div_self hvpos.ne'])
  simp only [smul_eq_mul] at key
  have e₁ : a * v₁ / v * (u₁ / v₁) + b * v₂ / v * (u₂ / v₂) = (a * u₁ + b * u₂) / v := by
    field_simp
  rw [e₁] at key
  have := mul_le_mul_of_nonneg_left key hvpos.le
  calc (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / v)
      = v * ((a * u₁ + b * u₂) / v * Real.log ((a * u₁ + b * u₂) / v)) := by
        field_simp
    _ ≤ v * (a * v₁ / v * (u₁ / v₁ * Real.log (u₁ / v₁)) +
          b * v₂ / v * (u₂ / v₂ * Real.log (u₂ / v₂))) := this
    _ = a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
        field_simp

/-- **The strict two-point log-sum inequality**: at `u ≥ 0`, positive `v`, positive weights and
distinct ratios `u₁/v₁ ≠ u₂/v₂` the inequality of `mul_log_div_add_le` is strict (the weights need
not sum to one). -/
theorem mul_log_div_add_lt {u₁ u₂ v₁ v₂ a b : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 < v₁)
    (hv₂ : 0 < v₂) (ha : 0 < a) (hb : 0 < b) (hne : u₁ / v₁ ≠ u₂ / v₂) :
    (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / (a * v₁ + b * v₂)) <
      a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
  set v := a * v₁ + b * v₂ with hv
  have hvpos : 0 < v := by positivity
  have key := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.2 (div_nonneg hu₁ hv₁.le))
    (Set.mem_Ici.2 (div_nonneg hu₂ hv₂.le)) hne (div_pos (mul_pos ha hv₁) hvpos)
    (div_pos (mul_pos hb hv₂) hvpos)
    (by rw [← add_div, ← hv, div_self hvpos.ne'])
  simp only [smul_eq_mul] at key
  have e₁ : a * v₁ / v * (u₁ / v₁) + b * v₂ / v * (u₂ / v₂) = (a * u₁ + b * u₂) / v := by
    field_simp
  rw [e₁] at key
  have := mul_lt_mul_of_pos_left key hvpos
  calc (a * u₁ + b * u₂) * Real.log ((a * u₁ + b * u₂) / v)
      = v * ((a * u₁ + b * u₂) / v * Real.log ((a * u₁ + b * u₂) / v)) := by
        field_simp
    _ < v * (a * v₁ / v * (u₁ / v₁ * Real.log (u₁ / v₁)) +
          b * v₂ / v * (u₂ / v₂ * Real.log (u₂ / v₂))) := this
    _ = a * (u₁ * Real.log (u₁ / v₁)) + b * (u₂ * Real.log (u₂ / v₂)) := by
        field_simp

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The count function is convex** on the nonnegative vectors on productions, at rows `P`
strictly positive on every production. -/
theorem convexOn_countDivergence {P : G.ProdFun} (hP : G.IsPositiveLaw P) :
    ConvexOn ℝ {N : G.ProdFun | ∀ R (p : G.Production R), 0 ≤ N R p} (G.countDivergence P) := by
  refine ⟨fun N hN M hM a b ha hb _ R p => ?_, fun N hN M hM a b ha hb hab => ?_⟩
  · exact add_nonneg (mul_nonneg ha (hN R p)) (mul_nonneg hb (hM R p))
  have hmass : ∀ R, G.ruleMass (a • N + b • M) R = a * G.ruleMass N R + b * G.ruleMass M R :=
    fun R => by
      simp only [ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
  have hz : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 ≤ N R p) → ∀ R (p : G.Production R),
      G.ruleMass N R * P R p = 0 → N R p = 0 := fun N hN R p h => by
    rcases mul_eq_zero.1 h with h | h
    · rw [ruleMass_apply] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN R q).1 h p (Finset.mem_univ p)
    · exact absurd h (hP R p).ne'
  have hmnn : ∀ N : G.ProdFun, (∀ R (p : G.Production R), 0 ≤ N R p) → ∀ R, 0 ≤ G.ruleMass N R :=
    fun N hN R => by rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hN R q
  simp only [countDivergence_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun R _ => Finset.sum_le_sum fun p _ => ?_
  have e : (a • N + b • M) R p = a * N R p + b * M R p := rfl
  rw [e, hmass R]
  have h := mul_log_div_add_le (hN R p) (hM R p) (mul_nonneg (hmnn N hN R) (hP R p).le)
    (mul_nonneg (hmnn M hM R) (hP R p).le) (hz N hN R p) (hz M hM R p) ha hb hab
  rw [show a * (G.ruleMass N R * P R p) + b * (G.ruleMass M R * P R p) =
    (a * G.ruleMass N R + b * G.ruleMass M R) * P R p by ring] at h
  linarith

/-- **The count function is strictly convex on the strictly positive flows from `s`.** At an
admissible grammar with start `s` and rows `P` strictly positive on every production, `𝒦_P` is
strictly convex on the vectors strictly positive at every production that conserve flow with root
mass `𝟙_s`. -/
theorem strictConvexOn_countDivergence [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {P : G.ProdFun} (hP : G.IsPositiveLaw P) :
    StrictConvexOn ℝ
      {N : G.ProdFun | (∀ R (p : G.Production R), 0 < N R p) ∧ G.ConservesFlow N (Pi.single s 1)}
      (G.countDivergence P) := by
  refine ⟨fun N hN M hM a b ha hb hab => ⟨fun R p => ?_, ?_⟩, fun N hN M hM hNM a b ha hb hab => ?_⟩
  · rcases ha.eq_or_lt with ha0 | ha0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hM.1 R p
    · exact add_pos_of_pos_of_nonneg (mul_pos ha0 (hN.1 R p)) (mul_nonneg hb (hM.1 R p).le)
  · have h := (hN.2.const_mul ha).add (hM.2.const_mul hb)
    rw [← add_smul, hab, one_smul] at h
    exact h
  have hmass : ∀ R, G.ruleMass (a • N + b • M) R = a * G.ruleMass N R + b * G.ruleMass M R :=
    fun R => by
      simp only [ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
  have hmpos : ∀ K : G.ProdFun, (∀ R (p : G.Production R), 0 < K R p) → ∀ R (p : G.Production R),
      0 < G.ruleMass K R := fun K hK R p => by
    rw [ruleMass_apply]
    exact lt_of_lt_of_le (hK R p) (Finset.single_le_sum (fun q _ => (hK R q).le)
      (Finset.mem_univ p))
  -- one production where the count rows differ
  obtain ⟨R₀, p₀, hne⟩ : ∃ R, ∃ p : G.Production R,
      N R p / G.ruleMass N R ≠ M R p / G.ruleMass M R := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hNM (Skeleton.eq_of_isAnchored_of_countRows_eq hN.2 hM.2 (isAnchored_of_isCountTarget
  hadm hN.1) hall)
  have hterm : ∀ R (p : G.Production R),
      (a * N R p + b * M R p) *
          Real.log ((a * N R p + b * M R p) /
            ((a * G.ruleMass N R + b * G.ruleMass M R) * P R p)) ≤
        a * (N R p * Real.log (N R p / (G.ruleMass N R * P R p))) +
          b * (M R p * Real.log (M R p / (G.ruleMass M R * P R p))) := fun R p => by
    have h := mul_log_div_add_le (hN.1 R p).le (hM.1 R p).le
      (mul_pos (hmpos N hN.1 R p) (hP R p)).le (mul_pos (hmpos M hM.1 R p) (hP R p)).le
      (fun h => absurd h (mul_pos (hmpos N hN.1 R p) (hP R p)).ne')
      (fun h => absurd h (mul_pos (hmpos M hM.1 R p) (hP R p)).ne') ha.le hb.le hab
    rw [show a * (G.ruleMass N R * P R p) + b * (G.ruleMass M R * P R p) =
      (a * G.ruleMass N R + b * G.ruleMass M R) * P R p by ring] at h
    exact h
  have hstrict :
      (a * N R₀ p₀ + b * M R₀ p₀) *
          Real.log ((a * N R₀ p₀ + b * M R₀ p₀) /
            ((a * G.ruleMass N R₀ + b * G.ruleMass M R₀) * P R₀ p₀)) <
        a * (N R₀ p₀ * Real.log (N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀))) +
          b * (M R₀ p₀ * Real.log (M R₀ p₀ / (G.ruleMass M R₀ * P R₀ p₀))) := by
    have hne' : N R₀ p₀ / (G.ruleMass N R₀ * P R₀ p₀) ≠
        M R₀ p₀ / (G.ruleMass M R₀ * P R₀ p₀) := by
      rw [← div_div, ← div_div]
      exact fun h => hne ((div_left_inj' (hP R₀ p₀).ne').1 h)
    have h := mul_log_div_add_lt (hN.1 R₀ p₀).le (hM.1 R₀ p₀).le
      (mul_pos (hmpos N hN.1 R₀ p₀) (hP R₀ p₀)) (mul_pos (hmpos M hM.1 R₀ p₀) (hP R₀ p₀))
      ha hb hne'
    rw [show a * (G.ruleMass N R₀ * P R₀ p₀) + b * (G.ruleMass M R₀ * P R₀ p₀) =
      (a * G.ruleMass N R₀ + b * G.ruleMass M R₀) * P R₀ p₀ by ring] at h
    exact h
  simp only [countDivergence_eq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun R _ => Finset.sum_le_sum fun p _ => ?_)
    ⟨R₀, Finset.mem_univ _, Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩⟩
  · rw [show (a • N + b • M) R p = a * N R p + b * M R p from rfl, hmass R]
    exact hterm R p
  · rw [show (a • N + b • M) R₀ p = a * N R₀ p + b * M R₀ p from rfl, hmass R₀]
    exact hterm R₀ p
  · rw [show (a • N + b • M) R₀ p₀ = a * N R₀ p₀ + b * M R₀ p₀ from rfl, hmass R₀]
    exact hstrict

end Skeleton

end PricedGrammars

end CountConvexity

section DivergenceBound

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **Expected uses as a sum over derivations.** For a probability law `ν` on `Der(s)` whose
expected uses of `p` are finite, the real expected uses are the sum of `ν{τ}·#uses_p(τ)`. -/
theorem hasSum_toReal_mul_useCount (ν : Measure (G.Derivation s)) [IsProbabilityMeasure ν]
    {R : V} (p : G.Production R)
    (hfin : ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤) :
    HasSum (fun τ => (ν {τ}).toReal * (τ.useCount ⟨R, p⟩ : ℝ))
      (G.expectedCountsUnder ν R p) := by
  have he : ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν =
      ∑' τ, ν {τ} * DerivationLaw.derivProductionCount G p τ := by
    rw [lintegral_countable']
    exact tsum_congr fun τ => mul_comm _ _
  rw [expectedCountsUnder_apply, he]
  rw [he] at hfin
  have h := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq fun τ => ENNReal.mul_ne_top (measure_ne_top ν _)
    (by rw [← VisitationNeumann.useCount_cast]; exact ENNReal.natCast_ne_top _)] at h
  refine h.congr_fun fun τ => ?_
  rw [ENNReal.toReal_mul, ← VisitationNeumann.useCount_cast, ENNReal.toReal_natCast]

omit [DecidableEq V] in
/-- The likelihoods of proper rows over the derivations from `s` have total mass at most one. -/
theorem tsum_ofReal_prob_le_one {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (s : V) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ≤ 1 := by
  calc ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q)
      = DerivationLaw.mass (ResidualLedger.lawOf G Q) s := by
        rw [DerivationLaw.mass]
        exact tsum_congr fun τ => by
          rw [VisitKL.weight_lawOf hQ.1 hQ.2 τ, EntropyLedger.prob_eq_treeProb]
    _ ≤ 1 := DerivationLaw.mass_le_one _ s

/-- **The Pythagorean split of the divergence at the count rows.** Let `ν` be a probability law
on `Der(s)` with finite expected uses `U`, `P` proper, strictly positive and subcritical rows, and
`Q` proper rows reading the uses (`U(p) = U(R)·Q(p|R)`). Then `KL_s(ν ‖ P_P)` is the divergence of
`ν` from the likelihoods of `Q`, plus the count function `𝒦_P(U)`, plus the mass the likelihoods of
`Q` miss. -/
theorem discreteRelEntropy_eq_add_countDivergence (ν : Measure (G.Derivation s))
    [IsProbabilityMeasure ν]
    (hfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hUQ : ∀ R (p : G.Production R),
      G.expectedCountsUnder ν R p = G.ruleMass (G.expectedCountsUnder ν) R * Q R p) :
    InformationTheory.discreteRelEntropy ν (G.derivationMeasure P hP s) =
      InformationTheory.discDiv (fun τ => ν {τ}) (fun τ => ENNReal.ofReal (τ.prob Q)) +
        ENNReal.ofReal (G.countDivergence P (G.expectedCountsUnder ν)) +
        ENNReal.ofReal (1 - ∑' τ : G.Derivation s, τ.prob Q) := by
  set U := G.expectedCountsUnder ν with hUdef
  have hUnn : ∀ R (p : G.Production R), 0 ≤ U R p := fun R p => ENNReal.toReal_nonneg
  have hmass : ∀ R, 0 ≤ G.ruleMass U R := fun R => by
    rw [ruleMass_apply]; exact Finset.sum_nonneg fun p _ => hUnn R p
  have hUeq : U = fun R p => G.ruleMass U R * Q R p := funext fun R => funext fun p => hUQ R p
  have hsum : ∀ R (p : G.Production R),
      HasSum (fun τ => (ν {τ}).toReal * (τ.useCount ⟨R, p⟩ : ℝ)) (U R p) := fun R p =>
    hasSum_toReal_mul_useCount ν p (hfin R p)
  -- productions used by a charged derivation have positive rows
  have hQused : ∀ τ : G.Derivation s, 0 < (ν {τ}).toReal →
      ∀ T (p : G.Production T), 0 < τ.useCount ⟨T, p⟩ → 0 < Q T p := by
    intro τ hτ T p hc
    have hle : (ν {τ}).toReal * (τ.useCount ⟨T, p⟩ : ℝ) ≤ U T p :=
      le_hasSum (hsum T p) τ fun σ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    have hpos : 0 < U T p := lt_of_lt_of_le (mul_pos hτ (by exact_mod_cast hc)) hle
    rw [hUQ T p] at hpos
    exact (hQ.1 T p).lt_of_ne fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  -- the likelihoods of `P` sum to one
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  have hPsing : ∀ τ : G.Derivation s, G.derivationMeasure P hP s {τ} =
      ENNReal.ofReal (τ.prob P) := fun τ => RootConditioning.derivationMeasure_singleton G hP hPsub
          τ
  have hys : HasSum (fun τ : G.Derivation s => τ.prob P) 1 := by
    have h1 := ProbabilityTheory.Occupancy.tsum_measure_singleton (G.derivationMeasure P hP s)
    have h := ENNReal.hasSum_toReal (h1.symm ▸ ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun τ => measure_ne_top _ _, h1, ENNReal.toReal_one] at h
    exact h.congr_fun fun τ => by
      rw [hPsing, ENNReal.toReal_ofReal (Derivation.prob_nonneg hP.1 τ)]
  -- the likelihoods of `Q` have total mass at most one
  have hQtop : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_ofReal_prob_le_one hQ s)
  have hzs : Summable fun τ : G.Derivation s => τ.prob Q :=
    (ENNReal.summable_toReal hQtop).congr fun τ =>
      ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ)
  have hz1 : ∑' τ : G.Derivation s, τ.prob Q ≤ 1 := by
    rw [← tsum_congr fun τ => ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 τ),
      ← ENNReal.tsum_toReal_eq fun τ => ENNReal.ofReal_ne_top]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((tsum_ofReal_prob_le_one hQ s).trans_eq ENNReal.ofReal_one.symm)
  -- the log-linear statistic and its expectation
  set w : G.ProdFun := fun T p => Real.log (Q T p) - Real.log (P T p) with hwdef
  have hxL : HasSum (fun τ : G.Derivation s => (ν {τ}).toReal *
      ∑ T, ∑ p : G.Production T, (τ.useCount ⟨T, p⟩ : ℝ) * w T p)
      (∑ T, ∑ p : G.Production T, U T p * w T p) := by
    have h := hasSum_sum fun T (_ : T ∈ Finset.univ) =>
      hasSum_sum fun p (_ : p ∈ Finset.univ) => (hsum T p).mul_right (w T p)
    refine h.congr_fun fun τ => ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun p _ => by ring
  have hD : ∑ T, ∑ p : G.Production T, U T p * w T p = G.countDivergence P U := by
    conv_rhs => rw [hUeq]
    rw [countDivergence_lawUses_eq hQ P hmass]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [VisitKL.rowKL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hUQ T p]
    rcases (hQ.1 T p).eq_or_lt with h0 | hq
    · simp [← h0]
    · rw [hwdef, Real.log_div hq.ne' (hPpos T p).ne']
      ring
  have hDnn : 0 ≤ G.countDivergence P U := by
    conv_rhs => rw [hUeq]
    rw [countDivergence_lawUses_eq hQ P hmass]
    exact Finset.sum_nonneg fun R _ =>
      mul_nonneg (hmass R) (DivergenceRigidity.rowKL_nonneg hQ hP hPpos R)
  rw [InformationTheory.discreteRelEntropy_eq, InformationTheory.discDiv,
    InformationTheory.discDiv, ← hD, ← hxL.tsum_eq]
  simp only [hPsing, ENNReal.toReal_ofReal (Derivation.prob_nonneg hP.1 _),
    ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 _)]
  refine InformationTheory.tsum_klTerm_eq_add (fun τ => ENNReal.toReal_nonneg)
    (fun τ => Derivation.prob_pos_of_useCount fun T p _ => hPpos T p) hys
    (fun τ => Derivation.prob_nonneg hQ.1 τ) hzs hz1
    (fun τ hτ => Derivation.prob_pos_of_useCount (hQused τ hτ)) (fun τ hτ => ?_)
    hxL.summable (by rw [hxL.tsum_eq, hD]; exact hDnn)
  exact Derivation.log_prob_sub_log_prob_eq_sum (fun T p _ => hPpos T p) (hQused τ hτ)

omit [DecidableEq V] in
/-- **Every nonnegative count vector has proper count rows**: given any proper rows `P`, a
nonnegative vector `N` on productions has proper rows `Q` with `N(p) = N(R)·Q(p|R)` at every
production, the count ratios where `N(R) > 0`. -/
theorem exists_isProperLaw_eq_ruleMass_mul {P : G.ProdFun} (hP : G.IsProperLaw P)
    {N : G.ProdFun} (hN : ∀ R (p : G.Production R), 0 ≤ N R p) :
    ∃ Q : G.ProdFun, G.IsProperLaw Q ∧ ∀ R (p : G.Production R), N R p = G.ruleMass N R * Q R p
        := by
  classical
  refine ⟨fun R p => if G.ruleMass N R = 0 then P R p else N R p / G.ruleMass N R,
    ⟨fun R p => ?_, fun R => ?_⟩, fun R p => ?_⟩
  · dsimp only
    split_ifs
    · exact hP.1 R p
    · exact div_nonneg (hN R p) (by rw [ruleMass_apply]; exact Finset.sum_nonneg fun q _ => hN R q)
  · dsimp only
    split_ifs with h
    · exact hP.2 R
    · rw [← Finset.sum_div, ← ruleMass_apply, div_self h]
  · dsimp only
    split_ifs with h
    · rw [h, zero_mul]
      rw [ruleMass_apply] at h
      exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN R q).1 h p (Finset.mem_univ p)
    · rw [mul_div_cancel₀ _ h]

/-- **The count function bounds the divergence of every law.** For a probability law `ν` on
`Der(s)` with finite expected uses `t^ν_s` and proper, strictly positive, subcritical rows `P`:
`ofReal 𝒦_P(t^ν_s) ≤ KL_s(ν ‖ P_P)`. -/
theorem ofReal_countDivergence_le_discreteRelEntropy (ν : Measure (G.Derivation s))
    [IsProbabilityMeasure ν]
    (hfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) :
    ENNReal.ofReal (G.countDivergence P (G.expectedCountsUnder ν)) ≤
      InformationTheory.discreteRelEntropy ν (G.derivationMeasure P hP s) := by
  obtain ⟨Q, hQ, hUQ⟩ := exists_isProperLaw_eq_ruleMass_mul hP
    (N := G.expectedCountsUnder ν) fun R p => ENNReal.toReal_nonneg
  rw [discreteRelEntropy_eq_add_countDivergence ν hfin hP hPpos hPsub hQ hUQ]
  exact le_add_right le_add_self

/-- **The equality case: the law is the law of its count rows.** If a probability law `ν` on
`Der(s)` with finite expected uses `t^ν_s` has `KL_s(ν ‖ P_P) = ofReal 𝒦_P(t^ν_s)`, then `ν` gives
every derivation the likelihood under any proper rows `Q` reading the uses (`t^ν_s(p) =
t^ν_s(R)·Q(p|R)`). Here `P` is proper, strictly positive and subcritical. -/
theorem measure_singleton_eq_of_discreteRelEntropy_eq (ν : Measure (G.Derivation s))
    [IsProbabilityMeasure ν]
    (hfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hUQ : ∀ R (p : G.Production R),
      G.expectedCountsUnder ν R p = G.ruleMass (G.expectedCountsUnder ν) R * Q R p)
    (heq : InformationTheory.discreteRelEntropy ν (G.derivationMeasure P hP s) =
      ENNReal.ofReal (G.countDivergence P (G.expectedCountsUnder ν))) (τ : G.Derivation s) :
    ν {τ} = ENNReal.ofReal (τ.prob Q) := by
  rw [discreteRelEntropy_eq_add_countDivergence ν hfin hP hPpos hPsub hQ hUQ,
    add_right_comm] at heq
  have h0 := (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (heq.trans (zero_add _).symm)
  have hA := (add_eq_zero.1 h0).1
  rw [InformationTheory.discDiv, ENNReal.tsum_eq_zero] at hA
  have h := (InformationTheory.klTerm_eq_zero_iff ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg).1 (hA τ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν {τ}), h,
    ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]

/-- **The equality case at subcritical count rows.** If a probability law `ν` on `Der(s)` with
finite expected uses `t^ν_s` has `KL_s(ν ‖ P_P) = ofReal 𝒦_P(t^ν_s)`, and `Q` is proper subcritical
rows reading the uses (`t^ν_s(p) = t^ν_s(R)·Q(p|R)`), then `ν` is the law of `Q`. Here the rows `P`,
with derivation law `P_P` and count function `𝒦_P`, are proper, strictly positive and subcritical.
-/
theorem eq_derivationMeasure_of_discreteRelEntropy_eq (ν : Measure (G.Derivation s))
    [IsProbabilityMeasure ν]
    (hfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQsub : G.IsSubcriticalLaw Q)
    (hUQ : ∀ R (p : G.Production R),
      G.expectedCountsUnder ν R p = G.ruleMass (G.expectedCountsUnder ν) R * Q R p)
    (heq : InformationTheory.discreteRelEntropy ν (G.derivationMeasure P hP s) =
      ENNReal.ofReal (G.countDivergence P (G.expectedCountsUnder ν))) :
    ν = G.derivationMeasure Q hQ s := by
  rw [Measure.ext_iff_singleton]
  intro τ
  rw [measure_singleton_eq_of_discreteRelEntropy_eq ν hfin hP hPpos hPsub hQ hUQ heq τ,
    RootConditioning.derivationMeasure_singleton G hQ hQsub τ]

/-- **Finite expected uses give finite mean size.** -/
theorem hasFiniteMeanSize_of_lintegral_ne_top (ν : Measure (G.Derivation s))
    (hfin : ∀ R (p : G.Production R), ∫⁻ τ, DerivationLaw.derivProductionCount G p τ ∂ν ≠ ⊤) :
    G.HasFiniteMeanSize ν := by
  rw [HasFiniteMeanSize, lintegral_nodeCount_eq_sum_lintegral_useCount]
  refine ENNReal.sum_ne_top.2 fun a _ => ?_
  have h := hfin a.1 a.2
  simp only [← VisitationNeumann.useCount_cast] at h
  exact h

/-- **Expected uses meeting the count conditions give finite mean size.** -/
theorem hasFiniteMeanSize_of_usesMeetCountConditions {k : ℕ} {a : Fin k → G.ProdFun}
    {abar : Fin k → ℝ} {ν : Measure (G.Derivation s)} (h : G.UsesMeetCountConditions a abar ν) :
    G.HasFiniteMeanSize ν :=
  hasFiniteMeanSize_of_lintegral_ne_top ν h.1

/-- **Finite divergence from a subcritical law forces finite mean size.** A probability law `ν`
on `Der(s)` at finite divergence from the law of proper subcritical rows `P` has finite expected
size. -/
theorem hasFiniteMeanSize_of_discreteRelEntropy_ne_top (ν : Measure (G.Derivation s))
    [IsProbabilityMeasure ν] {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P)
    (h : InformationTheory.discreteRelEntropy ν (G.derivationMeasure P hP s) ≠ ⊤) :
    G.HasFiniteMeanSize ν := by
  have := isProbabilityMeasure_derivationMeasure hP hPsub s
  obtain ⟨t, ht, hmom⟩ := exists_pos_lintegral_exp_nodeCount_ne_top P hP hPsub
  by_contra hns
  refine h ?_
  rw [InformationTheory.discreteRelEntropy_eq]
  refine TreeTail.discDiv_eq_top_of_expProgeny _ _ ?_ ?_ ?_ (Real.one_lt_exp_iff.2 ht) ?_
  · rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _
  · rw [InformationTheory.tsum_measure_singleton]; exact measure_ne_top _ _
  · rw [HasFiniteMeanSize, lintegral_countable', not_not] at hns
    rw [TreeTail.expProgeny, ← hns]
    exact tsum_congr fun τ => mul_comm _ _
  · have e := hmom s
    rw [lintegral_countable'] at e
    refine ne_of_eq_of_ne (tsum_congr fun τ => ?_) e
    rw [mul_comm, ← ENNReal.ofReal_pow (Real.exp_pos t).le, ← Real.exp_nat_mul,
      mul_comm ((DerivationLaw.nodeCount τ : ℕ) : ℝ) t]

open scoped BigOperators in
/-- **Above the discovery exponent the powered sum is finite**, for every proper law. -/
theorem poweredSum_ne_top_of_discoveryExponent_lt {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    {β : ℝ} (hβ : G.discoveryExponent Q s < β) : G.poweredSum Q β s ≠ ⊤ := by
  have hne : ({k : ℝ | 0 ≤ k ∧ G.poweredSum Q k s ≠ ⊤} : Set ℝ).Nonempty := by
    refine ⟨1, zero_le_one, ?_⟩
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    simpa only [poweredSum_eq, ENNReal.rpow_one] using tsum_ofReal_prob_le_one hQ s
  rw [discoveryExponent_eq] at hβ
  obtain ⟨k, ⟨-, hk⟩, hkβ⟩ := exists_lt_of_csInf_lt hne hβ
  exact ne_top_of_le_ne_top hk (poweredSum_antitone_of_isProperLaw hQ s hkβ.le)

end Skeleton

end PricedGrammars

end DivergenceBound
