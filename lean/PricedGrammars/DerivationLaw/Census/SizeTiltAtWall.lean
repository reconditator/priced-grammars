/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.Charge.CutSkeletonChoice
import PricedGrammars.DerivationLaw.BranchingProcess.PointFloor
import PricedGrammars.DerivationLaw.BranchingProcess.ProperLawRadius
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.DerivationLaw.Enumeration.FiniteDerivationSets
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The size tilt at its radius of convergence: criticality there, and a general base below, at and
  beyond it

For strictly positive rows `Q` on a grammar, the size transform `Z^x_R = Σ_τ x^{|τ|}·Q(τ)` is
finite below its radius of convergence `x_Q` (`sizeWall`, the wall) and infinite beyond it; below
the radius of convergence the size tilt `τ ↦ x^{|τ|}·Q(τ)/Z^x_R` is a law. This module shows what
happens AT the radius of convergence, and describes the tilt of a general base law below, at and
beyond it.

**At the radius of convergence.** Let the grammar be productive and preconditioned at the start, the
radius of convergence positive and the transform from the start finite there. Then the size tilt
there is not a proper subcritical law. Were it one, its size would have a finite exponential moment
at some factor `z > 1`, and the transform of the tilt at `z` is `Z(x·z)/Z(x)`, so the transform of
`Q` would be finite at `x·z`, beyond the radius of convergence. So the tilt at the radius of
convergence is exactly critical: it is a proper law, the spectral radius of its mean matrix is
exactly one, and its expected size from the start is infinite (a law of total mass one with a finite
expected size is subcritical). The upper bound on the spectral radius is general: a proper law whose
mean matrix has spectral radius above one lets the total derivation mass of some rule fall below one
(the reducible survival theorem, `DerivationLaw.exists_mass_lt_one_of_spectralRadius`), while the
size tilt has total mass one from every rule wherever the transform is finite and nonzero at every
rule (`Skeleton.tsum_ofReal_prob_sizeTiltRows`). The expected size of the tilt tends to infinity as
the parameter rises to the radius of convergence from below (monotone convergence).

**The unit rows**, whose transform is the counting series and whose tilts are the Boltzmann laws:
on a productive grammar with infinitely many derivations from the start, the singular point `ρ` of
the counting series is finite, the Boltzmann expected size is unbounded below `ρ`
(`Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top`, module `BoltzmannTuning`) and tends to
infinity there, the tuned parameter lies strictly below `ρ`, and its target is the expected size of
the equal-share pricing at the unit charge.

**Derivation masses.** On a preconditioned productive grammar, at a positive radius of convergence,
no law that is proper and subcritical — the output of a pricing at a positive charge, a share vector
and a fixed point, or the drawn rows of a cut pricing — gives the derivations from the start masses
proportional to `x_Q^{|τ|}·Q(τ)` at the radius of convergence, nor masses proportional to `ρ^{|τ|}`
at the singular point.

**A general base.** For a proper, strictly positive, subcritical law `P` on a preconditioned
productive grammar, with radius of convergence `x_P` from the start `s`: below the radius of
convergence the tilt is a proper, strictly positive, subcritical law, its derivation law from `s` is
the member of the class-factor family of `P`'s derivation law with factor `n ↦ x^n`, and at every
positive charge exactly one share vector prices to it. Beyond the radius of convergence the
normaliser is infinite, so no member of that family has the factor; at a finite radius of
convergence the tilt is critical or its normaliser is infinite. Tilting the flat law at its tuned
parameter `x_U` by `x > 0` gives the flat law at `x_U·x`, wherever `x_U·x` lies below the singular
point.

## Main results

### At the radius of convergence

* `Skeleton.sizeWall_ne_top_of_infinite` — at strictly positive rows, infinitely many
  derivations make the radius of convergence finite.
* `Skeleton.sizeWall_eq_top_iff_finite` — at strictly positive rows the radius of convergence is
  infinite exactly when the derivations from the rule are finitely many.
* `Skeleton.sizeTransform_eq_top_or_tendsto_sizeTiltExpectedSize` — for strictly positive rows on a
  preconditioned productive grammar with the radius of convergence at a positive `x`, either the
  transform is infinite at the radius of convergence or the expected size of the tilt diverges
  there. That the size tilt at the radius of convergence is not a proper subcritical law,
  `Skeleton.not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq` (where the transform from the start is
  finite there), is proved in `PricedGrammars.DerivationLaw.Census.SizeTilt`.
* The general bound on the spectral radius used at the radius of convergence (a proper law with
  total derivation mass one from every rule has spectral radius at most one,
  `Skeleton.spectralRadius_le_one_of_tsum_ofReal_prob_eq_one`) is in
  `PricedGrammars.DerivationLaw.BranchingProcess.ProperLawRadius`.
* `Skeleton.spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq` — at strictly positive rows
  on a preconditioned productive grammar, with the radius of convergence at a positive
  `x` and the transform from the start finite there, the size tilt at the radius of convergence is
  proper and the spectral radius of its mean matrix is exactly one. With
  `Skeleton.sizeTiltExpectedSize_eq_top_of_sizeWall_eq` (module `BoltzmannSizeLaw`: the
  expected size of the tilt at the radius of convergence is infinite) the tilt at the radius of
  convergence is proper, critical, with an infinite expected size.

### The counting series and the Boltzmann tuning

Here the grammar is productive.

* `Skeleton.tsum_nodeCount_mul_pow_pred_eq_top_of_sizeWall_eq` — the derivative of the counting
  series diverges at a finite singular point.
* `Skeleton.existsUnique_lt_sizeTiltExpectedSize_unitCharge_eq_chargedLfp` — below a finite
  singular point the Boltzmann expected size takes the unit base's expected size exactly once.
* `Skeleton.tendsto_sizeTiltExpectedSize_unitCharge_wall` — the Boltzmann expected size tends to
  infinity at a finite singular point.
* `Skeleton.boltzmannTargetSize_eq_of_infinite`, `Skeleton.boltzmannTargetSize_eq` — the tuning
  target is the expected size of the equal-share pricing at the unit charge: with infinitely many
  derivations from the start, and at every start.
* `Skeleton.ofReal_boltzmannParameter_lt_sizeWall` — the tuned parameter of the flat law
  lies strictly below the singular point of the counting series.

### Derivation masses at the radius of convergence

* `Skeleton.not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq`,
  `Skeleton.not_exists_prob_eq_mul_pow_of_sizeWall_unitCharge_eq`,
  `Skeleton.not_exists_pricingOutput_prob_eq_mul_pow_mul_prob_of_sizeWall_eq`,
  `Skeleton.not_exists_drawnRows_prob_eq_mul_pow_mul_prob_of_sizeWall_eq`,
  `Skeleton.not_exists_pricingOutput_prob_eq_mul_pow_of_sizeWall_unitCharge_eq` — on a
  preconditioned productive grammar, at strictly positive rows with a positive radius of convergence
  (a base `P` also proper and subcritical), no proper subcritical law gives the derivations masses
  proportional to the size tilt at the radius of convergence (to `ρ^{|τ|}` at the singular point),
  in particular no pricing output and no drawn rows.

### A general base below, at and beyond the radius of convergence

* `Skeleton.tsum_nodeCount_mul_sizeTerm_ne_top` — below the radius of convergence of any rows the
  size-weighted transform `Σ_τ |τ|·x^{|τ|}·Q(τ)` is finite;
  `Skeleton.sizeTiltExpectedSize_ne_top_of_lt_sizeWall` — so is the tilt's expected size,
  where the transform is nonzero.
* `Skeleton.classNormalizer_derivationMeasure_nodeCount` — for a proper subcritical law the
  class normaliser of the size factor `n ↦ x^n` is the size transform.
* `Skeleton.derivationMeasure_sizeTiltRows_eq_factorLaw` — for a proper subcritical base, where the
  transform is finite and nonzero at every rule and the tilt is proper and subcritical, its
  derivation law is the class-factor law of the base with factor `n ↦ x^n`.
* `Skeleton.exists_isProperLaw_sizeTiltRows_eq_factorLaw` — below the radius of convergence of a
  proper, strictly positive, subcritical base on a preconditioned productive grammar: a proper,
  strictly positive, subcritical tilt, its derivation law as the class-factor law, and exactly one
  share vector pricing to it at every positive charge.
* `Skeleton.classNormalizer_eq_top_of_sizeWall_lt`,
  `Skeleton.sizeTransform_eq_top_or_critical_of_sizeWall_eq` — for a proper subcritical base the
  normaliser is infinite beyond the radius of convergence; at a finite radius of convergence of a
  proper, strictly positive, subcritical base on a preconditioned productive grammar the tilt is
  critical or the transform is infinite.
* `Skeleton.sizeTiltRows_flatLaw_tilt_eq` — the tilt of the flat law at `x_U` by `x > 0` is, on a
  preconditioned productive grammar, the flat law at `x_U·x`, wherever `x_U·x` lies below the
  singular point.
* `Skeleton.sizeTransform_eq_top_or_tendsto_of_sizeWall_eq`,
  `Skeleton.sizeWall_unitCharge_ne_top_of_infinite`,
  `Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top_of_infinite` — the size tilt at the radius
  of convergence: at proper strictly positive subcritical rows on a preconditioned productive
  grammar the transform is infinite there or the expected size of the tilt diverges; at the unit
  charge, with infinitely many derivations from the start, the radius of convergence is finite, and
  on a productive grammar the Boltzmann expected size is unbounded below it.
* `Skeleton.not_exists_drawnRows_prob_eq_mul_pow_of_sizeWall_unitCharge_eq` — at a finite singular
  point of the counting series on a preconditioned productive grammar no cut pricing draws a law
  proportional to `ρ^{|τ|}`.

## Modeling decisions

* **The radius of convergence as a real.** Statements at the radius of convergence take a real `x`
  with `sizeWall Q s = ENNReal.ofReal x`, as the Boltzmann tuning does; the positivity of `x` is a
  hypothesis of the general statements and is proved for a proper subcritical law (whose radius of
  convergence is at least one) and for the unit rows (whose singular point is positive).
* **Rows only name the tilt.** The size-tilt rows are read only to name the target law and to
  state what it is or is not; the object the chart reads is the share vector it prices from, and
  nothing here edits a row of a pricing. Masses are compared on derivations,
  `τ.prob L = c·x^{|τ|}·Q(τ)`, so the case `Z^x_s = ∞`, where the tilt's rows are junk, is read
  without junk.
* **Strict positivity.** The general statements at the radius of convergence take strictly positive
  rows (`IsPositiveLaw`); properness is not needed for the rows themselves (the unit rows are not
  proper). The general-base results take a proper, strictly positive, subcritical law `P` on a
  grammar preconditioned at `s` and productive.
* **The spectral radius over `ℂ`.** The spectral radius of the mean matrix is read through the
  complexification, `spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal)`, exactly as
  `IsSubcriticalLaw` reads it, so the lower bound is the negation of subcriticality. "Critical"
  reads the tilt's rows as proper with spectral radius one; the critical statement returns the
  properness of the tilt as the witness of an existential, so the spectral radius is stated about a
  law, not about junk rows.
* **The class-factor family** is `ClassInvariantLaw.factorLaw` of the derivation measure of `P`
  from `s`, with the size `DerivationLaw.nodeCount` as the class and `n ↦ x^n` (read through
  `Real.toNNReal`) as the factor; its normaliser is `ClassInvariantLaw.classNormalizer`.
* The flat law at `y` is named by its rows `sizeTiltRows unitCharge y`, and its tuned parameter is
  `Skeleton.boltzmannParameter s`.

## Scope

* The radius of convergence is told finite or infinite at strictly positive rows only.
* The expected size of a general size tilt is not shown to be increasing, continuous or
  differentiable in the parameter; its left limit at the radius of convergence is obtained by
  monotone convergence where the transform is finite at the radius of convergence, and at the unit
  rows the divergence where the counting series diverges at the singular point uses the monotonicity
  of the Boltzmann expected size.
* Criticality at the radius of convergence is proved only where the transform from the start is
  finite at the radius of convergence; where it is infinite the tilt's rows are junk and nothing is
  claimed about them. Which of the two cases holds at a finite radius of convergence depends on the
  grammar and the base and is not decided here. The converse — that a spectral radius of one occurs
  only at the radius of convergence — is not stated.
* The upper bound `≤ 1` on the spectral radius is obtained from the reducible survival theorem
  through the offspring law of the rows (`Skeleton.rowsLaw`); no Perron–Frobenius argument on the
  tilt itself is made here.
* That the tilt of a general base below the radius of convergence is a proper law is shown for a
  base proper, strictly positive and subcritical, on a preconditioned productive grammar; the
  finiteness of the size-weighted transform holds for any rows.

## Tags

size tilt, radius of convergence, critical law, Boltzmann sampler, singular point, counting series,
expected size, spectral radius, mean matrix, derivation mass
-/

@[expose] public section
section WallBehaviour

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### A finite radius of convergence -/

/-- **Infinitely many derivations make the radius of convergence finite.** At strictly positive rows
every derivation has likelihood at least `c^{|τ|}` for a floor `c > 0` of the rows, so at the
parameter `1/c` every derivation from `s` contributes at least one to the transform, which then
diverges. -/
theorem sizeWall_ne_top_of_infinite {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {s : V}
    (hinf : Infinite (G.Derivation s)) : G.sizeWall Q s ≠ ⊤ := by
  obtain ⟨c, hc, -, hcQ⟩ := G.exists_pos_le_of_pos hQ
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  have hlow : ∀ τ : G.Derivation s, c ^ nodeCount τ ≤ τ.prob Q := fun τ =>
    pow_nodeCount_le_prob hc.le (fun T q _ => hcQ T q) τ (RootConditioning.prob_pos hQ τ).ne'
  have htop : sizeTransform G Q c⁻¹ s = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := G.Derivation s) one_ne_zero]
    refine ENNReal.tsum_le_tsum fun τ => ?_
    rw [← ENNReal.ofReal_pow hc', ← ENNReal.ofReal_mul (pow_nonneg hc' _), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 : ℝ) = c⁻¹ ^ nodeCount τ * c ^ nodeCount τ := by
          rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
      _ ≤ c⁻¹ ^ nodeCount τ * τ.prob Q := mul_le_mul_of_nonneg_left (hlow τ) (pow_nonneg hc' _)
  intro hW
  exact sizeTransform_ne_top_of_lt_sizeWall (by rw [hW]; exact ENNReal.ofReal_lt_top) htop

/-- **The radius of convergence is infinite exactly when the derivations are finitely many**: at
strictly positive rows `Q`, the size transform from `s` converges at every parameter if and only if
`s` has finitely many complete derivations. -/
theorem sizeWall_eq_top_iff_finite {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {s : V} :
    G.sizeWall Q s = ⊤ ↔ Finite (G.Derivation s) :=
  ⟨fun h => not_infinite_iff_finite.1 fun hinf => sizeWall_ne_top_of_infinite hQ hinf h,
    sizeWall_eq_top_of_finite⟩

/-! ### The size tilt where the transform is finite -/

/-! ### At the radius of convergence -/

section AtTheRadius

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **At the radius of convergence the transform is infinite or the expected size of the tilt
diverges.** For strictly positive rows on a preconditioned productive grammar, with
the radius of convergence at a positive `x`: either the transform from the start is infinite at the
radius of convergence, or it is finite there and the expected size of the tilt tends to infinity as
the parameter rises to the radius of convergence. That the tilt at the radius of convergence is not
a proper subcritical law is `not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq`. -/
theorem sizeTransform_eq_top_or_tendsto_sizeTiltExpectedSize
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {x : ℝ} (hx : 0 < x) (hW : G.sizeWall Q s = ENNReal.ofReal x) :
    sizeTransform G Q x s = ⊤ ∨
      (sizeTransform G Q x s ≠ ⊤ ∧
        Tendsto (fun y : ℝ => G.sizeTiltExpectedSize Q y s) (𝓝[<] x) (𝓝 ⊤)) := by
  by_cases hs : sizeTransform G Q x s = ⊤
  · exact Or.inl hs
  · refine Or.inr ⟨hs, ?_⟩
    rw [← sizeTiltExpectedSize_eq_top_of_sizeWall_eq hG hpre hQ hx hW hs]
    exact tendsto_sizeTiltExpectedSize_nhdsLT hs (sizeTransform_pos hG hQ hx s).ne'


end AtTheRadius

/-! ### The Boltzmann laws at a finite singular point -/

section Boltzmann

/-- **The derivative of the counting series of the unit charge diverges at a finite singular
point**: were it finite, the counting series and the expected size of the Boltzmann law would be
finite there. Here `G` is productive. -/
theorem tsum_nodeCount_mul_pow_pred_eq_top_of_sizeWall_eq (hG : G.Productive) {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) :
    ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ (nodeCount τ - 1) = ⊤ := by
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  by_contra hD
  have hM := ENNReal.mul_ne_top hD (ENNReal.ofReal_ne_top (r := ρ))
  rw [tsum_nodeCount_mul_ofReal_pow_pred_mul] at hM
  have hC : sizeTransform G G.unitCharge ρ s ≠ ⊤ := by
    rw [sizeTransform_unitCharge]
    refine ne_top_of_le_ne_top hM (ENNReal.tsum_le_tsum fun τ =>
      le_mul_of_one_le_left zero_le (Nat.one_le_cast.2 ?_))
    cases τ
    rw [nodeCount]
    exact Nat.le_add_right 1 _
  refine ENNReal.div_ne_top hM (sizeTransform_unitCharge_ne_zero hG hρ s) ?_
  rw [← sizeTiltExpectedSize_unitCharge]
  exact sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq hG hW hC

/-- **The unit base's expected size is attained exactly once below a finite singular point** by the
Boltzmann expected size at a positive parameter. Here `G` is productive, the unit base is the
pricing at the unit charge and equal shares, and the Boltzmann law and the singular point are those
of the unit charge. -/
theorem existsUnique_lt_sizeTiltExpectedSize_unitCharge_eq_chargedLfp (hG : G.Productive) {s : V}
    {ρ : ℝ} (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) :
    ∃! x : ℝ, 0 < x ∧ x < ρ ∧ G.sizeTiltExpectedSize G.unitCharge x s =
      ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) := by
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  have h := existsUnique_sizeTiltExpectedSize_unitCharge_eq_chargedLfp hG
    (iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW)
  simpa only [hW, ENNReal.ofReal_lt_ofReal_iff hρ] using h

/-- **The Boltzmann expected size tends to infinity at a finite singular point**: it is strictly
increasing below the singular point and unbounded there. Here `G` is productive, and the Boltzmann
law and the singular point are those of the unit charge. -/
theorem tendsto_sizeTiltExpectedSize_unitCharge_wall (hG : G.Productive) {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s) (𝓝[<] ρ) (𝓝 ⊤) := by
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  have hmono := strictMonoOn_sizeTiltExpectedSize_unitCharge hG
    (not_subsingleton_attainableSizes_of_sizeWall_eq hW)
  have hS := iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => absurd hb not_top_lt⟩
  obtain ⟨y, hyU, hay⟩ := exists_lt_sizeTiltExpectedSize_unitCharge (hS ▸ ha)
  have hyρ : y < ρ := (ENNReal.ofReal_lt_ofReal_iff hρ).1 (hW ▸ hyU.2)
  filter_upwards [Ioo_mem_nhdsLT hyρ] with y' hy'
  have hy'U : 0 < y' ∧ ENNReal.ofReal y' < G.sizeWall G.unitCharge s :=
    ⟨hyU.1.trans hy'.1, hW ▸ (ENNReal.ofReal_lt_ofReal_iff hρ).2 hy'.2⟩
  exact hay.trans (hmono hyU hy'U hy'.1)

/-- **The tuning target at a finite singular point.** On a productive grammar with infinitely many
derivations from `s`, the tuning target is the expected size of the equal-share pricing at the unit
charge. -/
theorem boltzmannTargetSize_eq_of_infinite (hG : G.Productive) {s : V}
    (hinf : Infinite (G.Derivation s)) :
    G.boltzmannTargetSize s
      = ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) := by
  classical
  have hU : G.IsPositiveLaw G.unitCharge := fun _ _ => one_pos
  have hWtop := sizeWall_ne_top_of_infinite hU hinf
  have hW0 : G.sizeWall G.unitCharge s = ENNReal.ofReal (G.sizeWall G.unitCharge s).toReal :=
    (ENNReal.ofReal_toReal hWtop).symm
  have hS := iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW0
  rw [boltzmannTargetSize, hS, min_eq_left le_top]

/-- **The tuning target is the unit base's expected size**, at the unit charge and equal shares, at
every start of a productive grammar: the supremum of the Boltzmann expected sizes, by which it is
capped, is infinite at a finite singular point, and is the largest size when the derivations are
finitely many. -/
theorem boltzmannTargetSize_eq (hG : G.Productive) (s : V) :
    G.boltzmannTargetSize s = ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) := by
  classical
  rcases finite_or_infinite (G.Derivation s) with hfin | hinf
  swap
  · exact boltzmannTargetSize_eq_of_infinite hG hinf
  have hWtop := sizeWall_eq_top_of_finite (Q := G.unitCharge) hfin
  have := Fintype.ofFinite (G.Derivation s)
  have hM : ∀ τ : G.Derivation s, nodeCount τ ≤ sSup (G.attainableSizes s) := fun τ =>
    le_csSup ⟨Finset.univ.sup fun τ : G.Derivation s => nodeCount τ, fun n ⟨τ, hτ⟩ =>
      hτ ▸ Finset.le_sup (f := fun τ : G.Derivation s => nodeCount τ) (Finset.mem_univ τ)⟩ ⟨τ, rfl⟩
  obtain ⟨hP, -, hsub⟩ := ChargedChartBijection.chart_mem hG (γ := G.unitCharge)
    (fun _ _ => one_pos) isShareVector_equalShares
  refine min_eq_left (le_trans (b := ((sSup (G.attainableSizes s) : ℕ) : ℝ≥0∞)) ?_ ?_)
  · rw [← congrFun (G.expectedCharge_chart hG (γ := G.unitCharge) (fun _ _ => one_pos)
      isShareVector_equalShares) s, ← G.lintegral_nodeCount_eq_expectedCharge_unitCharge hP hsub s]
    refine (lintegral_mono fun τ => Nat.cast_le.2 (hM τ)).trans_eq ?_
    have := G.isProbabilityMeasure_derivationMeasure hP hsub s
    rw [lintegral_const, measure_univ, mul_one]
  · refine le_of_tendsto (tendsto_sizeTiltExpectedSize_unitCharge_atTop hG hWtop) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy using
      sizeTiltExpectedSize_unitCharge_le_iSup hy (hWtop ▸ ENNReal.ofReal_lt_top)

end Boltzmann

/-! ### Derivation masses proportional to the size tilt at the radius of convergence -/

section Masses

variable [DecidableEq V]

/-- **No proper subcritical law has the masses of the size tilt at the radius of convergence.** At
strictly positive rows `Q` on a preconditioned productive grammar, with the radius of
convergence at a positive `x`, no proper subcritical law `L` gives the derivations from `s` masses
`c·x^{|τ|}·Q(τ)` with `c > 0`: total mass one would make the transform finite at the radius of
convergence, and the finite expected size of `L` would make the expected size of the tilt there
finite. -/
theorem not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : 0 < x) (hW : G.sizeWall Q s = ENNReal.ofReal x) {L : G.ProdFun} (hL : G.IsProperLaw L)
    (hLsub : G.IsSubcriticalLaw L) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s,
      τ.prob L = c * x ^ nodeCount τ * τ.prob Q := by
  rintro ⟨c, hc, hprob⟩
  have hterm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob L)
      = ENNReal.ofReal c * (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) :=
    fun τ => by
      rw [hprob τ, mul_assoc, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_mul (pow_nonneg hx.le _),
        ENNReal.ofReal_pow hx.le]
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hmass := tsum_ofReal_prob_eq_one hL hLsub s
  rw [tsum_congr hterm, ENNReal.tsum_mul_left] at hmass
  have hs : sizeTransform G Q x s ≠ ⊤ := fun hs => by
    change ENNReal.ofReal c * sizeTransform G Q x s = 1 at hmass
    rw [hs, ENNReal.mul_top hc0] at hmass
    exact ENNReal.top_ne_one hmass
  have hE := sizeTiltExpectedSize_eq_top_of_sizeWall_eq hG hpre hQ hx hW hs
  have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hL hLsub s
  rw [lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hL hLsub, hterm] at hl
  have hN : ∑' τ : G.Derivation s,
      (nodeCount τ : ℝ≥0∞) * (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) ≠ ⊤ := by
    intro hN
    have hmul : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
        (ENNReal.ofReal c * (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)))
        = ENNReal.ofReal c * ∑' τ : G.Derivation s,
          (nodeCount τ : ℝ≥0∞) * (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun τ => by ring
    rw [hmul, hN, ENNReal.mul_top hc0] at hl
    exact ENNReal.ofReal_ne_top hl.symm
  exact ENNReal.div_ne_top hN (sizeTransform_pos hG hQ hx s).ne' hE

/-- **No proper subcritical law has the masses of the Boltzmann law at the singular point**: no
proper subcritical law gives the derivations from `s` masses `c·ρ^{|τ|}` with `c > 0`. Here `G` is
productive and preconditioned at `s`, and `ρ` is the singular point at the unit charge from `s`. -/
theorem not_exists_prob_eq_mul_pow_of_sizeWall_unitCharge_eq
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) {L : G.ProdFun} (hL : G.IsProperLaw L)
    (hLsub : G.IsSubcriticalLaw L) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s, τ.prob L = c * ρ ^ nodeCount τ := by
  rintro ⟨c, hc, hprob⟩
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  exact not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq hG hpre (Q := G.unitCharge)
    (fun _ _ => one_pos) hρ hW
    hL hLsub ⟨c, hc, fun τ => by rw [hprob τ, Derivation.prob_unitCharge, mul_one]⟩

/-- **No pricing output carries the size tilt of a law at its radius of convergence.** On a
preconditioned productive grammar, for a proper, strictly positive, subcritical law
`P` with its radius of convergence at `x_P`: no pricing output at a positive charge, a share vector
and a fixed point gives the derivations from `s` masses `c·x_P^{|τ|}·P(τ)` with `c > 0`. -/
theorem not_exists_pricingOutput_prob_eq_mul_pow_mul_prob_of_sizeWall_eq
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {xP : ℝ}
    (hΓ : G.sizeWall P s = ENNReal.ofReal xP) {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hm : G.IsShareVector m) {Γ : V → ℝ} (hfix : G.IsNonnegFixedPoint γ m Γ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s,
      τ.prob (G.pricingOutput γ m Γ) = c * xP ^ nodeCount τ * τ.prob P := by
  have hx : 0 < xP :=
    ENNReal.ofReal_pos.1 (hΓ ▸ zero_lt_one.trans_le (one_le_sizeWall hPp hPsub s))
  exact not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq hG hpre hPpos hx hΓ
    (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hfix)
    (UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
      (fun R => (hm.2 R).le) hfix)

/-- **No cut pricing draws the size tilt of a law at its radius of convergence.** On a
preconditioned productive grammar, for a proper, strictly positive, subcritical law
`P` with its radius of convergence at `x_P`: the drawn rows of no cut pricing give the derivations
from `s` masses `c·x_P^{|τ|}·P(τ)` with `c > 0`. -/
theorem not_exists_drawnRows_prob_eq_mul_pow_mul_prob_of_sizeWall_eq
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {xP : ℝ}
    (hΓ : G.sizeWall P s = ENNReal.ofReal xP) (cp : G.CutPricing) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s,
      τ.prob cp.drawnRows = c * xP ^ nodeCount τ * τ.prob P := by
  have hx : 0 < xP :=
    ENNReal.ofReal_pos.1 (hΓ ▸ zero_lt_one.trans_le (one_le_sizeWall hPp hPsub s))
  exact not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq hG hpre hPpos hx hΓ
    cp.drawnRows_isProperLaw (cp.isSubcriticalLaw_drawnRows)

omit [DecidableEq V] in
/-- **No pricing output carries the Boltzmann law at the singular point.** On a preconditioned
productive grammar, at the singular point `ρ` of the counting series of the unit charge from `s`, no
pricing output at a positive charge, a share vector and a fixed point gives the derivations from `s`
masses `c·ρ^{|τ|}` with `c > 0` (the drawn rows of a cut pricing: the same statement through
`not_exists_prob_eq_mul_pow_of_sizeWall_unitCharge_eq`). -/
theorem not_exists_pricingOutput_prob_eq_mul_pow_of_sizeWall_unitCharge_eq
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {ρ : ℝ}
    (hΓ : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s,
      τ.prob (G.pricingOutput γ m Γ) = c * ρ ^ nodeCount τ := by
  classical
  exact not_exists_prob_eq_mul_pow_of_sizeWall_unitCharge_eq hG hpre hΓ
    (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hfix)
    (UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
      (fun R => (hm.2 R).le) hfix)

end Masses

end Skeleton

end PricedGrammars

end WallBehaviour

section WallCriticality

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size tilt at the radius of convergence is critical.** At strictly positive rows on a
preconditioned productive grammar, with the radius of convergence at a positive `x`
and the transform from the start finite there, the size tilt at the radius of convergence is a
proper law and the spectral radius of its mean matrix is exactly one: at least one because the tilt
at the radius of convergence is not subcritical, at most one because its derivation masses sum to
one from every rule. -/
theorem spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : 0 < x) (hW : G.sizeWall Q s = ENNReal.ofReal x) (hs : sizeTransform G Q x s ≠ ⊤) :
    ∃ _hP : G.IsProperLaw (G.sizeTiltRows Q x),
      spectralRadius ℂ ((G.meanMatrix (G.sizeTiltRows Q x)).map Complex.ofReal) = 1 := by
  have hfin := sizeTransform_ne_top_of_start hG hpre hQ hx hs
  have hne : ∀ S, sizeTransform G Q x S ≠ 0 := fun S => (sizeTransform_pos hG hQ hx S).ne'
  have hP := isProperLaw_sizeTiltRows (fun R p => (hQ R p).le) hx.le hfin hne
  exact ⟨hP, le_antisymm
    (spectralRadius_le_one_of_tsum_ofReal_prob_eq_one hP
      (tsum_ofReal_prob_sizeTiltRows hx.le hfin hne))
    (not_lt.1 (not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq hG hpre hQ hx hW hs))⟩

end Skeleton

end PricedGrammars

end WallCriticality

section GeneralBase

open scoped ENNReal NNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Below the radius of convergence the size-weighted transform is finite**, for any rows: at `0 ≤
x` strictly below the radius of convergence from `s`, `Σ_τ |τ|·x^{|τ|}·Q(τ) < ∞`. -/
theorem tsum_nodeCount_mul_sizeTerm_ne_top {Q : G.ProdFun} {s : V} {x : ℝ} (hx : 0 ≤ x)
    (hxw : ENNReal.ofReal x < G.sizeWall Q s) :
    ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
      (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) ≠ ⊤ := by
  obtain ⟨y, hxy, hyw⟩ := ENNReal.exists_gt_of_ofReal_lt hxw
  have hy0 : 0 < y := hx.trans_lt hxy
  have hZ := sizeTransform_ne_top_of_lt_sizeWall hyw
  have hq0 : 0 ≤ x / y := div_nonneg hx hy0.le
  have habs : |x / y| < 1 := by rw [abs_of_nonneg hq0]; exact (div_lt_one hy0).2 hxy
  obtain ⟨B, hB⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 habs).bddAbove_range
  have hle : ∀ τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
      (ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal y ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) := by
    intro τ
    have h1 : (nodeCount τ : ℝ) ^ 1 * (x / y) ^ nodeCount τ ≤ B := hB ⟨nodeCount τ, rfl⟩
    have h2 : (nodeCount τ : ℝ) * x ^ nodeCount τ ≤ B * y ^ nodeCount τ := by
      calc (nodeCount τ : ℝ) * x ^ nodeCount τ
          = ((nodeCount τ : ℝ) ^ 1 * (x / y) ^ nodeCount τ) * y ^ nodeCount τ := by
            rw [pow_one, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_pos hy0 _).ne']
        _ ≤ B * y ^ nodeCount τ := mul_le_mul_of_nonneg_right h1 (pow_nonneg hy0.le _)
    rw [← mul_assoc, ← mul_assoc]
    gcongr ?_ * _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ

/-- **Below the radius of convergence the tilt's expected size is finite**, at `0 ≤ x`, wherever the
transform from `s` is nonzero. -/
theorem sizeTiltExpectedSize_ne_top_of_lt_sizeWall {Q : G.ProdFun} {s : V} {x : ℝ}
    (hx : 0 ≤ x) (hxw : ENNReal.ofReal x < G.sizeWall Q s) (hne : sizeTransform G Q x s ≠ 0) :
    G.sizeTiltExpectedSize Q x s ≠ ⊤ :=
  ENNReal.div_ne_top (tsum_nodeCount_mul_sizeTerm_ne_top hx hxw) hne

/-- **The normaliser of the size factor is the size transform**: for a proper subcritical law,
the class normaliser of its derivation law from `s` with factor `n ↦ x^n` on the size is
`Z^x_s`. -/
theorem classNormalizer_derivationMeasure_nodeCount [DecidableEq V] {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (x : ℝ) (s : V) :
    ClassInvariantLaw.classNormalizer (G.derivationMeasure P hPp s) nodeCount
      (fun n => x.toNNReal ^ n) = sizeTransform G P x s := by
  rw [ClassInvariantLaw.classNormalizer_eq, sizeTransform]
  refine tsum_congr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hPp hPsub, ENNReal.coe_pow]
  rfl

/-- **The derivation law of the size tilt is the size-factor law of its base**: for a proper
subcritical base, where the transform is finite and nonzero at every rule and the tilt by `0 ≤ x` is
proper and subcritical, its derivation law from `s` is the class-factor law of the base's derivation
law with factor `n ↦ x^n` on the size. -/
theorem derivationMeasure_sizeTiltRows_eq_factorLaw [DecidableEq V] {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) {x : ℝ} (hx : 0 ≤ x)
    (hfin : ∀ R, sizeTransform G P x R ≠ ⊤) (hne : ∀ R, sizeTransform G P x R ≠ 0)
    (hPx : G.IsProperLaw (G.sizeTiltRows P x)) (hsub : G.IsSubcriticalLaw (G.sizeTiltRows P x))
    (s : V) :
    G.derivationMeasure (G.sizeTiltRows P x) hPx s =
      ClassInvariantLaw.factorLaw (G.derivationMeasure P hPp s) nodeCount
        (fun n => x.toNNReal ^ n) := by
  refine Measure.ext_of_singleton fun τ => ?_
  rw [ClassInvariantLaw.factorLaw_singleton,
    classNormalizer_derivationMeasure_nodeCount hPp hPsub,
    RootConditioning.derivationMeasure_singleton G hPx hsub,
    RootConditioning.derivationMeasure_singleton G hPp hPsub, prob_sizeTiltRows hfin hne,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (hne s) (hfin s)),
    ENNReal.ofReal_toReal (hfin s), ENNReal.ofReal_mul (pow_nonneg hx _),
    ENNReal.ofReal_pow hx, ENNReal.div_eq_inv_mul, ENNReal.coe_pow]
  rfl

/-- **The tuned parameter lies below the singular point**: on a productive grammar, `x_U` is
strictly below the singular point of the counting series of the unit charge from `s`. -/
theorem ofReal_boltzmannParameter_lt_sizeWall (hG : G.Productive) (s : V) :
    ENNReal.ofReal (G.boltzmannParameter s) < G.sizeWall G.unitCharge s := by
  classical
  rcases finite_or_infinite (G.Derivation s) with hfin | hinf
  · rw [sizeWall_eq_top_of_finite hfin]
    exact ENNReal.ofReal_lt_top
  · have hU : G.IsPositiveLaw G.unitCharge := fun _ _ => one_pos
    have hWtop := sizeWall_ne_top_of_infinite hU hinf
    have hL : ¬ (G.attainableSizes s).Subsingleton := fun h => hWtop
        (sizeWall_eq_top_of_subsingleton h)
    have hℓ0 : ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) ≠ 0 :=
      (lt_of_le_of_lt zero_le (sInf_attainableSizes_lt_chargedLfp hG hL)).ne'
    obtain ⟨x₀, hx₀, -⟩ := existsUnique_boltzmannTarget hG hL
    obtain ⟨-, hle, heq⟩ := boltzmannParameter_spec hL ⟨x₀, hx₀⟩
    refine lt_of_le_of_ne hle fun hEq => ?_
    rw [boltzmannTargetSize_eq_of_infinite hG hinf] at heq
    exact sizeTiltExpectedSize_unitCharge_wall_ne hG hEq.symm hℓ0 ENNReal.ofReal_ne_top heq

/-- **The size tilt of a general base below its radius of convergence.** For a proper, strictly
positive, subcritical law `P` on a preconditioned productive grammar and `0 < x` below
the radius of convergence, the tilt is a proper, strictly positive, subcritical law whose derivation
law from `s` is the class-factor law of `P` with factor `n ↦ x^n`, the pricing of exactly one share
vector at every positive charge (the transform is finite at every rule,
`sizeTransform_ne_top_of_start`). -/
theorem exists_isProperLaw_sizeTiltRows_eq_factorLaw [DecidableEq V] (G : Skeleton V)
    (s : V) (hG : G.Productive) (hpre : G.IsPreconditioned s)
    (P : G.ProdFun) (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hPsub : G.IsSubcriticalLaw P) (x : ℝ) (hx : 0 < x)
    (hxP : ENNReal.ofReal x < G.sizeWall P s) :
    ∃ hPx : G.IsProperLaw (G.sizeTiltRows P x),
      G.IsPositiveLaw (G.sizeTiltRows P x) ∧ G.IsSubcriticalLaw (G.sizeTiltRows P x) ∧
      G.derivationMeasure (G.sizeTiltRows P x) hPx s =
        ClassInvariantLaw.factorLaw (G.derivationMeasure P hPp s) DerivationLaw.nodeCount
          (fun n => x.toNNReal ^ n) ∧
      ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
        ∃! w : G.ProdFun, G.IsShareVector w ∧ G.chart γ w = G.sizeTiltRows P x := by
  have hfin : ∀ R, sizeTransform G P x R ≠ ⊤ :=
    sizeTransform_ne_top_of_start hG hpre hPpos hx (sizeTransform_ne_top_of_lt_sizeWall hxP)
  have hne : ∀ R, sizeTransform G P x R ≠ 0 := fun R => (sizeTransform_pos hG hPpos hx R).ne'
  have hPx := isProperLaw_sizeTiltRows (fun R p => (hPpos R p).le) hx.le hfin hne
  have hpos := isPositiveLaw_sizeTiltRows hPpos hx hfin hne
  have hsub : G.IsSubcriticalLaw (G.sizeTiltRows P x) := by
    refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre hPx hpos
      (tsum_ofReal_prob_sizeTiltRows hx.le hfin hne) ?_
    rw [← sizeTiltExpectedSize_eq_tsum hx.le hfin hne]
    exact sizeTiltExpectedSize_ne_top_of_lt_sizeWall hx.le hxP (hne s)
  exact ⟨hPx, hpos, hsub,
    derivationMeasure_sizeTiltRows_eq_factorLaw hPp hPsub hx.le hfin hne hPx hsub s,
    fun γ hγ => existsUnique_chart_eq_of_isSubcriticalLaw hG hPx hpos hsub hγ⟩

/-- **Beyond its radius of convergence the class normaliser of the size factor is infinite.** For a
proper subcritical law `P`, beyond the radius of convergence of `P` from `s` the normaliser of the
size factor `n ↦ x^n` is infinite (and so is the transform,
`sizeTransform_eq_top_of_sizeWall_lt`). -/
theorem classNormalizer_eq_top_of_sizeWall_lt [DecidableEq V] {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) {s : V} {x : ℝ}
    (hx : G.sizeWall P s < ENNReal.ofReal x) :
    ClassInvariantLaw.classNormalizer (G.derivationMeasure P hPp s)
      DerivationLaw.nodeCount (fun n => x.toNNReal ^ n) = ⊤ :=
  (classNormalizer_derivationMeasure_nodeCount hPp hPsub x s).trans
    (sizeTransform_eq_top_of_sizeWall_lt hx)

/-- **At its radius of convergence the size tilt of a general base is critical or its transform is
infinite.** For a proper, strictly positive, subcritical law `P` on a preconditioned productive
grammar, at a finite radius of convergence `x_P`: the transform from `s` is infinite,
or the tilt is proper with spectral radius one. -/
theorem sizeTransform_eq_top_or_critical_of_sizeWall_eq [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {xP : ℝ}
    (hxP : G.sizeWall P s = ENNReal.ofReal xP) :
    BranchingGap.sizeTransform G P xP s = ⊤ ∨
      (G.IsProperLaw (G.sizeTiltRows P xP) ∧
        spectralRadius ℂ ((G.meanMatrix (G.sizeTiltRows P xP)).map Complex.ofReal) = 1) := by
  have hxP0 : 0 < xP := by
    have h1 := one_le_sizeWall hPp hPsub s
    rw [hxP, ENNReal.one_le_ofReal] at h1
    exact one_pos.trans_le h1
  by_cases htop : sizeTransform G P xP s = ⊤
  · exact Or.inl htop
  · obtain ⟨hp, hr⟩ :=
      spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hG hpre hPpos hxP0 hxP htop
    exact Or.inr ⟨hp, hr⟩

/-- **Tilting the flat law gives a flat law**: on a preconditioned productive grammar, the tilt by
`x > 0` of the flat law at the tuned parameter `x_U` is the flat law at `x_U·x`, wherever `x_U·x`
lies below the singular point of the counting series of the unit charge from `s`. -/
theorem sizeTiltRows_flatLaw_tilt_eq (G : Skeleton V) (s : V)
    (hG : G.Productive) (hpre : G.IsPreconditioned s) :
    ∀ x : ℝ, 0 < x →
      ENNReal.ofReal (G.boltzmannParameter s * x) < G.sizeWall G.unitCharge s →
        G.sizeTiltRows (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) x =
          G.sizeTiltRows G.unitCharge (G.boltzmannParameter s * x) := by
  intro x hx hlt
  have hU := boltzmannParameter_pos (G := G) s
  exact sizeTiltRows_sizeTiltRows_unitCharge hG hU hx
    (sizeTransform_unitCharge_ne_top_of_start hG hpre hU
      (sizeTransform_ne_top_of_lt_sizeWall (ofReal_boltzmannParameter_lt_sizeWall hG s)))
    (sizeTransform_unitCharge_ne_top_of_start hG hpre (mul_pos hU hx)
      (sizeTransform_ne_top_of_lt_sizeWall hlt))

open Filter Topology PricedGrammars.BatchCollision in
open scoped BigOperators in
/-- At proper strictly positive subcritical rows on a productive skeleton
preconditioned at the start, at the radius of convergence the transform is infinite or the expected
size of the tilt diverges as the parameter rises to the radius of convergence. -/
theorem sizeTransform_eq_top_or_tendsto_of_sizeWall_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) {xP : ℝ}
    (hW : G.sizeWall P s = ENNReal.ofReal xP) : PricedGrammars.BranchingGap.sizeTransform G
    P xP s = ⊤ ∨ PricedGrammars.BranchingGap.sizeTransform G P xP s ≠ ⊤ ∧ Filter.Tendsto
    (fun x ↦ G.sizeTiltExpectedSize P x s) (nhdsWithin xP (Set.Iio xP)) (nhds ⊤) :=
  sizeTransform_eq_top_or_tendsto_sizeTiltExpectedSize hG hpre hPpos
    (ENNReal.ofReal_pos.1 (hW ▸ zero_lt_one.trans_le (one_le_sizeWall hPp hPsub s))) hW

open Filter Topology PricedGrammars.BatchCollision in
open scoped BigOperators in
/-- With infinitely many derivations from the start the radius of convergence of the counting series
of the unit charge is finite. -/
theorem sizeWall_unitCharge_ne_top_of_infinite {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {s : V} (hinf : Infinite (G.Derivation s)) :
    G.sizeWall G.unitCharge s ≠ ⊤ :=
  sizeWall_ne_top_of_infinite (fun _ _ => one_pos) hinf

open Filter Topology PricedGrammars.BatchCollision in
open scoped BigOperators in
/-- On a productive skeleton with infinitely many derivations from the start, the expected size of
the Boltzmann law, the size tilt of the unit charge, is unbounded below the singular point. -/
theorem iSup_sizeTiltExpectedSize_unitCharge_eq_top_of_infinite {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hinf : Infinite (G.Derivation s)) :
    (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
      G.sizeTiltExpectedSize G.unitCharge y s) = ⊤ :=
  iSup_sizeTiltExpectedSize_unitCharge_eq_top hG
    (ENNReal.ofReal_toReal (sizeWall_unitCharge_ne_top_of_infinite hinf)).symm

open scoped BigOperators in
/-- On a productive skeleton preconditioned at the start, at a finite singular point `ρ` of the
counting series of the unit charge, the drawn rows of no cut pricing give the derivations from the
start masses proportional to `ρ^{|τ|}`. -/
theorem not_exists_drawnRows_prob_eq_mul_pow_of_sizeWall_unitCharge_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) (cp : G.CutPricing) : ¬∃ c, (0 : ℝ) < c
        ∧ ∀ (τ
    : G.Derivation s), PricedGrammars.Skeleton.Derivation.prob cp.drawnRows τ = c * ρ
    ^ PricedGrammars.DerivationLaw.nodeCount τ :=
  not_exists_prob_eq_mul_pow_of_sizeWall_unitCharge_eq hG hpre hW cp.drawnRows_isProperLaw
    (cp.isSubcriticalLaw_drawnRows)

end Skeleton

end PricedGrammars

end GeneralBase
