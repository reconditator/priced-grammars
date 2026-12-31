/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Estimation.PriorPseudoCounts
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.InformationTheory.MomentProjection
import PricedGrammars.DerivationLaw.BranchingProcess.PointwiseDerivationLaw
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
import PricedGrammars.Estimation.CountTest
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.FlatBaseMaxEntropy
import PricedGrammars.Pricing.SizeTargetClosest
import PricedGrammars.Pricing.SizeTargetParameter
import PricedGrammars.StructureChange.RefinementForgetting
import PricedGrammars.Sweep.CutSkeletonLaw
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon
import PricedGrammars.Sweep.SizeCutDiscovery

/-!
# Fitting at a size target: the size-tilted reading of a fit

Let `P` be a proper subcritical law on a grammar `G` (rows; for instance the re-priced output of
the plug-in estimate of a corpus, which vanishes at unobserved productions) and `x` a parameter
strictly between `0` and the radius of convergence of the size series of `P` from the start `s`.
The size-tilted reading `G.sizeTiltRows P x` gives a derivation `τ` from `s` the mass
`x^{|τ|} P(τ) / Z^x_s`; its law is taken pointwise, `Σ_τ P^{(x)}(τ) δ_τ`. This module proves that
this law is the unique law on the derivations from `s` of expected size `n̄_P(x)` closest to the law
of `P` in relative entropy `KL(· ‖ ℙ_P)`, with every competitor allowed (laws charging derivations
of `P`-likelihood `0` are at infinite divergence). It reads the result at the plug-in fit of a
corpus at a size target `L` strictly between two expected sizes; when the fit is strictly positive
it reads the tilt's share vector as the closest pricing under the size conditions `Σ N ≤ L`,
`−Σ N ≤ −L` with the exponential form of its rows. Finally, on every weighted corpus, the corpus
likelihood orders share vectors as the relative entropy from the corpus's empirical law does.

## Main results

* `Skeleton.sizeTiltLaw_closest`: for a proper subcritical law `P` and `x` below the radius of
  convergence, the pointwise law of `G.sizeTiltRows P x` is a probability law of expected size
  `n̄_P(x)` at finite relative entropy from the derivation law of `P`; every probability law of
  that expected size is at least as far, with equality only at the tilt's law.
* `Skeleton.existsUnique_sizeTiltExpectedSize_eq_of_between`: for a table `ω ≥ 0`, a target
  strictly between `n̄_ω(x₀)` and `n̄_ω(x₁)` (`0 < x₀ < x₁` below the radius of convergence) is the
  expected size at exactly one parameter.
* `Skeleton.repricedOutput_sizeTilt_closest`: the two results above at any shares whose re-priced
  output is proper and subcritical, against their law on either arm.
* `Skeleton.Corpus.repricedOutput_plugIn_safe`: at an admissible grammar and base shares a share
  vector, the plug-in fit of every corpus is proper and subcritical, positive where the estimate is.
* `Skeleton.sizeTilt_closest_pricing`: for a share vector whose drawn rows are a proper, strictly
  positive, subcritical law `P` (admissible grammar, either arm), the read-off of the tilt at `x`
  is a share vector drawing the tilt, meeting the size conditions at `L = n̄_P(x)`, whose law is at
  least as close to the law of the share vector as that of every share vector meeting them; the
  tilt's log-ratio to `P` is `−Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)` with `ζ ≥ 0`,
  `ζ₀ − ζ₁ = −ln x`.
* `Skeleton.Corpus.plugIn_isShareVector_of_pos`: at an admissible grammar and base shares a share
  vector, a strictly positive plug-in fit comes from a plug-in estimate that is a share vector
  drawing it.
* `Skeleton.lintegral_nodeCount_derivationMeasure`, `Skeleton.meetsCountConditions_size_iff`: the
  expected size of a proper subcritical law is its total tree-law visitation; the size conditions
  say the total is `L`.
* `Skeleton.Corpus.toReal_discreteRelEntropy_empirical`: for a nonempty corpus and a proper,
  strictly positive, subcritical law `Q`, `KL(μ̂ ‖ ℙ_Q)` is finite and equals the cross-entropy
  `−Σ_i (ω_i/W) ln Q(τ_i)` minus the entropy of the empirical law `μ̂`.
* `Skeleton.Corpus.prod_prob_rpow_le_iff_discreteRelEntropy_le`: at an admissible grammar, either
  arm and every weighted corpus, `Π_i ℙ_m(τ_i)^{ω_i} ≤ Π_i ℙ_{m'}(τ_i)^{ω_i}` exactly when
  `KL(μ̂ ‖ ℙ_{m'}) ≤ KL(μ̂ ‖ ℙ_m)`, for share vectors `m`, `m'`.

## Modeling decisions

* **The tilt's law is pointwise.** It is `Measure.sum (fun τ => ofReal (P^{(x)}(τ)) • δ_τ)`, defined
  whether or not the tilted rows are subcritical on the whole grammar; the base law is the
  derivation law of `P` (equal to the pointwise law of `P` at a proper subcritical `P`,
  `Skeleton.derivationMeasure_eq_sum_smul_dirac`). On either arm the law of a closed share vector
  is `cutRepricedMeasure` or `repricedMeasure`, the derivation law of its re-priced output
  (`Skeleton.arm_repricedMeasure_eq_rowsMeasure`).
* **Divergence.** `InformationTheory.discreteRelEntropy`, the relative entropy in `[0, ∞]` of the
  singleton masses; a law charging a derivation of likelihood `0` is at divergence `⊤`.
* **Expected size** is `∫⁻ |τ| dμ` in `[0, ∞]`; a target `L : ℝ` enters as `ENNReal.ofReal L`.
* **Size conditions** are the two count conditions `a₀ = 𝟙`, bound `L`, and `a₁ = −𝟙`, bound
  `−L`, on the expected uses of the drawn rows.
* **Pricing coordinates.** The tilted rows are named by their formula and read back through the
  chart's read-off `chartInv`; nothing here installs a share vector or edits a probability.
* **The empirical law** of a corpus is `Σ_i (ω_i / Σ_j ω_j) δ_{τ_i}`; the corpus likelihood is
  `Π_i Q(τ_i)^{ω_i}` with real exponents.

## Scope

* The closest-law results ask the base `P` proper and subcritical. The pricing result asks it
  strictly positive (every production observed): for a fit that vanishes at some production, nothing
  here excludes that at a parameter below the radius of convergence from the start the size series
  is infinite at a rule the fit never reaches from the start. The tilted rows then read `0` at that
  rule, and nothing here reads the tilt's share vector there.
* The parameter is assumed or produced strictly inside the radius of convergence; behaviour at
  the radius is not treated.
* The likelihood ordering is an equivalence of orderings; nothing here asserts the existence,
  uniqueness or computation of a maximiser of the likelihood under a size constraint.

## Tags

size target, size tilt, relative entropy, Gibbs variational principle, plug-in estimate,
count conditions, corpus likelihood
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap InformationTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size tilt of a proper subcritical law is the closest law of its expected size.** For a
proper subcritical `Q` and `0 < x` below the radius of convergence from `s`, the tilt's pointwise
law `Σ_τ Q^{(x)}(τ) δ_τ` is a probability law, its expected size is `n̄_Q(x)`, its relative entropy
from the derivation law of `Q` is finite, and every probability law on `Der(s)` of that expected
size is at least as far from the law of `Q`, with equality only at the tilt's law. -/
theorem sizeTiltLaw_closest {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {s : V} {x : ℝ}
    (hx : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall Q s}) :
    IsProbabilityMeasure (Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ) ∧
    ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ) =
      G.sizeTiltExpectedSize Q x s ∧
    discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ)
      (G.derivationMeasure Q hQ s) ≠ ⊤ ∧
    ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
      ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = G.sizeTiltExpectedSize Q x s →
      discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
          ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ)
        (G.derivationMeasure Q hQ s) ≤ discreteRelEntropy μ (G.derivationMeasure Q hQ s) ∧
      (discreteRelEntropy μ (G.derivationMeasure Q hQ s) =
          discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
            ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ)
          (G.derivationMeasure Q hQ s) →
        μ = Measure.sum fun τ : G.Derivation s =>
          ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ) := by
  set ν : Measure (G.Derivation s) := Measure.sum fun τ : G.Derivation s =>
    ENNReal.ofReal (τ.prob (G.sizeTiltRows Q x)) • Measure.dirac τ with hνdef
  set P := G.derivationMeasure Q hQ s with hPdef
  have hω : ∀ T (p : G.Production T), 0 ≤ Q T p := hQ.1
  have hfin := sizeTransform_ne_top_of_lt_sizeWall hx.2
  have hp1 : HasSum (fun τ : G.Derivation s => τ.prob Q) 1 := hasSum_prob_one hQ hsub s
  have hp0 : ∀ τ : G.Derivation s, 0 ≤ τ.prob Q := fun τ => Derivation.prob_nonneg hω τ
  have hZ : sizeTransform G Q x s ≠ 0 := by
    obtain ⟨τ₀, hτ₀⟩ : ∃ τ : G.Derivation s, τ.prob Q ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : HasSum (fun τ : G.Derivation s => τ.prob Q) 0 := by
        simp [h, hasSum_zero]
      exact zero_ne_one (h0.unique hp1)
    exact fun h => hτ₀ (prob_eq_zero_of_sizeTransform_eq_zero hω hx.1 h τ₀)
  set c : ℝ := (sizeTransform G Q x s).toReal with hcdef
  have hc : 0 < c := ENNReal.toReal_pos hZ hfin
  set t : G.Derivation s → ℝ := fun τ => τ.prob (G.sizeTiltRows Q x) with htdef
  have ht0 : ∀ τ, 0 ≤ t τ := fun τ =>
    Derivation.prob_nonneg (G.sizeTiltRows_nonneg hω hx.1.le) τ
  have ht1 : HasSum t 1 := hasSum_prob_sizeTiltRows hω hx hZ
  have htn : HasSum (fun τ => (nodeCount τ : ℝ) * t τ) (G.sizeTiltExpectedSize Q x s).toReal :=
    hasSum_nodeCount_mul_prob_sizeTiltRows hω hx hZ
  have htp : ∀ τ, 0 < t τ → 0 < τ.prob Q := by
    intro τ h
    rcases (hp0 τ).eq_or_lt with h' | h'
    · have : t τ = 0 := by
        simp only [htdef]
        rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin, ← h']
        simp
      exact absurd this h.ne'
    · exact h'
  have hpt : ∀ τ, 0 < τ.prob Q → 0 < t τ := by
    intro τ h
    simp only [htdef]
    rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin]
    exact div_pos (mul_pos (pow_pos hx.1 _) h) hc
  set g : G.Derivation s → ℝ := fun τ => (nodeCount τ : ℝ) * Real.log x - Real.log c with hgdef
  have hlog : ∀ τ, 0 < τ.prob Q → Real.log (t τ) - Real.log (τ.prob Q) = g τ := by
    intro τ h
    simp only [htdef, hgdef]
    rw [prob_sizeTiltRows_of_ne_top hω hx.1 τ hfin,
      Real.log_div (mul_pos (pow_pos hx.1 _) h).ne' hc.ne',
      Real.log_mul (pow_pos hx.1 _).ne' h.ne', Real.log_pow]
    ring
  set a : ℝ := (G.sizeTiltExpectedSize Q x s).toReal * Real.log x - Real.log c with hadef
  have hga : ∀ r : G.Derivation s → ℝ, HasSum r 1 →
      HasSum (fun τ => (nodeCount τ : ℝ) * r τ) (G.sizeTiltExpectedSize Q x s).toReal →
      HasSum (fun τ => r τ * g τ) a := by
    intro r hr hrn
    have h := (hrn.mul_right (Real.log x)).sub (hr.mul_right (Real.log c))
    rw [one_mul] at h
    rw [show (fun τ => r τ * g τ) = fun τ => (nodeCount τ : ℝ) * r τ * Real.log x -
      r τ * Real.log c from funext fun τ => by simp only [hgdef]; ring]
    exact h
  have hνs : ∀ τ, ν {τ} = ENNReal.ofReal (t τ) := fun τ => Measure.sum_smul_dirac_singleton
  have hPs : ∀ τ, P {τ} = ENNReal.ofReal (τ.prob Q) := fun τ =>
    RootConditioning.derivationMeasure_singleton G hQ hsub τ
  have hKLν : discreteRelEntropy ν P =
      discDiv (fun τ => ENNReal.ofReal (t τ)) (fun τ => ENNReal.ofReal (τ.prob Q)) := by
    rw [discreteRelEntropy_eq]
    simp only [hνs, hPs]
  have hνfin : discreteRelEntropy ν P ≠ ⊤ := by
    rw [hKLν, discDiv_ofReal ht0 hp0]
    have hk : ∀ τ, klTerm (t τ) (τ.prob Q) =
        ENNReal.ofReal (t τ * Real.log (t τ / τ.prob Q) - t τ + τ.prob Q) := fun τ =>
      (klTerm_eq_ofReal_of_pos_imp (ht0 τ) (hp0 τ) (htp τ)).1
    rw [tsum_congr hk, ← ENNReal.ofReal_tsum_of_nonneg
      (fun τ => (klTerm_eq_ofReal_of_pos_imp (ht0 τ) (hp0 τ) (htp τ)).2)
      (((summable_prob_sizeTiltRows_mul_log_div hω hx).sub ht1.summable).add hp1.summable)]
    exact ENNReal.ofReal_ne_top
  refine ⟨isProbabilityMeasure_sum_smul_dirac
      (tsum_ofReal_prob_sizeTiltRows_of_ne_top hω hx.1 hfin hZ), ?_, hνfin,
    fun μ hμ hsize => ?_⟩
  · rw [lintegral_countable', ← ENNReal.ofReal_toReal
      (sizeTiltExpectedSize_ne_top_of_mem_belowWall hω hx), ← htn.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun τ => mul_nonneg (Nat.cast_nonneg _) (ht0 τ))
        htn.summable]
    refine tsum_congr fun τ => ?_
    rw [hνs, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  set m : G.Derivation s → ℝ := fun τ => (μ {τ}).toReal with hmdef
  have hm0 : ∀ τ, 0 ≤ m τ := fun τ => ENNReal.toReal_nonneg
  have hm1 : HasSum m 1 := RepeatPenalty.hasSum_toReal_measure_singleton μ
  have hmμ : ∀ τ, μ {τ} = ENNReal.ofReal (m τ) := fun τ =>
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hmn : HasSum (fun τ => (nodeCount τ : ℝ) * m τ) (G.sizeTiltExpectedSize Q x s).toReal := by
    refine hasSum_of_tsum_ofReal_eq (fun τ => mul_nonneg (Nat.cast_nonneg _) (hm0 τ))
      ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal (sizeTiltExpectedSize_ne_top_of_mem_belowWall hω hx), ← hsize,
      lintegral_countable']
    refine tsum_congr fun τ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← hmμ]
  have hKLμ : discreteRelEntropy μ P =
      discDiv (fun τ => ENNReal.ofReal (m τ)) (fun τ => ENNReal.ofReal (τ.prob Q)) := by
    rw [discreteRelEntropy_eq]
    simp only [← hmμ, hPs]
  by_cases hac : ∀ τ, 0 < m τ → 0 < τ.prob Q
  · have hmg : ∀ τ, m τ * (Real.log (t τ) - Real.log (τ.prob Q)) = m τ * g τ := by
      intro τ
      rcases (hm0 τ).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hlog τ (hac τ h)]
    have htg : ∀ τ, t τ * (Real.log (t τ) - Real.log (τ.prob Q)) = t τ * g τ := by
      intro τ
      rcases (ht0 τ).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · rw [hlog τ (htp τ h)]
    have hmL := hga m hm1 hmn
    have htL := hga t ht1 htn
    rw [← funext hmg] at hmL
    rw [← funext htg] at htL
    have hpy := discDiv_eq_add_of_tsum_mul_log_eq hm0 ht0 ht1 hp0 hp1
      (fun τ h => hpt τ (hac τ h)) htp hmL.summable htL.summable
      (hmL.tsum_eq.trans htL.tsum_eq.symm)
    have hνfin' := hνfin
    rw [hKLν] at hνfin'
    rw [hKLμ, hKLν, hpy]
    refine ⟨le_add_self, fun h => ?_⟩
    have h0 : discDiv (fun τ => ENNReal.ofReal (m τ)) (fun τ => ENNReal.ofReal (t τ)) = 0 := by
      exact (ENNReal.add_left_inj hνfin').1 (h.trans (zero_add _).symm)
    rw [discDiv_ofReal hm0 ht0, ENNReal.tsum_eq_zero] at h0
    refine Measure.ext_of_singleton fun τ => ?_
    rw [hmμ, hνs, (klTerm_eq_zero_iff (hm0 τ) (ht0 τ)).1 (h0 τ)]
  · push Not at hac
    obtain ⟨τ, hmτ, hpτ⟩ := hac
    have htop : discreteRelEntropy μ P = ⊤ := by
      rw [discreteRelEntropy_eq]
      refine discDiv_eq_top_of_ne_zero_of_eq_zero _ _ τ ?_ (measure_ne_top μ _) ?_
      · rw [hmμ]
        exact (ENNReal.ofReal_pos.2 hmτ).ne'
      · rw [hPs, le_antisymm hpτ (hp0 τ), ENNReal.ofReal_zero]
    rw [htop]
    exact ⟨le_top, fun h => absurd h.symm hνfin⟩

omit [DecidableEq V] in
/-- **A target strictly between two expected sizes is met by exactly one parameter**: for a table
`ω ≥ 0` and parameters `0 < x₀ < x₁` below the radius of convergence, every target strictly
between `n̄_ω(x₀)` and `n̄_ω(x₁)` is the expected size `n̄_ω(x)` at exactly one `x` below the
radius of convergence. -/
theorem existsUnique_sizeTiltExpectedSize_eq_of_between {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {s : V} {x₀ x₁ : ℝ} {L : ℝ≥0∞}
    (hx₀ : 0 < x₀) (hx₀₁ : x₀ < x₁) (hx₁ : ENNReal.ofReal x₁ < G.sizeWall ω s)
    (hL₀ : G.sizeTiltExpectedSize ω x₀ s < L) (hL₁ : L < G.sizeTiltExpectedSize ω x₁ s) :
    ∃! x : ℝ, x ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} ∧
      G.sizeTiltExpectedSize ω x s = L := by
  have hmem₀ : x₀ ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
    ⟨hx₀, (ENNReal.ofReal_le_ofReal hx₀₁.le).trans_lt hx₁⟩
  have hmem₁ : x₁ ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s} :=
    ⟨hx₀.trans hx₀₁, hx₁⟩
  refine existsUnique_sizeTiltExpectedSize_eq hω s L ?_ ?_
  · refine lt_of_le_of_lt (le_of_tendsto (tendsto_sizeTiltExpectedSize_zero hω s) ?_) hL₀
    filter_upwards [Ioo_mem_nhdsGT hx₀] with y hy
    exact monotoneOn_sizeTiltExpectedSize hω s
      ⟨hy.1, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt hmem₀.2⟩ hmem₀ hy.2.le
  · exact lt_of_lt_of_le hL₁
      (le_iSup₂ (f := fun y (_ : y ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall ω s}) =>
        G.sizeTiltExpectedSize ω y s) x₁ hmem₁)

/-- **The re-priced output of shares, refitted at a size target.** On either arm, let `m` be any
shares whose re-priced output `P = (G.cutIf cut).repricedOutput γ m` is a proper subcritical law,
and `L` a target strictly between two expected sizes `n̄_P(x₀) < L < n̄_P(x₁)`, `0 < x₀ < x₁` below
the radius of convergence of `P` from a rule `s`. Then exactly one `x > 0` below that radius has
`n̄_P(x) = L`, and the law of the size tilt `G.sizeTiltRows P x` (given pointwise) is a probability
law of expected size `L`, at finite relative entropy from the law at `m`, and at most as far from it
as every law of expected size `L`, with equality only at the tilt's law. -/
theorem repricedOutput_sizeTilt_closest (cut : Bool) (γ m : G.ProdFun)
    (hQ : G.IsProperLaw ((G.cutIf cut).repricedOutput γ m))
    (hsub : G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m)) (s : V) (L : ℝ)
    (hL : ∃ x₀ x₁ : ℝ, 0 < x₀ ∧ x₀ < x₁ ∧
      ENNReal.ofReal x₁ < G.sizeWall ((G.cutIf cut).repricedOutput γ m) s ∧
      G.sizeTiltExpectedSize ((G.cutIf cut).repricedOutput γ m) x₀ s < ENNReal.ofReal L ∧
      ENNReal.ofReal L < G.sizeTiltExpectedSize ((G.cutIf cut).repricedOutput γ m) x₁ s) :
    ∃ x : ℝ,
      (0 < x ∧ ENNReal.ofReal x < G.sizeWall ((G.cutIf cut).repricedOutput γ m) s ∧
        G.sizeTiltExpectedSize ((G.cutIf cut).repricedOutput γ m) x s = ENNReal.ofReal L) ∧
      (∀ x' : ℝ, 0 < x' →
        ENNReal.ofReal x' < G.sizeWall ((G.cutIf cut).repricedOutput γ m) s →
        G.sizeTiltExpectedSize ((G.cutIf cut).repricedOutput γ m) x' s = ENNReal.ofReal L →
        x' = x) ∧
      IsProbabilityMeasure (Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
          Measure.dirac τ) ∧
      ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
          Measure.dirac τ) = ENNReal.ofReal L ∧
      discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
          ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
            Measure.dirac τ)
        (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) ≠ ⊤ ∧
      ∀ μ : Measure (G.Derivation s), IsProbabilityMeasure μ →
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = ENNReal.ofReal L →
        discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
            ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
              Measure.dirac τ)
          (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) ≤
          discreteRelEntropy μ
            (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) ∧
        (discreteRelEntropy μ
              (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) =
            discreteRelEntropy (Measure.sum fun τ : G.Derivation s =>
                ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
                  Measure.dirac τ)
              (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) →
          μ = Measure.sum fun τ : G.Derivation s =>
            ENNReal.ofReal (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) •
              Measure.dirac τ) := by
  obtain ⟨x₀, x₁, hx₀, hx₀₁, hx₁, hL₀, hL₁⟩ := hL
  obtain ⟨x, ⟨hxmem, hxL⟩, huniq⟩ :=
    existsUnique_sizeTiltExpectedSize_eq_of_between hQ.1 hx₀ hx₀₁ hx₁ hL₀ hL₁
  obtain ⟨h1, h2, h3, h4⟩ := sizeTiltLaw_closest hQ hsub hxmem
  rw [arm_repricedMeasure_eq_rowsMeasure, G.rowsMeasure_of_isProperLaw _ s hQ]
  exact ⟨x, ⟨hxmem.1, hxmem.2, hxL⟩, fun x' h1' h2' h3' => huniq x' ⟨⟨h1', h2'⟩, h3'⟩, h1,
    h2.trans hxL, h3, fun μ hμ hs => h4 μ hμ (hs.trans hxL.symm)⟩

/-- **The plug-in fit prices safely on its support**: on either arm, at an admissible grammar and
base shares a share vector, the re-priced output of the plug-in estimate of every corpus is a proper
subcritical law, strictly positive wherever the estimate is. -/
theorem Corpus.repricedOutput_plugIn_safe (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (c : G.Corpus s) :
    G.IsProperLaw ((G.cutIf cut).repricedOutput γ
        (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0)) ∧
      (∀ R (p : G.Production R),
        0 < (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) R p →
        0 < (G.cutIf cut).repricedOutput γ
          (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) R p) ∧
      G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ
        (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0)) := by
  obtain ⟨hcl, hsupp⟩ := c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0
  obtain ⟨-, -, -, hP, hpos, hsub⟩ := (Corpus.countTest G s γ hadm cut c).2.2 _ hcl
    fun R => by rw [hsupp]
  exact ⟨hP, hpos, hsub⟩

/-- **The expected size of a proper subcritical law is its total tree-law visitation**: on a
grammar, `∫ |τ| dℙ_Q = Σ_R Gr_Q(s, R)`, `Gr_Q(s, ·) = G.treeLawVisitation Q s` the tree-law
visitation from `s`. -/
theorem lintegral_nodeCount_derivationMeasure {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (s : V) :
    ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(G.derivationMeasure Q hQ s) =
      ENNReal.ofReal (∑ R, G.treeLawVisitation Q s R) := by
  have h := hasSum_prob_mul_nodeCount hQ hsub s
  rw [lintegral_countable', ← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun τ => mul_nonneg (Derivation.prob_nonneg hQ.1 τ) (Nat.cast_nonneg _)) h.summable]
  refine tsum_congr fun τ => ?_
  rw [RootConditioning.derivationMeasure_singleton G hQ hsub τ, mul_comm,
    ENNReal.ofReal_mul (Derivation.prob_nonneg hQ.1 τ), ENNReal.ofReal_natCast]

omit [DecidableEq V] in
/-- **The two count conditions of a size target**: the conditions `Σ N ≤ L` and `−Σ N ≤ −L` on a
vector of uses `N` say exactly that its total is `L`. -/
theorem meetsCountConditions_size_iff (L : ℝ) (N : G.ProdFun) :
    G.MeetsCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1) ![L, -L]
        N ↔ ∑ R, ∑ p : G.Production R, N R p = L := by
  simp only [MeetsCountConditions, Fin.forall_fin_two, Fin.isValue, if_true, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_ne_zero, if_false, neg_mul,
    Finset.sum_neg_distrib, neg_le_neg_iff]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

omit [DecidableEq V] in
/-- **The log-ratio of the size tilt to its rows.** Let `P` be a real function on the productions,
`x ≠ 0` a real number and `p` a production of `R` with `P(p|R) ≠ 0`, and let the size transform
`Z` of `P` at `x` have a nonzero real value at `R` and at every rule `p` references. Then the tilt
`P^{(x)}` of `P` at `x` satisfies `ln(P^{(x)}(p|R)/P(p|R)) = ln x + Σ_S c_p(S) ln Z(S) − ln Z(R)`,
`c_p(S)` the number of references to `S` in `p`. -/
theorem log_sizeTiltRows_div_eq {P : G.ProdFun} {x : ℝ} (hx : x ≠ 0) {R : V} {p : G.Production R}
    (hp : P R p ≠ 0) (hR : (sizeTransform G P x R).toReal ≠ 0)
    (hS : ∀ S, G.mult R p S ≠ 0 → (sizeTransform G P x S).toReal ≠ 0) :
    Real.log (G.sizeTiltRows P x R p / P R p) =
      Real.log x + ∑ S, (G.mult R p S : ℝ) * Real.log (sizeTransform G P x S).toReal -
        Real.log (sizeTransform G P x R).toReal := by
  have hfac : ∀ S, (sizeTransform G P x S).toReal ^ G.mult R p S ≠ 0 := fun S => by
    by_cases h : G.mult R p S = 0
    · simp [h]
    · exact pow_ne_zero _ (hS S h)
  have hprod : ∏ S, (sizeTransform G P x S).toReal ^ G.mult R p S ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun S _ => hfac S
  rw [sizeTiltRows_apply,
    show P R p * x * (∏ S, (sizeTransform G P x S).toReal ^ G.mult R p S) /
        (sizeTransform G P x R).toReal / P R p =
      x * (∏ S, (sizeTransform G P x S).toReal ^ G.mult R p S) /
        (sizeTransform G P x R).toReal by
      field_simp,
    Real.log_div (mul_ne_zero hx hprod) hR, Real.log_mul hx hprod,
    Real.log_prod fun S _ => hfac S]
  simp only [Real.log_pow]

/-- **The size tilt of a strictly positive priced law is the closest pricing at a size target.**
On either arm, at an admissible grammar, let `m` be a share vector whose drawn rows `P` are a
proper, strictly positive, subcritical law, and `x` below the radius of convergence of `P` with
`n̄_P(x) = L`. The read-off `m⋆` of the size tilt `G.sizeTiltRows P x` on the priced skeleton is a
share vector whose drawn rows are the tilt; its expected uses meet the size conditions
`Σ N ≤ L`, `−Σ N ≤ −L`; its law is at most as far from the law of `m`, in relative entropy, as the
law of every share vector whose expected uses meet them; and the log-ratio of the tilt to `P` is
the exponential form `−Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)` with `ζ ≥ 0` and net multiplier
`ζ₀ − ζ₁ = −ln x` (`π = ln Z`, the log transforms). -/
theorem sizeTilt_closest_pricing {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {m P : G.ProdFun} (hdraw : G.drawnChart cut γ m = P) (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (L x : ℝ)
    (hx : 0 < x ∧ ENNReal.ofReal x < G.sizeWall P s ∧
      G.sizeTiltExpectedSize P x s = ENNReal.ofReal L) :
    G.IsShareVector ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) ∧
    G.drawnChart cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) = G.sizeTiltRows P x ∧
    G.MeetsCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1) ![L, -L]
      (G.drawnUses cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) s) ∧
    (∀ m' : G.ProdFun, G.IsShareVector m' →
      G.MeetsCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1) ![L, -L]
        (G.drawnUses cut γ m' s) →
      discreteRelEntropy (G.shareLaw cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) s)
        (G.shareLaw cut γ m s) ≤
      discreteRelEntropy (G.shareLaw cut γ m' s) (G.shareLaw cut γ m s)) ∧
    ∃ (ζ : Fin 2 → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
      (∀ R (p : G.Production R),
        Real.log (G.sizeTiltRows P x R p / P R p) =
          -∑ i, ζ i * (if i = 0 then (1 : ℝ) else -1) + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
      ζ 0 - ζ 1 = -Real.log x := by
  have hxw : x ∈ {x | 0 < x ∧ ENNReal.ofReal x < G.sizeWall P s} := ⟨hx.1, hx.2.1⟩
  obtain ⟨hTp, hTpos, hTsub, -, -⟩ := exists_isProperLaw_sizeTiltRows_eq_factorLaw G s
    hadm.productive hadm.preconditioned P hP hPpos hPsub x hx.1 hx.2.1
  have hTsubc : (G.cutIf cut).IsSubcriticalLaw (G.sizeTiltRows P x) :=
    isSubcriticalLaw_cutIf G cut hTp.1 hTsub
  have hdrawT : G.drawnChart cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) =
      G.sizeTiltRows P x :=
    ChargedChartBijection.chart_chartInv hadm.charge_pos hTp hTpos hTsubc
  obtain ⟨hν, hνsize, -, hclose⟩ := sizeTiltLaw_closest hP hPsub hxw
  have hTlaw : G.shareLaw cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) s =
      Measure.sum fun τ : G.Derivation s =>
        ENNReal.ofReal (τ.prob (G.sizeTiltRows P x)) • Measure.dirac τ := by
    change G.rowsMeasure (G.drawnChart cut γ ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x))) s
      = _
    rw [hdrawT, G.rowsMeasure_of_isProperLaw _ s hTp,
      derivationMeasure_eq_sum_smul_dirac hTp hTsub]
  have hPlaw : G.shareLaw cut γ m s = G.derivationMeasure P hP s := by
    change G.rowsMeasure (G.drawnChart cut γ m) s = _
    rw [hdraw, G.rowsMeasure_of_isProperLaw _ s hP]
  have hL1 : 1 ≤ L := by
    have h := one_le_lintegral_nodeCount (Measure.sum fun τ : G.Derivation s =>
      ENNReal.ofReal (τ.prob (G.sizeTiltRows P x)) • Measure.dirac τ)
    rw [hνsize, hx.2.2] at h
    exact ENNReal.one_le_ofReal.1 h
  have huses : ∀ m' : G.ProdFun, G.IsShareVector m' →
      ∑ R, ∑ p : G.Production R, G.drawnUses cut γ m' s R p =
        ∑ R, G.treeLawVisitation (G.drawnChart cut γ m') s R := fun m' hm' =>
    sum_sum_mul_of_isProperLaw (drawnChart_safe hadm cut hm').1 _
  have hTvis : ∑ R, G.treeLawVisitation (G.sizeTiltRows P x) s R = L := by
    have h := lintegral_nodeCount_derivationMeasure hTp hTsub s
    rw [derivationMeasure_eq_sum_smul_dirac hTp hTsub, hνsize, hx.2.2] at h
    have hnn : 0 ≤ ∑ R, G.treeLawVisitation (G.sizeTiltRows P x) s R :=
      (hasSum_prob_mul_nodeCount hTp hTsub s).nonneg fun τ =>
        mul_nonneg (Derivation.prob_nonneg hTp.1 τ) (Nat.cast_nonneg _)
    exact ((ENNReal.ofReal_eq_ofReal_iff (zero_le_one.trans hL1) hnn).1 h).symm
  have hsvT : G.IsShareVector ((G.cutIf cut).chartInv γ (G.sizeTiltRows P x)) :=
    ChargedChartBijection.isShareVector_chartInv (G := G.cutIf cut) hadm.charge_pos hTp hTpos
      hTsubc
  refine ⟨hsvT, hdrawT, ?_, fun m' hm' hcond => ?_, ?_⟩
  · rw [meetsCountConditions_size_iff, huses _ hsvT, hdrawT, hTvis]
  · rw [meetsCountConditions_size_iff, huses _ hm'] at hcond
    obtain ⟨hQ', -, hQ'sub⟩ := drawnChart_safe hadm cut hm'
    have hlaw' : G.shareLaw cut γ m' s = G.derivationMeasure _ hQ' s :=
      G.rowsMeasure_of_isProperLaw _ s hQ'
    have hprob := isProbabilityMeasure_derivationMeasure hQ' hQ'sub s
    rw [hTlaw, hPlaw, hlaw']
    refine (hclose _ hprob ?_).1
    rw [lintegral_nodeCount_derivationMeasure hQ' hQ'sub, hcond, hx.2.2]
  · have hZfin : ∀ R, sizeTransform G P x R ≠ ⊤ := sizeTransform_ne_top_of_start
      hadm.productive hadm.preconditioned hPpos hx.1
      (sizeTransform_ne_top_of_lt_sizeWall hx.2.1)
    have hZpos : ∀ R, 0 < (sizeTransform G P x R).toReal := fun R =>
      ENNReal.toReal_pos (sizeTransform_pos hadm.productive hPpos hx.1 R).ne' (hZfin R)
    refine ⟨![max (-Real.log x) 0, max (Real.log x) 0],
      fun S => Real.log (sizeTransform G P x S).toReal, ?_, fun R p => ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · rw [log_sizeTiltRows_div_eq hx.1.ne' (hPpos R p).ne' (hZpos R).ne' fun S _ => (hZpos S).ne']
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, if_true, one_ne_zero, if_false]
      rcases le_total (Real.log x) 0 with h | h
      · rw [max_eq_left (neg_nonneg.2 h), max_eq_right h]
        ring
      · rw [max_eq_right (neg_nonpos.2 h), max_eq_left h]
        ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases le_total (Real.log x) 0 with h | h
      · rw [max_eq_left (neg_nonneg.2 h), max_eq_right h, sub_zero]
      · rw [max_eq_right (neg_nonpos.2 h), max_eq_left h, zero_sub]

/-- **The plug-in estimate is a share vector when every production is observed**: on either arm,
at an admissible grammar and base shares a share vector, if the plug-in fit (the re-priced output
of the plug-in estimate) is strictly positive, the plug-in estimate is a share vector and its
drawn rows are the plug-in fit. -/
theorem Corpus.plugIn_isShareVector_of_pos (G : Skeleton V) (s : V) (γ : G.ProdFun)
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun}
    (hm0 : G.IsShareVector m0) (c : G.Corpus s)
    (hobs : ∀ R (p : G.Production R), 0 < (G.cutIf cut).repricedOutput γ
      (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) R p) :
    G.IsShareVector (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) ∧
      G.drawnChart cut γ (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) =
        (G.cutIf cut).repricedOutput γ
          (bif cut then c.cutPlugInEstimate γ m0 else c.plugInEstimate γ m0) := by
  obtain ⟨hcl, hsupp⟩ := c.plugIn_isClosedShare_supportMask cut hadm.charge_pos hm0
  have hgate := ((Corpus.countTest G s γ hadm cut c).2.2 _ hcl fun R => by rw [hsupp]).1
  have hvis : ∀ R, c.IsVisited R → ∀ p : G.Production R, 0 < c.count R p := by
    intro R hR p
    have h := hobs R p
    rw [c.repricedOutput_plugIn G s γ hadm cut m0 hm0 R hR p] at h
    rcases (c.count_nonneg R p).eq_or_lt with h0 | h0
    · rw [← h0, zero_div] at h
      exact absurd h (lt_irrefl 0)
    · exact h0
  exact ⟨⟨c.plugIn_pos_of_observed cut hadm.charge_pos hm0 hvis, hcl.2⟩,
    (Corpus.drawnChart_eq_repricedOutput G s γ hadm cut hgate).1⟩

/-- **The relative entropy of a corpus's empirical law from a strictly positive law**: for a
nonempty corpus of derivations `τ_i` with weights `ω_i`, with empirical law
`μ̂ = Σ_i (ω_i/W)·δ_{τ_i}` (`W = Σ_j ω_j`), and a proper, strictly positive, subcritical law `Q`,
`KL(μ̂ ‖ ℙ_Q)` is finite and equals the cross-entropy `−Σ_i (ω_i/W) ln Q(τ_i)` minus the entropy of
`μ̂`, a constant of the corpus. -/
theorem Corpus.toReal_discreteRelEntropy_empirical {s : V} (c : G.Corpus s) (hc : 0 < c.size)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q)
    (hsub : G.IsSubcriticalLaw Q) :
    discreteRelEntropy (∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
        Measure.dirac (c.tree i)) (G.derivationMeasure Q hQ s) ≠ ⊤ ∧
      (discreteRelEntropy (∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
          Measure.dirac (c.tree i)) (G.derivationMeasure Q hQ s)).toReal =
        -(∑ i, c.weight i / (∑ j, c.weight j) * Real.log ((c.tree i).prob Q)) -
          ENNReal.toReal (∑' τ : G.Derivation s, ENNReal.ofReal ((∑ i, ENNReal.ofReal
            (c.weight i / ∑ j, c.weight j) • Measure.dirac (c.tree i)) {τ}).toReal.negMulLog) := by
  set μ : Measure (G.Derivation s) := ∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
    Measure.dirac (c.tree i) with hμdef
  have hW : 0 < ∑ j, c.weight j :=
    Finset.sum_pos (fun j _ => c.weight_pos j) ⟨⟨0, hc⟩, Finset.mem_univ _⟩
  have hw : ∀ i, 0 ≤ c.weight i / ∑ j, c.weight j := fun i => (div_pos (c.weight_pos i) hW).le
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    simp only [hμdef, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, ← Finset.sum_div, div_self hW.ne',
      ENNReal.ofReal_one]
  have hPprob := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hPs : ∀ τ : G.Derivation s, G.derivationMeasure Q hQ s {τ} = ENNReal.ofReal (τ.prob Q) :=
    fun τ => RootConditioning.derivationMeasure_singleton G hQ hsub τ
  have hlog : ∀ τ : G.Derivation s, 0 ≤ -Real.log (τ.prob Q) := fun τ =>
    neg_nonneg.2 (Real.log_nonpos (Derivation.prob_nonneg hQ.1 τ) (EntropyLedger.prob_le_one hQ τ))
  have hCE : ∑' τ : G.Derivation s, μ {τ} *
      ENNReal.ofReal (-Real.log (G.derivationMeasure Q hQ s {τ}).toReal) =
      ENNReal.ofReal (∑ i, c.weight i / (∑ j, c.weight j) * -Real.log ((c.tree i).prob Q)) := by
    simp only [hPs, ENNReal.toReal_ofReal (Derivation.prob_nonneg hQ.1 _)]
    rw [show (∑' τ : G.Derivation s, μ {τ} * ENNReal.ofReal (-Real.log (τ.prob Q))) =
        ∫⁻ τ, ENNReal.ofReal (-Real.log (τ.prob Q)) ∂μ by
      rw [lintegral_countable']
      exact tsum_congr fun τ => mul_comm _ _]
    simp only [hμdef, lintegral_finsetSum_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (hlog _)]
    simp_rw [ENNReal.ofReal_mul (hw _)]
  obtain ⟨-, hfin, heq⟩ := DataProcessing.discDiv_eq_cross_sub_entropy μ
    (G.derivationMeasure Q hQ s) (fun τ => by
      rw [hPs]; exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQpos τ)).ne')
    (by rw [hCE]; exact ENNReal.ofReal_ne_top)
  rw [discreteRelEntropy_eq]
  refine ⟨hfin, ?_⟩
  rw [heq, hCE, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hlog _))]
  simp only [mul_neg, Finset.sum_neg_distrib]

/-- **The corpus likelihood orders share vectors exactly as the relative entropy from the empirical
law does.** On either arm, at an admissible grammar and every corpus of derivations `τ_i` with
weights `ω_i`, for two share vectors `m`, `m'` with laws `ℙ_m`, `ℙ_{m'}`, the corpus likelihood
`Π_i ℙ_m(τ_i)^{ω_i}` is at most that of `m'` exactly when `KL(μ̂ ‖ ℙ_{m'}) ≤ KL(μ̂ ‖ ℙ_m)`,
`μ̂ = Σ_i (ω_i/W)·δ_{τ_i}` the weighted empirical law and `W = Σ_j ω_j` (at the empty corpus both
sides hold). -/
theorem Corpus.prod_prob_rpow_le_iff_discreteRelEntropy_le (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (c : G.Corpus s) :
    ∀ m m' : G.ProdFun, G.IsShareVector m → G.IsShareVector m' →
      ((∏ i, (c.tree i).prob (G.drawnChart cut γ m) ^ c.weight i ≤
          ∏ i, (c.tree i).prob (G.drawnChart cut γ m') ^ c.weight i) ↔
        discreteRelEntropy (∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
            Measure.dirac (c.tree i)) (G.shareLaw cut γ m' s) ≤
          discreteRelEntropy (∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
            Measure.dirac (c.tree i)) (G.shareLaw cut γ m s)) := by
  intro m m' hm hm'
  obtain ⟨hQ, hQpos, hQsub⟩ := drawnChart_safe hadm cut hm
  obtain ⟨hQ', hQ'pos, hQ'sub⟩ := drawnChart_safe hadm cut hm'
  rw [G.shareLaw_of_isProperLaw cut γ m s hQ, G.shareLaw_of_isProperLaw cut γ m' s hQ']
  rcases Nat.eq_zero_or_pos c.size with h0 | hc
  · have : IsEmpty (Fin c.size) := by rw [h0]; infer_instance
    have hKL : ∀ (P : Measure (G.Derivation s)), IsProbabilityMeasure P →
        discreteRelEntropy (∑ i, ENNReal.ofReal (c.weight i / ∑ j, c.weight j) •
          Measure.dirac (c.tree i)) P = 1 := by
      intro P hP
      rw [discreteRelEntropy_eq, Finset.univ_eq_empty, Finset.sum_empty, discDiv]
      simp only [Measure.coe_zero, Pi.zero_apply, ENNReal.toReal_zero,
        klTerm_of_nonpos le_rfl, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [tsum_measure_singleton, measure_univ]
    rw [hKL _ (isProbabilityMeasure_derivationMeasure hQ hQsub s),
      hKL _ (isProbabilityMeasure_derivationMeasure hQ' hQ'sub s), Finset.univ_eq_empty,
      Finset.prod_empty, Finset.prod_empty]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · obtain ⟨hfin, heq⟩ := c.toReal_discreteRelEntropy_empirical hc hQ hQpos hQsub
    obtain ⟨hfin', heq'⟩ := c.toReal_discreteRelEntropy_empirical hc hQ' hQ'pos hQ'sub
    have hW : 0 < ∑ j, c.weight j :=
      Finset.sum_pos (fun j _ => c.weight_pos j) ⟨⟨0, hc⟩, Finset.mem_univ _⟩
    have hlogprod : ∀ {n : G.ProdFun}, G.IsPositiveLaw n →
        Real.log (∏ i, (c.tree i).prob n ^ c.weight i) =
          ∑ i, c.weight i * Real.log ((c.tree i).prob n) := by
      intro n hn
      rw [Real.log_prod fun i _ => (Real.rpow_pos_of_pos (RootConditioning.prob_pos hn _) _).ne']
      exact Finset.sum_congr rfl fun i _ =>
        Real.log_rpow (RootConditioning.prob_pos hn _) _
    have hpos : ∀ {n : G.ProdFun}, G.IsPositiveLaw n → 0 < ∏ i, (c.tree i).prob n ^ c.weight i :=
      fun hn => Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (RootConditioning.prob_pos hn _) _
    rw [← ENNReal.toReal_le_toReal hfin' hfin, heq, heq', ← Real.log_le_log_iff (hpos hQpos)
      (hpos hQ'pos), hlogprod hQpos, hlogprod hQ'pos, sub_le_sub_iff_right, neg_le_neg_iff]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_le_div_iff_of_pos_right hW).symm

end Skeleton

end PricedGrammars
