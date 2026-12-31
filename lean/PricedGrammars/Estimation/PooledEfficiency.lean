/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import PricedGrammars.Classical.Probability.CovarianceMatrix
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Estimation.ShareEstimatorNormality
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Estimation.ShareScoreIdentity
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# The pooled estimate is regular, and its excess over the plug-in covariance

At an admissible charge and share vectors `m*` (the truth) and `m⁰` (the base shares), on either
arm, the pooled estimate `m̂^loc` (the share map at counts read at the pooled subtree charge
`Γ̂ = Σ T_τ / Σ cnt_τ`) of independent draws from the law at `m*` is regular asymptotically linear,
with influence function `IF^loc = D𝔣_loc·(X_τ − 𝔼[X])` in local coordinates, `X_τ` the per-tree
statistics (production counts and accumulated subtree charges). Its delta-method covariance exceeds
the plug-in covariance `I(m*)⁻¹` by the covariance of `IF^loc − I⁻¹ℓ̇`, which is
`∂_x𝔪·Cov(ξ)·∂_x𝔪ᵀ`: the derivative of the share map at counts in the state, applied to the residual
`ξ` of the influence function of `Γ̂` after its projection on the score.

Regularity comes from Fisher consistency: at every share vector near `m*` the pooled map sends the
mean totals to the share vector itself, and the derivative of the mean totals in the shares is
their covariance with the score (the score identity).

## Main results

* `Skeleton.abs_perTreeStats_le` — the per-tree statistics grow at most quadratically in the size.
* `Skeleton.meanPerTreeStats_coordShares_fderiv` — the mean totals are differentiable in the local
  coordinates, with derivative their covariance with the score.
* `Skeleton.pooledInfluence_regular` — the pooled influence is regular in derivative form.
* `Skeleton.pooledEstimate_unweighted_eq`, `Skeleton.pooledShareMap_mul_totals` — the
  pooled estimate of a corpus is the pooled share map of its (scaled) totals.
* `Skeleton.pooled_isRAL` — the pooled estimate is regular asymptotically linear.
* `Skeleton.pooled_covariance_coords`, `Skeleton.pooled_sub_inv_fisher` — its
  delta-method covariance is `Cov(IF^loc)`, and exceeds `I(m*)⁻¹` by `Cov(IF^loc − I⁻¹ℓ̇) ⪰ 0`.
* `Skeleton.pooledInfluence_eq_decomp`, `Skeleton.countPart_eq_mulVec`,
  `Skeleton.pooledInfluence_sub_efficientInfluence` — `IF^loc − I⁻¹ℓ̇ = ∂_x𝔪·ξ`.
* `Skeleton.limitCovariance_pooled_sub_eq` — `Cov(IF^loc − I⁻¹ℓ̇) = ∂_x𝔪·Cov(ξ)·∂_x𝔪ᵀ`.
* `Skeleton.pooled_efficiency_gap` — the four statements together.

## Modeling decisions

* **Shares only.** The estimate is the share map at counts at the pooled subtree charges;
  the drawn rows enter only through the law. Nothing here edits a probability row.

## Scope

* The statements are at a share vector of an admissible grammar, under independent draws from the
  law at that share vector.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The per-tree statistics grow at most quadratically in the size**: at every charge `γ`, on
either arm, every production count and every accumulated subtree charge of a derivation is at most
`C·(|τ| + 1)²`, with `|τ|` the number of nodes of the derivation and `C` one constant for all
derivations. -/
theorem abs_perTreeStats_le {s : V} {γ : G.ProdFun}
    (cut : Bool) : ∃ C : ℝ, ∀ (τ : G.Derivation s) (j : (Σ R : V, G.Production R) ⊕ V),
      |perTreeStats cut γ τ j| ≤ C * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ 2 := by
  set c : ℝ := ∑ R, ∑ p : G.Production R, |γ R p| with hcdef
  have hc : ∀ T (q : G.Production T), γ T q ≤ c := fun T q =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun q : G.Production T => |γ T q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, |γ R p|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ T)))
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hone : DerivationLaw.chargeStat (G := G) (fun _ _ => (1 : ℝ)) = fun _ _ => 1 := by
    funext T q
    simp [DerivationLaw.chargeStat]
  have hsize : ∀ {R : V} (w : G.Derivation R),
      DerivationLaw.derivAccum (DerivationLaw.chargeStat (fun _ _ => (1 : ℝ))) w =
        (DerivationLaw.nodeCount w : ℝ≥0∞) := fun w => by
    rw [hone, ProgenyMoments.derivAccum_const_one_eq_nodeCount]
  refine ⟨max 1 c, fun τ j => ?_⟩
  set n : ℝ := (DerivationLaw.nodeCount τ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h1 : n ≤ (n + 1) ^ 2 := by nlinarith
  have h2 : n ^ 2 ≤ (n + 1) ^ 2 := by nlinarith
  rcases j with a | S
  · rw [perTreeStats_inl, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle := derivProductionCount_le_size (G := G) a.2 τ
    rw [hsize] at hle
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
    rw [ENNReal.toReal_natCast] at this
    calc _ ≤ n := this
      _ ≤ (n + 1) ^ 2 := h1
      _ ≤ max 1 c * (n + 1) ^ 2 := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · rw [perTreeStats_inr, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : DerivationLaw.derivFringeTotal
        (cond cut (G.pieceAccumulatedCharge γ) (G.accumulatedCharge γ)) S τ ≤
        ENNReal.ofReal c *
          DerivationLaw.derivAccum (DerivationLaw.chargeStat (fun _ _ => (1 : ℝ)))
            τ ^ 2 := by
      cases cut
      · refine derivFringeTotal_le_sq_size hc
          (fun T u => ?_) S τ
        rw [accumulatedCharge_eq_derivAccum]
        exact le_rfl
      · exact derivFringeTotal_le_sq_size hc
          (pieceAccumulatedCharge_le γ) S τ
    rw [hsize] at hle
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_pow,
      ENNReal.toReal_natCast] at this
    calc _ ≤ c * n ^ 2 := this
      _ ≤ max 1 c * (n + 1) ^ 2 := mul_le_mul (le_max_right _ _) h2 (by positivity)
          (by positivity)

/-- **The mean totals are differentiable in the local coordinates, with derivative their covariance
with the score.** At a share vector `m*` of an admissible grammar, on either arm, the mean per-tree
statistics under the law at the shares of local coordinates `ϑ` are differentiable at `ϑ(m*)`, and
the derivative along the coordinate direction `b` is `𝔼_{m*}[X·ℓ̇_b]`. -/
theorem meanPerTreeStats_coordShares_fderiv {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s
    γ)
    (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m) :
    DifferentiableAt ℝ (fun ϑ => meanPerTreeStats cut γ (G.coordShares ϑ) s) (G.simplexCoords m) ∧
      ∀ b j, fderiv ℝ (fun ϑ => meanPerTreeStats cut γ (G.coordShares ϑ) s) (G.simplexCoords m)
        (Pi.single b 1) j = ∫ τ, perTreeStats cut γ τ j * G.score cut γ m τ b
          ∂G.shareLaw cut γ m s := by
  obtain ⟨C, hC⟩ := abs_perTreeStats_le (G := G) (s := s) (γ := γ) cut
  have hj := fun j => hasFDerivAt_integral_coordShares hadm cut hm
    (X := fun τ => perTreeStats cut γ τ j) (fun τ => hC τ j)
  have hd : ∀ j, DifferentiableAt ℝ (fun ϑ => meanPerTreeStats cut γ (G.coordShares ϑ) s j)
      (G.simplexCoords m) := fun j => (hj j).1
  refine ⟨differentiableAt_pi.2 hd, fun b j => ?_⟩
  rw [fderiv_pi hd]
  exact (hj j).2 b

/-- **The pooled influence is regular in derivative form.** At a share vector `m*` of an admissible
grammar, on either arm, for any base shares, the influence `IF^loc(τ) = D𝔣_loc·(X_τ − 𝔼[X])` in
local coordinates satisfies `𝔼_{m*}[IF^loc_a ℓ̇_b] = δ_{ab}`. -/
theorem pooledInfluence_regular {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    (a b : G.CoordIdx) :
    ∫ t, fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
        (fun j => perTreeStats cut γ t j - meanPerTreeStats cut γ mstar s j) a.1.1 a.1.2 *
        G.score cut γ mstar t b ∂G.shareLaw cut γ mstar s = if a = b then 1 else 0 := by
  classical
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set μ := G.shareLaw cut γ mstar s with hμ
  set Z := meanPerTreeStats cut γ mstar s with hZ
  set p := pooledShareMap cut γ m0 with hp
  set D := fderiv ℝ p Z with hD
  set Zf : (G.CoordIdx → ℝ) → ((Σ R : V, G.Production R) ⊕ V) → ℝ :=
    fun ϑ => meanPerTreeStats cut γ (G.coordShares ϑ) s with hZf
  set ϑ0 := G.simplexCoords mstar with hϑ0
  have hZ0 : Zf ϑ0 = Z := by simp only [hZf, hϑ0, coordShares_simplexCoords hmstar.2, hZ]
  obtain ⟨hZd, hZder⟩ := meanPerTreeStats_coordShares_fderiv hadm cut hmstar
  obtain ⟨-, hpd, -⟩ := pooledShareMap_meanPerTreeStats hadm cut hmstar m0
  have hpd' : HasFDerivAt p D (Zf ϑ0) := by
    rw [hZ0]; exact hpd.hasFDerivAt
  have hcomp := hpd'.comp ϑ0 hZd.hasFDerivAt
  have hcs : HasFDerivAt (p ∘ Zf) (fderiv ℝ G.coordShares ϑ0) ϑ0 := by
    refine (differentiable_coordShares ϑ0).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_isShareVector_coordShares hmstar] with ϑ hϑ
    exact (pooledShareMap_meanPerTreeStats hadm cut hϑ m0).1
  have huniq := hcomp.unique hcs
  set Ls : G.ProdFun →L[ℝ] (G.CoordIdx → ℝ) := simplexCoordsL with hLs
  have hid : HasFDerivAt (fun ϑ => Ls (G.coordShares ϑ))
      (ContinuousLinearMap.id ℝ (G.CoordIdx → ℝ)) ϑ0 := by
    have h : (fun ϑ => Ls (G.coordShares ϑ)) = id := funext fun ϑ =>
      simplexCoords_coordShares ϑ
    rw [h]
    exact hasFDerivAt_id ϑ0
  have hLcs := (Ls.hasFDerivAt.comp ϑ0 (differentiable_coordShares ϑ0).hasFDerivAt).unique hid
  have hval : D (fderiv ℝ Zf ϑ0 (Pi.single b 1)) a.1.1 a.1.2 = if a = b then 1 else 0 := by
    have h1 : D (fderiv ℝ Zf ϑ0 (Pi.single b 1)) = fderiv ℝ G.coordShares ϑ0 (Pi.single b 1) :=
      DFunLike.congr_fun huniq (Pi.single b 1)
    have h2 : Ls (fderiv ℝ G.coordShares ϑ0 (Pi.single b 1)) = Pi.single b 1 :=
      DFunLike.congr_fun hLcs (Pi.single b 1)
    calc D (fderiv ℝ Zf ϑ0 (Pi.single b 1)) a.1.1 a.1.2
        = Ls (D (fderiv ℝ Zf ϑ0 (Pi.single b 1))) a := rfl
      _ = Ls (fderiv ℝ G.coordShares ϑ0 (Pi.single b 1)) a := by rw [h1]
      _ = (Pi.single b 1 : G.CoordIdx → ℝ) a := by rw [h2]
      _ = if a = b then 1 else 0 := Pi.single_apply b 1 a
  -- the integral, coordinate by coordinate
  have hmem : ∀ j, MemLp (fun τ => perTreeStats cut γ τ j) 2 μ := fun j =>
    memLp_perTreeStats hadm cut hmstar j
  have hℓ := memLp_score (s := s) hadm cut hmstar
  have hexp : ∀ t : G.Derivation s, D (fun j => perTreeStats cut γ t j - Z j) a.1.1 a.1.2 =
      ∑ j, (perTreeStats cut γ t j - Z j) * D (Pi.single j 1) a.1.1 a.1.2 := fun t => by
    rw [clm_apply_eq_sum_single D]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [hexp, Finset.sum_mul]
  have hint : ∀ j, Integrable (fun t => (perTreeStats cut γ t j - Z j) *
      D (Pi.single j 1) a.1.1 a.1.2 * G.score cut γ mstar t b) μ := fun j =>
    ((((hmem j).sub (memLp_const (Z j))).integrable_mul (hℓ b)).mul_const
      (D (Pi.single j 1) a.1.1 a.1.2)).congr
      (Eventually.of_forall fun t => by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  rw [integral_finsetSum _ fun j _ => hint j]
  have hterm : ∀ j, ∫ t, (perTreeStats cut γ t j - Z j) * D (Pi.single j 1) a.1.1 a.1.2 *
      G.score cut γ mstar t b ∂μ =
      fderiv ℝ Zf ϑ0 (Pi.single b 1) j * D (Pi.single j 1) a.1.1 a.1.2 := by
    intro j
    set Dj := D (Pi.single j 1) a.1.1 a.1.2 with hDj
    have hi1 : Integrable (fun t => perTreeStats cut γ t j * G.score cut γ mstar t b) μ :=
      (hmem j).integrable_mul (hℓ b)
    have hi2 : Integrable (fun t => G.score cut γ mstar t b) μ := (hℓ b).integrable one_le_two
    calc ∫ t, (perTreeStats cut γ t j - Z j) * Dj * G.score cut γ mstar t b ∂μ
        = ∫ t, (Dj * (perTreeStats cut γ t j * G.score cut γ mstar t b) -
            (Dj * Z j) * G.score cut γ mstar t b) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun t => by ring)
      _ = Dj * ∫ t, perTreeStats cut γ t j * G.score cut γ mstar t b ∂μ -
            (Dj * Z j) * ∫ t, G.score cut γ mstar t b ∂μ := by
          rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ = fderiv ℝ Zf ϑ0 (Pi.single b 1) j * Dj := by
          rw [integral_score hadm cut hmstar, mul_zero, sub_zero, hZder b j]
          ring
  simp only [hterm]
  rw [← hval, clm_apply_eq_sum_single D (fderiv ℝ Zf ϑ0 (Pi.single b 1))]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-! ### The pooled estimate as a map of the sample mean totals -/

/-- **The pooled share map is invariant under scaling the totals** by a positive constant. -/
theorem pooledShareMap_mul_totals (cut : Bool) (γ m0 : G.ProdFun)
    (z : ((Σ R : V, G.Production R) ⊕ V) → ℝ) {c : ℝ} (hc : 0 < c) :
    pooledShareMap cut γ m0 (fun j => c * z j) = pooledShareMap cut γ m0 z := by
  have hmass : ∀ S, G.ruleMass (fun R p => c * z (Sum.inl ⟨R, p⟩)) S =
      c * G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S := fun S => by
    simp only [ruleMass_apply, Finset.mul_sum]
  have hw : (fun S => c * z (Sum.inr S) / G.ruleMass (fun R p => c * z (Sum.inl ⟨R, p⟩)) S) =
      fun S => z (Sum.inr S) / G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S := by
    funext S
    rw [hmass, mul_div_mul_left _ _ hc.ne']
  unfold pooledShareMap
  rw [hw]
  exact shareAtCounts_const_mul (G.cutIf cut) γ m0 _
    (fun R p => z (Sum.inl ⟨R, p⟩)) hc

/-- **The pooled estimate of a corpus is the pooled share map of its totals.** For the unweighted
corpus of finitely many derivations, on either arm, the pooled estimate (the
`pooledEstimate`, or `cutPooledEstimate` on the cut arm) is the pooled share map at the sum of the
per-tree statistics. -/
theorem pooledEstimate_unweighted_eq {s : V} (cut : Bool) (γ m0 : G.ProdFun) {n : ℕ}
    (t : Fin n → G.Derivation s) :
    cond cut ((Corpus.unweighted t).cutPooledEstimate γ m0)
        ((Corpus.unweighted t).pooledEstimate γ m0) =
      pooledShareMap cut γ m0 (∑ i, perTreeStats cut γ (t i)) := by
  set z := ∑ i, perTreeStats cut γ (t i) with hz
  have hcnt : (Corpus.unweighted t).count = fun R p => z (Sum.inl ⟨R, p⟩) := by
    funext R p
    rw [Corpus.count_apply, hz, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [perTreeStats_inl]
    change (1 : ℝ) * _ = _
    rw [one_mul]
    rfl
  have hT : ∀ S, cond cut ((Corpus.unweighted t).pieceSubtreeCharge γ S)
      ((Corpus.unweighted t).subtreeCharge γ S) = z (Sum.inr S) := by
    intro S
    rw [hz, Finset.sum_apply]
    simp only [perTreeStats_inr]
    cases cut
    · rw [cond_false, Corpus.subtreeCharge_apply]
      exact Finset.sum_congr rfl fun i _ => one_mul _
    · rw [cond_true, Corpus.pieceSubtreeCharge_apply]
      exact Finset.sum_congr rfl fun i _ => one_mul _
  have hrc : ∀ S, (Corpus.unweighted t).ruleCount S =
      G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S := fun S => by
    rw [Corpus.ruleCount_apply, ruleMass_apply, hcnt]
  cases cut
  · have hw : (Corpus.unweighted t).pooledCharge γ =
        fun S => z (Sum.inr S) / G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S := by
      funext S
      rw [Corpus.pooledCharge_apply, ← hrc, ← hT S]
      rfl
    change G.shareAtCounts γ m0 ((Corpus.unweighted t).pooledCharge γ)
        (Corpus.unweighted t).count = _
    rw [hw, hcnt]
    rfl
  · have hw : (Corpus.unweighted t).piecePooledCharge γ =
        fun S => z (Sum.inr S) / G.ruleMass (fun R p => z (Sum.inl ⟨R, p⟩)) S := by
      funext S
      rw [Corpus.piecePooledCharge_apply, ← hrc, ← hT S]
      rfl
    change (Condensation.cutGraph G).shareAtCounts γ m0
        ((Corpus.unweighted t).piecePooledCharge γ) (Corpus.unweighted t).count = _
    rw [hw, hcnt]
    rfl

/-! ### The pooled estimate is regular asymptotically linear -/

/-- **The influence function of the pooled estimate** in local coordinates:
`IF^loc(τ) = D𝔣_loc·(X_τ − 𝔼[X])`, the derivative of the pooled share map at the mean per-tree
statistics applied to the deviation of the totals of `τ`, read at the non-pivot productions. JUNK
VALUE: `0` where `pooledShareMap` is not differentiable at the mean per-tree statistics. -/
noncomputable def pooledInfluence (cut : Bool) (γ mstar m0 : G.ProdFun) (s : V)
    (t : G.Derivation s) : G.CoordIdx → ℝ :=
  fun b => fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s)
    (fun j => perTreeStats cut γ t j - meanPerTreeStats cut γ mstar s j) b.1.1 b.1.2

open Classical in
/-- The pooled influence is a combination of the deviations of the per-tree statistics. -/
theorem pooledInfluence_eq_sum (cut : Bool) (γ mstar m0 : G.ProdFun) (s : V)
    (t : G.Derivation s) (b : G.CoordIdx) :
    pooledInfluence cut γ mstar m0 s t b =
      ∑ j, (perTreeStats cut γ t j - meanPerTreeStats cut γ mstar s j) *
        fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s) (Pi.single j 1)
          b.1.1 b.1.2 := by
  classical
  simp only [pooledInfluence]
  rw [clm_apply_eq_sum_single]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **The pooled influence is centred and square integrable** under the law at a share vector of
an admissible grammar, on either arm. -/
theorem pooledInfluence_moments {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    (∀ b, MemLp (fun t => pooledInfluence cut γ mstar m0 s t b) 2 (G.shareLaw cut γ mstar s)) ∧
    ∀ b, ∫ t, pooledInfluence cut γ mstar m0 s t b ∂G.shareLaw cut γ mstar s = 0 := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  have hmem : ∀ j, MemLp (fun τ => perTreeStats cut γ τ j) 2 (G.shareLaw cut γ mstar s) :=
    fun j => memLp_perTreeStats hadm cut hmstar j
  refine ⟨fun b => ?_, fun b => ?_⟩
  · simp only [pooledInfluence_eq_sum]
    exact memLp_finsetSum _ fun j _ => ((hmem j).sub (memLp_const _)).mul_const _
  · have key : ∀ c : ((Σ R : V, G.Production R) ⊕ V) → ℝ,
        ∫ t, ∑ j, (perTreeStats cut γ t j - meanPerTreeStats cut γ mstar s j) * c j
          ∂G.shareLaw cut γ mstar s = 0 := by
      intro c
      have hi : ∀ j, Integrable (fun t => (perTreeStats cut γ t j -
          meanPerTreeStats cut γ mstar s j) * c j) (G.shareLaw cut γ mstar s) := fun j =>
        (((hmem j).sub (memLp_const _)).mul_const (c j)).integrable one_le_two
      rw [integral_finsetSum _ fun j _ => hi j]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_mul_const, integral_sub ((hmem j).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul]
      change (meanPerTreeStats cut γ mstar s j - meanPerTreeStats cut γ mstar s j) * _ = 0
      rw [sub_self, zero_mul]
    simp only [pooledInfluence_eq_sum]
    exact key _

/-- **The pooled estimate is regular asymptotically linear.** At a share vector `m*` of an
admissible grammar, on either arm, for any base shares, along independent draws from the law at
`m*`, the pooled estimate of the unweighted corpus of the first `n` draws is regular asymptotically
linear with influence function `IF^loc`. -/
theorem pooled_isRAL {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    G.IsRAL P τ cut γ mstar
      (fun _ t => cond cut ((Corpus.unweighted t).cutPooledEstimate γ m0)
        ((Corpus.unweighted t).pooledEstimate γ m0))
      (pooledInfluence cut γ mstar m0 s) := by
  obtain ⟨hψmem, hψ0⟩ := pooledInfluence_moments hadm cut hmstar m0
  obtain ⟨hf, hfd, -⟩ := pooledShareMap_meanPerTreeStats hadm cut hmstar m0
  have hest : ∀ n, 0 < n → ∀ t : Fin n → G.Derivation s,
      G.simplexCoords (cond cut ((Corpus.unweighted t).cutPooledEstimate γ m0)
        ((Corpus.unweighted t).pooledEstimate γ m0)) =
      G.simplexCoords (pooledShareMap cut γ m0 ((n : ℝ)⁻¹ • ∑ i, perTreeStats cut γ (t i))) := by
    intro n hn t
    rw [pooledEstimate_unweighted_eq cut γ m0 t]
    exact congrArg G.simplexCoords (pooledShareMap_mul_totals cut γ m0 _
      (inv_pos.2 (Nat.cast_pos.2 hn : (0 : ℝ) < n))).symm
  exact ⟨hψmem, hψ0, tendstoInMeasure_expansion_of_sampleMean hdata
    (memLp_perTreeStats hadm cut hmstar) (fun _ => rfl)
    (hasFDerivAt_simplexCoords_comp hfd.hasFDerivAt) hest
    (congrArg G.simplexCoords hf.symm) fun _ => rfl, pooledInfluence_regular hadm cut hmstar m0⟩

/-! ### The pooled covariance and its excess over the plug-in covariance -/

open Classical in
/-- **The delta-method covariance of the pooled estimate is the covariance of its influence.** At
a share vector `m*` of an admissible grammar, on either arm, for any base shares, the matrix
`D𝔣_loc·Cov(X)·D𝔣_locᵀ` (with `D𝔣_loc` the derivative of the pooled share map at the mean totals
and `Cov(X)` the covariance of the per-tree statistics), read in local coordinates, is
`Cov(IF^loc)`. -/
theorem pooled_covariance_coords {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    (Matrix.of fun a b : G.CoordIdx =>
      ((Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
          fderiv ℝ (pooledShareMap cut γ m0)
            (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
            (Pi.single j 1) a.1 a.2) *
        (Matrix.of fun i j : (Σ R : V, G.Production R) ⊕ V =>
          covariance (fun τ => perTreeStats cut γ τ i) (fun τ => perTreeStats cut γ τ j)
            (G.shareLaw cut γ mstar s)) *
        (Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
          fderiv ℝ (pooledShareMap cut γ m0)
            (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
            (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) =
      G.limitCovariance cut γ mstar s (pooledInfluence cut γ mstar m0 s) := by
  exact deltaMethod_covariance_coords hadm cut hmstar (X := perTreeStats cut γ)
    (memLp_perTreeStats hadm cut hmstar) (meanPerTreeStats cut γ mstar s)
    (fderiv ℝ (pooledShareMap cut γ m0) (meanPerTreeStats cut γ mstar s))

/-- **The pooled covariance exceeds the plug-in covariance by the covariance of the difference of
the influences.** At a share vector `m*` of an admissible grammar, on either arm, for any base
shares, `Cov(IF^loc) − I(m*)⁻¹ = Cov(IF^loc − I⁻¹ℓ̇)`, and it is positive semidefinite; `IF^loc` is
the influence function of the pooled estimate and `I⁻¹ℓ̇` the efficient influence. -/
theorem pooled_sub_inv_fisher {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    G.limitCovariance cut γ mstar s (pooledInfluence cut γ mstar m0 s) -
        (G.fisherInfo cut γ mstar s)⁻¹ =
      G.limitCovariance cut γ mstar s (fun t => pooledInfluence cut γ mstar m0 s t -
        G.efficientInfluence cut γ mstar s t) ∧
    (G.limitCovariance cut γ mstar s (fun t => pooledInfluence cut γ mstar m0 s t -
        G.efficientInfluence cut γ mstar s t)).PosSemidef := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  have hmem : ∀ j, MemLp (fun τ => perTreeStats cut γ τ j) 2 (G.shareLaw cut γ mstar s) :=
    fun j => memLp_perTreeStats hadm cut hmstar j
  obtain ⟨hψmem, hψ0⟩ := pooledInfluence_moments hadm cut hmstar m0
  have hkey := ProbabilityTheory.covMatrix_sub_inv_eq hψmem (memLp_score hadm cut hmstar) hψ0
    (integral_score hadm cut hmstar) (pooledInfluence_regular hadm cut hmstar m0)
  have heq : G.limitCovariance cut γ mstar s (fun t => pooledInfluence cut γ mstar m0 s t -
      G.efficientInfluence cut γ mstar s t) =
      ProbabilityTheory.covMatrix (fun a t => pooledInfluence cut γ mstar m0 s t a -
        ((Matrix.of fun a b => ∫ t, G.score cut γ mstar t a * G.score cut γ mstar t b
          ∂G.shareLaw cut γ mstar s)⁻¹ *ᵥ G.score cut γ mstar t) a)
      (G.shareLaw cut γ mstar s) := rfl
  have hdmem : ∀ a, MemLp (fun t => pooledInfluence cut γ mstar m0 s t a -
      ((Matrix.of fun a b => ∫ t, G.score cut γ mstar t a * G.score cut γ mstar t b
        ∂G.shareLaw cut γ mstar s)⁻¹ *ᵥ G.score cut γ mstar t) a) 2
      (G.shareLaw cut γ mstar s) := fun a =>
    (hψmem a).sub ((efficientInfluence_moments hadm cut hmstar).1 a)
  exact ⟨hkey.trans heq.symm, heq ▸ ProbabilityTheory.posSemidef_covMatrix hdmem⟩

/-! ### The share map at counts as a function of the state and the counts -/

/-- **The share map at counts is jointly differentiable in the state and the counts** at
the solved charges and the mean counts of a share vector of an admissible grammar, on
either arm. -/
theorem differentiableAt_shareAtCounts_pair {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    DifferentiableAt ℝ (fun q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) =>
        (G.cutIf cut).shareAtCounts γ m0 q.1 (fun R p => q.2 ⟨R, p⟩))
      ((G.cutIf cut).chargedLfp γ mstar,
        fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) := by
  set H := G.cutIf cut with hHdef
  have hprod : H.Productive := G.cutIf_productive cut hadm.productive
  obtain ⟨hQ, -, hQsub⟩ := ChargedChartBijection.chart_mem (G := H) hprod hadm.charge_pos
    hmstar
  obtain ⟨hv, hcnt, -⟩ := meanPerTreeStats_structure hadm cut hmstar
  set q0 : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) :=
    (H.chargedLfp γ mstar, fun a => meanPerTreeStats cut γ mstar s (Sum.inl a)) with hq0
  have hden : ∀ R, ∑ q, q0.2 ⟨R, q⟩ * H.prodChargeFun γ q0.1 R q ≠ 0 := by
    intro R
    have hW : q0.1 = H.expectedCharge γ (H.chart γ mstar) :=
      (H.expectedCharge_chart hprod hadm.charge_pos hmstar).symm
    rw [hW]
    have h1 : ∑ q, q0.2 ⟨R,
        q⟩ * H.prodChargeFun γ (H.expectedCharge γ (H.chart γ mstar)) R q =
        G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) R *
          ∑ q, H.chart γ mstar R q * H.prodChargeAtExpected γ (H.chart γ mstar) R q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      change meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, q⟩) *
          H.prodChargeFun γ (H.expectedCharge γ (H.chart γ mstar)) R q = _
      rw [hcnt R q]
      change _ = G.ruleMass (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)) R *
        (H.chart γ mstar R q
            * H.prodChargeFun γ (H.expectedCharge γ (H.chart γ mstar)) R q)
      rw [drawnChart_eq]
      ring
    rw [h1, ChargedChartBijection.sum_mul_prodChargeAtExpected hQsub γ R]
    exact mul_ne_zero (hv R).ne' (ChargedChartBijection.expectedCharge_pos (G := H)
      hadm.charge_pos hQ hQsub R).ne'
  have hx : ∀ S, DifferentiableAt ℝ (fun q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) => q.1 S) q0
      :=
    fun S => by fun_prop
  have hN : ∀ R (p : H.Production R), DifferentiableAt ℝ
      (fun q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) => q.2 ⟨R, p⟩) q0 := fun R p => by fun_prop
  have hmass_ev : ∀ᶠ q in 𝓝 q0, ∀ R, 0 < H.ruleMass (fun R p => q.2 ⟨R, p⟩) R := by
    have hc : ContinuousAt (fun q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) => q.2) q0 :=
      continuousAt_snd
    exact hc.eventually (eventually_ruleMass_pos (H := H) (fun a => a) hv)
  have heq : (fun q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) =>
      H.shareAtCounts γ m0 q.1 (fun R p => q.2 ⟨R, p⟩)) =ᶠ[𝓝 q0]
      fun q R p => H.rowShareAt γ q.1 R (fun p => q.2 ⟨R, p⟩) p := by
    filter_upwards [hmass_ev] with q hq
    funext R p
    exact H.shareAtCounts_of_pos γ m0 _ _ (hq R) p
  refine heq.differentiableAt_iff.2 (differentiableAt_pi.2 fun R => differentiableAt_pi.2
    fun p => ?_)
  exact differentiableAt_rowShareAt (H := H)
    (N := fun (q : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ)) R (p : H.Production R) => q.2 ⟨R, p⟩)
        γ hx hN
    (hden R) p

omit [DecidableEq V] in
/-- **The derivative of the pooled subtree charges along a line**: at totals whose production totals
have nonzero mass at `S`, the pooled subtree charge at `S` along `z + t·δ` has derivative
`(δ_T(S)·Σz_cnt(S) − z_T(S)·Σδ_cnt(S))/(Σz_cnt(S))²` at `t = 0`, with `z_cnt` the production totals
and `z_T` the subtree charge totals of `z`, and the same for `δ`. -/
theorem hasDerivAt_pooledChargeOfTotals_line (z δ : ((Σ R : V, G.Production R) ⊕ V) → ℝ) (S : V)
    (hz : ∑ q, z (Sum.inl ⟨S, q⟩) ≠ 0) :
    HasDerivAt (fun t : ℝ => G.pooledChargeOfTotals (z + t • δ) S)
      ((δ (Sum.inr S) * ∑ q, z (Sum.inl ⟨S, q⟩) - z (Sum.inr S) * ∑ q, δ (Sum.inl ⟨S, q⟩)) /
        (∑ q, z (Sum.inl ⟨S, q⟩)) ^ 2) 0 := by
  refine (hasDerivAt_div_sum_line (z (Sum.inr S)) (δ (Sum.inr S)) (fun q => z (Sum.inl ⟨S, q⟩))
    (fun q => δ (Sum.inl ⟨S, q⟩)) hz).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [pooledChargeOfTotals, ruleMass_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- **The pooled influence splits into a part through the pooled subtree charges and a count part.**
At a share vector `m*` of an admissible grammar, on either arm, for any base shares and every
derivation `τ`, the pooled influence is `∂_x𝔪·φ(τ) + ∂_N𝔪·(cnt_τ − 𝔼[cnt])` in local coordinates,
where `𝔪` is the share map at counts at the solved charges `Γ̄_{γ,m*}` and the mean counts, and
`φ(τ)(S) = (T_τ(S) − Γ̄_{γ,m*}(S)·cnt_τ(S))/𝔼[cnt(S)]` is the influence function of the pooled
subtree charges. -/
theorem pooledInfluence_eq_decomp {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    (t : G.Derivation s) :
    pooledInfluence cut γ mstar m0 s t = fun b =>
      (fderiv ℝ (fun y => (G.cutIf cut).shareAtCounts γ m0 y
            (fun R p => meanPerTreeStats cut γ mstar s (Sum.inl ⟨R, p⟩)))
          ((G.cutIf cut).chargedLfp γ mstar)
          (fun S => (perTreeStats cut γ t (Sum.inr S) -
              (G.cutIf cut).chargedLfp γ mstar S
                  * (Corpus.unweighted ![t]).ruleCount S) /
            ∫ t', (Corpus.unweighted ![t']).ruleCount S ∂G.shareLaw cut γ mstar s) +
        fderiv ℝ (fun N : (Σ R : V, G.Production R) → ℝ => (G.cutIf cut).shareAtCounts γ m0
            ((G.cutIf cut).chargedLfp γ mstar) (fun R p => N ⟨R, p⟩))
          (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))
          (fun a => perTreeStats cut γ t (Sum.inl a) - meanPerTreeStats cut γ mstar s (Sum.inl a)))
        b.1.1 b.1.2 := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set H := G.cutIf cut with hHdef
  set Γ := H.chargedLfp γ mstar with hΓdef
  set Z := meanPerTreeStats cut γ mstar s with hZ
  set N0 : (Σ R : V, G.Production R) → ℝ := fun a => Z (Sum.inl a) with hN0
  set F : (V → ℝ) × ((Σ R : V, G.Production R) → ℝ) → G.ProdFun :=
    fun q => H.shareAtCounts γ m0 q.1 (fun R p => q.2 ⟨R, p⟩) with hF
  have hFd : DifferentiableAt ℝ F (Γ, N0) := differentiableAt_shareAtCounts_pair hadm cut hmstar m0
  set LF := fderiv ℝ F (Γ, N0) with hLF
  obtain ⟨hwZ, hwd⟩ := pooledChargeOfTotals_meanPerTreeStats hadm cut hmstar
  set Dw := fderiv ℝ G.pooledChargeOfTotals Z with hDw
  set Lc : (((Σ R : V, G.Production R) ⊕ V) → ℝ) →L[ℝ] ((Σ R : V, G.Production R) → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (Sum.inl a) with hLc
  have hΨ : HasFDerivAt (fun z : ((Σ R : V, G.Production R) ⊕ V) → ℝ =>
      (G.pooledChargeOfTotals z, fun a => z (Sum.inl a))) (Dw.prod Lc) Z :=
    hwd.hasFDerivAt.prodMk Lc.hasFDerivAt
  have hΨZ : (G.pooledChargeOfTotals Z, fun a => Z (Sum.inl a)) = (Γ, N0) :=
    Prod.ext hwZ rfl
  have hFd' : HasFDerivAt F LF (G.pooledChargeOfTotals Z, fun a => Z (Sum.inl a)) := by
    rw [hΨZ]; exact hFd.hasFDerivAt
  have hp : HasFDerivAt (pooledShareMap cut γ m0) (LF.comp (Dw.prod Lc)) Z := by
    have h := HasFDerivAt.comp Z hFd' hΨ
    exact h
  have hKx : HasFDerivAt (fun y => F (y, N0)) (LF.comp (ContinuousLinearMap.inl ℝ _ _)) Γ := by
    have h := HasFDerivAt.comp Γ hFd.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) Γ N0)
    exact h
  have hKN : HasFDerivAt (fun N => F (Γ, N)) (LF.comp (ContinuousLinearMap.inr ℝ _ _)) N0 := by
    have h := HasFDerivAt.comp N0 hFd.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) Γ N0)
    exact h
  -- the part of the deviation through the pooled subtree charges is their influence
  obtain ⟨hv, -, hT⟩ := meanPerTreeStats_structure hadm cut hmstar
  have hprod : H.Productive := G.cutIf_productive cut hadm.productive
  have hdoor : H.expectedCharge γ (G.drawnChart cut γ mstar) = Γ :=
    H.expectedCharge_chart hprod hadm.charge_pos hmstar
  have hT' : ∀ S, Z (Sum.inr S) = G.ruleMass (fun R p => Z (Sum.inl ⟨R, p⟩)) S *
      H.expectedCharge γ (G.drawnChart cut γ mstar) S := hT
  have hmem : ∀ j, MemLp (fun τ => perTreeStats cut γ τ j) 2 (G.shareLaw cut γ mstar s) :=
    fun j => memLp_perTreeStats hadm cut hmstar j
  have hden : ∀ S, ∫ t', (Corpus.unweighted ![t']).ruleCount S ∂G.shareLaw cut γ mstar s =
      G.ruleMass (fun R p => Z (Sum.inl ⟨R, p⟩)) S := by
    intro S
    simp only [Corpus.ruleCount_apply, ruleMass_apply]
    rw [integral_finsetSum _ (fun p _ => (show Integrable
      (fun t' : G.Derivation s => (Corpus.unweighted ![t']).count S p)
      (G.shareLaw cut γ mstar s) from (hmem (Sum.inl ⟨S, p⟩)).integrable one_le_two))]
    rfl
  have hφ : Dw (fun j => perTreeStats cut γ t j - Z j) = fun S =>
      (perTreeStats cut γ t (Sum.inr S) - Γ S * (Corpus.unweighted ![t]).ruleCount S) /
        ∫ t', (Corpus.unweighted ![t']).ruleCount S ∂G.shareLaw cut γ mstar s := by
    funext S
    set δ : ((Σ R : V, G.Production R) ⊕ V) → ℝ := fun j => perTreeStats cut γ t j - Z j with hδ
    have hw0 : HasDerivAt (fun r : ℝ => G.pooledChargeOfTotals (Z + r • δ)) (Dw δ) 0 :=
      hwd.hasFDerivAt.hasLineDerivAt δ
    have h1 := hasDerivAt_pi.1 hw0 S
    have hvS := hv S
    rw [ruleMass_apply] at hvS
    have h2 := hasDerivAt_pooledChargeOfTotals_line (G := G) Z δ S hvS.ne'
    have huniq := h1.unique h2
    change Dw δ S = _
    rw [huniq, hden S, ruleMass_apply]
    simp only [hδ, Corpus.ruleCount_apply, Finset.sum_sub_distrib]
    rw [hT' S, hdoor, ruleMass_apply]
    have hcnt : ∀ p : G.Production S, (Corpus.unweighted ![t]).count S p =
        perTreeStats cut γ t (Sum.inl ⟨S, p⟩) := fun p => rfl
    simp only [hcnt]
    field_simp
    ring
  -- assemble
  funext b
  change fderiv ℝ (pooledShareMap cut γ m0) Z (fun j => perTreeStats cut γ t j - Z j)
    b.1.1 b.1.2 = _
  rw [hp.fderiv]
  change LF (Dw (fun j => perTreeStats cut γ t j - Z j),
    fun a => perTreeStats cut γ t (Sum.inl a) - Z (Sum.inl a)) b.1.1 b.1.2 = _
  have hsplit : ((Dw (fun j => perTreeStats cut γ t j - Z j),
      fun a => perTreeStats cut γ t (Sum.inl a) - Z (Sum.inl a)) :
        (V → ℝ) × ((Σ R : V, G.Production R) → ℝ)) =
      ContinuousLinearMap.inl ℝ _ _ (Dw (fun j => perTreeStats cut γ t j - Z j)) +
        ContinuousLinearMap.inr ℝ _ _
          (fun a => perTreeStats cut γ t (Sum.inl a) - Z (Sum.inl a)) := by
    ext <;> simp
  rw [hsplit, map_add, hφ]
  rw [show fderiv ℝ (fun y => H.shareAtCounts γ m0 y (fun R p => Z (Sum.inl ⟨R, p⟩))) Γ =
      LF.comp (ContinuousLinearMap.inl ℝ _ _) from hKx.fderiv,
    show fderiv ℝ (fun N : (Σ R : V, G.Production R) → ℝ => H.shareAtCounts γ m0 Γ
        (fun R p => N ⟨R, p⟩)) N0 = LF.comp (ContinuousLinearMap.inr ℝ _ _) from hKN.fderiv]
  rfl

/-- **The count part of the pooled influence is a fixed linear image of the efficient influence.**
At a share vector `m*` of an admissible grammar, on either arm, for any base shares, there is a
matrix `M` with `∂_N𝔪·(cnt_τ − 𝔼[cnt]) = M·I⁻¹ℓ̇(τ)` in local coordinates for every derivation `τ`:
the share map at counts at a fixed state does not see the per-rule scale of the counts, and
the normalised count deviations are the chart differential applied to the efficient influence. -/
theorem countPart_eq_mulVec {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    ∃ M : Matrix G.CoordIdx G.CoordIdx ℝ, ∀ t : G.Derivation s,
      (fun b => fderiv ℝ (fun N : (Σ R : V, G.Production R) → ℝ => (G.cutIf
          cut).shareAtCounts
            γ m0 ((G.cutIf cut).chargedLfp γ mstar) (fun R p => N ⟨R, p⟩))
          (fun a => meanPerTreeStats cut γ mstar s (Sum.inl a))
          (fun a => perTreeStats cut γ t (Sum.inl a) - meanPerTreeStats cut γ mstar s (Sum.inl a))
          b.1.1 b.1.2) = M *ᵥ G.efficientInfluence cut γ mstar s t := by
  set H := G.cutIf cut with hHdef
  set Γ := H.chargedLfp γ mstar with hΓdef
  set N0 : (Σ R : V, G.Production R) → ℝ := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) with
      hN0
  set Q := G.drawnChart cut γ mstar with hQ
  set v := G.drawnTreeLawVisitation cut γ mstar s with hv
  set J := G.chartCoordJacobian cut γ mstar with hJ
  set FN : ((Σ R : V, G.Production R) → ℝ) → G.ProdFun :=
    fun N => H.shareAtCounts γ m0 Γ (fun R p => N ⟨R, p⟩) with hFN
  set KN := fderiv ℝ FN N0 with hKN
  have hFNd : HasFDerivAt FN KN N0 := by
    have hpair := differentiableAt_shareAtCounts_pair hadm cut hmstar m0
    have h := HasFDerivAt.comp N0 hpair.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) Γ N0)
    exact h.differentiableAt.hasFDerivAt
  have hvpos : ∀ R, 0 < v R := drawnTreeLawVisitation_pos hadm cut hmstar
  have hQpos : ∀ R (p : G.Production R), 0 < Q R p := (drawnChart_safe hadm cut hmstar).2.1
  have hN0 : ∀ a, N0 a = v a.1 * Q a.1 a.2 := fun a => meanPerTreeStats_inl_eq hadm cut hmstar a
  -- per-rule scaling directions are invisible
  have hscale : ∀ c : V → ℝ, KN (fun a => Q a.1 a.2 * c a.1) = 0 := by
    intro c
    set Sc : (Σ R : V, G.Production R) → ℝ := fun a => Q a.1 a.2 * c a.1 with hSc
    have h1 : HasDerivAt (FN ∘ fun r : ℝ => N0 + r • Sc) (KN Sc) 0 := hFNd.hasLineDerivAt Sc
    have hpos_ev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ R, 0 < v R + r * c R := by
      refine eventually_all.2 fun R => ?_
      have hc : ContinuousAt (fun r : ℝ => v R + r * c R) 0 := by fun_prop
      exact hc.eventually (lt_mem_nhds (by simpa using hvpos R))
    have hconst : (FN ∘ fun r : ℝ => N0 + r • Sc) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => fun R p => H.rowShareAt γ Γ R (Q R) p := by
      filter_upwards [hpos_ev] with r hr
      funext R p
      have hrow : (fun p => (N0 + r • Sc) ⟨R, p⟩) = fun p => (v R + r * c R) * Q R p := by
        funext p
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hN0, hSc]
        ring
      have hmass : 0 < H.ruleMass (fun R p => (N0 + r • Sc) ⟨R, p⟩) R := by
        rw [ruleMass_apply]
        change 0 < ∑ p : G.Production R, (fun p => (N0 + r • Sc) ⟨R, p⟩) p
        rw [hrow]
        have hne : Nonempty (G.Production R) := G.nonempty R
        obtain q := Classical.choice hne
        exact Finset.sum_pos (fun p _ => mul_pos (hr R) (hQpos R p)) ⟨q, Finset.mem_univ _⟩
      change H.shareAtCounts γ m0 Γ (fun R p => (N0 + r • Sc) ⟨R, p⟩) R p = _
      rw [H.shareAtCounts_of_pos γ m0 _ _ hmass p]
      exact (congrArg (fun q : G.Production R → ℝ => H.rowShareAt γ Γ R q p) hrow).trans
        (H.rowShareAt_const_mul γ Γ R (Q R) (hr R).ne' p)
    have h2 : HasDerivAt (FN ∘ fun r : ℝ => N0 + r • Sc) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (fun R p => H.rowShareAt γ Γ R (Q R) p)).congr_of_eventuallyEq
        hconst
    exact h1.unique h2
  -- the linear map `w ↦ ∂_N𝔪·(v·(Dχ w))` and its matrix
  set M : Matrix G.CoordIdx G.CoordIdx ℝ := Matrix.of fun a c =>
    KN (fun a' => v a'.1 * (J *ᵥ Pi.single c 1) a') a.1.1 a.1.2 with hM
  refine ⟨M, fun t => ?_⟩
  set δ : (Σ R : V, G.Production R) → ℝ :=
    fun a => perTreeStats cut γ t (Sum.inl a) - N0 a with hδ
  set eff := G.efficientInfluence cut γ mstar s t with heff
  -- the normalised count deviations are the chart differential applied to the efficient influence
  have hy : J *ᵥ eff = fun a => (δ a - Q a.1 a.2 * ∑ q, δ ⟨a.1, q⟩) / v a.1 := by
    rw [heff, countShareMap_influence_eq hadm cut hmstar m0 t]
    exact chartCoordJacobian_mulVec_countShareMap hadm cut hmstar m0 _
  have hdecomp : δ = (fun a => v a.1 * (J *ᵥ eff) a) +
      (fun a => Q a.1 a.2 * ∑ q, δ ⟨a.1, q⟩) := by
    funext a
    rw [hy]
    simp only [Pi.add_apply]
    field_simp [(hvpos a.1).ne']
    ring
  have he : eff = ∑ c, eff c • (Pi.single c 1 : G.CoordIdx → ℝ) :=
    clm_apply_eq_sum_single (ContinuousLinearMap.id ℝ _) eff
  have hJe : J *ᵥ eff = ∑ c, eff c • (J *ᵥ Pi.single c 1) := by
    conv_lhs => rw [he]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  have hlin : (fun a => v a.1 * (J *ᵥ eff) a) =
      ∑ c, eff c • (fun a => v a.1 * (J *ᵥ Pi.single c 1) a) := by
    funext a
    rw [hJe]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hKδ : KN δ = ∑ c, eff c • KN (fun a => v a.1 * (J *ᵥ Pi.single c 1) a) := by
    have h0 : KN (fun a => Q a.1 a.2 * ∑ q, δ ⟨a.1, q⟩) = 0 :=
      hscale (fun R => ∑ q, δ ⟨R, q⟩)
    rw [hdecomp, map_add, h0, add_zero, hlin, map_sum]
    simp only [map_smul]
  funext b
  change KN δ b.1.1 b.1.2 = _
  refine (congrFun (congrFun hKδ b.1.1) b.1.2).trans ?_
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    hM, Matrix.of_apply]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-! ### The excess of the pooled influence over the efficient influence -/

/-- **The influence function of the pooled subtree charges is square integrable** under the law at a
share vector of an admissible grammar, on either arm. -/
theorem memLp_pooledChargeInfluence {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (S : V) :
    MemLp (fun τ : G.Derivation s =>
      (perTreeStats cut γ τ (Sum.inr S) - (G.cutIf cut).chargedLfp γ mstar S *
          (Corpus.unweighted ![τ]).ruleCount S) /
        ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) 2
      (G.shareLaw cut γ mstar s) := by
  have h1 : MemLp (fun τ : G.Derivation s => (Corpus.unweighted ![τ]).ruleCount S) 2
      (G.shareLaw cut γ mstar s) := by
    simp only [Corpus.ruleCount_apply]
    exact memLp_finsetSum _ fun p _ => memLp_perTreeStats hadm cut hmstar (Sum.inl ⟨S, p⟩)
  simp only [div_eq_mul_inv]
  exact ((memLp_perTreeStats hadm cut hmstar (Sum.inr S)).sub (h1.const_mul _)).mul_const _

/-- **The pooled influence minus the efficient influence is the derivative in the state of the share
map applied to the score residual of the pooled subtree charges.** At a share vector `m*` of an
admissible grammar, on either arm, for any base shares and every derivation `τ`, `IF^loc(τ) −
I⁻¹ℓ̇(τ) = ∂_x𝔪·ξ(τ)` in local coordinates, with `∂_x𝔪` the count-share Jacobian at the mean counts
and the solved charges, and `ξ` the part of the influence function of the pooled subtree charges
orthogonal to the score. -/
theorem pooledInfluence_sub_efficientInfluence {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) (t : G.Derivation s) :
    pooledInfluence cut γ mstar m0 s t - G.efficientInfluence cut γ mstar s t =
      (G.cutIf cut).countShareJacobian γ m0
          (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂G.shareLaw cut γ mstar s)
          ((G.cutIf cut).chargedLfp γ mstar) *ᵥ
        G.scoreResidual cut γ mstar s (fun τ S =>
          (perTreeStats cut γ τ (Sum.inr S) -
              (G.cutIf cut).chargedLfp γ mstar S
                  * (Corpus.unweighted ![τ]).ruleCount S) /
            ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set μ := G.shareLaw cut γ mstar s with hμ
  set H := G.cutIf cut with hHdef
  set Γ := H.chargedLfp γ mstar with hΓdef
  set N0 : (Σ R : V, G.Production R) → ℝ := fun a => meanPerTreeStats cut γ mstar s (Sum.inl a) with
      hN0
  set φ : G.Derivation s → V → ℝ := fun τ S =>
    (perTreeStats cut γ τ (Sum.inr S) - Γ S * (Corpus.unweighted ![τ]).ruleCount S) /
      ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ with hφ
  set K : Matrix G.CoordIdx V ℝ := H.countShareJacobian γ m0 (fun R p => N0 ⟨R, p⟩) Γ with hK
  set Kx : (V → ℝ) →L[ℝ] G.ProdFun :=
    fderiv ℝ (fun y => H.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩)) Γ with hKx
  set I := G.fisherInfo cut γ mstar s with hI
  set ℓ := fun τ : G.Derivation s => G.score cut γ mstar τ with hℓdef
  set eff := G.efficientInfluence cut γ mstar s with heff
  obtain ⟨M, hM⟩ := countPart_eq_mulVec hadm cut hmstar m0
  -- the part through the state, in local coordinates, is the count-share Jacobian
  have hKxd : HasFDerivAt (fun y => H.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩)) Kx Γ := by
    have hpair := differentiableAt_shareAtCounts_pair hadm cut hmstar m0
    have h := HasFDerivAt.comp Γ hpair.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) Γ N0)
    exact h.differentiableAt.hasFDerivAt
  set Ls : G.ProdFun →L[ℝ] (G.CoordIdx → ℝ) := simplexCoordsL with hLs
  have hKfd : fderiv ℝ (fun y => H.simplexCoords (H.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩)))
      Γ = Ls.comp Kx := (Ls.hasFDerivAt.comp Γ hKxd).fderiv
  have hKent : ∀ (a : G.CoordIdx) S, K a S = Kx (Pi.single S 1) a.1.1 a.1.2 := fun a S => by
    change fderiv ℝ (fun y => H.simplexCoords (H.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩))) Γ
      (Pi.single S 1) a = _
    rw [hKfd]
    rfl
  have hKmul : ∀ x : V → ℝ, K *ᵥ x = fun a => Kx x a.1.1 a.1.2 := by
    intro x
    funext a
    rw [clm_apply_eq_sum_single Kx x]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hKent, mul_comm]
  -- the pooled influence in terms of the two parts
  have hψ : ∀ τ, pooledInfluence cut γ mstar m0 s τ = K *ᵥ φ τ + M *ᵥ eff τ := by
    intro τ
    rw [pooledInfluence_eq_decomp hadm cut hmstar m0 τ, ← hM τ, hKmul]
    rfl
  -- square integrability of the pieces
  have hφmem : ∀ S, MemLp (fun τ => φ τ S) 2 μ := memLp_pooledChargeInfluence hadm cut hmstar
  have hℓmem := memLp_score (s := s) hadm cut hmstar
  obtain ⟨heffmem, -, heffreg⟩ := efficientInfluence_moments hadm cut hmstar
  obtain ⟨hψmem, -⟩ := pooledInfluence_moments hadm cut hmstar m0
  have hψreg := pooledInfluence_regular hadm cut hmstar m0
  -- regularity forces `M = 1 − K·𝔼[φ ℓ̇ᵀ]`
  set A : Matrix V G.CoordIdx ℝ := Matrix.of fun S b => ∫ τ, φ τ S * ℓ τ b ∂μ with hA
  have hMeq : M = 1 - K * A := by
    ext a b
    have h := hψreg a b
    change ∫ τ, pooledInfluence cut γ mstar m0 s τ a * ℓ τ b ∂μ = _ at h
    obtain ⟨k, hk⟩ : ∃ k : V → ℝ, k = fun S => K a S := ⟨_, rfl⟩
    obtain ⟨mm, hmm⟩ : ∃ mm : G.CoordIdx → ℝ, mm = fun c => M a c := ⟨_, rfl⟩
    have hsplit : ∀ τ, pooledInfluence cut γ mstar m0 s τ a * ℓ τ b =
        ∑ S, k S * (φ τ S * ℓ τ b) + ∑ c, mm c * (eff τ c * ℓ τ b) := fun τ => by
      rw [hψ τ, hk, hmm]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, add_mul, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hi1 : ∀ S, Integrable (fun τ => k S * (φ τ S * ℓ τ b)) μ := fun S =>
      (show Integrable (fun τ => φ τ S * ℓ τ b) μ from
        (hφmem S).integrable_mul (hℓmem b)).const_mul _
    have hi2 : ∀ c, Integrable (fun τ => mm c * (eff τ c * ℓ τ b)) μ := fun c =>
      (show Integrable (fun τ => eff τ c * ℓ τ b) μ from
        (heffmem c).integrable_mul (hℓmem b)).const_mul _
    have e1 : ∫ τ, ∑ S, k S * (φ τ S * ℓ τ b) ∂μ = ∑ S, k S * A S b := by
      rw [integral_finsetSum _ fun S _ => hi1 S]
      simp only [integral_const_mul, hA, Matrix.of_apply]
    have e2 : ∫ τ, ∑ c, mm c * (eff τ c * ℓ τ b) ∂μ = mm b := by
      rw [integral_finsetSum _ fun c _ => hi2 c]
      simp only [integral_const_mul]
      have : ∀ c, ∫ τ, eff τ c * ℓ τ b ∂μ = if c = b then 1 else 0 := fun c => heffreg c b
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hsplit] at h
    rw [integral_add (integrable_finsetSum _ fun S _ => hi1 S)
      (integrable_finsetSum _ fun c _ => hi2 c), e1, e2] at h
    have hgoal : ((1 : Matrix G.CoordIdx G.CoordIdx ℝ) - K * A) a b =
        (if a = b then 1 else 0) - ∑ S, k S * A S b := by
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, hk]
    rw [hgoal]
    have hmb : M a b = mm b := by rw [hmm]
    rw [hmb]
    linarith
  -- assemble
  have hres : G.scoreResidual cut γ mstar s φ t = φ t - A *ᵥ eff t := by
    rw [scoreResidual_eq, ← Matrix.mulVec_mulVec]
    rfl
  rw [hψ t, hres, hMeq, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec]
  abel

/-- **The score residual of the influence function of the pooled subtree charges is square
integrable** under the law at a share vector of an admissible grammar, on either arm. -/
theorem memLp_scoreResidual_pooledCharge {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {mstar : G.ProdFun}
    (hmstar : G.IsShareVector mstar) (S : V) :
    MemLp (fun t => G.scoreResidual cut γ mstar s (fun τ S =>
        (perTreeStats cut γ τ (Sum.inr S) - (G.cutIf cut).chargedLfp γ mstar S *
            (Corpus.unweighted ![τ]).ruleCount S) /
          ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t S) 2
      (G.shareLaw cut γ mstar s) := by
  set μ := G.shareLaw cut γ mstar s with hμ
  set Γ := (G.cutIf cut).chargedLfp γ mstar with hΓdef
  set φ : G.Derivation s → V → ℝ := fun τ S =>
    (perTreeStats cut γ τ (Sum.inr S) - Γ S * (Corpus.unweighted ![τ]).ruleCount S) /
      ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ with hφ
  have hφmem : ∀ S, MemLp (fun τ => φ τ S) 2 μ := memLp_pooledChargeInfluence hadm cut hmstar
  have hℓmem := memLp_score (s := s) hadm cut hmstar
  have he : (fun t => G.scoreResidual cut γ mstar s φ t S) = fun t => φ t S - ∑ b,
      ((Matrix.of fun S b => ∫ t, φ t S * G.score cut γ mstar t b ∂μ) *
        (G.fisherInfo cut γ mstar s)⁻¹) S b * G.score cut γ mstar t b := by
    funext t
    rw [scoreResidual_eq]
    rfl
  change MemLp (fun t => G.scoreResidual cut γ mstar s φ t S) 2 μ
  rw [he]
  exact (hφmem S).sub (memLp_finsetSum _ fun b _ => (hℓmem b).const_mul _)

/-- **The covariance of the excess influence is `∂_x𝔪·Cov(ξ)·∂_x𝔪ᵀ`.** At a share vector `m*` of an
admissible grammar, on either arm, for any base shares, the covariance of `IF^loc − I⁻¹ℓ̇` (the
pooled influence minus the efficient influence) is the count-share Jacobian `∂_x𝔪` at the mean
counts and the solved charges applied on both sides to the covariance of the score residual `ξ` of
the influence function of the pooled subtree charges. -/
theorem limitCovariance_pooled_sub_eq {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun) :
    G.limitCovariance cut γ mstar s (fun t => pooledInfluence cut γ mstar m0 s t -
        G.efficientInfluence cut γ mstar s t) =
      (G.cutIf cut).countShareJacobian γ m0
          (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂G.shareLaw cut γ mstar s)
          ((G.cutIf cut).chargedLfp γ mstar) *
        (Matrix.of fun S S' : V =>
          covariance (fun t => G.scoreResidual cut γ mstar s (fun τ S =>
              (perTreeStats cut γ τ (Sum.inr S)
                  - (G.cutIf cut).chargedLfp γ mstar S *
                  (Corpus.unweighted ![τ]).ruleCount S) /
                ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t S)
            (fun t => G.scoreResidual cut γ mstar s (fun τ S =>
              (perTreeStats cut γ τ (Sum.inr S)
                  - (G.cutIf cut).chargedLfp γ mstar S *
                  (Corpus.unweighted ![τ]).ruleCount S) /
                ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t S')
            (G.shareLaw cut γ mstar s)) *
        ((G.cutIf cut).countShareJacobian γ m0
          (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂G.shareLaw cut γ mstar s)
          ((G.cutIf cut).chargedLfp γ mstar))ᵀ := by
  have := isProbabilityMeasure_shareLaw hadm cut hmstar s
  set μ := G.shareLaw cut γ mstar s with hμ
  set Γ := (G.cutIf cut).chargedLfp γ mstar with hΓdef
  set φ : G.Derivation s → V → ℝ := fun τ S =>
    (perTreeStats cut γ τ (Sum.inr S) - Γ S * (Corpus.unweighted ![τ]).ruleCount S) /
      ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ with hφ
  set K : Matrix G.CoordIdx V ℝ := (G.cutIf cut).countShareJacobian γ m0
    (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂μ) Γ with hK
  set ξ := G.scoreResidual cut γ mstar s φ with hξ
  have hsub : ∀ t, pooledInfluence cut γ mstar m0 s t - G.efficientInfluence cut γ mstar s t =
      K *ᵥ ξ t := fun t => pooledInfluence_sub_efficientInfluence hadm cut hmstar m0 t
  have hξmem : ∀ S, MemLp (fun t => ξ t S) 2 μ := fun S =>
    memLp_scoreResidual_pooledCharge hadm cut hmstar S
  exact limitCovariance_eq_mul_covariance_mul hadm cut hmstar hξmem 0 K fun t => by
    rw [hsub t, sub_zero]

/-! ### The efficiency gap of the pooled estimate -/

open Classical in
/-- **The efficiency gap of the pooled estimate.** At a share vector `m*` of an admissible grammar,
on either arm, for any base shares, along independent draws from the law at `m*`: the pooled
estimate is regular asymptotically linear with some influence function `IF^loc`; its delta-method
covariance `Σ_loc` exceeds the plug-in delta-method covariance `Σ_pl` (both read in local
coordinates) by `Cov(IF^loc − I⁻¹ℓ̇)`, which equals `∂_x𝔪·Cov(ξ)·∂_x𝔪ᵀ` (the count-share Jacobian at
the mean counts and the solved charges, and the score residual `ξ` of the influence
function of the pooled subtree charges), and is positive semidefinite. -/
theorem pooled_efficiency_gap {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) {mstar : G.ProdFun} (hmstar : G.IsShareVector mstar) (m0 : G.ProdFun)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℕ → Ω → G.Derivation s} (hdata : G.IsDataSample P τ (G.shareLaw cut γ mstar s)) :
    ∃ ψloc : G.Derivation s → G.CoordIdx → ℝ,
      G.IsRAL P τ cut γ mstar
        (fun _ t => cond cut ((Corpus.unweighted t).cutPooledEstimate γ m0)
          ((Corpus.unweighted t).pooledEstimate γ m0)) ψloc ∧
      (Matrix.of fun a b : G.CoordIdx =>
        ((Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2) *
          (Matrix.of fun i j : (Σ R : V, G.Production R) ⊕ V =>
            covariance (fun τ => perTreeStats cut γ τ i) (fun τ => perTreeStats cut γ τ j)
              (G.shareLaw cut γ mstar s)) *
          (Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) -
        (Matrix.of fun a b : G.CoordIdx =>
          ((Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2) *
            (Matrix.of fun i j : Σ R : V, G.Production R =>
              covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
                (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
            (Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) =
        G.limitCovariance cut γ mstar s (fun t => ψloc t - G.efficientInfluence cut γ mstar s t) ∧
      (Matrix.of fun a b : G.CoordIdx =>
        ((Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2) *
          (Matrix.of fun i j : (Σ R : V, G.Production R) ⊕ V =>
            covariance (fun τ => perTreeStats cut γ τ i) (fun τ => perTreeStats cut γ τ j)
              (G.shareLaw cut γ mstar s)) *
          (Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) -
        (Matrix.of fun a b : G.CoordIdx =>
          ((Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2) *
            (Matrix.of fun i j : Σ R : V, G.Production R =>
              covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
                (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
            (Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) =
        (G.cutIf cut).countShareJacobian γ m0
            (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂G.shareLaw cut γ mstar s)
            ((G.cutIf cut).chargedLfp γ mstar) *
          (Matrix.of fun S S' : V =>
            covariance (fun t => G.scoreResidual cut γ mstar s (fun τ S =>
                (perTreeStats cut γ τ (Sum.inr S)
                    - (G.cutIf cut).chargedLfp γ mstar S *
                    (Corpus.unweighted ![τ]).ruleCount S) /
                  ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t S)
              (fun t => G.scoreResidual cut γ mstar s (fun τ S =>
                (perTreeStats cut γ τ (Sum.inr S)
                    - (G.cutIf cut).chargedLfp γ mstar S *
                    (Corpus.unweighted ![τ]).ruleCount S) /
                  ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂G.shareLaw cut γ mstar s) t S')
              (G.shareLaw cut γ mstar s)) *
          ((G.cutIf cut).countShareJacobian γ m0
            (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂G.shareLaw cut γ mstar s)
            ((G.cutIf cut).chargedLfp γ mstar))ᵀ ∧
      ((Matrix.of fun a b : G.CoordIdx =>
        ((Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2) *
          (Matrix.of fun i j : (Σ R : V, G.Production R) ⊕ V =>
            covariance (fun τ => perTreeStats cut γ τ i) (fun τ => perTreeStats cut γ τ j)
              (G.shareLaw cut γ mstar s)) *
          (Matrix.of fun (a : Σ R : V, G.Production R) (j : (Σ R : V, G.Production R) ⊕ V) =>
            fderiv ℝ (pooledShareMap cut γ m0)
              (fun j => ∫ τ, perTreeStats cut γ τ j ∂G.shareLaw cut γ mstar s)
              (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1) -
        (Matrix.of fun a b : G.CoordIdx =>
          ((Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2) *
            (Matrix.of fun i j : Σ R : V, G.Production R =>
              covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
                (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) (G.shareLaw cut γ mstar s)) *
            (Matrix.of fun (a j : Σ R : V, G.Production R) => fderiv ℝ (countShareMap cut γ m0)
                (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂G.shareLaw cut γ mstar s)
                (Pi.single j 1) a.1 a.2)ᵀ) a.1 b.1)).PosSemidef := by
  rw [pooled_covariance_coords hadm cut hmstar m0, plugIn_covariance_coords hadm cut hmstar m0]
  obtain ⟨h1, h2⟩ := pooled_sub_inv_fisher hadm cut hmstar m0
  exact ⟨pooledInfluence cut γ mstar m0 s, pooled_isRAL hadm cut hmstar m0 hdata, h1,
    h1.trans (limitCovariance_pooled_sub_eq hadm cut hmstar m0), h1 ▸ h2⟩

end Skeleton

end PricedGrammars
