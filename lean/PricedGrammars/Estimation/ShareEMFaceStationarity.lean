/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.ShareEMFit
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.ShareScoreIdentity
import PricedGrammars.Pricing.ChargedSolveFaceAnalytic
import PricedGrammars.Pricing.ClosedFacePricing

/-!
# A closed fixed point of the round is stationary on its own face

At a gated closed share vector `m` some shares may vanish, and `m` then has no neighbourhood of
share vectors. It has one on its own face: the closed share vectors that vanish wherever `m` does.
This module proves that at an admissible grammar, with base shares a share vector, a gated closed
share vector which gives every observation positive mass and is fixed by the EM step is a stationary
point of the fit within that face.

The proof brackets the gain in log-likelihood from `m` to a nearby `m'` of the face between two
sums over the productions, one from the ascent bound at `m` and one from the ascent bound at `m'`.
At a fixed point the output of `m` is the count ratio, so each sum is a product of two small terms.

## Main results

* `Skeleton.tendsto_expectedCountsUnder_posteriorMix_of_support` — the posterior expected counts
  converge when proper subcritical rows converge, without gaining a production, to proper
  subcritical rows that give every observation positive mass.
* `Skeleton.hasFDerivWithinAt_emLikelihood_face_of_emStep_eq` — the stationarity, at an admissible
  grammar with base shares a share vector, on either arm.

## Modeling decisions

* **The derivative** is taken within the face, in the shares themselves (`HasFDerivWithinAt`).
* **The rows on the face** are the re-priced output, which at a gated closed share vector extends
  analytically (`ChargedSolveFaceAnalytic.solve_face_regularity`).

## Scope

* Directions that open a vanishing share are not in the face, and nothing is stated about them.
* Stationary is not optimal: no maximum is stated.

## Tags

expectation-maximisation, stationary point, closed shares, face, likelihood
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The posterior expected counts converge along rows that gain no production.** Let the rows `Q`
be proper and subcritical and give every observation positive mass, and let proper subcritical rows
`Q_x` tend to `Q` along a filter and vanish, eventually, wherever `Q` does. Then the expected counts
under the posterior mixture of the law of `Q_x` tend to those under the posterior mixture of the law
of `Q`. -/
theorem tendsto_expectedCountsUnder_posteriorMix_of_support {ι : Type*} {l : Filter ι}
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (d : G.ObservationData s)
    (hpos : ∀ i, 0 < G.derivationMeasure Q hQ s (d.obs i).carrier) {Qx : ι → G.ProdFun}
    (hx : ∀ᶠ x in l, G.IsProperLaw (Qx x) ∧ G.IsSubcriticalLaw (Qx x))
    (hlim : Tendsto Qx l (𝓝 Q)) (hz : ∀ᶠ x in l, ∀ R p, Q R p = 0 → Qx x R p = 0) (T : V)
    (p : G.Production T) :
    Tendsto (fun x => G.expectedCountsUnder (d.posteriorMix (G.rowsMeasure (Qx x) s)) T p) l
      (𝓝 (G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q hQ s)) T p)) := by
  classical
  set A : Fin d.size → G.ProdFun → ℝ := fun i Q' =>
    ∑' τ, (d.obs i).carrier.indicator 1 τ * τ.prob Q' with hAdef
  set B : Fin d.size → G.ProdFun → ℝ := fun i Q' =>
    ∑' τ, (d.obs i).carrier.indicator (fun τ => (τ.useCount ⟨T, p⟩ : ℝ)) τ * τ.prob Q' with hBdef
  have hXA : ∀ i, ∀ τ : G.Derivation s, |(d.obs i).carrier.indicator (1 : G.Derivation s → ℝ) τ| ≤
      1 * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ 0 := fun i τ => by
    by_cases h : τ ∈ (d.obs i).carrier <;> simp [h]
  have hcnt : ∀ τ : G.Derivation s, (τ.useCount ⟨T, p⟩ : ℝ) ≤ DerivationLaw.nodeCount τ := by
    intro τ
    rw [← sum_useCount_eq_nodeCount]
    exact Finset.single_le_sum (f := fun a : Σ T : V, G.Production T => (τ.useCount a : ℝ))
      (fun a _ => Nat.cast_nonneg _) (Finset.mem_univ (⟨T, p⟩ : Σ T : V, G.Production T))
  have hXc : ∀ τ : G.Derivation s, |(τ.useCount ⟨T, p⟩ : ℝ)| ≤
      1 * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ 1 := fun τ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]
    linarith [hcnt τ]
  have hXB : ∀ i, ∀ τ : G.Derivation s,
      |(d.obs i).carrier.indicator (fun τ => (τ.useCount ⟨T, p⟩ : ℝ)) τ| ≤
        1 * ((DerivationLaw.nodeCount τ : ℝ) + 1) ^ 1 := fun i τ => by
    by_cases h : τ ∈ (d.obs i).carrier
    · rw [Set.indicator_of_mem h]
      exact hXc τ
    · rw [Set.indicator_of_notMem h, abs_zero]
      positivity
  -- the counts through the two sums
  have hform : ∀ {Q' : G.ProdFun} (hQ' : G.IsProperLaw Q') (_ : G.IsSubcriticalLaw Q'),
      G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure Q' hQ' s)) T p =
        ∑ i, d.weight i * ((A i Q')⁻¹ * B i Q') := by
    intro Q' hQ' hsub'
    have hprob := isProbabilityMeasure_derivationMeasure hQ' hsub' s
    have hint := integrable_of_abs_le_pow hQ' hsub' hXc
    rw [expectedCountsUnder_apply]
    have hE : (∫⁻ τ, DerivationLaw.derivProductionCount G p τ
        ∂d.posteriorMix (G.derivationMeasure Q' hQ' s)).toReal =
        ∫ τ, (τ.useCount ⟨T, p⟩ : ℝ) ∂d.posteriorMix (G.derivationMeasure Q' hQ' s) :=
      (integral_useCount_eq_expectedCountsUnder _ T p).symm
    rw [hE, ObservationData.integral_posteriorMix d hint]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((G.derivationMeasure Q' hQ' s) (d.obs i).carrier).toReal = A i Q' := by
      rw [← measureReal_def, ← integral_indicator_one MeasurableSet.of_discrete]
      exact integral_eq_tsum_mul_prob hQ' hsub' (hXA i)
    rw [h1, integral_eq_tsum_mul_prob hQ' hsub' (hXB i)]
  have h0 : ∀ᶠ x in l, ∀ R p, 0 ≤ Qx x R p := hx.mono fun x h => h.1.1
  have hA : ∀ i, Tendsto (fun x => A i (Qx x)) l (𝓝 (A i Q)) := fun i =>
    tendsto_tsum_mul_prob_of_support hQ hsub h0 hlim hz (hXA i)
  have hB : ∀ i, Tendsto (fun x => B i (Qx x)) l (𝓝 (B i Q)) := fun i =>
    tendsto_tsum_mul_prob_of_support hQ hsub h0 hlim hz (hXB i)
  have hprob := isProbabilityMeasure_derivationMeasure hQ hsub s
  have hApos : ∀ i, 0 < A i Q := fun i => by
    have h1 : ((G.derivationMeasure Q hQ s) (d.obs i).carrier).toReal = A i Q := by
      rw [← measureReal_def, ← integral_indicator_one MeasurableSet.of_discrete]
      exact integral_eq_tsum_mul_prob hQ hsub (hXA i)
    rw [← h1]
    exact ENNReal.toReal_pos (hpos i).ne' (measure_ne_top _ _)
  rw [hform hQ hsub]
  refine (tendsto_finsetSum Finset.univ fun i _ =>
    (((hA i).inv₀ (hApos i).ne').mul (hB i)).const_mul (d.weight i)).congr' ?_
  filter_upwards [hx] with x hx
  rw [rowsMeasure_of_isProperLaw _ _ _ hx.1, hform hx.1 hx.2]

omit [DecidableEq V] in
/-- **Near a gated closed share vector its face keeps the support.** Within the closed share
vectors that vanish wherever the gated closed share vector `m` does, the shares near `m` are gated
and are positive exactly where `m` is. -/
theorem eventually_isGatedClosedShare_and_pos_iff_face {m : G.ProdFun}
    (hg : G.IsGatedClosedShare m) :
    ∀ᶠ m' in 𝓝[{m' | G.IsClosedShare m' ∧ ∀ R p, m R p = 0 → m' R p = 0}] m,
      G.IsGatedClosedShare m' ∧ ∀ R p, 0 < m' R p ↔ 0 < m R p := by
  set F : Set G.ProdFun := {m' | G.IsClosedShare m' ∧ ∀ R p, m R p = 0 → m' R p = 0} with hF
  have hid : Tendsto (fun m' : G.ProdFun => m') (𝓝[F] m) (𝓝 m) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  have hcoord : ∀ R p, Tendsto (fun m' : G.ProdFun => m' R p) (𝓝[F] m) (𝓝 (m R p)) := fun R p =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hid R) p
  have h1 : ∀ᶠ m' in 𝓝[F] m, ∀ R p, 0 < m R p → 0 < m' R p := by
    refine eventually_all.2 fun R => eventually_all.2 fun p => ?_
    by_cases h : 0 < m R p
    · exact ((hcoord R p).eventually_const_lt h).mono fun x hx _ => hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [h1, self_mem_nhdsWithin] with m' h1 h2
  have hsupp : ∀ R p, 0 < m' R p ↔ 0 < m R p := fun R p =>
    ⟨fun h => lt_of_le_of_ne (hg.nonneg R p) fun h0 => h.ne' (h2.2 R p h0.symm), h1 R p⟩
  exact ⟨hg.of_support h2.1 hsupp, hsupp⟩

omit [DecidableEq V] in
/-- **The re-priced output moves at first order within the closed share vectors.** At a positive
charge and a gated closed share vector `m`, the difference of the re-priced outputs at `m'` and at
`m` is `O(m' − m)` as `m'` tends to `m` among the closed share vectors. -/
theorem repricedOutput_sub_isBigO_closedShare {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    {m : G.ProdFun} (hg : G.IsGatedClosedShare m) :
    (fun m' => G.repricedOutput γ m' - G.repricedOutput γ m)
      =O[𝓝[{m' | G.IsClosedShare m'}] m] fun m' => m' - m := by
  classical
  set C : Set G.ProdFun := {m' | G.IsClosedShare m'} with hC
  have hid : Tendsto (fun m' : G.ProdFun => m') (𝓝[C] m) (𝓝 m) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  obtain ⟨_, _, Pf, _, hPan, _, _, hPeq⟩ :=
    ChargedSolveFaceAnalytic.solve_face_regularity G γ m hγ ⟨hg.nonneg, hg.share⟩ hg.productive
  have hinc : Tendsto (fun m' : G.ProdFun => (γ, m')) (𝓝[C] m) (𝓝 (γ, m)) :=
    tendsto_const_nhds.prodMk_nhds hid
  have hPQ : ∀ᶠ m' in 𝓝[C] m, Pf (γ, m') = G.repricedOutput γ m' := by
    filter_upwards [hinc.eventually hPeq, self_mem_nhdsWithin] with m' h h'
    exact (h hγ (Or.inr h')).2
  have hPm : Pf (γ, m) = G.repricedOutput γ m :=
    (hPeq.self_of_nhds hγ (Or.inr ⟨hg.nonneg, hg.share⟩)).2
  have h1 : DifferentiableAt ℝ (fun m' : G.ProdFun => Pf (γ, m')) m :=
    hPan.differentiableAt.comp m ((differentiableAt_const γ).prodMk differentiableAt_id)
  refine (h1.hasFDerivAt.isBigO_sub.mono (nhdsWithin_le_nhds (s := C))).congr' ?_ .rfl
  filter_upwards [hPQ] with m' h
  exact congrArg₂ (· - ·) h hPm

/-- **At a fed fixed point of the EM step the posterior counts are the rule masses times the
output.** At an admissible grammar, on either arm, with base shares a share vector: if a fed share
vector `m` is fixed by the EM step, the posterior expected count of every production is the count
mass of its rule times the drawn probability of the production at `m`. -/
theorem expectedCountsUnder_eq_ruleMass_mul_of_emStep_eq {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hfix : (bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = m) (R : V)
    (p : G.Production R) :
    let N := G.expectedCountsUnder
      (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s))
    N R p = G.ruleMass N R * (G.cutIf cut).repricedOutput γ m R p := by
  intro N
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  have hN0 : ∀ R p, 0 ≤ N R p := fun R p => ENNReal.toReal_nonneg
  by_cases hR : 0 < G.ruleMass N R
  · obtain ⟨hprob, hfin⟩ :=
      G.posteriorMix_rowsMeasure_isProbabilityMeasure_hasFiniteMeanSize hadm cut d hg hobs
    have hfix' : (G.cutIf cut).countSystemShares γ m0 N = m := by
      refine Eq.trans ?_ hfix
      cases cut <;> rfl
    have h := G.repricedOutput_countSystemShares_expectedCountsUnder s γ hadm cut hm0
      (d.posteriorMix (G.rowsMeasure ((G.cutIf cut).repricedOutput γ m) s)) hfin R hR p
    have h' : (G.cutIf cut).repricedOutput γ m R p = N R p / G.ruleMass N R := by
      refine Eq.trans ?_ h
      exact (congrFun (congrFun (congrArg ((G.cutIf cut).repricedOutput γ) hfix') R) p).symm
    rw [h', mul_div_cancel₀ _ hR.ne']
  · have hz : G.ruleMass N R = 0 :=
      le_antisymm (not_lt.1 hR) (Finset.sum_nonneg fun q _ => hN0 R q)
    rw [hz, zero_mul]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN0 R q).1 hz p (Finset.mem_univ _)

/-- **A closed fixed point of the EM step is stationary for the fit on its own face.** At an
admissible grammar, on either arm, with base shares a share vector: let `m` be a fed share vector
(closed, with productive support, and giving every observation positive mass) that the EM step
fixes. Within the closed share vectors that vanish wherever `m` does, the observed likelihood has
derivative zero at `m`. -/
theorem hasFDerivWithinAt_emLikelihood_face_of_emStep_eq {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m0 : G.ProdFun} (hm0 : G.IsShareVector m0)
    (d : G.ObservationData s) {m : G.ProdFun}
    (hm : if cut then G.IsCutFed γ d m else G.IsFed γ d m)
    (hfix : (bif cut then G.cutEmStep γ m0 d m else G.emStep γ m0 d m) = m) :
    HasFDerivWithinAt (fun m' => bif cut then G.cutEmLikelihood γ d m' else G.emLikelihood γ d m')
      (0 : G.ProdFun →L[ℝ] ℝ)
      {m' | (G.cutIf cut).IsClosedShare m' ∧ ∀ R p, m R p = 0 → m' R p = 0} m := by
  classical
  set H := G.cutIf cut with hH
  set F : Set G.ProdFun := {m' | H.IsClosedShare m' ∧ ∀ R p, m R p = 0 → m' R p = 0} with hF
  obtain ⟨hg, hobs⟩ := (G.isFed_arm_iff cut γ d m).1 hm
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  set Q : G.ProdFun → G.ProdFun := fun m' => H.repricedOutput γ m' with hQdef
  have hid : Tendsto (fun m' : G.ProdFun => m') (𝓝[F] m) (𝓝 m) := tendsto_id.mono_left
    nhdsWithin_le_nhds
  -- near `m` the face keeps the support, so its share vectors are gated
  have hface : ∀ᶠ m' in 𝓝[F] m,
      H.IsGatedClosedShare m' ∧ ∀ R p, 0 < m' R p ↔ 0 < m R p :=
    eventually_isGatedClosedShare_and_pos_iff_face hg
  have hgated : ∀ᶠ m' in 𝓝[F] m, H.IsGatedClosedShare m' := hface.mono fun _ h => h.1
  -- the output on the face
  obtain ⟨hQm, hsubm, -, hlawm⟩ :=
    G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut hg
  have hrows : ∀ᶠ m' in 𝓝[F] m, G.IsProperLaw (Q m') ∧ G.IsSubcriticalLaw (Q m') := by
    filter_upwards [hgated] with m' h
    obtain ⟨h1, h2, -, -⟩ :=
      G.exists_rowsMeasure_repricedOutput_eq_derivationMeasure (s := s) hadm cut h
    exact ⟨h1, h2⟩
  have hQpos : ∀ᶠ m' in 𝓝[F] m, ∀ R p, 0 < Q m' R p ↔ 0 < Q m R p := by
    filter_upwards [hface] with m' h R p
    exact (cutIf_repricedOutput_pos_iff hadm cut h.1 R p).trans
      ((h.2 R p).trans (cutIf_repricedOutput_pos_iff hadm cut hg R p).symm)
  have hQzero : ∀ᶠ m' in 𝓝[F] m, ∀ R p, Q m R p = 0 → Q m' R p = 0 := by
    filter_upwards [hQpos, hrows] with m' h h' R p h0
    exact le_antisymm (not_lt.1 fun h1 => ((h R p).1 h1).ne' h0) (h'.1.1 R p)
  -- the output is differentiable within the face
  have hQO : (fun m' => Q m' - Q m) =O[𝓝[F] m] fun m' => m' - m :=
    (repricedOutput_sub_isBigO_closedShare hγ hg).mono (nhdsWithin_mono m fun _ h => h.1)
  have hQOc : ∀ R p, (fun m' => Q m' R p - Q m R p) =O[𝓝[F] m] fun m' => m' - m := fun R p =>
    (IsBigO.of_norm_le fun m' => (norm_le_pi_norm ((Q m' - Q m) R) p).trans
      (norm_le_pi_norm (Q m' - Q m) R)).trans hQO.norm_left
  have hQlim : Tendsto Q (𝓝[F] m) (𝓝 (Q m)) := by
    have h : Tendsto (fun m' : G.ProdFun => m' - m) (𝓝[F] m) (𝓝 0) := by
      simpa using hid.sub_const m
    simpa using (hQO.trans_tendsto h).add_const (Q m)
  have hQlimc : ∀ R p, Tendsto (fun m' => Q m' R p) (𝓝[F] m) (𝓝 (Q m R p)) := fun R p =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hQlim R) p
  -- the counts
  set N : G.ProdFun → G.ProdFun := fun m' =>
    G.expectedCountsUnder (d.posteriorMix (G.rowsMeasure (Q m') s)) with hN
  have hobs' : ∀ i, 0 < G.derivationMeasure (Q m) hQm s (d.obs i).carrier := fun i =>
    hlawm ▸ hobs i
  have hNm : N m = G.expectedCountsUnder (d.posteriorMix (G.derivationMeasure (Q m) hQm s)) := by
    simp only [hN]
    rw [hlawm]
  have hNlim : ∀ R p, Tendsto (fun m' => N m' R p) (𝓝[F] m) (𝓝 (N m R p)) := fun R p => by
    rw [hNm]
    exact tendsto_expectedCountsUnder_posteriorMix_of_support hQm hsubm d hobs' hrows hQlim
      hQzero R p
  have hN0 : ∀ m' R p, 0 ≤ N m' R p := fun m' R p => ENNReal.toReal_nonneg
  -- at the fixed point the output is the count ratio
  have hratio : ∀ R p, N m R p = G.ruleMass (N m) R * Q m R p :=
    expectedCountsUnder_eq_ruleMass_mul_of_emStep_eq hadm cut hm0 d hm hfix
  -- the two brackets
  set lo : G.ProdFun → ℝ := fun m' => ∑ R, ∑ p : G.Production R,
    N m R p * ((Q m' R p)⁻¹ - (Q m R p)⁻¹) * (Q m' R p - Q m R p) with hlo
  set up : G.ProdFun → ℝ := fun m' => ∑ R, ∑ p : G.Production R,
    (N m' R p - N m R p) * (Q m R p)⁻¹ * (Q m' R p - Q m R p) with hup
  have hsmall : ∀ {f g : G.ProdFun → ℝ}, Tendsto f (𝓝[F] m) (𝓝 0) →
      (g =O[𝓝[F] m] fun m' => m' - m) → (fun m' => f m' * g m') =o[𝓝[F] m] fun m' => m' - m := by
    intro f g hf hg
    have h := ((isLittleO_one_iff ℝ).2 hf).mul_isBigO hg.norm_right
    simp only [one_mul] at h
    exact h.of_norm_right
  have hloo : lo =o[𝓝[F] m] fun m' => m' - m := by
    refine IsLittleO.fun_sum fun R _ => IsLittleO.fun_sum fun p _ => ?_
    by_cases h : Q m R p = 0
    · refine (isLittleO_zero (fun m' : G.ProdFun => m' - m) (𝓝[F] m)).congr' ?_ .rfl
      filter_upwards [hQzero] with m' h'
      rw [h' R p h, h]; ring
    · refine hsmall ?_ (hQOc R p)
      simpa using (((hQlimc R p).inv₀ h).sub_const (Q m R p)⁻¹).const_mul (N m R p)
  have hupo : up =o[𝓝[F] m] fun m' => m' - m := by
    refine IsLittleO.fun_sum fun R _ => IsLittleO.fun_sum fun p _ => hsmall ?_ (hQOc R p)
    simpa using ((hNlim R p).sub_const (N m R p)).mul_const (Q m R p)⁻¹
  have hzero : ∀ m', G.IsProperLaw (Q m') → (∀ R p, Q m R p = 0 → Q m' R p = 0) →
      ∑ R, ∑ p : G.Production R, N m R p * (Q m R p)⁻¹ * (Q m' R p - Q m R p) = 0 := by
    intro m' hP hz
    refine Finset.sum_eq_zero fun R _ => ?_
    have h : ∀ p : G.Production R, N m R p * (Q m R p)⁻¹ * (Q m' R p - Q m R p) =
        G.ruleMass (N m) R * (Q m' R p - Q m R p) := fun p => by
      by_cases h0 : Q m R p = 0
      · rw [hz R p h0, h0]; ring
      · rw [hratio R p, mul_assoc (G.ruleMass (N m) R), mul_inv_cancel₀ h0, mul_one]
    rw [Finset.sum_congr rfl fun p _ => h p, ← Finset.mul_sum, Finset.sum_sub_distrib, hP.2 R,
      hQm.2 R, sub_self, mul_zero]
  -- the fit
  set L : G.ProdFun → ℝ := fun m' => d.observationLikelihood (G.rowsMeasure (Q m') s) with hL
  have hLeq : (fun m' => bif cut then G.cutEmLikelihood γ d m' else G.emLikelihood γ d m') = L :=
    funext fun m' => arm_emLikelihood_eq_observationLikelihood G cut γ d m'
  have hLm : 0 < L m := by
    simp only [hL]
    rw [hlawm]
    have := isProbabilityMeasure_derivationMeasure hQm hsubm s
    exact observationLikelihood_pos d hobs'
  have hbr : ∀ᶠ m' in 𝓝[F] m, 0 < L m' ∧ lo m' ≤ Real.log (L m') - Real.log (L m) ∧
      Real.log (L m') - Real.log (L m) ≤ up m' := by
    filter_upwards [hrows, hQpos, hQzero] with m' ⟨hP, hsub⟩ hpos hz
    have hlaw : G.rowsMeasure (Q m') s = G.derivationMeasure (Q m') hP s :=
      rowsMeasure_of_isProperLaw _ _ _ hP
    have := isProbabilityMeasure_derivationMeasure hP hsub s
    have := isProbabilityMeasure_derivationMeasure hQm hsubm s
    have hNpos : ∀ T (p : G.Production T), 0 < N m T p → 0 < Q m' T p := fun T p h =>
      (hpos T p).2 (pos_of_expectedCountsUnder_posteriorMix_pos hQm hsubm d (hNm ▸ h))
    have hobsm' : ∀ i, 0 < G.derivationMeasure (Q m') hP s (d.obs i).carrier :=
      derivationMeasure_obs_pos_of_pos hQm hsubm hP hsub d hobs' (hNm ▸ hNpos)
    have hNm' : N m' = G.expectedCountsUnder (d.posteriorMix
        (G.derivationMeasure (Q m') hP s)) := by
      simp only [hN]
      rw [hlaw]
    have hNpos' : ∀ T (p : G.Production T), 0 < N m' T p → 0 < Q m T p := fun T p h =>
      (hpos T p).1 (pos_of_expectedCountsUnder_posteriorMix_pos hP hsub d (hNm' ▸ h))
    have hlow := sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos hQm hsubm hP hsub d hobs'
      (hNm ▸ hNpos)
    have hupp := sum_mul_log_sub_le_log_observationLikelihood_sub_of_pos hP hsub hQm hsubm d hobsm'
      (hNm' ▸ hNpos')
    rw [← hNm] at hlow
    rw [← hNm'] at hupp
    have hLm' : L m' = d.observationLikelihood (G.derivationMeasure (Q m') hP s) := by
      simp only [hL]; rw [hlaw]
    have hLm0 : L m = d.observationLikelihood (G.derivationMeasure (Q m) hQm s) := by
      simp only [hL]; rw [hlawm]
    -- at the fixed point the terms at the counts of `m` add nothing
    have hdrop : ∀ f g : (R : V) → G.Production R → ℝ,
        (∀ R p, f R p = g R p - N m R p * (Q m R p)⁻¹ * (Q m' R p - Q m R p)) →
        ∑ R, ∑ p, f R p = ∑ R, ∑ p, g R p := fun f g h => by
      simp only [h, Finset.sum_sub_distrib]
      rw [hzero m' hP hz, sub_zero]
    refine ⟨hLm' ▸ observationLikelihood_pos d hobsm', ?_, ?_⟩
    · rw [hLm', hLm0]
      refine le_trans ?_ hlow
      have h1 : lo m' = ∑ R, ∑ p : G.Production R, N m R p * ((Q m' R p)⁻¹ *
          (Q m' R p - Q m R p)) := hdrop _ _ fun R p => by ring
      rw [h1]
      exact Finset.sum_le_sum fun R _ => Real.sum_mul_inv_mul_sub_le_sum_mul_log_sub
        (hN0 m R) (hNpos R) fun p h => (hpos R p).1 (hNpos R p h)
    · rw [hLm', hLm0]
      have h1 : up m' = ∑ R, ∑ p : G.Production R, N m' R p * ((Q m R p)⁻¹ *
          (Q m' R p - Q m R p)) := hdrop _ _ fun R p => by ring
      have h3 : ∑ R, ∑ p : G.Production R, N m' R p * ((Q m R p)⁻¹ * (Q m R p - Q m' R p)) ≤
          ∑ R, ∑ p : G.Production R,
            N m' R p * (Real.log (Q m R p) - Real.log (Q m' R p)) :=
        Finset.sum_le_sum fun R _ => Real.sum_mul_inv_mul_sub_le_sum_mul_log_sub
          (hN0 m' R) (hNpos' R) fun p h => (hpos R p).2 (hNpos' R p h)
      have h4 : ∑ R, ∑ p : G.Production R, N m' R p * ((Q m R p)⁻¹ * (Q m R p - Q m' R p)) =
          -up m' := by
        simp only [h1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => by ring
      linarith
  have hlogo : (fun m' => Real.log (L m') - Real.log (L m)) =o[𝓝[F] m] fun m' => m' - m := by
    refine IsBigO.trans_isLittleO (g := fun m' => |lo m'| + |up m'|) ?_
      (hloo.abs_left.add hupo.abs_left)
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hbr] with m' h
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (a := |lo m'| + |up m'|) (add_nonneg (abs_nonneg _) (abs_nonneg _)), abs_le]
    constructor
    · linarith [neg_abs_le (lo m'), abs_nonneg (up m'), h.2.1]
    · linarith [le_abs_self (up m'), abs_nonneg (lo m'), h.2.2]
  have hlogd : HasFDerivWithinAt (fun m' => Real.log (L m')) (0 : G.ProdFun →L[ℝ] ℝ) F m :=
    HasFDerivWithinAt.of_isLittleO (by simpa using hlogo)
  rw [hLeq]
  have hexp := (Real.hasDerivAt_exp (Real.log (L m))).comp_hasFDerivWithinAt m hlogd
  rw [smul_zero] at hexp
  refine hexp.congr_of_eventuallyEq ?_ (Real.exp_log hLm).symm
  filter_upwards [hbr] with m' h
  exact (Real.exp_log h.1).symm

end Skeleton

end PricedGrammars
