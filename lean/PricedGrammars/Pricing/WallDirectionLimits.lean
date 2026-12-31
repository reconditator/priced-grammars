/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.Classical.NonnegMatrix.PerronDirection
import PricedGrammars.DerivationLaw.Census.CriticalSizeWall
import PricedGrammars.DerivationLaw.Entropy.RadiusTargetEntropy
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Approaching a critical table: diverging expected charges and their direction

Let rows `P_t` approach, along a filter, a table `Q` whose mean matrix fixes a strictly positive
direction. This module records what happens to the expected charges and to the shares read off
`P_t` at a positive charge `γ`.

* **The rescaled share identity.** If shares `m_t` satisfy the share identity
  `m_t(p)/n_R = P_t(p|R)·Γ_t(p)/Γ_t(R)` with positive states `Γ_t` whose total diverges,
  and `P_t → Q`, `Γ_t/|Γ_t| → y`, then `m_t(p)/n_R · Γ_t(R)/|Γ_t| → Q(p|R)·Σ_S c_p(S)·y(S)`: the
  charge `γ(p)` is lost against the diverging total.
* **Divergence.** If `Q` is strictly positive and its mean matrix has a strictly positive left
  eigenvector at one, the expected charges `Γ̄^γ_{P_t}` of subcritical proper rows `P_t → Q`
  diverge in total.
* **Direction and read-off.** If moreover, on a productive skeleton, the rows `P_t` are strictly
  positive and `M_Q` is irreducible with a strictly positive eigenvector `y` at one (`Σ y = 1`), the
  directions `Γ̄^γ_{P_t}/|Γ̄^γ_{P_t}|` converge to `y`, the chart at the read-off share vector
  `chartInv γ P_t` returns `P_t → Q`, and the read-off share vectors converge to the wall share
  `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`.
* **The size tilt from below.** At proper, strictly positive rows with spectral radius at most
  one, on a productive skeleton, the size tilt `sizeTiltRows Q x` converges to `Q`
  as `x ↑ 1`.

## Main results

* `Skeleton.tendsto_div_n_mul_direction` — the rescaled share identity in the limit.
* `Skeleton.tendsto_sum_expectedCharge_atTop` — the expected charges of subcritical proper
  rows tending to a strictly positive table with a positive left eigenvector at one diverge.
* `Skeleton.tendsto_chartInv_and_direction` — on a productive skeleton, for proper, strictly
  positive, subcritical rows tending to an irreducible strictly positive limit table with a positive
  eigenvector `y` at one: the read-off share vectors converge to the wall share, and the pairs
  (chart at the read-off share vector, direction of its expected charges) converge to `(Q, y)`.
* `Skeleton.tendsto_toReal_sizeTransform_nhdsLT_one`, `Skeleton.tendsto_sizeTiltRows_nhdsLT_one` —
  the size transform tends to one and the size tilt to `Q` as `x ↑ 1`, on a productive skeleton, at
  proper strictly positive rows with spectral radius at most one.

## Modeling decisions

* The direction of a positive vector `Γ` is `R ↦ Γ(R)/Σ_S Γ(S)`, written out.
* The limit table is given; the rows `P_t` are any family along any filter, and the share vectors
  are read off by the chart (`Skeleton.chartInv`); nothing here forms or edits a row.
* The wall share is written out as `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`.

## Scope

* Divergence and convergence of the directions are proved only when the limit mean matrix has a
  strictly positive eigenvector at one (and is irreducible, for the direction); reducible limit
  tables are not covered here.
* The divergence is proved for subcritical proper rows tending to the limit table, the direction and
  the read-off for such rows that are also strictly positive; no other approach is treated.
* The size tilt statement is one-sided (`x ↑ 1`); nothing is said at or beyond `x = 1`.

## Tags

critical table, wall, Perron direction, size tilt
-/

@[expose] public section

open Filter Topology

open scoped Matrix ENNReal

namespace PricedGrammars

namespace Skeleton

section Rescaled

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The rescaled share identity in the limit.** Let shares `m_t`, rows `P_t` and positive
vectors `Γ_t` satisfy `m_t(p)/n_R = P_t(p|R)·γ_{Γ_t}(p)/Γ_t(R)` eventually, with
`γ_Γ(p) = γ(p) + Σ_S c_p(S)·Γ(S)`. If `P_t → Q`, the directions `Γ_t/|Γ_t|` tend to `y` and the
totals `|Γ_t|` diverge, then `m_t(p)/n_R · Γ_t(R)/|Γ_t| → Q(p|R)·Σ_S c_p(S)·y(S)`. -/
theorem tendsto_div_n_mul_direction {ι : Type*} {l : Filter ι} {γ Q : G.ProdFun} {y : V → ℝ}
    {P m : ι → G.ProdFun} {Γ : ι → V → ℝ} (hP : Tendsto P l (𝓝 Q))
    (hy : Tendsto (fun t R => Γ t R / ∑ S, Γ t S) l (𝓝 y))
    (hΓ : Tendsto (fun t => ∑ S, Γ t S) l atTop) (hpos : ∀ᶠ t in l, ∀ R, 0 < Γ t R)
    (hm : ∀ᶠ t in l, ∀ R (p : G.Production R),
      m t R p / G.n R = P t R p * G.prodChargeFun γ (Γ t) R p / Γ t R)
    (R : V) (p : G.Production R) :
    Tendsto (fun t => m t R p / G.n R * (Γ t R / ∑ S, Γ t S)) l
      (𝓝 (Q R p * ∑ S, (G.mult R p S : ℝ) * y S)) := by
  have key : ∀ᶠ t in l, P t R p * (γ R p * (∑ S, Γ t S)⁻¹ +
      ∑ S, (G.mult R p S : ℝ) * (Γ t S / ∑ S', Γ t S')) =
      m t R p / G.n R * (Γ t R / ∑ S, Γ t S) := by
    filter_upwards [hpos, hm] with t ht hmt
    have hR : 0 < Γ t R := ht R
    have hsum : 0 < ∑ S, Γ t S :=
      Finset.sum_pos (fun S _ => ht S) ⟨R, Finset.mem_univ R⟩
    have hs : ∑ S, (G.mult R p S : ℝ) * (Γ t S / ∑ S', Γ t S') =
        (∑ S, (G.mult R p S : ℝ) * Γ t S) / ∑ S, Γ t S := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    rw [hs, hmt R p, prodChargeFun_apply]
    field_simp
  have hPR : Tendsto (fun t => P t R p) l (𝓝 (Q R p)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP R) p
  have hinv : Tendsto (fun t => (∑ S, Γ t S)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hΓ
  have hsumy : Tendsto (fun t => ∑ S, (G.mult R p S : ℝ) * (Γ t S / ∑ S', Γ t S')) l
      (𝓝 (∑ S, (G.mult R p S : ℝ) * y S)) :=
    tendsto_finsetSum _ fun S _ => (tendsto_pi_nhds.1 hy S).const_mul _
  have hlim := hPR.mul ((hinv.const_mul (γ R p)).add hsumy)
  rw [mul_zero, zero_add] at hlim
  exact hlim.congr' key

end Rescaled

section Divergence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Expected charges diverge at a critical limit.** On a skeleton, at a positive
charge, let proper subcritical rows `P_t` tend to strictly positive rows `Q` whose mean matrix has
a strictly positive left eigenvector `u` at one. Then the total expected charge
`Σ_R Γ̄^γ_{P_t}(R)` diverges: `u·d_{P_t} = u·(M_Q − M_{P_t})·Γ̄^γ_{P_t}` stays away from zero
while `M_{P_t} → M_Q`. -/
theorem tendsto_sum_expectedCharge_atTop [Nonempty V] {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsPositiveLaw Q) {u : V → ℝ} (hu : ∀ R, 0 < u R)
    (huM : ∀ S, (u ᵥ* G.meanMatrix Q) S = u S) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun} (hP : Tendsto P l (𝓝 Q))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsSubcriticalLaw (P t)) :
    Tendsto (fun t => ∑ R, G.expectedCharge γ (P t) R) l atTop := by
  set M := G.meanMatrix Q with hM
  set K : ι → ℝ := fun t => ∑ R, u R * ∑ S, |M R S - G.meanMatrix (P t) R S| with hK
  -- the left eigenvector identity
  have huM' : u ᵥ* M = u := funext huM
  -- the key inequality `u·d_t ≤ K_t · |Γ_t|`
  have hineq : ∀ᶠ t in l, u ⬝ᵥ G.chargePerNode γ (P t) ≤
      K t * ∑ R, G.expectedCharge γ (P t) R := by
    filter_upwards [hsafe] with t ht
    set Γ := G.expectedCharge γ (P t) with hΓ
    have hfix : Γ = G.chargePerNode γ (P t) + G.meanMatrix (P t) *ᵥ Γ :=
      ChargedChartBijection.expectedCharge_eq_affine ht.2 γ
    have hΓpos : ∀ R, 0 < Γ R :=
      ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2
    have hd : u ⬝ᵥ G.chargePerNode γ (P t) = u ⬝ᵥ ((M - G.meanMatrix (P t)) *ᵥ Γ) := by
      have h1 : u ⬝ᵥ Γ = u ⬝ᵥ (M *ᵥ Γ) := by rw [Matrix.dotProduct_mulVec, huM']
      have h2 : u ⬝ᵥ Γ = u ⬝ᵥ G.chargePerNode γ (P t) + u ⬝ᵥ (G.meanMatrix (P t) *ᵥ Γ) := by
        conv_lhs => rw [hfix]
        rw [dotProduct_add]
      rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith
    rw [hd, hK]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (hu R).le
    calc (M R S - G.meanMatrix (P t) R S) * Γ S
        ≤ |M R S - G.meanMatrix (P t) R S| * Γ S :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hΓpos S).le
      _ ≤ |M R S - G.meanMatrix (P t) R S| * ∑ S', Γ S' :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun S' _ => (hΓpos S').le) (Finset.mem_univ S))
            (abs_nonneg _)
  -- `K_t → 0`
  have hMt : Tendsto (fun t => G.meanMatrix (P t)) l (𝓝 M) :=
    (continuous_meanMatrix.tendsto Q).comp hP
  have hK0 : Tendsto K l (𝓝 0) := by
    have h : Tendsto K l (𝓝 (∑ R, u R * ∑ S, |M R S - M R S|)) := by
      refine tendsto_finsetSum _ fun R _ => (tendsto_finsetSum _ fun S _ => ?_).const_mul _
      exact (tendsto_const_nhds.sub (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hMt R) S)).abs
    simpa using h
  -- `u·d_t → u·d_Q > 0`
  have hdQ : 0 < u ⬝ᵥ G.chargePerNode γ Q :=
    Finset.sum_pos (fun R _ => mul_pos (hu R) (chargePerNode_pos_of_isPositiveLaw hγ hQ R))
      ⟨_, Finset.mem_univ (Classical.arbitrary V)⟩
  have hdt : Tendsto (fun t => u ⬝ᵥ G.chargePerNode γ (P t)) l (𝓝 (u ⬝ᵥ G.chargePerNode γ Q)) := by
    simp only [dotProduct, chargePerNode_apply]
    refine tendsto_finsetSum _ fun R _ => (tendsto_finsetSum _ fun p _ => ?_).const_mul _
    exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hP R) p).mul_const _
  refine tendsto_atTop.2 fun B => ?_
  have hc : 0 < u ⬝ᵥ G.chargePerNode γ Q / 2 := half_pos hdQ
  have hB : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hK1 : ∀ᶠ t in l, K t * max B 1 < u ⬝ᵥ G.chargePerNode γ Q / 2 := by
    have h := hK0.mul_const (max B 1)
    rw [zero_mul] at h
    exact h.eventually (eventually_lt_nhds hc)
  have hd1 : ∀ᶠ t in l, u ⬝ᵥ G.chargePerNode γ Q / 2 < u ⬝ᵥ G.chargePerNode γ (P t) :=
    hdt.eventually (eventually_gt_nhds (half_lt_self hdQ))
  have hK0' : ∀ t, 0 ≤ K t := fun t =>
    Finset.sum_nonneg fun R _ => mul_nonneg (hu R).le
      (Finset.sum_nonneg fun S _ => abs_nonneg _)
  filter_upwards [hineq, hK1, hd1] with t h1 h2 h3
  refine le_of_not_gt fun hlt => ?_
  have : K t * ∑ R, G.expectedCharge γ (P t) R ≤ K t * max B 1 :=
    mul_le_mul_of_nonneg_left (hlt.le.trans (le_max_left B 1)) (hK0' t)
  linarith

/-- **Direction and read-off at an irreducible critical limit.** On a productive skeleton,
at a positive charge `γ`, let proper, strictly positive, subcritical rows `P_t` tend along a
filter to strictly positive rows `Q` whose mean matrix is irreducible and fixes a strictly
positive `y` with `Σ y = 1`. Then the share vectors read off `P_t` by the chart converge to the
wall share `n_R·Q(p|R)·(Σ_S c_p(S)·y(S))/y(R)`, and the pairs (chart at the read-off share vector,
direction of its from-zero solves) converge to `(Q, y)`. -/
theorem tendsto_chartInv_and_direction (hprod : G.Productive)
    {γ Q : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hQ : G.IsPositiveLaw Q)
    (hirr : (G.meanMatrix Q).IsIrreducible) {y : V → ℝ} (hy : ∀ R, 0 < y R)
    (hy1 : ∑ R, y R = 1) (hMy : G.meanMatrix Q *ᵥ y = y) {ι : Type*} {l : Filter ι}
    {P : ι → G.ProdFun} (hP : Tendsto P l (𝓝 Q))
    (hsafe : ∀ᶠ t in l, G.IsProperLaw (P t) ∧ G.IsPositiveLaw (P t) ∧
      G.IsSubcriticalLaw (P t)) :
    Tendsto (fun t => G.chartInv γ (P t)) l
        (𝓝 (fun R p => (G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * y S) / y R)) ∧
      Tendsto (fun t => (G.chart γ (G.chartInv γ (P t)),
          fun R => G.chargedLfp γ (G.chartInv γ (P t)) R /
            ∑ S, G.chargedLfp γ (G.chartInv γ (P t)) S)) l (𝓝 (Q, y)) := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hy1
  set Γ : ι → V → ℝ := fun t => G.expectedCharge γ (P t) with hΓdef
  have hMt : Tendsto (fun t => G.meanMatrix (P t)) l (𝓝 (G.meanMatrix Q)) :=
    (continuous_meanMatrix.tendsto Q).comp hP
  have hvr : ∀ i, (G.meanMatrix Q *ᵥ y) i = 1 * y i := fun i => by rw [hMy, one_mul]
  have hΓpos : ∀ᶠ t in l, ∀ R, 0 < Γ t R := hsafe.mono fun t ht =>
    ChargedChartBijection.expectedCharge_pos hγ ht.1 ht.2.2
  -- the direction
  have hdir0 : Tendsto (fun t => (∑ i, Γ t i)⁻¹ • Γ t) l (𝓝 ((∑ i, y i)⁻¹ • y)) := by
    refine hirr.tendsto_inv_sum_smul_of_mulVec_le hy hvr hMt tendsto_const_nhds
      (hΓpos.mono fun t ht i => (ht i).le) (hΓpos.mono fun t ht h0 => ?_) ?_
    · have := ht (Classical.arbitrary V)
      rw [h0] at this
      exact lt_irrefl _ this
    · filter_upwards [hsafe] with t ht i
      have hfix := congrFun (ChargedChartBijection.expectedCharge_eq_affine ht.2.2 γ) i
      have hd : 0 ≤ G.chargePerNode γ (P t) i := by
        rw [chargePerNode_apply]
        exact Finset.sum_nonneg fun p _ => mul_nonneg (ht.1.1 i p) (hγ i p).le
      rw [Pi.add_apply] at hfix
      change (G.meanMatrix (P t) *ᵥ Γ t) i ≤ 1 * Γ t i
      linarith
  have hdir : Tendsto (fun t R => Γ t R / ∑ S, Γ t S) l (𝓝 y) := by
    rw [hy1, inv_one, one_smul] at hdir0
    refine hdir0.congr fun t => ?_
    funext R
    simp [div_eq_inv_mul]
  -- divergence
  obtain ⟨u, hu, huM⟩ := Matrix.exists_left_pos_eigenvector hirr hy hvr
  have hdiv : Tendsto (fun t => ∑ S, Γ t S) l atTop :=
    tendsto_sum_expectedCharge_atTop hγ hQ hu (fun S => by rw [huM S, one_mul]) hP
      (hsafe.mono fun t ht => ⟨ht.1, ht.2.2⟩)
  -- the read-off share vectors
  have hm : ∀ᶠ t in l, ∀ R (p : G.Production R), G.chartInv γ (P t) R p / G.n R =
      P t R p * G.prodChargeFun γ (Γ t) R p / Γ t R := by
    refine Eventually.of_forall fun t R p => ?_
    have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    rw [chartInv_apply]
    change (G.n R : ℝ) * P t R p * G.prodChargeFun γ (Γ t) R p / Γ t R / G.n R = _
    field_simp
  have hres := tendsto_div_n_mul_direction hP hdir hdiv hΓpos hm
  refine ⟨tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_, ?_⟩
  · have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (G.n_ne_zero R)
    have h := ((hres R p).const_mul (G.n R : ℝ)).div (tendsto_pi_nhds.1 hdir R) (hy R).ne'
    have heq : ∀ᶠ t in l, (G.n R : ℝ) * (G.chartInv γ (P t) R p / G.n R *
        (Γ t R / ∑ S, Γ t S)) / (Γ t R / ∑ S, Γ t S) = G.chartInv γ (P t) R p := by
      filter_upwards [hΓpos] with t ht
      have hsum : 0 < ∑ S, Γ t S := Finset.sum_pos (fun S _ => ht S) ⟨R, Finset.mem_univ R⟩
      have hR : Γ t R / ∑ S, Γ t S ≠ 0 := (div_pos (ht R) hsum).ne'
      have hΓR : Γ t R ≠ 0 := (ht R).ne'
      field_simp
    convert h.congr' heq using 2
    ring
  · refine (hP.congr' ?_).prodMk_nhds (hdir.congr' ?_)
    · filter_upwards [hsafe] with t ht
      exact (ChargedChartBijection.chart_chartInv hγ ht.1 ht.2.1 ht.2.2).symm
    · filter_upwards [hsafe] with t ht
      rw [CrossAgreement.chargedLfp_chartInv hprod hγ ht.1 ht.2.1 ht.2.2]

end Divergence

section SizeTilt

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The size transform of a finishing law tends to one from below.** At proper, strictly
positive rows whose mean matrix has spectral radius at most one, on a productive skeleton,
`Z^x_R → 1` as `x ↑ 1`, by dominated convergence against the derivation masses. -/
theorem tendsto_toReal_sizeTransform_nhdsLT_one (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) (R : V) :
    Tendsto (fun x => (BranchingGap.sizeTransform G Q x R).toReal) (𝓝[<] 1) (𝓝 1) := by
  have hnn : ∀ τ : G.Derivation R, 0 ≤ τ.prob Q := fun τ => Derivation.prob_nonneg hQ.1 τ
  have hform : ∀ x : ℝ, 0 ≤ x → (BranchingGap.sizeTransform G Q x R).toReal =
      ∑' τ : G.Derivation R, x ^ DerivationLaw.nodeCount τ * τ.prob Q := by
    intro x hx
    rw [BranchingGap.sizeTransform, ENNReal.tsum_toReal_eq fun τ =>
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top]
    refine tsum_congr fun τ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx,
      ENNReal.toReal_ofReal (hnn τ)]
  have hone := sizeTransform_one_eq_one_of_realRadius_le_one hprod hQ hpos hρ R
  have h1 : ∑' τ : G.Derivation R, τ.prob Q = 1 := by
    have := hform 1 zero_le_one
    rw [hone, ENNReal.toReal_one] at this
    simpa using this.symm
  have hsum : Summable fun τ : G.Derivation R => τ.prob Q := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h1
    exact zero_ne_one h1
  have hlim : Tendsto (fun x => ∑' τ : G.Derivation R, x ^ DerivationLaw.nodeCount τ * τ.prob Q)
      (𝓝[<] 1) (𝓝 (∑' τ : G.Derivation R, τ.prob Q)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun τ => ?_) ?_
    · have h := ((continuous_pow (DerivationLaw.nodeCount τ)).tendsto (1 : ℝ)).mul_const
        (τ.prob Q)
      rw [one_pow, one_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx τ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) (hnn τ))]
      exact mul_le_of_le_one_left (hnn τ) (pow_le_one₀ hx.1.le hx.2.le)
  rw [h1] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  exact (hform x hx.1.le).symm

/-- **The size tilt of a finishing law tends to the law from below.** At proper, strictly positive
rows whose mean matrix has spectral radius at most one, on a productive skeleton,
the size-tilt rows `sizeTiltRows Q x` converge to `Q` as `x ↑ 1`. -/
theorem tendsto_sizeTiltRows_nhdsLT_one (hprod : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : (G.meanMatrix Q).realRadius ≤ 1) :
    Tendsto (G.sizeTiltRows Q) (𝓝[<] 1) (𝓝 Q) := by
  have hZ := tendsto_toReal_sizeTransform_nhdsLT_one hprod hQ hpos hρ
  refine tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => ?_
  have hx : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h := ((tendsto_const_nhds (x := Q R p)).mul hx).mul
    (tendsto_finsetProd Finset.univ fun S _ => (hZ S).pow (G.mult R p S)) |>.div (hZ R)
    one_ne_zero
  simp only [one_pow, Finset.prod_const_one, mul_one, div_one] at h
  exact h.congr fun x => rfl

end SizeTilt

end Skeleton

end PricedGrammars
