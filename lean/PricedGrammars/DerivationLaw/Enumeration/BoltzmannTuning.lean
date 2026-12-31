/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SizeSeriesCalculus
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import PricedGrammars.DerivationLaw.BranchingProcess.HelperCountReach
import PricedGrammars.DerivationLaw.Census.ComponentStrataTransfer
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Tuning the Boltzmann parameter

Let `n̄(x)` be the expected size of the Boltzmann law at parameter `x` from the start `s` of a
grammar (the size tilt of the unit rows), and `ρ` the singular point of the counting series from
`s`. This file describes the shape of `n̄` on `(0, ρ)`, its behaviour at both ends, and what happens
at the singular point itself, and deduces that, unless every derivation from `s` has one size, the
tuned Boltzmann parameter, whose Boltzmann law has the expected size of the equal-share pricing at
the unit charge, exists and is unique, and that the law it names is priced by a share vector.

* `n̄` is finite and continuous on `(0, ρ)`, strictly increasing unless every derivation from `s`
  has one size, tends to the least realised size as `x → 0`, and to the largest one as `x → ∞`
  when `ρ = ∞`.
* At a finite singular point `ρ` the expected size `n̄` is unbounded on `(0, ρ)`: were it bounded,
  the counting series and the size-weighted series would converge at `ρ`, and where the counting
  series converges at `ρ`, `n̄(ρ) = ∞`.
* Past the singular point no probability law gives derivations masses proportional to `x^{|τ|}`,
  and at a finite singular point no pricing output does.

## Main results

* `Skeleton.tendsto_tsum_mul_ofReal_pow_nhdsLT` — a series `Σ_i c_i·y^{n_i}` with finite
  coefficients is continuous from the left in `[0, ∞]` (monotone convergence).
* `Skeleton.strictMonoOn_sizeTiltExpectedSize_unitCharge`,
  `Skeleton.continuousOn_sizeTiltExpectedSize_unitCharge`,
  `Skeleton.tendsto_sizeTiltExpectedSize_unitCharge_zero`,
  `Skeleton.tendsto_sizeTiltExpectedSize_unitCharge_atTop` — the shape of `n̄`.
* `Skeleton.sizeTransform_unitCharge_ne_top_of_bdd` — a bounded expected size below a finite
  singular point keeps the counting series finite there (a Markov bound).
* `Skeleton.sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq`,
  `Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top` — at a finite singular point `ρ`: where the
  counting series converges at `ρ`, `n̄(ρ) = ∞`; and `n̄` is unbounded on `(0, ρ)`.
* `Skeleton.existsUnique_boltzmannTarget` — outside the one-size case the tuning equation has
  exactly one solution in `(0, ρ]`.
* `Skeleton.sizeTiltRows_unitCharge_eq_of_subsingleton` — in the one-size case the Boltzmann
  rows do not depend on the parameter.
* `Skeleton.sizeTiltRows_sizeTiltRows_unitCharge` — the size tilt of the Boltzmann law at `x` by `y`
  is the Boltzmann law at `x·y`, for positive `x` and `y` where the counting series is finite at `x`
  and at `x·y` at every rule.
* `Skeleton.tendsto_sizeTiltExpectedSize_nhdsLT` — the expected size of the size tilt is
  continuous from the left where the transform is finite.
* `Skeleton.eq_boltzmannParameter_iff`, `Skeleton.sizeTiltRows_boltzmannParameter_safe`,
  `Skeleton.isShareVector_boltzmannShares`, `Skeleton.chart_unitCharge_boltzmannShares`
  — the parameter rule: outside the one-size case the tuned parameter is the unique solution of the
  tuning equation, and the law it names is safe and priced at the unit charge by the Boltzmann
  share vector.
* `Skeleton.sizeTransform_const_one_eq_unitCharge`,
  `Skeleton.chartInv_namedRows_const` — the Boltzmann law as the named-law
  import of the constant weight, priced below the singular point by the share vector the chart
  reads off it.
* `Skeleton.not_exists_pmf_eq_mul_pow_of_sizeWall_lt`,
  `Skeleton.not_exists_prob_pricingOutput_eq_mul_pow_of_wall` — past the singular point no law is
  proportional to `x^{|τ|}`; at a finite singular point no pricing output is proportional to
  `ρ^{|τ|}`.
* `Skeleton.sizeTransform_const_one_eq_unitCharge_of_pos`,
  `Skeleton.sizeTiltRows_sizeTiltRows_unitCharge_of_lt_sizeWall` — the size transform of the
  constant weight at a positive parameter, and the composition of size tilts of the unit charge
  below the radius of convergence.

## Modeling decisions

* **Expected sizes in `[0, ∞]`.** `n̄` is the `sizeTiltExpectedSize` of the unit rows,
  read in `[0, ∞]`; its junk value `0` past the singular point is never read below it.
* **The singular point as a real.** Statements at a finite singular point take a real `ρ` with
  `sizeWall unitCharge s = ENNReal.ofReal ρ`.

## Scope

The grammar is productive throughout. The statements on the expected size at a finite singular point
and on the tuning equation do not ask that it be preconditioned: the derivations from `s` are those
of the grammar preconditioned at `s`. The statements on the Boltzmann rows take a grammar
preconditioned at `s`, save `Skeleton.sizeTiltRows_sizeTiltRows_unitCharge`, which asks instead that
the counting series be finite at `x` and at `x·y` at every rule.

## Tags

Boltzmann sampler, tuning, singular point, expected size, intermediate value theorem
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Left continuity of series with nonnegative coefficients -/

/-- **Monotone convergence at a point from the left**: a series `Σ_i c_i·y^{n_i}` with finite
coefficients, read in `[0, ∞]`, tends to its value at `ρ` as `y → ρ⁻`. -/
theorem tendsto_tsum_mul_ofReal_pow_nhdsLT {ι : Type*} (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤)
    (n : ι → ℕ) (ρ : ℝ) :
    Tendsto (fun y : ℝ => ∑' i, c i * ENNReal.ofReal y ^ n i) (𝓝[<] ρ)
      (𝓝 (∑' i, c i * ENNReal.ofReal ρ ^ n i)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rw [ENNReal.tsum_eq_iSup_sum] at ha
    obtain ⟨F, hF⟩ := lt_iSup_iff.1 ha
    have hcont : Continuous fun y : ℝ => ∑ i ∈ F, c i * ENNReal.ofReal y ^ n i :=
      continuous_finsetSum _ fun i _ =>
        (ENNReal.continuous_const_mul (hc i)).comp ((ENNReal.continuous_pow (n i)).comp
          ENNReal.continuous_ofReal)
    have hev : ∀ᶠ y in 𝓝 ρ, a < ∑ i ∈ F, c i * ENNReal.ofReal y ^ n i :=
      (hcont.tendsto ρ).eventually (lt_mem_nhds hF)
    filter_upwards [nhdsWithin_le_nhds hev] with y hy
    exact hy.trans_le (ENNReal.sum_le_tsum F)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hb
    gcongr
    exact le_of_lt hy

/-! ### The expected size below the singular point -/

/-- At a positive parameter below the singular point from `s` the counting series from `s` is a
summable real series. -/
theorem summable_pow_nodeCount_of_lt_sizeWall {s : V} {y : ℝ} (hy : 0 < y)
    (hyw : ENNReal.ofReal y < G.sizeWall G.unitCharge s) :
    Summable fun τ : G.Derivation s => y ^ nodeCount τ :=
  summable_pow_nodeCount hy.le (sizeTransform_ne_top_of_lt_sizeWall hyw)

/-- On a productive grammar, on `(0, ρ)`, `ρ` the singular point of the counting series from `s`,
the Boltzmann expected size from `s` is the real mean size of the derivations from `s`. -/
theorem eqOn_sizeTiltExpectedSize_unitCharge (hG : G.Productive) (s : V) :
    Set.EqOn (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s)
      (fun x => ENNReal.ofReal (Boltzmann.SizeSeries.mean (fun τ : G.Derivation s => nodeCount τ)
          x))
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} := fun _ hx =>
  sizeTiltExpectedSize_unitCharge_eq_ofReal_mean hG hx.1
    (Boltzmann.SizeSeries.summable_moment (fun _ hy hyw => summable_pow_nodeCount_of_lt_sizeWall hy
        hyw)
      hx.1 hx.2 1) (summable_pow_nodeCount_of_lt_sizeWall hx.1 hx.2)

/-- **The expected size is continuous at the positive arguments below the singular point.** Here `G`
is productive, the expected size is that of the Boltzmann law from `s`, and the singular point is
that of the counting series from `s`. -/
theorem continuousOn_sizeTiltExpectedSize_unitCharge (hG : G.Productive) (s : V) :
    ContinuousOn (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} := by
  have := G.nonempty_derivation_of_isProductive (hG s)
  exact (ENNReal.continuous_ofReal.comp_continuousOn (Boltzmann.SizeSeries.continuousOn_mean
    fun _ hy hyw => summable_pow_nodeCount_of_lt_sizeWall hy hyw)).congr
    (eqOn_sizeTiltExpectedSize_unitCharge hG s)

/-- **The expected size is strictly increasing on the positive arguments below the singular point**
unless every derivation from `s` has one size. Here `G` is productive, the expected size is that of
the Boltzmann law from `s`, and the singular point is that of the counting series from `s`. -/
theorem strictMonoOn_sizeTiltExpectedSize_unitCharge (hG : G.Productive) {s : V}
    (hL : ¬ (G.attainableSizes s).Subsingleton) :
    StrictMonoOn (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s)
      {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} := by
  obtain ⟨n₁, ⟨τ₁, h₁⟩, n₂, ⟨τ₂, h₂⟩, hne⟩ := Set.not_subsingleton_iff.1 hL
  have hmono := Boltzmann.SizeSeries.strictMonoOn_mean (a := fun τ : G.Derivation s => nodeCount τ)
    (fun _ hy hyw => summable_pow_nodeCount_of_lt_sizeWall hy hyw) (i := τ₁) (j := τ₂)
    (by simp only [h₁, h₂]; exact hne)
  intro x hx y hy hxy
  rw [eqOn_sizeTiltExpectedSize_unitCharge hG s hx, eqOn_sizeTiltExpectedSize_unitCharge hG s hy]
  have hlt := hmono hx hy hxy
  exact (ENNReal.ofReal_lt_ofReal_iff ((Boltzmann.SizeSeries.mean_nonneg hx.1.le).trans_lt hlt)).2
      hlt

/-- **An upper bound on the sizes bounds the expected size**: if every derivation from `R` has at
most `M` nodes, the Boltzmann expected size at `x` from `R` is at most `M`. -/
theorem sizeTiltExpectedSize_unitCharge_le {x : ℝ} {R : V} {M : ℕ}
    (hM : ∀ τ : G.Derivation R, nodeCount τ ≤ M) :
    G.sizeTiltExpectedSize G.unitCharge x R ≤ M := by
  rw [sizeTiltExpectedSize_unitCharge]
  refine ENNReal.div_le_of_le_mul ?_
  rw [sizeTransform_unitCharge, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun τ => mul_le_mul_left (by exact_mod_cast hM τ) _

/-- **A lower bound on the sizes bounds the expected size from below**, wherever the counting series
is finite. Here `G` is productive, and the expected size is that of the Boltzmann law from `R` at
the parameter `x > 0`. -/
theorem le_sizeTiltExpectedSize_unitCharge (hG : G.Productive) {x : ℝ} (hx : 0 < x) {R : V}
    (hC : sizeTransform G G.unitCharge x R ≠ ⊤) {m : ℕ}
    (hm : ∀ τ : G.Derivation R, m ≤ nodeCount τ) :
    (m : ℝ≥0∞) ≤ G.sizeTiltExpectedSize G.unitCharge x R := by
  rw [sizeTiltExpectedSize_unitCharge, ENNReal.le_div_iff_mul_le
    (Or.inl (sizeTransform_unitCharge_ne_zero hG hx R)) (Or.inl hC), sizeTransform_unitCharge,
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun τ => mul_le_mul_left (by exact_mod_cast hm τ) _

/-- At a positive parameter below the singular point the size-weighted counting series from `s` is
finite. -/
theorem tsum_nodeCount_mul_ofReal_pow_ne_top {s : V} {y : ℝ} (hy : 0 < y)
    (hyw : ENNReal.ofReal y < G.sizeWall G.unitCharge s) :
    ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal y ^ nodeCount τ ≠ ⊤ := by
  have h1 := Boltzmann.SizeSeries.summable_moment (a := fun τ : G.Derivation s => nodeCount τ)
    (fun _ hy hyw => summable_pow_nodeCount_of_lt_sizeWall hy hyw) hy hyw 1
  have hnum : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal y ^ nodeCount τ
      = ENNReal.ofReal (∑' τ : G.Derivation s, (nodeCount τ : ℝ) ^ 1 * y ^ nodeCount τ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun τ => by positivity) h1]
    refine tsum_congr fun τ => ?_
    rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hy.le]
  rw [hnum]
  exact ENNReal.ofReal_ne_top

/-- **As `x → 0` the expected size tends to the least realised size.** Here `G` is productive, the
expected size is that of the Boltzmann law from `s` at the parameter `x`, and the sizes are those of
the derivations from `s`. -/
theorem tendsto_sizeTiltExpectedSize_unitCharge_zero (hG : G.Productive) (s : V) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s) (𝓝[>] (0 : ℝ))
      (𝓝 ((sInf (G.attainableSizes s) : ℕ) : ℝ≥0∞)) := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
  set m := sInf (G.attainableSizes s) with hmdef
  obtain ⟨τm, hτm⟩ := Nat.sInf_mem (s := G.attainableSizes s) ⟨_, τ₀, rfl⟩
  have hm : ∀ τ : G.Derivation s, m ≤ nodeCount τ := fun τ => Nat.sInf_le ⟨τ, rfl⟩
  obtain ⟨x₁, hx₁0, hx₁pos, hx₁w⟩ :=
    ENNReal.lt_iff_exists_real_btwn.1 (sizeWall_unitCharge_pos (G := G) s)
  have hx₁ : 0 < x₁ := ENNReal.ofReal_pos.1 hx₁pos
  set X₁ := ENNReal.ofReal x₁ with hX₁
  set K : ℝ≥0∞ := ∑' τ : G.Derivation s, ((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ (nodeCount τ - m)
    with hKdef
  have hK : K ≠ ⊤ := by
    have hle : X₁ ^ m * K ≤ ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * X₁ ^ nodeCount τ := by
      rw [hKdef, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      calc X₁ ^ m * (((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ (nodeCount τ - m))
          = ((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ (m + (nodeCount τ - m)) := by ring
        _ = ((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ nodeCount τ := by
          rw [Nat.add_sub_cancel' (hm τ)]
        _ ≤ (nodeCount τ : ℝ≥0∞) * X₁ ^ nodeCount τ := by
          gcongr
          exact_mod_cast Nat.sub_le _ _
    have hfin := (tsum_nodeCount_mul_ofReal_pow_ne_top hx₁ hx₁w)
    intro hKtop
    rw [hKtop, ENNReal.mul_top (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx₁).ne')] at hle
    exact hfin (top_le_iff.1 hle)
  have hup : ∀ y : ℝ, 0 < y → y ≤ x₁ →
      G.sizeTiltExpectedSize G.unitCharge y s ≤ m + ENNReal.ofReal (y / x₁) * K := by
    intro y hy hyx
    set Y := ENNReal.ofReal y with hY
    have hyw : ENNReal.ofReal y < G.sizeWall G.unitCharge s :=
      (ENNReal.ofReal_le_ofReal hyx).trans_lt hx₁w
    have hC := sizeTransform_ne_top_of_lt_sizeWall hyw
    have hpow : ∀ k : ℕ, (k : ℝ≥0∞) * Y ^ k ≤ ENNReal.ofReal (y / x₁) * ((k : ℝ≥0∞) * X₁ ^ k) := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hreal : y ^ k ≤ (y / x₁) * x₁ ^ k := by
          have h1 : y ^ (k - 1) ≤ x₁ ^ (k - 1) := pow_le_pow_left₀ hy.le hyx _
          calc y ^ k = y * y ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
            _ ≤ y * x₁ ^ (k - 1) := mul_le_mul_of_nonneg_left h1 hy.le
            _ = (y / x₁) * x₁ ^ k := by
              rw [div_mul_eq_mul_div, eq_div_iff hx₁.ne', mul_assoc, ← pow_succ,
                Nat.sub_add_cancel hk]
        have hY' : Y ^ k ≤ ENNReal.ofReal (y / x₁) * X₁ ^ k := by
          rw [hY, hX₁, ← ENNReal.ofReal_pow hy.le, ← ENNReal.ofReal_pow hx₁.le,
            ← ENNReal.ofReal_mul (div_nonneg hy.le hx₁.le)]
          exact ENNReal.ofReal_le_ofReal hreal
        calc (k : ℝ≥0∞) * Y ^ k ≤ (k : ℝ≥0∞) * (ENNReal.ofReal (y / x₁) * X₁ ^ k) := by gcongr
          _ = ENNReal.ofReal (y / x₁) * ((k : ℝ≥0∞) * X₁ ^ k) := by ring
    have hterm : ∀ τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ
        ≤ (m : ℝ≥0∞) * Y ^ nodeCount τ
          + Y ^ m * (ENNReal.ofReal (y / x₁)
            * (((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ (nodeCount τ - m))) := by
      intro τ
      have hsplit : nodeCount τ = m + (nodeCount τ - m) := (Nat.add_sub_cancel' (hm τ)).symm
      calc (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ
          = (m : ℝ≥0∞) * Y ^ nodeCount τ
            + Y ^ m * (((nodeCount τ - m : ℕ) : ℝ≥0∞) * Y ^ (nodeCount τ - m)) := by
            conv_lhs => rw [hsplit]
            rw [Nat.cast_add, add_mul, ← hsplit]
            congr 1
            rw [hsplit, pow_add, Nat.add_sub_cancel_left]
            ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl (hpow _))
    have hC0 : Y ^ m ≤ sizeTransform G G.unitCharge y s := by
      have hτm' : nodeCount τm = m := hτm
      rw [sizeTransform_unitCharge, ← hτm']
      exact ENNReal.le_tsum τm
    rw [sizeTiltExpectedSize_unitCharge]
    refine ENNReal.div_le_of_le_mul ?_
    calc ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal y ^ nodeCount τ
        ≤ ∑' τ : G.Derivation s, ((m : ℝ≥0∞) * Y ^ nodeCount τ
          + Y ^ m * (ENNReal.ofReal (y / x₁)
            * (((nodeCount τ - m : ℕ) : ℝ≥0∞) * X₁ ^ (nodeCount τ - m)))) :=
          ENNReal.tsum_le_tsum hterm
      _ = (m : ℝ≥0∞) * sizeTransform G G.unitCharge y s
          + Y ^ m * (ENNReal.ofReal (y / x₁) * K) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left, sizeTransform_unitCharge]
      _ ≤ (m : ℝ≥0∞) * sizeTransform G G.unitCharge y s
          + sizeTransform G G.unitCharge y s * (ENNReal.ofReal (y / x₁) * K) := by gcongr
      _ = (m + ENNReal.ofReal (y / x₁) * K) * sizeTransform G G.unitCharge y s := by ring
  have hlow : ∀ y : ℝ, 0 < y → y ≤ x₁ → (m : ℝ≥0∞) ≤ G.sizeTiltExpectedSize G.unitCharge y s :=
    fun y hy hyx => le_sizeTiltExpectedSize_unitCharge hG hy
      (sizeTransform_ne_top_of_lt_sizeWall ((ENNReal.ofReal_le_ofReal hyx).trans_lt hx₁w)) hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h := fun y : ℝ => (m : ℝ≥0∞) + ENNReal.ofReal (y / x₁) * K) tendsto_const_nhds ?_ ?_ ?_
  · have hlim : Tendsto (fun y : ℝ => (m : ℝ≥0∞) + ENNReal.ofReal (y / x₁) * K) (𝓝[>] 0)
        (𝓝 ((m : ℝ≥0∞) + ENNReal.ofReal (0 / x₁) * K)) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hK))
      exact ((ENNReal.continuous_ofReal.comp (continuous_id.div_const x₁)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa using hlim
  · filter_upwards [Ioo_mem_nhdsGT hx₁] with y hy using hlow y hy.1 hy.2.le
  · filter_upwards [Ioo_mem_nhdsGT hx₁] with y hy using hup y hy.1 hy.2.le


/-! ### At the singular point -/

/-- **The expected size is continuous from the left at a point where the counting series is
finite.** Here `G` is productive, the point is `ρ > 0`, the expected size is that of the Boltzmann
law from `s`, and the counting series is that from `s`. -/
theorem tendsto_sizeTiltExpectedSize_unitCharge_nhdsLT (hG : G.Productive) {s : V} {ρ : ℝ}
    (hρ : 0 < ρ) (hC : sizeTransform G G.unitCharge ρ s ≠ ⊤) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s) (𝓝[<] ρ)
      (𝓝 (G.sizeTiltExpectedSize G.unitCharge ρ s)) := by
  simp_rw [sizeTiltExpectedSize_unitCharge]
  have hD := tendsto_tsum_mul_ofReal_pow_nhdsLT
    (fun τ : G.Derivation s => (nodeCount τ : ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top _)
    (fun τ => nodeCount τ) ρ
  have hCt := tendsto_tsum_mul_ofReal_pow_nhdsLT (fun _ : G.Derivation s => (1 : ℝ≥0∞))
    (fun _ => ENNReal.one_ne_top) (fun τ => nodeCount τ) ρ
  simp only [one_mul, ← sizeTransform_unitCharge] at hCt
  exact ENNReal.Tendsto.div hD (Or.inr (sizeTransform_unitCharge_ne_zero hG hρ s)) hCt
    (Or.inl hC)

/-- **A bounded expected size keeps the counting series finite at the singular point** (a Markov
bound): if the counting series from `s` is finite on `(0, ρ)` and the Boltzmann expected size from
`s` is at most a finite `B` there, then more than half of the counting series comes from the
finitely many derivations of size below `4B + 4`, so the counting series stays bounded up to `ρ`.
Here `G` is productive and `ρ > 0`. -/
theorem sizeTransform_unitCharge_ne_top_of_bdd (hG : G.Productive) {s : V} {ρ : ℝ} (hρ : 0 < ρ)
    (hfin : ∀ y : ℝ, 0 < y → y < ρ → sizeTransform G G.unitCharge y s ≠ ⊤) {B : ℝ≥0∞}
    (hB : B ≠ ⊤) (hE : ∀ y : ℝ, 0 < y → y < ρ → G.sizeTiltExpectedSize G.unitCharge y s ≤ B) :
    sizeTransform G G.unitCharge ρ s ≠ ⊤ := by
  classical
  have hB₁ : B + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hB, ENNReal.one_ne_top⟩
  have hB₁0 : B + 1 ≠ 0 := by simp
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (r := 2 * (B + 1))
    (ENNReal.mul_ne_top (by norm_num) hB₁)
  set P := ENNReal.ofReal ρ with hP
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, g = fun n => if n < N then P ^ n else 0 := ⟨_, rfl⟩
  set A : ℝ≥0∞ := ∑' τ : G.Derivation s, g (nodeCount τ) with hAdef
  have hA : A ≠ ⊤ := by
    rw [hAdef, RigidDiscoveryExponent.tsum_of_nodeCount G s g,
      tsum_eq_sum (s := Finset.range N) (fun n hn => by
        rw [Finset.mem_range, not_lt] at hn
        simp [hg, not_lt.2 hn])]
    exact ENNReal.sum_ne_top.2 fun n _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by
      rw [hg]
      dsimp only
      split_ifs
      · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top)
  have hbound : ∀ y : ℝ, 0 < y → y < ρ → sizeTransform G G.unitCharge y s ≤ 2 * A := by
    intro y hy hyρ
    set Y := ENNReal.ofReal y with hY
    have hCy : sizeTransform G G.unitCharge y s ≠ ⊤ := hfin y hy hyρ
    have hCy0 : sizeTransform G G.unitCharge y s ≠ 0 := sizeTransform_unitCharge_ne_zero hG hy s
    set small : ℝ≥0∞ := ∑' τ : G.Derivation s,
      (if nodeCount τ < N then Y ^ nodeCount τ else 0) with hsmall
    set big : ℝ≥0∞ := ∑' τ : G.Derivation s,
      (if nodeCount τ < N then 0 else Y ^ nodeCount τ) with hbig
    have hsplit : sizeTransform G G.unitCharge y s = small + big := by
      rw [hsmall, hbig, ← ENNReal.tsum_add, sizeTransform_unitCharge]
      refine tsum_congr fun τ => ?_
      split_ifs <;> simp [hY]
    have hsm : small ≤ A := ENNReal.tsum_le_tsum fun τ => by
      rw [hg]
      simp only
      split_ifs
      · exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hyρ.le) _
      · exact le_rfl
    have hD : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ
        ≤ (B + 1) * sizeTransform G G.unitCharge y s := by
      have h := hE y hy hyρ
      rw [sizeTiltExpectedSize_unitCharge] at h
      calc ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ
          = (∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ)
              / sizeTransform G G.unitCharge y s * sizeTransform G G.unitCharge y s :=
            (ENNReal.div_mul_cancel hCy0 hCy).symm
        _ ≤ B * sizeTransform G G.unitCharge y s := mul_le_mul_left h _
        _ ≤ (B + 1) * sizeTransform G G.unitCharge y s := mul_le_mul_left le_self_add _
    have hbig2 : (B + 1) * (2 * big) ≤ (B + 1) * sizeTransform G G.unitCharge y s := by
      calc (B + 1) * (2 * big)
          = ∑' τ : G.Derivation s,
              (2 * (B + 1)) * (if nodeCount τ < N then 0 else Y ^ nodeCount τ) := by
            rw [hbig, ENNReal.tsum_mul_left]
            ring
        _ ≤ ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ :=
            ENNReal.tsum_le_tsum fun τ => by
              split_ifs with h
              · simp
              · exact mul_le_mul_left (hN.le.trans (by exact_mod_cast not_lt.1 h)) _
        _ ≤ (B + 1) * sizeTransform G G.unitCharge y s := hD
    have hbig' : 2 * big ≤ sizeTransform G G.unitCharge y s :=
      (ENNReal.mul_le_mul_iff_right hB₁0 hB₁).1 hbig2
    have h2 : sizeTransform G G.unitCharge y s + sizeTransform G G.unitCharge y s
        ≤ 2 * A + sizeTransform G G.unitCharge y s := by
      calc sizeTransform G G.unitCharge y s + sizeTransform G G.unitCharge y s
          = 2 * small + 2 * big := by rw [← two_mul, hsplit, mul_add]
        _ ≤ 2 * A + sizeTransform G G.unitCharge y s := add_le_add (by gcongr) hbig'
    exact (ENNReal.add_le_add_iff_right hCy).1 h2
  have hlim := tendsto_tsum_mul_ofReal_pow_nhdsLT (fun _ : G.Derivation s => (1 : ℝ≥0∞))
    (fun _ => ENNReal.one_ne_top) (fun τ => nodeCount τ) ρ
  simp only [one_mul, ← sizeTransform_unitCharge] at hlim
  have hle : sizeTransform G G.unitCharge ρ s ≤ 2 * A := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hρ] with y hy using hbound y hy.1 hy.2
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) hA) hle

/-- **A bounded expected size bounds the size-weighted series at the singular point.** Here `G` is
productive, `ρ > 0`, and on `(0, ρ)` the counting series from `s` is finite and the Boltzmann
expected size from `s` is at most `B`; the bound is `B` times the counting series at `ρ`. -/
theorem tsum_nodeCount_mul_ofReal_pow_le_of_bdd (hG : G.Productive) {s : V} {ρ : ℝ}
    (hρ : 0 < ρ) (hfin : ∀ y : ℝ, 0 < y → y < ρ → sizeTransform G G.unitCharge y s ≠ ⊤)
    {B : ℝ≥0∞} (hE : ∀ y : ℝ, 0 < y → y < ρ → G.sizeTiltExpectedSize G.unitCharge y s ≤ B) :
    ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ nodeCount τ
      ≤ B * sizeTransform G G.unitCharge ρ s := by
  have hlim := tendsto_tsum_mul_ofReal_pow_nhdsLT
    (fun τ : G.Derivation s => (nodeCount τ : ℝ≥0∞)) (fun _ => ENNReal.natCast_ne_top _)
    (fun τ => nodeCount τ) ρ
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hρ] with y hy
  have h := hE y hy.1 hy.2
  rw [sizeTiltExpectedSize_unitCharge] at h
  calc ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal y ^ nodeCount τ
      = (∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal y ^ nodeCount τ)
          / sizeTransform G G.unitCharge y s * sizeTransform G G.unitCharge y s :=
        (ENNReal.div_mul_cancel (sizeTransform_unitCharge_ne_zero hG hy.1 s)
          (hfin y hy.1 hy.2)).symm
    _ ≤ B * sizeTransform G G.unitCharge y s := mul_le_mul_left h _
    _ ≤ B * sizeTransform G G.unitCharge ρ s := by
      gcongr
      exact sizeTransform_mono G _ hy.2.le s

/-- **As `x → ∞` at an infinite singular point the expected size tends to the largest realised
size.** Here `G` is productive, the expected size is that of the Boltzmann law from `s` at the
parameter `x`, the singular point is that of the counting series from `s`, and the sizes are those
of the derivations from `s`. -/
theorem tendsto_sizeTiltExpectedSize_unitCharge_atTop (hG : G.Productive) {s : V}
    (h : G.sizeWall G.unitCharge s = ⊤) :
    Tendsto (fun x : ℝ => G.sizeTiltExpectedSize G.unitCharge x s) atTop
      (𝓝 ((sSup (G.attainableSizes s) : ℕ) : ℝ≥0∞)) := by
  have hfinW := finite_derivation_of_sizeWall_eq_top h
  have := Fintype.ofFinite (G.Derivation s)
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
  have hbdd : BddAbove (G.attainableSizes s) :=
    ⟨Finset.univ.sup fun τ : G.Derivation s => nodeCount τ, fun n ⟨τ, hτ⟩ =>
      hτ ▸ Finset.le_sup (f := fun τ : G.Derivation s => nodeCount τ) (Finset.mem_univ τ)⟩
  set M := sSup (G.attainableSizes s) with hMdef
  obtain ⟨τM, hτM⟩ := Nat.sSup_mem (s := G.attainableSizes s) ⟨_, τ₀, rfl⟩ hbdd
  have hτM' : nodeCount τM = M := hτM
  have hM : ∀ τ : G.Derivation s, nodeCount τ ≤ M := fun τ => le_csSup hbdd ⟨τ, rfl⟩
  set K : ℝ≥0∞ := ∑' τ : G.Derivation s, ((M - nodeCount τ : ℕ) : ℝ≥0∞) with hKdef
  have hK : K ≠ ⊤ := by
    rw [hKdef, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.natCast_ne_top _
  have hCfin : ∀ y : ℝ, sizeTransform G G.unitCharge y s ≠ ⊤ := fun y => by
    rw [sizeTransform_unitCharge, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun τ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hlow : ∀ y : ℝ, 1 ≤ y →
      (M : ℝ≥0∞) - K / ENNReal.ofReal y ≤ G.sizeTiltExpectedSize G.unitCharge y s := by
    intro y hy
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    set Y := ENNReal.ofReal y with hY
    have hY0 : Y ≠ 0 := (ENNReal.ofReal_pos.2 hy0).ne'
    have hY1 : 1 ≤ Y := by rw [hY, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hy
    have hC0 := sizeTransform_unitCharge_ne_zero hG hy0 s
    have hCt := hCfin y
    set D := ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * Y ^ nodeCount τ with hDdef
    set Rm := ∑' τ : G.Derivation s, ((M - nodeCount τ : ℕ) : ℝ≥0∞) * Y ^ nodeCount τ
      with hRdef
    have hMC : (M : ℝ≥0∞) * sizeTransform G G.unitCharge y s = D + Rm := by
      rw [hDdef, hRdef, ← ENNReal.tsum_add, sizeTransform_unitCharge, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun τ => ?_
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (hM τ)]
    have hYM : Y ^ M ≤ sizeTransform G G.unitCharge y s := by
      rw [sizeTransform_unitCharge, ← hτM']
      exact ENNReal.le_tsum τM
    have hRY : Rm * Y ≤ K * sizeTransform G G.unitCharge y s := by
      rw [hRdef, hKdef, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun τ => ?_
      rcases (hM τ).lt_or_eq with hlt | heq
      · calc ((M - nodeCount τ : ℕ) : ℝ≥0∞) * Y ^ nodeCount τ * Y
            = ((M - nodeCount τ : ℕ) : ℝ≥0∞) * Y ^ (nodeCount τ + 1) := by ring
          _ ≤ ((M - nodeCount τ : ℕ) : ℝ≥0∞) * Y ^ M := by
            gcongr
            exact hlt
          _ ≤ ((M - nodeCount τ : ℕ) : ℝ≥0∞) * sizeTransform G G.unitCharge y s := by gcongr
      · simp [heq]
    have hR : Rm ≤ K * sizeTransform G G.unitCharge y s / Y :=
      (ENNReal.le_div_iff_mul_le (Or.inl hY0) (Or.inl ENNReal.ofReal_ne_top)).2 hRY
    rw [tsub_le_iff_right]
    refine (ENNReal.mul_le_mul_iff_left hC0 hCt).1 ?_
    rw [hMC, add_mul, sizeTiltExpectedSize_unitCharge, ← hDdef,
      ENNReal.div_mul_cancel hC0 hCt]
    refine add_le_add le_rfl (hR.trans (le_of_eq ?_))
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  have hup : ∀ y : ℝ, G.sizeTiltExpectedSize G.unitCharge y s ≤ M := fun y =>
    sizeTiltExpectedSize_unitCharge_le hM
  have hKlim : Tendsto (fun y : ℝ => K / ENNReal.ofReal y) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div (tendsto_const_nhds (x := K)) (Or.inr ENNReal.top_ne_zero)
      ENNReal.tendsto_ofReal_atTop (Or.inr hK)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun y : ℝ => (M : ℝ≥0∞) - K / ENNReal.ofReal y) ?_ tendsto_const_nhds ?_ ?_
  · simpa using ENNReal.Tendsto.sub tendsto_const_nhds hKlim (Or.inl (ENNReal.natCast_ne_top M))
  · filter_upwards [eventually_ge_atTop 1] with y hy using hlow y hy
  · exact Eventually.of_forall hup


/-! ### The expected size of a law against the realised sizes -/

/-- **A law giving every derivation positive mass averages strictly above the least size**: at a
proper, strictly positive, subcritical `Q`, when the derivations from `s` have two sizes, the
least realised size is strictly below the expected size `Γ̄^{γ_u}_Q(s)` (the unit-charge expected
charge of `Q`). -/
theorem sInf_attainableSizes_lt_expectedCharge_unitCharge [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hL : ¬ (G.attainableSizes s).Subsingleton) :
    ((sInf (G.attainableSizes s) : ℕ) : ℝ≥0∞)
        < ENNReal.ofReal (G.expectedCharge G.unitCharge Q s) := by
  have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hQ hQsub s
  rw [lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hQ hQsub] at hl
  rw [← hl]
  have hmass := tsum_ofReal_prob_eq_one hQ hQsub s
  set m := sInf (G.attainableSizes s) with hmdef
  have hm : ∀ τ : G.Derivation s, m ≤ nodeCount τ := fun τ => Nat.sInf_le ⟨τ, rfl⟩
  obtain ⟨n₁, ⟨τ₁, h₁⟩, n₂, ⟨τ₂, h₂⟩, hne⟩ := Set.not_subsingleton_iff.1 hL
  obtain ⟨τ, hτ⟩ : ∃ τ : G.Derivation s, m < nodeCount τ := by
    by_cases h : nodeCount τ₁ = m
    · refine ⟨τ₂, lt_of_le_of_ne (hm τ₂) fun h' => hne ?_⟩
      rw [← h₁, ← h₂, h, h']
    · exact ⟨τ₁, lt_of_le_of_ne (hm τ₁) (Ne.symm h)⟩
  have hsplit : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q)
      = m + ∑' τ : G.Derivation s,
          ((nodeCount τ - m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) := by
    rw [← mul_one (m : ℝ≥0∞), ← hmass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun τ => ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (hm τ)]
  rw [hsplit]
  refine ENNReal.lt_add_right (ENNReal.natCast_ne_top m)
    (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)))
  exact ENNReal.mul_pos (by exact_mod_cast (Nat.sub_pos_of_lt hτ).ne')
    (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQpos τ)).ne'

/-- **A law giving every derivation positive mass averages strictly below the largest size**, when
the realised sizes are bounded and not all equal. Here the average is the expected charge of the law
`Q` at the unit charge from `s`, the sizes are those of the derivations from `s`, and `Q` is proper,
strictly positive and subcritical. -/
theorem expectedCharge_unitCharge_lt_sSup_attainableSizes [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (hQsub : G.IsSubcriticalLaw Q) {s : V}
    (hbdd : BddAbove (G.attainableSizes s)) (hL : ¬ (G.attainableSizes s).Subsingleton) :
    ENNReal.ofReal (G.expectedCharge G.unitCharge Q s)
        < ((sSup (G.attainableSizes s) : ℕ) : ℝ≥0∞) := by
  have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hQ hQsub s
  rw [lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hQ hQsub] at hl
  rw [← hl]
  have hmass := tsum_ofReal_prob_eq_one hQ hQsub s
  set M := sSup (G.attainableSizes s) with hMdef
  have hM : ∀ τ : G.Derivation s, nodeCount τ ≤ M := fun τ => le_csSup hbdd ⟨τ, rfl⟩
  obtain ⟨n₁, ⟨τ₁, h₁⟩, n₂, ⟨τ₂, h₂⟩, hne⟩ := Set.not_subsingleton_iff.1 hL
  obtain ⟨τ, hτ⟩ : ∃ τ : G.Derivation s, nodeCount τ < M := by
    by_cases h : nodeCount τ₁ = M
    · refine ⟨τ₂, lt_of_le_of_ne (hM τ₂) fun h' => hne ?_⟩
      rw [← h₁, ← h₂, h, h']
    · exact ⟨τ₁, lt_of_le_of_ne (hM τ₁) h⟩
  have hsplit : (M : ℝ≥0∞)
      = ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q)
        + ∑' τ : G.Derivation s,
          ((M - nodeCount τ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) := by
    rw [← ENNReal.tsum_add]
    conv_lhs => rw [← mul_one (M : ℝ≥0∞), ← hmass, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun τ => ?_
    rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (hM τ)]
  conv_rhs => rw [hsplit]
  refine ENNReal.lt_add_right (hl ▸ ENNReal.ofReal_ne_top)
    (ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum τ)))
  exact ENNReal.mul_pos (by exact_mod_cast (Nat.sub_pos_of_lt hτ).ne')
    (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hQpos τ)).ne'

/-! ### Solving for the parameter -/

/-- **The intermediate value step**: when the Boltzmann expected size from `s` is below a target `t`
at one point of `(0, ρ)`, `ρ` the singular point of the counting series from `s`, and above it at
another, exactly one point of `(0, ρ)` has expected size `t`. Here `G` is productive and the
derivations from `s` have at least two sizes. -/
theorem existsUnique_sizeTiltExpectedSize_unitCharge_eq (hG : G.Productive) {s : V}
    (hL : ¬ (G.attainableSizes s).Subsingleton) {t : ℝ≥0∞}
    (ha : ∃ a : ℝ, (0 < a ∧ ENNReal.ofReal a < G.sizeWall G.unitCharge s) ∧
      G.sizeTiltExpectedSize G.unitCharge a s < t)
    (hb : ∃ b : ℝ, (0 < b ∧ ENNReal.ofReal b < G.sizeWall G.unitCharge s) ∧
      t < G.sizeTiltExpectedSize G.unitCharge b s) :
    ∃! x : ℝ, (0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s) ∧
      G.sizeTiltExpectedSize G.unitCharge x s = t := by
  obtain ⟨a, haU, hat⟩ := ha
  obtain ⟨b, hbU, htb⟩ := hb
  have hmono := strictMonoOn_sizeTiltExpectedSize_unitCharge hG hL
  have hab : a ≤ b := by
    by_contra h
    exact absurd (hat.trans htb) (not_lt.2 ((hmono.le_iff_le hbU haU).2 (le_of_lt (not_le.1 h))))
  have hsub : Set.Icc a b ⊆ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s} :=
    (Boltzmann.ordConnected_domain _).out haU hbU
  obtain ⟨x, hx, hxt⟩ := intermediate_value_Icc hab
    ((continuousOn_sizeTiltExpectedSize_unitCharge hG s).mono hsub) ⟨hat.le, htb.le⟩
  exact ⟨x, ⟨hsub hx, hxt⟩, fun y hy => hmono.injOn hy.1 (hsub hx) (hy.2.trans hxt.symm)⟩

/-- Near `0` every positive parameter lies below the singular point of the counting series from `s`.
-/
theorem eventually_mem_domain_nhdsGT (s : V) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y ∧ ENNReal.ofReal y < G.sizeWall G.unitCharge s := by
  have h0 : ENNReal.ofReal 0 < G.sizeWall G.unitCharge s := by
    rw [ENNReal.ofReal_zero]; exact sizeWall_unitCharge_pos s
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((isOpen_lt ENNReal.continuous_ofReal continuous_const).mem_nhds h0)] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- For a target above the least realised size of the derivations from `s` there is a point of
`(0, ρ)`, `ρ` the singular point of the counting series from `s`, whose Boltzmann expected size from
`s` is below the target, on a productive grammar. -/
theorem exists_sizeTiltExpectedSize_unitCharge_lt (hG : G.Productive) {s : V} {t : ℝ≥0∞}
    (ht : ((sInf (G.attainableSizes s) : ℕ) : ℝ≥0∞) < t) :
    ∃ a : ℝ, (0 < a ∧ ENNReal.ofReal a < G.sizeWall G.unitCharge s) ∧
      G.sizeTiltExpectedSize G.unitCharge a s < t :=
  ((eventually_mem_domain_nhdsGT s).and
    ((tendsto_sizeTiltExpectedSize_unitCharge_zero hG s).eventually (gt_mem_nhds ht))).exists

/-- For a target below the supremum over `(0, ρ)` of the Boltzmann expected sizes from `s`, `ρ` the
singular point of the counting series from `s`, the expected size at some point of `(0, ρ)` exceeds
the target. -/
theorem exists_lt_sizeTiltExpectedSize_unitCharge {s : V} {t : ℝ≥0∞}
    (ht : t < ⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
      G.sizeTiltExpectedSize G.unitCharge y s) :
    ∃ b : ℝ, (0 < b ∧ ENNReal.ofReal b < G.sizeWall G.unitCharge s) ∧
      t < G.sizeTiltExpectedSize G.unitCharge b s := by
  obtain ⟨b, hb⟩ := lt_iSup_iff.1 ht
  obtain ⟨hb0, hb'⟩ := lt_iSup_iff.1 hb
  obtain ⟨hbw, hbt⟩ := lt_iSup_iff.1 hb'
  exact ⟨b, ⟨hb0, hbw⟩, hbt⟩

/-- The Boltzmann expected size from `s` at a point of `(0, ρ)`, `ρ` the singular point of the
counting series from `s`, is at most its supremum over `(0, ρ)`. -/
theorem sizeTiltExpectedSize_unitCharge_le_iSup {s : V} {y : ℝ} (hy : 0 < y)
    (hyw : ENNReal.ofReal y < G.sizeWall G.unitCharge s) :
    G.sizeTiltExpectedSize G.unitCharge y s ≤
      ⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
        G.sizeTiltExpectedSize G.unitCharge y s :=
  le_iSup_of_le y (le_iSup_of_le hy (le_iSup_of_le hyw le_rfl))

/-- **Where the counting series converges at a finite singular point, the Boltzmann expected size
there is infinite.** Here `G` is productive; it need not be preconditioned at `s`, since the
derivations from `s` are those of the grammar preconditioned at `s`. -/
theorem sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq (hG : G.Productive) {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ)
    (hC : sizeTransform G G.unitCharge ρ s ≠ ⊤) :
    G.sizeTiltExpectedSize G.unitCharge ρ s = ⊤ := by
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  have hZ : ∀ x : ℝ, sizeTransform (G.precondition s) (G.precondition s).unitCharge x
      (G.reachStart s) = sizeTransform G G.unitCharge x s := fun x => by
    rw [sizeTransform_unitCharge, sizeTransform_unitCharge]
    exact tsum_nodeCount_precondition s fun n => ENNReal.ofReal x ^ n
  have h := sizeTiltExpectedSize_eq_top_of_sizeWall_eq
    (G.productive_precondition s fun R _ => hG R) (G.isPreconditioned_precondition s)
    (Q := (G.precondition s).unitCharge) (fun _ _ => one_pos) hρ
    (by simpa only [sizeWall, hZ] using hW) (by rwa [hZ])
  rw [sizeTiltExpectedSize_unitCharge, hZ,
    tsum_nodeCount_precondition s fun n => (n : ℝ≥0∞) * ENNReal.ofReal ρ ^ n] at h
  rwa [sizeTiltExpectedSize_unitCharge]

/-- **The Boltzmann expected size is unbounded below a finite singular point**: were it bounded, the
counting series and its size-weighted series would converge at the singular point, and the expected
size there would be finite. Here `G` is productive. -/
theorem iSup_sizeTiltExpectedSize_unitCharge_eq_top (hG : G.Productive) {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) :
    (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
      G.sizeTiltExpectedSize G.unitCharge y s) = ⊤ := by
  by_contra hS
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hW ▸ sizeWall_unitCharge_pos s)
  have hlt : ∀ y : ℝ, 0 < y → y < ρ → ENNReal.ofReal y < G.sizeWall G.unitCharge s :=
    fun y _ hyρ => hW ▸ (ENNReal.ofReal_lt_ofReal_iff hρ).2 hyρ
  have hfin : ∀ y : ℝ, 0 < y → y < ρ → sizeTransform G G.unitCharge y s ≠ ⊤ :=
    fun y hy hyρ => sizeTransform_ne_top_of_lt_sizeWall (hlt y hy hyρ)
  have hE : ∀ y : ℝ, 0 < y → y < ρ → G.sizeTiltExpectedSize G.unitCharge y s ≤
      ⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
        G.sizeTiltExpectedSize G.unitCharge y s :=
    fun y hy hyρ => sizeTiltExpectedSize_unitCharge_le_iSup hy (hlt y hy hyρ)
  have hC := sizeTransform_unitCharge_ne_top_of_bdd hG hρ hfin hS hE
  have hD := ne_top_of_le_ne_top (ENNReal.mul_ne_top hS hC)
    (tsum_nodeCount_mul_ofReal_pow_le_of_bdd hG hρ hfin hE)
  refine ENNReal.div_ne_top hD (sizeTransform_unitCharge_ne_zero hG hρ s) ?_
  rw [← sizeTiltExpectedSize_unitCharge]
  exact sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq hG hW hC

/-- At any real `ρ`, the derivative series of the counting series from `s` at `ρ` times `ρ` is the
size-weighted series at `ρ`. -/
theorem tsum_nodeCount_mul_ofReal_pow_pred_mul (s : V) (ρ : ℝ) :
    (∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ (nodeCount τ - 1))
        * ENNReal.ofReal ρ
      = ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ nodeCount τ := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rcases Nat.eq_zero_or_pos (nodeCount τ) with h | h
  · simp [h]
  · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h]


/-! ### The one-size case -/

/-- **One size from the start means one size from every reachable rule**: a derivation from `s`
through `R` can be refilled at `R` with any derivation from `R`, shifting its size by the change of
the refill's size. Here `G` is productive. -/
theorem attainableSizes_subsingleton_of_mem_downClosure [DecidableEq V] (hG : G.Productive)
    {s R : V} (hR : R ∈ Condensation.downClosure G s) (hL : (G.attainableSizes s).Subsingleton) :
    (G.attainableSizes R).Subsingleton := by
  obtain ⟨m₀, hm₀⟩ := occupiedSizes_nonempty
    (fun S => Classical.choice (G.nonempty_derivation_of_isProductive (hG S))) hR
  obtain ⟨a, t, c, hc, -, -, hcut⟩ := exists_cut_const_strataSum_le (Q := G.unitCharge)
    (fun _ _ => one_pos) (le_refl (0 : ℝ)) hm₀
  have hmem : ∀ k ∈ G.attainableSizes R, a + k ∈ G.attainableSizes s := by
    rintro k ⟨τ, hτ⟩
    by_contra hnot
    have h0 := strataSum_eq_zero_of_not_mem_attainableSizes G.unitCharge hnot 0
    have hpos := strataSum_pos_of_derivation G.unitCharge 0 τ hτ
      (by rw [Derivation.prob_unitCharge]; exact one_pos)
    have h1 := hcut k
    rw [h0, nonpos_iff_eq_zero] at h1
    exact (mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne' hpos.ne') h1
  intro k₁ hk₁ k₂ hk₂
  have := hL (hmem k₁ hk₁) (hmem k₂ hk₂)
  omega

/-- **In the one-size case the Boltzmann rows do not depend on the parameter**: when every
derivation from the start has one size, the rows are equal at any two positive parameters. In the
proof every derivation from every rule `R` has one size `m_R`, the counting series is `d_R·x^{m_R}`,
`d_R` the number of derivations from `R`, and the Boltzmann row of a production `p` is
`Π_S d_S^{c_p(S)}/d_R`, `c_p(S)` the number of its references to `S`. Here `G` is productive and
preconditioned at `s`. -/
theorem sizeTiltRows_unitCharge_eq_of_subsingleton (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) (hL : (G.attainableSizes s).Subsingleton) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) : G.sizeTiltRows G.unitCharge x = G.sizeTiltRows G.unitCharge y := by
  classical
  let w : ∀ S, G.Derivation S := fun S =>
    Classical.choice (G.nonempty_derivation_of_isProductive (hG S))
  have hLR : ∀ R, (G.attainableSizes R).Subsingleton := fun R => by
    rcases (G.reach_iff_eq_or_reach).1 (hpre R) with rfl | h
    · exact hL
    · exact attainableSizes_subsingleton_of_mem_downClosure hG
        ((Condensation.mem_downClosure G s R).2 (Or.inr h)) hL
  obtain ⟨m, hm⟩ : ∃ m : V → ℕ, m = fun R => nodeCount (w R) := ⟨_, rfl⟩
  have hall : ∀ R (τ : G.Derivation R), nodeCount τ = m R := fun R τ => by
    rw [hm]
    exact hLR R ⟨τ, rfl⟩ ⟨w R, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : V → ℕ, N = fun R => DerivationSizeCount.exactCount G R (m R) :=
    ⟨_, rfl⟩
  have hNpos : ∀ R, (N R : ℝ) ≠ 0 := fun R => by
    have hfin := Skeleton.finite_fiber_nodeCount G (s := R) (m R)
    have hne : Nonempty {τ : G.Derivation R // nodeCount τ = m R} := ⟨⟨w R, hall R (w R)⟩⟩
    have : 0 < N R := by
      rw [hN]
      exact Nat.card_pos
    exact_mod_cast this.ne'
  have hC : ∀ z : ℝ, 0 < z → ∀ R,
      (sizeTransform G G.unitCharge z R).toReal = (N R : ℝ) * z ^ m R := by
    intro z hz R
    rw [sizeTransform_unitCharge,
      RigidDiscoveryExponent.tsum_of_nodeCount G R (fun n => ENNReal.ofReal z ^ n),
      tsum_eq_single (m R)]
    · rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.le, hN]
      simp
    · intro n hn
      have h0 : DerivationSizeCount.exactCount G R n = 0 := by
        rw [DerivationSizeCount.exactCount, Nat.card_eq_zero]
        exact Or.inl ⟨fun ⟨τ, hτ⟩ => hn (hτ ▸ hall R τ)⟩
      simp [h0]
  have hexp : ∀ R (p : G.Production R), m R = 1 + ∑ S, G.mult R p S * m S := by
    intro R p
    rw [← hall R (Derivation.node p fun S _ => w S), nodeCount_node, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_congr rfl fun i _ => hall S (w S), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hrow : ∀ z : ℝ, 0 < z → ∀ R (p : G.Production R),
      G.sizeTiltRows G.unitCharge z R p = (∏ S, (N S : ℝ) ^ G.mult R p S) / N R := by
    intro z hz R p
    rw [sizeTiltRows_apply]
    simp only [hC z hz]
    have h1 : G.unitCharge R p = 1 := rfl
    have hprod : ∏ S, ((N S : ℝ) * z ^ m S) ^ G.mult R p S
        = (∏ S, (N S : ℝ) ^ G.mult R p S) * z ^ (∑ S, G.mult R p S * m S) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (m S)]
    rw [h1, hprod, hexp R p, pow_add, pow_one]
    have hz0 : z ^ (∑ S, G.mult R p S * m S) ≠ 0 := pow_ne_zero _ hz.ne'
    have hN0 := hNpos R
    field_simp
  funext R p
  rw [hrow x hx R p, hrow y hy R p]

/-! ### The size tilt of a Boltzmann law -/

/-- **The size tilt of the Boltzmann law at `x` by `y` is the Boltzmann law at `x·y`**, wherever the
counting series `𝒞_R` is finite at `x` and at `x·y` at every rule `R`: its transform is
`𝒞_R(xy)/𝒞_R(x)`, and the normalisers cancel. Here `G` is productive and the parameters `x` and `y`
are positive. -/
theorem sizeTiltRows_sizeTiltRows_unitCharge (hG : G.Productive) {x y : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hfx : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤)
    (hfxy : ∀ R, sizeTransform G G.unitCharge (x * y) R ≠ ⊤) :
    G.sizeTiltRows (G.sizeTiltRows G.unitCharge x) y = G.sizeTiltRows G.unitCharge (x * y) := by
  have hne := sizeTransform_unitCharge_ne_zero hG hx
  have hnexy := sizeTransform_unitCharge_ne_zero hG (mul_pos hx hy)
  have hZ : ∀ S, sizeTransform G (G.sizeTiltRows G.unitCharge x) y S
      = sizeTransform G G.unitCharge (x * y) S / sizeTransform G G.unitCharge x S := by
    intro S
    have hCS := ENNReal.toReal_pos (hne S) (hfx S)
    rw [sizeTransform, sizeTransform_unitCharge, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    rw [prob_sizeTiltRows_unitCharge hfx hne, ENNReal.ofReal_div_of_pos hCS,
      ENNReal.ofReal_toReal (hfx S), ENNReal.ofReal_pow hx.le, ENNReal.ofReal_mul hx.le, mul_pow,
      div_eq_mul_inv]
    ring
  have hZr : ∀ S, (sizeTransform G (G.sizeTiltRows G.unitCharge x) y S).toReal
      = (sizeTransform G G.unitCharge (x * y) S).toReal
        / (sizeTransform G G.unitCharge x S).toReal := fun S => by
    rw [hZ, ENNReal.toReal_div]
  have hA : ∀ S, (sizeTransform G G.unitCharge x S).toReal ≠ 0 := fun S =>
    (ENNReal.toReal_pos (hne S) (hfx S)).ne'
  have hB : ∀ S, (sizeTransform G G.unitCharge (x * y) S).toReal ≠ 0 := fun S =>
    (ENNReal.toReal_pos (hnexy S) (hfxy S)).ne'
  funext R p
  rw [sizeTiltRows_apply, sizeTiltRows_apply, sizeTiltRows_apply]
  simp only [hZr]
  have h1 : G.unitCharge R p = 1 := rfl
  rw [h1]
  simp_rw [div_pow]
  rw [Finset.prod_div_distrib]
  have hpA : ∏ S, (sizeTransform G G.unitCharge x S).toReal ^ G.mult R p S ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun S _ => pow_ne_zero _ (hA S)
  have hpB : ∏ S, (sizeTransform G G.unitCharge (x * y) S).toReal ^ G.mult R p S ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun S _ => pow_ne_zero _ (hB S)
  have hAR := hA R
  have hBR := hB R
  field_simp


/-! ### The parameter rule -/

/-- **The equal-share expected size is above the least realised size**: when the derivations from
`s` have two sizes, the least of them is strictly below `Γ̄_{γ_u,𝟙}(s)`, the expected size of the
equal-share pricing at the unit charge. Here `G` is productive. -/
theorem sInf_attainableSizes_lt_chargedLfp (hG : G.Productive)
    {s : V} (hL : ¬ (G.attainableSizes s).Subsingleton) :
    ((sInf (G.attainableSizes s) : ℕ) : ℝ≥0∞) <
      ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) := by
  classical
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG (γ := G.unitCharge)
    (fun _ _ => one_pos) isShareVector_equalShares
  rw [← congrFun (G.expectedCharge_chart hG (γ := G.unitCharge) (fun _ _ => one_pos)
    isShareVector_equalShares) s]
  exact sInf_attainableSizes_lt_expectedCharge_unitCharge hP hpos hsub hL

/-- At a finite singular point of the counting series from `s` not every derivation from `s` has one
size. -/
theorem not_subsingleton_attainableSizes_of_sizeWall_eq {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) : ¬ (G.attainableSizes s).Subsingleton :=
  fun h => by
    have := sizeWall_eq_top_of_subsingleton (G := G) h
    rw [hW] at this
    exact ENNReal.ofReal_ne_top this

/-- **The equal-share expected size is attained once.** When the Boltzmann expected sizes from `s`
below the singular point `ρ` of the counting series from `s` are unbounded, as at every finite
singular point (`Skeleton.iSup_sizeTiltExpectedSize_unitCharge_eq_top`), exactly one `x ∈ (0, ρ)`
has expected size `Γ̄_{γ_u,𝟙}(s)`, the expected size of the equal-share pricing at the unit charge.
Here `G` is productive. -/
theorem existsUnique_sizeTiltExpectedSize_unitCharge_eq_chargedLfp
    (hG : G.Productive) {s : V}
    (hS : (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
        G.sizeTiltExpectedSize G.unitCharge y s) = ⊤) :
    ∃! x : ℝ, 0 < x ∧ ENNReal.ofReal x < G.sizeWall G.unitCharge s ∧
      G.sizeTiltExpectedSize G.unitCharge x s =
        ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) := by
  have hL : ¬ (G.attainableSizes s).Subsingleton := by
    intro h
    obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
    have hall : ∀ τ : G.Derivation s, nodeCount τ ≤ nodeCount τ₀ := fun τ =>
      (h ⟨τ, rfl⟩ ⟨τ₀, rfl⟩).le
    have hle : (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
        G.sizeTiltExpectedSize G.unitCharge y s) ≤ nodeCount τ₀ :=
      iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => sizeTiltExpectedSize_unitCharge_le hall
    rw [hS] at hle
    exact ENNReal.natCast_ne_top _ (top_le_iff.1 hle)
  obtain ⟨x, ⟨hxU, hxt⟩, huniq⟩ := existsUnique_sizeTiltExpectedSize_unitCharge_eq hG hL
    (exists_sizeTiltExpectedSize_unitCharge_lt hG
        (sInf_attainableSizes_lt_chargedLfp hG hL))
    (exists_lt_sizeTiltExpectedSize_unitCharge (by rw [hS]; exact ENNReal.ofReal_lt_top))
  exact ⟨x, ⟨hxU.1, hxU.2, hxt⟩, fun y hy => huniq y ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩⟩

/-- At a finite singular point of the counting series from `s` the Boltzmann expected size from `s`
meets no finite positive target: it is the junk `0` where the counting series diverges there, and
`∞` otherwise. Here `G` is productive. -/
theorem sizeTiltExpectedSize_unitCharge_wall_ne (hG : G.Productive) {s : V} {ρ : ℝ}
    (hW : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ) {t : ℝ≥0∞} (ht0 : t ≠ 0)
    (httop : t ≠ ⊤) : G.sizeTiltExpectedSize G.unitCharge ρ s ≠ t := by
  by_cases hC : sizeTransform G G.unitCharge ρ s = ⊤
  · rw [sizeTiltExpectedSize_of_eq_top hC]
    exact ht0.symm
  · rw [sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq hG hW hC]
    exact httop.symm

/-- **The tuning equation has exactly one solution** unless every derivation from `s` has one size:
exactly one `x ∈ (0, ρ]` has Boltzmann expected size `min(Γ̄_{γ_u,𝟙}(s), sup_{y<ρ} n̄(y))`. There
`ρ` is the singular point of the counting series from `s`, `n̄` the Boltzmann expected size from
`s`, and `Γ̄_{γ_u,𝟙}(s)` the expected size of the equal-share pricing at the unit charge. Here `G`
is productive. -/
theorem existsUnique_boltzmannTarget (hG : G.Productive)
    {s : V} (hL : ¬ (G.attainableSizes s).Subsingleton) :
    ∃! x : ℝ, 0 < x ∧ ENNReal.ofReal x ≤ G.sizeWall G.unitCharge s ∧
      G.sizeTiltExpectedSize G.unitCharge x s = G.boltzmannTargetSize s := by
  classical
  have hmin := sInf_attainableSizes_lt_chargedLfp hG hL
  have hℓ0 : ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) ≠ 0 :=
    (lt_of_le_of_lt zero_le hmin).ne'
  rw [boltzmannTargetSize]
  by_cases hWtop : G.sizeWall G.unitCharge s = ⊤
  · have hfinW := finite_derivation_of_sizeWall_eq_top hWtop
    have := Fintype.ofFinite (G.Derivation s)
    have hbdd : BddAbove (G.attainableSizes s) :=
      ⟨Finset.univ.sup fun τ : G.Derivation s => nodeCount τ, fun n ⟨τ, hτ⟩ =>
        hτ ▸ Finset.le_sup (f := fun τ : G.Derivation s => nodeCount τ) (Finset.mem_univ τ)⟩
    have hM : ∀ τ : G.Derivation s, nodeCount τ ≤ sSup (G.attainableSizes s) :=
      fun τ => le_csSup hbdd ⟨τ, rfl⟩
    obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG (γ := G.unitCharge)
      (fun _ _ => one_pos) isShareVector_equalShares
    have hmax : ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) <
        ((sSup (G.attainableSizes s) : ℕ) : ℝ≥0∞) := by
      rw [← congrFun (G.expectedCharge_chart hG (γ := G.unitCharge) (fun _ _ => one_pos)
        isShareVector_equalShares) s]
      exact expectedCharge_unitCharge_lt_sSup_attainableSizes hP hpos hsub hbdd hL
    have hlt : ∀ y : ℝ, ENNReal.ofReal y < G.sizeWall G.unitCharge s := fun y => by
      rw [hWtop]; exact ENNReal.ofReal_lt_top
    have hSM : (⨆ (y : ℝ) (_ : 0 < y) (_ : ENNReal.ofReal y < G.sizeWall G.unitCharge s),
        G.sizeTiltExpectedSize G.unitCharge y s) = ((sSup (G.attainableSizes s) : ℕ) : ℝ≥0∞) := by
      refine le_antisymm (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ =>
        sizeTiltExpectedSize_unitCharge_le hM) ?_
      refine le_of_tendsto (tendsto_sizeTiltExpectedSize_unitCharge_atTop hG hWtop) ?_
      filter_upwards [eventually_gt_atTop 0] with y hy using
        sizeTiltExpectedSize_unitCharge_le_iSup hy (hlt y)
    rw [min_eq_left (hmax.trans_eq hSM.symm).le]
    obtain ⟨x, ⟨hxU, hxt⟩, huniq⟩ := existsUnique_sizeTiltExpectedSize_unitCharge_eq hG hL
      (exists_sizeTiltExpectedSize_unitCharge_lt hG hmin)
      (exists_lt_sizeTiltExpectedSize_unitCharge (hmax.trans_eq hSM.symm))
    exact ⟨x, ⟨hxU.1, hxU.2.le, hxt⟩, fun y ⟨hy, _, hyt⟩ => huniq y ⟨⟨hy, hlt y⟩, hyt⟩⟩
  · have hW : G.sizeWall G.unitCharge s = ENNReal.ofReal (G.sizeWall G.unitCharge s).toReal :=
      (ENNReal.ofReal_toReal hWtop).symm
    have hρ : 0 < (G.sizeWall G.unitCharge s).toReal :=
      ENNReal.toReal_pos (sizeWall_unitCharge_pos s).ne' hWtop
    have hS := iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW
    rw [hS, min_eq_left le_top]
    obtain ⟨x, hx, huniq⟩ := existsUnique_sizeTiltExpectedSize_unitCharge_eq_chargedLfp hG hS
    refine ⟨x, ⟨hx.1, hx.2.1.le, hx.2.2⟩, fun y ⟨hy, hyW, hyt⟩ => ?_⟩
    rcases hyW.lt_or_eq with h | h
    · exact huniq y ⟨hy, h, hyt⟩
    · have hyρ : y = (G.sizeWall G.unitCharge s).toReal := by
        rw [hW] at h
        exact (ENNReal.ofReal_eq_ofReal_iff hy.le hρ.le).1 h
      rw [hyρ] at hyt
      exact absurd hyt (sizeTiltExpectedSize_unitCharge_wall_ne hG hW hℓ0 ENNReal.ofReal_ne_top)


/-- **The tuned parameter is the unique solution of the tuning equation.** On a productive grammar,
unless every derivation from `s` has one size, `x` satisfies `0 < x`, `x ≤ ρ` and `n̄(x) = ` the
Boltzmann target size exactly when `x` is the Boltzmann parameter; `ρ` is the singular point of the
counting series from `s` and `n̄` the Boltzmann expected size from `s`. -/
theorem eq_boltzmannParameter_iff (hG : G.Productive) {s : V}
    (hL : ¬ (G.attainableSizes s).Subsingleton) (x : ℝ) :
    (0 < x ∧ ENNReal.ofReal x ≤ G.sizeWall G.unitCharge s ∧
        G.sizeTiltExpectedSize G.unitCharge x s = G.boltzmannTargetSize s) ↔
      x = G.boltzmannParameter s := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_boltzmannTarget hG hL
  have hspec := boltzmannParameter_spec hL ⟨x₀, hx₀⟩
  exact ⟨fun hx => (huniq x hx).trans (huniq _ hspec).symm, fun hx => hx ▸ hspec⟩

/-- **The Boltzmann law at the tuned parameter is safe.** On a preconditioned productive grammar,
the Boltzmann rows at the Boltzmann parameter are proper, strictly positive and
subcritical. -/
theorem sizeTiltRows_boltzmannParameter_safe [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) :
    G.IsProperLaw (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) ∧
      G.IsPositiveLaw (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) := by
  by_cases hL : (G.attainableSizes s).Subsingleton
  · rw [boltzmannParameter_of_subsingleton hL]
    have hW := sizeWall_eq_top_of_subsingleton hL
    obtain ⟨hP, hpos, hsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre one_pos
      (by rw [hW]; exact ENNReal.ofReal_lt_top)
    exact ⟨hP, hpos, hsub⟩
  · obtain ⟨x₀, hx₀, -⟩ := existsUnique_boltzmannTarget hG hL
    obtain ⟨hpos₀, hle, heq⟩ := boltzmannParameter_spec hL ⟨x₀, hx₀⟩
    rcases hle.lt_or_eq with hlt | hW
    · obtain ⟨hP, hpos, hsub, -⟩ :=
        sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hpos₀ hlt
      exact ⟨hP, hpos, hsub⟩
    · have hℓ0 : ENNReal.ofReal (G.chargedLfp G.unitCharge G.equalShares s) ≠ 0 :=
        (lt_of_le_of_lt zero_le (sInf_attainableSizes_lt_chargedLfp hG hL)).ne'
      rw [boltzmannTargetSize, iSup_sizeTiltExpectedSize_unitCharge_eq_top hG hW.symm,
        min_eq_left le_top] at heq
      exact absurd heq (sizeTiltExpectedSize_unitCharge_wall_ne hG hW.symm hℓ0
        ENNReal.ofReal_ne_top)

/-- **The Boltzmann share vector is a share vector.** On a preconditioned productive grammar,
the share vector the chart reads off the tuned Boltzmann law at the unit charge is a
share vector. -/
theorem isShareVector_boltzmannShares [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) : G.IsShareVector (G.boltzmannShares s) := by
  obtain ⟨hP, hpos, hsub⟩ := sizeTiltRows_boltzmannParameter_safe hG hpre
  exact ChargedChartBijection.isShareVector_chartInv (fun _ _ => one_pos) hP hpos hsub

/-- **The Boltzmann share vector prices to the tuned Boltzmann law.** On a preconditioned
productive grammar, at the unit charge the Boltzmann share vector prices to the
Boltzmann rows at the Boltzmann parameter. -/
theorem chart_unitCharge_boltzmannShares [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) :
    G.chart G.unitCharge (G.boltzmannShares s) =
      G.sizeTiltRows G.unitCharge (G.boltzmannParameter s) := by
  obtain ⟨hP, hpos, hsub⟩ := sizeTiltRows_boltzmannParameter_safe hG hpre
  exact ChargedChartBijection.chart_chartInv (fun _ _ => one_pos) hP hpos hsub

/-- **The counting series is the tree total of the constant weight**: for `0 ≤ x`, the
size transform at `1` of the constant weight `x` is the counting series at `x`. -/
theorem sizeTransform_const_one_eq_unitCharge {x : ℝ} (hx : 0 ≤ x) (R : V) :
    BranchingGap.sizeTransform G (fun _ _ => x) 1 R =
      BranchingGap.sizeTransform G G.unitCharge x R := by
  have hfun : (fun (T : V) (_ : G.Production T) => x) = fun T q => x * G.unitCharge T q := by
    funext T q
    simp [unitCharge]
  rw [hfun, sizeTransform_const_mul G G.unitCharge hx 1 R, mul_one]

/-- **The Boltzmann law as an import is priced by the share vector the chart reads off it.** On a
preconditioned productive grammar, at a positive parameter `x` below the singular point and at every
positive charge, the vector the chart reads off the named law of the constant weight `x` (the
Boltzmann law at `x`) is a share vector, prices to that reading, and is the only share vector doing
so. -/
theorem chartInv_namedRows_const [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) :
    G.IsShareVector (G.chartInv γ (G.namedRows fun _ _ => x)) ∧
      G.chart γ (G.chartInv γ (G.namedRows fun _ _ => x)) =
        G.namedRows (fun _ _ => x) ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = G.namedRows (fun _ _ => x) →
        m = G.chartInv γ (G.namedRows fun _ _ => x) := by
  obtain ⟨hP, hpos, hsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw
  rw [← sizeTiltRows_unitCharge_eq_namedRows hx.le]
  exact ⟨ChargedChartBijection.isShareVector_chartInv hγ hP hpos hsub,
    ChargedChartBijection.chart_chartInv hγ hP hpos hsub,
    fun m hm hc => ImportedLaw.eq_chartInv_of_chart_eq hG hγ hm hc⟩

/-- **No law past the singular point is proportional to `x^{|τ|}`**: past the singular point of
the counting series from `s`, no probability law on the derivations from `s` gives them masses
proportional to `x^{|τ|}`. -/
theorem not_exists_pmf_eq_mul_pow_of_sizeWall_lt {s : V} {x : ℝ}
    (hx : G.sizeWall G.unitCharge s < ENNReal.ofReal x) :
    ¬ ∃ μ : PMF (G.Derivation s), ∃ c : ENNReal, c ≠ 0 ∧
      ∀ τ : G.Derivation s, μ τ = c * ENNReal.ofReal x ^ DerivationLaw.nodeCount τ := by
  rintro ⟨μ, c, hc, hμ⟩
  have h1 := μ.tsum_coe
  rw [tsum_congr hμ, ENNReal.tsum_mul_left, ← sizeTransform_unitCharge,
    sizeTransform_eq_top_of_sizeWall_lt hx, ENNReal.mul_top hc] at h1
  exact ENNReal.top_ne_one h1


/-- **At a finite singular point no pricing output is proportional to `ρ^{|τ|}`.** On a productive
grammar, at a finite singular point `ρ` of the counting series from `s`, no pricing output of a
positive charge and a share vector gives the derivations from `s` masses proportional to `ρ^{|τ|}`.
-/
theorem not_exists_prob_pricingOutput_eq_mul_pow_of_wall (hG : G.Productive)
    {s : V} {ρ : ℝ} (hΓ : G.sizeWall G.unitCharge s = ENNReal.ofReal ρ)
    {γ m : G.ProdFun} (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ m Γ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ τ : G.Derivation s,
      τ.prob (G.pricingOutput γ m Γ) = c * ρ ^ DerivationLaw.nodeCount τ := by
  classical
  rintro ⟨c, hc, hprob⟩
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 (hΓ ▸ sizeWall_unitCharge_pos s)
  have hQ := UnnormalizedSharePricing.isProperLaw_pricingOutput hγ hm.1 hfix
  have hQsub := UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
    (fun R => (hm.2 R).le) hfix
  have hterm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.pricingOutput γ m Γ))
      = ENNReal.ofReal c * ENNReal.ofReal ρ ^ nodeCount τ := fun τ => by
    rw [hprob τ, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hρ.le]
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hmass := tsum_ofReal_prob_eq_one hQ hQsub s
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← sizeTransform_unitCharge] at hmass
  have hC : sizeTransform G G.unitCharge ρ s ≠ ⊤ := fun hC => by
    rw [hC, ENNReal.mul_top hc0] at hmass
    exact ENNReal.top_ne_one hmass
  have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hQ hQsub s
  rw [lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hQ hQsub, hterm] at hl
  have hcD : ENNReal.ofReal c *
      ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ nodeCount τ ≠ ⊤ := by
    rw [← ENNReal.tsum_mul_left]
    have : ∑' τ : G.Derivation s,
        ENNReal.ofReal c * ((nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ nodeCount τ)
        = ∑' τ : G.Derivation s,
          (nodeCount τ : ℝ≥0∞) * (ENNReal.ofReal c * ENNReal.ofReal ρ ^ nodeCount τ) :=
      tsum_congr fun τ => by ring
    rw [this, hl]
    exact ENNReal.ofReal_ne_top
  have hD : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal ρ ^ nodeCount τ
      ≠ ⊤ := fun hD => hcD (by rw [hD, ENNReal.mul_top hc0])
  have hE : G.sizeTiltExpectedSize G.unitCharge ρ s ≠ ⊤ := by
    rw [sizeTiltExpectedSize_unitCharge]
    exact ENNReal.div_ne_top hD (sizeTransform_unitCharge_ne_zero hG hρ s)
  exact hE (sizeTiltExpectedSize_unitCharge_eq_top_of_sizeWall_eq hG hΓ hC)

/-- **The expected size of the size tilt is continuous from the left** at a parameter where the
transform from `s` is finite and nonzero (monotone convergence of the size-weighted series and of
the transform). -/
theorem tendsto_sizeTiltExpectedSize_nhdsLT {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun} {s : V} {x : ℝ}
    (hs : PricedGrammars.BranchingGap.sizeTransform G Q x s ≠ ⊤)
    (hs0 : PricedGrammars.BranchingGap.sizeTransform G Q x s ≠ (0 : ENNReal)) :
    Filter.Tendsto (fun y ↦ G.sizeTiltExpectedSize Q y s) (nhdsWithin x (Set.Iio x)) (nhds
    (G.sizeTiltExpectedSize Q x s)) := by
  have hN := tendsto_tsum_mul_ofReal_pow_nhdsLT
    (fun τ : G.Derivation s => (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q))
    (fun _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (fun τ => nodeCount τ) x
  have hZ := tendsto_tsum_mul_ofReal_pow_nhdsLT
    (fun τ : G.Derivation s => ENNReal.ofReal (τ.prob Q)) (fun _ => ENNReal.ofReal_ne_top)
    (fun τ => nodeCount τ) x
  have hNeq : ∀ y : ℝ, (∑' τ : G.Derivation s,
      (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal y ^ nodeCount τ)
      = ∑' τ : G.Derivation s,
          (nodeCount τ : ℝ≥0∞) * (ENNReal.ofReal y ^ nodeCount τ * ENNReal.ofReal (τ.prob Q)) :=
    fun y => tsum_congr fun τ => by ring
  have hZeq : ∀ y : ℝ, (∑' τ : G.Derivation s,
      ENNReal.ofReal (τ.prob Q) * ENNReal.ofReal y ^ nodeCount τ) = sizeTransform G Q y s :=
    fun y => (tsum_congr fun τ => mul_comm _ _).trans rfl
  simp only [hNeq, hZeq] at hN hZ
  exact ENNReal.Tendsto.div hN (Or.inr hs0) hZ (Or.inl hs)

/-- At a positive parameter the transform of the constant weight at one is the transform of the
unit charge at the parameter. -/
theorem sizeTransform_const_one_eq_unitCharge_of_pos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {x : ℝ} (hx : (0 : ℝ) < x) (R : V) :
    PricedGrammars.BranchingGap.sizeTransform G (fun _ _ ↦ x) (1 : ℝ) R =
    PricedGrammars.BranchingGap.sizeTransform G G.unitCharge x R :=
  sizeTransform_const_one_eq_unitCharge hx.le R

/-- On a productive skeleton preconditioned at the start, for positive `x` and `y` with `x` and
`x·y` below the singular point of the counting series from the start, the size tilt by `y` of the
Boltzmann rows at `x` is the Boltzmann rows at `x·y`. -/
theorem sizeTiltRows_sizeTiltRows_unitCharge_of_lt_sizeWall {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {x y : ℝ} (hx : (0 : ℝ) < x) (hy : (0 : ℝ) < y)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s)
    (hxyw : ENNReal.ofReal (x * y) < G.sizeWall G.unitCharge s) : G.sizeTiltRows (G.sizeTiltRows
    G.unitCharge x) y = G.sizeTiltRows G.unitCharge (x * y) :=
  sizeTiltRows_sizeTiltRows_unitCharge hG hx hy
    (sizeTransform_unitCharge_ne_top_of_start hG hpre hx (sizeTransform_ne_top_of_lt_sizeWall
        hxw))
    (sizeTransform_unitCharge_ne_top_of_start hG hpre (mul_pos hx hy)
      (sizeTransform_ne_top_of_lt_sizeWall hxyw))

end Skeleton

end PricedGrammars
