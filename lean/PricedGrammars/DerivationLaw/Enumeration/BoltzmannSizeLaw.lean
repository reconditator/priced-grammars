/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Combinatorics.SizeSeriesCalculus
public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Moments.ConsistentFirstMoment
import PricedGrammars.DerivationLaw.BranchingProcess.SubcriticalExpectedSize
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The Boltzmann law below the singular point of the counting series

Count the derivations of a grammar by size: `𝒞_R(x) = Σ_τ x^{|τ|}` over the derivations from a rule
`R` (the size transform of the unit rows). Its singular point from a start `s` is the radius of
convergence `x_G = sizeWall unitCharge s`. Below it, on a grammar that is productive and
preconditioned at `s`, the Boltzmann law at a parameter `x > 0` — the size tilt of the unit rows,
giving a derivation `τ` from `R` the mass `x^{|τ|}/𝒞_R(x)` — is a genuine branching law of the
grammar: its rows are proper and strictly positive, its mean matrix is subcritical, so at every
positive charge exactly one share vector prices to it. At the unit charge its expected charges are
its expected sizes `n̄_R(x) = x·𝒞_R'(x)/𝒞_R(x)`, which gives the share vector in closed form, and
within every size it is uniform.

## Main results

Apart from the two subcriticality criteria, every statement takes a productive grammar,
and those on the Boltzmann rows, on the derivative and at the radius of convergence take it
preconditioned at `s` as well; the parameter is positive.

* `Skeleton.sizeTransform_unitCharge_ne_top_of_reach` — below the singular point the
  counting series is finite at every rule the start reaches (the singular point is positive by
  `Skeleton.sizeWall_unitCharge_pos`, and past it the series from the start diverges by
  `Skeleton.sizeTransform_eq_top_of_sizeWall_lt`).
* `Skeleton.isSubcriticalLaw_of_tsum_ofReal_prob_eq_one` — on a preconditioned grammar a
  proper, strictly positive law whose derivations carry total mass one from every rule and whose
  expected size from the start is finite is subcritical.
* `Skeleton.sizeTiltRows_unitCharge_safe` — at a positive parameter where the counting
  series from the start and its size-weighted series are finite, the Boltzmann rows are proper,
  strictly positive and subcritical, and at every positive charge one share vector prices to them.
* `Skeleton.hasDerivAt_toReal_sizeTransform_unitCharge` — `𝒞_R' = n̄_R·𝒞_R/x` below the
  singular point.
* `Skeleton.sizeTiltRows_unitCharge_safe_of_lt_sizeWall`,
  `Skeleton.expectedCharge_unitCharge_sizeTiltRows_of_lt_sizeWall`,
  `Skeleton.chartInv_unitCharge_sizeTiltRows` — the Boltzmann law below the singular point:
  proper, strictly positive, subcritical, chart-defined at every charge, with its expected sizes
  as its unit-charge expected charges and its unit-charge share vector in closed form.
* `Skeleton.boltzmann_uniform_within_sizes` — within a size the Boltzmann law is uniform,
  and the size `n` has mass `|Der_n(s)|·x^n/𝒞_s(x)`.
* `Skeleton.sizeTiltExpectedSize_eq_top_of_sizeWall_eq` — for strictly positive rows whose
  transform is finite at the radius of convergence, the expected size of the tilt there is infinite.
* `Skeleton.isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top` — on any skeleton, proper
  rows whose derivations carry total mass one and whose expected size is finite, both from every
  rule, are subcritical.

## Modeling decisions

* **Rows name the law.** The Boltzmann rows `sizeTiltRows unitCharge x` only name the target law;
  what is priced is the share vector `chartInv γ` of those rows (the chart theorems).
* **Sizes count applications.** The size of a derivation is `nodeCount`.

## Scope

The Boltzmann statements are at a parameter where the counting series is finite, save one
statement at the radius of convergence of strictly positive rows (the expected size of the tilt
there is infinite); the rest of the behaviour at the singular point and the tuning of the parameter
are treated elsewhere. The two subcriticality criteria are converses of finite expected size, not
characterisations at the radius of convergence.

## Tags

counting series, Boltzmann law, size tilt, singular point, radius of convergence, subcriticality,
chart
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The singular point of the counting series -/

/-- **Below the singular point the counting series is finite at every reached rule.** On a
productive grammar, for `0 < x` with `x` below the singular point `x_G` of the
counting series from `s`, the counting series is finite at every rule reachable from `s`. Its
positivity is `sizeWall_unitCharge_pos`, its divergence past `x_G` is
`sizeTransform_eq_top_of_sizeWall_lt`. -/
theorem sizeTransform_unitCharge_ne_top_of_reach (hG : G.Productive) {s : V}
    {x : ℝ} (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) {R : V}
    (hR : G.Reach s R) : BranchingGap.sizeTransform G G.unitCharge x R ≠ ⊤ := by
  have hs := sizeTransform_ne_top_of_lt_sizeWall hxw
  rcases (G.reach_iff_eq_or_reach).1 hR with rfl | h
  · exact hs
  · exact sizeTransform_ne_top_of_reach hG (fun _ _ => one_pos) hx h hs

/-! ### Real readings of the counting series and of the expected size -/

/-- **The expected size as a real mean**: at a positive parameter where the counting series and its
size-weighted series converge, the expected size of the Boltzmann law is the mean size `M₁/M₀` of
the sized family of derivations, `M₀` the counting series and `M₁` the size-weighted one. Here `G`
is productive. -/
theorem sizeTiltExpectedSize_unitCharge_eq_ofReal_mean (hG : G.Productive) {x : ℝ} (hx : 0 < x)
    {R : V} (h1 : Summable fun τ : G.Derivation R => (nodeCount τ : ℝ) ^ 1 * x ^ nodeCount τ)
    (h0 : Summable fun τ : G.Derivation R => x ^ nodeCount τ) :
    G.sizeTiltExpectedSize G.unitCharge x R =
      ENNReal.ofReal (Boltzmann.SizeSeries.mean (fun τ : G.Derivation R => nodeCount τ) x) := by
  have := G.nonempty_derivation_of_isProductive (hG R)
  have hM0 := Boltzmann.SizeSeries.moment_zero_pos (a := fun τ : G.Derivation R => nodeCount τ) hx
      h0
  rw [Boltzmann.SizeSeries.mean, ENNReal.ofReal_div_of_pos hM0, sizeTiltExpectedSize_unitCharge,
    sizeTransform_unitCharge, Boltzmann.SizeSeries.moment, Boltzmann.SizeSeries.moment,
    ENNReal.ofReal_tsum_of_nonneg (fun τ => by positivity) h1,
    ENNReal.ofReal_tsum_of_nonneg (fun τ => by positivity) (by simpa using h0)]
  congr 1
  · refine tsum_congr fun τ => ?_
    rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hx.le]
  · refine tsum_congr fun τ => ?_
    rw [pow_zero, one_mul, ENNReal.ofReal_pow hx.le]

/-! ### The Boltzmann rows at a parameter where the counting series is finite -/

/-- The Boltzmann rows are proper wherever the counting series is finite at every rule. Here `G` is
productive and the parameter `x` is positive. -/
theorem isProperLaw_sizeTiltRows_unitCharge (hG : G.Productive) {x : ℝ}
    (hx : 0 < x) (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤) :
    G.IsProperLaw (G.sizeTiltRows G.unitCharge x) :=
  ⟨sizeTiltRows_nonneg (fun _ _ => zero_le_one) hx.le, fun R =>
    sum_sizeTiltRows (fun _ _ => zero_le_one) hx.le (hfin R)
      (sizeTransform_unitCharge_ne_zero hG hx R)⟩

/-- The Boltzmann rows are strictly positive wherever the counting series is finite at every rule.
Here `G` is productive and the parameter `x` is positive. -/
theorem isPositiveLaw_sizeTiltRows_unitCharge (hG : G.Productive) {x : ℝ} (hx : 0 < x)
    (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤) :
    G.IsPositiveLaw (G.sizeTiltRows G.unitCharge x) := by
  intro R p
  have hpos : ∀ S, 0 < (sizeTransform G G.unitCharge x S).toReal := fun S =>
    ENNReal.toReal_pos (sizeTransform_unitCharge_ne_zero hG hx S) (hfin S)
  rw [sizeTiltRows_apply]
  have h1 : G.unitCharge R p = 1 := rfl
  rw [h1]
  exact div_pos (mul_pos (mul_pos one_pos hx) (Finset.prod_pos fun S _ => pow_pos (hpos S) _))
    (hpos R)

/-- **The Boltzmann masses sum to one** from every rule wherever the counting series is finite at
every rule. Here `G` is productive and the parameter `x` is positive. -/
theorem tsum_ofReal_prob_sizeTiltRows_unitCharge (hG : G.Productive) {x : ℝ} (hx : 0 < x)
    (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤) (R : V) :
    ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob (G.sizeTiltRows G.unitCharge x)) = 1 := by
  have hne := sizeTransform_unitCharge_ne_zero hG hx
  have hC := ENNReal.toReal_pos (hne R) (hfin R)
  simp_rw [prob_sizeTiltRows_unitCharge hfin hne, ENNReal.ofReal_div_of_pos hC,
    ENNReal.ofReal_toReal (hfin R), ENNReal.ofReal_pow hx.le, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← sizeTransform_unitCharge, ENNReal.mul_inv_cancel (hne R) (hfin R)]

/-- **Subcriticality from total mass one and a finite expected size.** On a grammar
preconditioned at `s`, a proper, strictly positive law whose derivations carry total mass one
from every rule, and whose expected size from `s` is finite, is subcritical: the expected size by
generations equals the expected size of the derivations, is finite at `s`, and spreads to every
rule along the positive references. -/
theorem isSubcriticalLaw_of_tsum_ofReal_prob_eq_one [DecidableEq V] {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q)
    (hmass : ∀ T, ∑' τ : G.Derivation T, ENNReal.ofReal (τ.prob Q) = 1)
    (hsize : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob Q) ≠ ⊤) :
    G.IsSubcriticalLaw Q := by
  have : Nonempty V := ⟨s⟩
  set L := G.rowsLaw Q hQ with hL
  have hcons : ∀ T, mass L T = 1 := fun T => by
    rw [mass]
    simp_rw [hL, weight_rowsLaw]
    exact hmass T
  set a : V → ℝ≥0∞ := fun R =>
    ∑' k, ((DerivationLaw.lawMeanMatrix L ^ k) *ᵥ fun _ => (1 : ℝ≥0∞)) R
    with ha
  have hexp := CriticalSize.expect_derivSize_of_consistent L hcons s
  rw [PMF.expect_def] at hexp
  simp_rw [CriticalSize.derivPMFOfConsistent_apply, ProgenyMoments.derivSize_eq_nodeCount,
    hL, weight_rowsLaw] at hexp
  have hs : a s ≠ ⊤ := by
    rw [ha]
    simp only
    rw [hL, ← hexp]
    simpa [mul_comm] using hsize
  have hstep : ∀ R S, Condensation.Refs G R S → a R ≠ ⊤ → a S ≠ ⊤ := by
    intro R S ⟨p, hp⟩ hR
    have hM : DerivationLaw.lawMeanMatrix L R S ≠ 0 := by
      rw [lawMeanMatrix_apply L]
      refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun q => L.productionLaw R q * (G.mult R q S : ℝ≥0∞)) (fun q _ => zero_le)
        (Finset.mem_univ p)))
      rw [hL, rowsLaw_productionLaw_apply]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (hQpos R p)).ne' (by exact_mod_cast hp)
    have hshift := tsum_pow_mulVec_eq_add (DerivationLaw.lawMeanMatrix L)
      (fun _ => (1 : ℝ≥0∞)) R
    intro hS
    apply hR
    rw [ha]
    simp only
    rw [hshift]
    have hle : DerivationLaw.lawMeanMatrix L R S * a S
        ≤ ∑ T, DerivationLaw.lawMeanMatrix L R T * a T :=
      Finset.single_le_sum (f := fun T => DerivationLaw.lawMeanMatrix L R T * a T)
        (fun _ _ => zero_le) (Finset.mem_univ S)
    rw [hS, ENNReal.mul_top hM] at hle
    exact top_le_iff.1 (hle.trans le_add_self)
  have hall : ∀ R, a R ≠ ⊤ := by
    intro R
    rcases (G.reach_iff_eq_or_reach).1 (hpre R) with rfl | h
    · exact hs
    · induction h with
      | single hab => exact hstep _ _ hab hs
      | tail _ hbc ih => exact hstep _ _ hbc ih
  unfold IsSubcriticalLaw
  rw [spectralRadius_lt_one_iff_tsum_ne_top hQ.1 fun R => hQ.2 R]
  intro R
  have := hall R
  rw [ha, hL, G.rowsLaw_eq_ofAssignment hQ] at this
  exact this

/-- **The Boltzmann law is safe where its counting series and expected size are finite.** On a
preconditioned productive grammar, at a positive parameter `x` where the counting
series from the start is finite and the Boltzmann law from the start has finite expected size,
the Boltzmann rows are proper, strictly positive and subcritical, and at every positive charge
exactly one share vector prices to them. -/
theorem sizeTiltRows_unitCharge_safe [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hs : sizeTransform G G.unitCharge x s ≠ ⊤)
    (hE : G.sizeTiltExpectedSize G.unitCharge x s ≠ ⊤) :
    G.IsProperLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsPositiveLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x) ∧
      ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
        ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = G.sizeTiltRows G.unitCharge x := by
  have hfin := sizeTransform_unitCharge_ne_top_of_start hG hpre hx hs
  have hP := isProperLaw_sizeTiltRows_unitCharge hG hx hfin
  have hpos := isPositiveLaw_sizeTiltRows_unitCharge hG hx hfin
  have hsub : G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x) := by
    refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre hP hpos
      (tsum_ofReal_prob_sizeTiltRows_unitCharge hG hx hfin) ?_
    rw [← sizeTiltExpectedSize_eq_tsum hx.le hfin (sizeTransform_unitCharge_ne_zero hG hx)]
    exact hE
  exact ⟨hP, hpos, hsub, fun γ hγ =>
    existsUnique_chart_eq_of_isSubcriticalLaw hG hP hpos hsub hγ⟩


/-! ### Below the singular point -/

/-- **The Boltzmann expected size is finite below the singular point**, at every rule of a
preconditioned productive grammar. Here the parameter is positive and the singular point is that of
the counting series from the start. -/
theorem sizeTiltExpectedSize_unitCharge_ne_top_of_lt_sizeWall
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) (R : V) :
    G.sizeTiltExpectedSize G.unitCharge x R ≠ ⊤ := by
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall G.unitCharge s →
      Summable fun τ : G.Derivation R => y ^ nodeCount τ := fun y hy hyw =>
    summable_pow_nodeCount hy.le (sizeTransform_unitCharge_ne_top_of_start hG hpre hy
      (sizeTransform_ne_top_of_lt_sizeWall hyw) R)
  have h1 := Boltzmann.SizeSeries.summable_moment (a := fun τ : G.Derivation R => nodeCount τ) hsum
      hx
    hxw 1
  have hnum : ∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal x ^ nodeCount τ
      = ENNReal.ofReal (∑' τ : G.Derivation R, (nodeCount τ : ℝ) ^ 1 * x ^ nodeCount τ) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun τ => by positivity) h1]
    refine tsum_congr fun τ => ?_
    rw [pow_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hx.le]
  rw [sizeTiltExpectedSize_unitCharge, hnum]
  exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (sizeTransform_unitCharge_ne_zero hG hx R)

/-- **The derivative of the counting series**: below the singular point from `s`,
`𝒞_R'(x) = n̄_R(x)·𝒞_R(x)/x` at every rule `R`, with `𝒞_R` the counting series from `R` and `n̄_R`
the Boltzmann expected size. Here `G` is productive and preconditioned at `s`, and `x` is positive.
-/
theorem hasDerivAt_toReal_sizeTransform_unitCharge (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) (R : V) :
    HasDerivAt (fun y : ℝ => (sizeTransform G G.unitCharge y R).toReal)
      ((G.sizeTiltExpectedSize G.unitCharge x R).toReal *
        (sizeTransform G G.unitCharge x R).toReal / x) x := by
  have := G.nonempty_derivation_of_isProductive (hG R)
  have hsum : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < G.sizeWall G.unitCharge s →
      Summable fun τ : G.Derivation R => y ^ nodeCount τ := fun y hy hyw =>
    summable_pow_nodeCount hy.le (sizeTransform_unitCharge_ne_top_of_start hG hpre hy
      (sizeTransform_ne_top_of_lt_sizeWall hyw) R)
  have hmom := Boltzmann.SizeSeries.hasDerivAt_moment (a := fun τ : G.Derivation R => nodeCount τ)
    hsum hx hxw 0
  have hM0 : ∀ y : ℝ, 0 ≤ y → (sizeTransform G G.unitCharge y R).toReal
      = Boltzmann.SizeSeries.moment (fun τ : G.Derivation R => nodeCount τ) 0 y := fun y hy => by
    rw [toReal_sizeTransform_unitCharge hy, Boltzmann.SizeSeries.moment]
    simp
  have heq : (fun y : ℝ => (sizeTransform G G.unitCharge y R).toReal) =ᶠ[𝓝 x]
      Boltzmann.SizeSeries.moment (fun τ : G.Derivation R => nodeCount τ) 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hM0 y (le_of_lt hy)
  refine (hmom.congr_of_eventuallyEq heq).congr_deriv ?_
  have h0 := hsum x hx hxw
  have h1 := Boltzmann.SizeSeries.summable_moment hsum hx hxw 1
  have hpos := Boltzmann.SizeSeries.moment_zero_pos (a := fun τ : G.Derivation R => nodeCount τ) hx
      h0
  have hmean : 0 ≤ Boltzmann.SizeSeries.mean (fun τ : G.Derivation R => nodeCount τ) x :=
    div_nonneg (tsum_nonneg fun τ => by positivity) hpos.le
  rw [sizeTiltExpectedSize_unitCharge_eq_ofReal_mean hG hx h1 h0, ENNReal.toReal_ofReal hmean,
    hM0 x hx.le, Boltzmann.SizeSeries.mean]
  field_simp

/-- **At the unit charge the expected charges of the Boltzmann law are its expected sizes**: at a
positive parameter where the counting series is finite at every rule and the Boltzmann rows are
proper and subcritical, the expected size from every rule is finite and is the expected charge of
the Boltzmann rows at the unit charge. Here `G` is productive. -/
theorem expectedCharge_unitCharge_sizeTiltRows [DecidableEq V] (hG : G.Productive) {x : ℝ}
    (hx : 0 < x) (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤)
    (hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x))
    (hsub : G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x)) (R : V) :
    G.sizeTiltExpectedSize G.unitCharge x R ≠ ⊤ ∧
      G.expectedCharge G.unitCharge (G.sizeTiltRows G.unitCharge x) R =
        (G.sizeTiltExpectedSize G.unitCharge x R).toReal := by
  have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hP hsub R
  rw [lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hP hsub] at hl
  rw [← sizeTiltExpectedSize_eq_tsum hx.le hfin (sizeTransform_unitCharge_ne_zero hG hx) R] at hl
  refine ⟨hl ▸ ENNReal.ofReal_ne_top, ?_⟩
  rw [hl, ENNReal.toReal_ofReal (ChargedChartBijection.expectedCharge_nonneg (γ := G.unitCharge)
    (fun _ _ => one_pos) hP.1 R)]

/-- **The Boltzmann law below the singular point is a safe law.** On a preconditioned productive
grammar, for `0 < x < x_G`, `x_G` the singular point of the counting series from `s`: the Boltzmann
rows are proper, strictly positive and subcritical, and at every positive charge one share vector
prices to them. -/
theorem sizeTiltRows_unitCharge_safe_of_lt_sizeWall [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) :
    G.IsProperLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsPositiveLaw (G.sizeTiltRows G.unitCharge x) ∧
      G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x) ∧
      ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
        ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = G.sizeTiltRows G.unitCharge x :=
  sizeTiltRows_unitCharge_safe hG hpre hx (sizeTransform_ne_top_of_lt_sizeWall hxw)
    (sizeTiltExpectedSize_unitCharge_ne_top_of_lt_sizeWall hG hpre hx hxw s)

/-- **The expected sizes below the singular point are the unit-charge expected charges.** On a
preconditioned productive grammar, for `0 < x < x_G`, `x_G` the singular point of the counting
series from `s`, at every rule the expected size `n̄_R(x)` is finite and is the unit-charge expected
charge of the Boltzmann rows. -/
theorem expectedCharge_unitCharge_sizeTiltRows_of_lt_sizeWall [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {x : ℝ}
    (hx : 0 < x) (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) (R : V) :
    G.sizeTiltExpectedSize G.unitCharge x R ≠ ⊤ ∧
      G.expectedCharge G.unitCharge (G.sizeTiltRows G.unitCharge x) R =
        (G.sizeTiltExpectedSize G.unitCharge x R).toReal := by
  obtain ⟨hP, -, hsub, -⟩ := sizeTiltRows_unitCharge_safe_of_lt_sizeWall hG hpre hx hxw
  exact expectedCharge_unitCharge_sizeTiltRows hG hx
    (sizeTransform_unitCharge_ne_top_of_start hG hpre hx
      (sizeTransform_ne_top_of_lt_sizeWall hxw)) hP hsub R

/-- **The unit-charge share vector of the Boltzmann law in closed form.** On a preconditioned
productive grammar, for `0 < x < x_G`, `x_G` the singular point of the counting series from `s`, the
unit-charge share vector of the Boltzmann rows reads
`n_R·ℙ_x(p|R)·(1 + Σ_S c_p(S)·n̄_S(x))/n̄_R(x)`; it is the only share vector pricing to the law
(`ImportedLaw.eq_chartInv_of_chart_eq`). Here `n_R` is the number of productions at `R`, `ℙ_x(p|R)`
the Boltzmann row, `c_p(S)` the number of references of `p` to `S` and `n̄_S(x)` the Boltzmann
expected size from `S`. -/
theorem chartInv_unitCharge_sizeTiltRows [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall G.unitCharge s) (R : V) (p : G.Production R) :
    G.chartInv G.unitCharge (G.sizeTiltRows G.unitCharge x) R p =
      (G.n R : ℝ) * G.sizeTiltRows G.unitCharge x R p *
        (1 + ∑ S, (G.mult R p S : ℝ) * (G.sizeTiltExpectedSize G.unitCharge x S).toReal) /
        (G.sizeTiltExpectedSize G.unitCharge x R).toReal := by
  have hdoor := expectedCharge_unitCharge_sizeTiltRows_of_lt_sizeWall hG hpre hx hxw
  rw [chartInv_apply, prodChargeAtExpected_apply, (hdoor R).2]
  simp_rw [(hdoor _).2]
  rfl

/-! ### Uniform within every size -/

/-- The Boltzmann law gives a derivation of size `n` the mass `x^n/𝒞_R(x)`. Here `G` is productive,
`x` is positive, the counting series is finite at `x` at every rule, and `G.sizeTiltRows
G.unitCharge x` is proper and subcritical. -/
theorem derivationMeasure_sizeTiltRows_unitCharge_singleton [DecidableEq V] (hG : G.Productive)
    {x : ℝ} (hx : 0 < x) (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤)
    (hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x))
    (hsub : G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x)) {R : V} (τ : G.Derivation R) :
    G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP R {τ} =
      ENNReal.ofReal x ^ nodeCount τ / sizeTransform G G.unitCharge x R := by
  have hne := sizeTransform_unitCharge_ne_zero hG hx
  rw [RootConditioning.derivationMeasure_singleton G hP hsub, prob_sizeTiltRows_unitCharge hfin hne,
    ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos (hne R) (hfin R)),
    ENNReal.ofReal_toReal (hfin R), ENNReal.ofReal_pow hx.le]

/-- **The mass of a size under the Boltzmann law** is `|Der_n(R)|·x^n/𝒞_R(x)`, with `|Der_n(R)|` the
number of derivations from `R` of size `n`. Here `G` is productive, `x` is positive, the counting
series is finite at `x` at every rule, and `G.sizeTiltRows G.unitCharge x` is proper and
subcritical. -/
theorem derivationMeasure_sizeTiltRows_unitCharge_size [DecidableEq V] (hG : G.Productive)
    {x : ℝ} (hx : 0 < x) (hfin : ∀ R, sizeTransform G G.unitCharge x R ≠ ⊤)
    (hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x))
    (hsub : G.IsSubcriticalLaw (G.sizeTiltRows G.unitCharge x)) (R : V) (n : ℕ) :
    G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP R {τ | nodeCount τ = n} =
      (DerivationSizeCount.exactCount G R n : ℝ≥0∞) *
        (ENNReal.ofReal x ^ n / sizeTransform G G.unitCharge x R) := by
  classical
  rw [SizeEquipartition.derivationMeasure_eq_tsum hP hsub]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, g = fun m => if m = n then
      ENNReal.ofReal x ^ m / sizeTransform G G.unitCharge x R else 0 := ⟨_, rfl⟩
  have hterm : ∀ τ : G.Derivation R,
      {τ' : G.Derivation R | nodeCount τ' = n}.indicator
        (fun τ' => ENNReal.ofReal (τ'.prob (G.sizeTiltRows G.unitCharge x))) τ
        = g (nodeCount τ) := by
    intro τ
    by_cases h : nodeCount τ = n
    · rw [Set.indicator_of_mem (by exact h), ← RootConditioning.derivationMeasure_singleton G hP
          hsub,
        derivationMeasure_sizeTiltRows_unitCharge_singleton hG hx hfin hP hsub τ]
      simp [hg, h]
    · rw [Set.indicator_of_notMem (by exact h)]
      simp [hg, h]
  rw [tsum_congr hterm, RigidDiscoveryExponent.tsum_of_nodeCount G R g, tsum_eq_single n]
  · simp [hg]
  · intro m hm
    simp [hg, hm]

/-- **Uniform within every size, bundled.** On a preconditioned productive grammar, for
`0 < x < x_G` and every proof that the Boltzmann rows are proper: from every rule the Boltzmann law
conditioned on the size `n` gives each derivation of that size the mass `1/|Der_n(R)|`, whatever
`x`; and from the start the size `n` has mass `|Der_n(s)|·x^n/𝒞_s(x)`. Here `x_G` is the singular
point of the counting series `𝒞_s` from `s`, and `Der_n(R)` the set of derivations from `R` of size
`n`. -/
theorem boltzmann_uniform_within_sizes [DecidableEq V] (hG : G.Productive)
    (s : V) (hpre : G.IsPreconditioned s) :
    ∀ x : ℝ, 0 < x → ENNReal.ofReal x < G.sizeWall G.unitCharge s →
      ∀ hP : G.IsProperLaw (G.sizeTiltRows G.unitCharge x),
        (∀ (R : V) (n : ℕ) (τ : G.Derivation R), DerivationLaw.nodeCount τ = n →
          ProbabilityTheory.cond (G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP R)
              {τ' | DerivationLaw.nodeCount τ' = n} {τ} =
            ((DerivationSizeCount.exactCount G R n : ℕ) : ENNReal)⁻¹) ∧
        ∀ n : ℕ, G.derivationMeasure (G.sizeTiltRows G.unitCharge x) hP s
            {τ | DerivationLaw.nodeCount τ = n} =
          ((DerivationSizeCount.exactCount G s n : ℕ) : ENNReal) * ENNReal.ofReal x ^ n /
            BranchingGap.sizeTransform G G.unitCharge x s := by
  intro x hx hxw hP
  have hs := sizeTransform_ne_top_of_lt_sizeWall hxw
  have hfin := sizeTransform_unitCharge_ne_top_of_start hG hpre hx hs
  have hsub := (sizeTiltRows_unitCharge_safe hG hpre hx hs
    (sizeTiltExpectedSize_unitCharge_ne_top_of_lt_sizeWall hG hpre hx hxw s)).2.2.1
  refine ⟨fun R n τ hτ => ?_, fun n => ?_⟩
  · have hne := sizeTransform_unitCharge_ne_zero hG hx R
    rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) _ _,
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2
        (show τ ∈ {τ' : G.Derivation R | nodeCount τ' = n} from hτ)),
      derivationMeasure_sizeTiltRows_unitCharge_size hG hx hfin hP hsub,
      derivationMeasure_sizeTiltRows_unitCharge_singleton hG hx hfin hP hsub, hτ]
    have ha0 : ENNReal.ofReal x ^ n / sizeTransform G G.unitCharge x R ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne', hfin R⟩
    have hatop : ENNReal.ofReal x ^ n / sizeTransform G G.unitCharge x R ≠ ⊤ :=
      ENNReal.div_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hne
    rw [ENNReal.mul_inv (Or.inr hatop) (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc,
      ENNReal.inv_mul_cancel ha0 hatop, mul_one]
  · rw [derivationMeasure_sizeTiltRows_unitCharge_size hG hx hfin hP hsub, mul_div_assoc]

/-- **Where the transform is finite at the radius of convergence, the expected size of the tilt
there is infinite**: the tilt is then proper and strictly positive with total mass one, so a finite
expected size would make it subcritical. Here `G` is productive and preconditioned at `s`, `Q` is
strictly positive and the radius `x` is positive. -/
theorem sizeTiltExpectedSize_eq_top_of_sizeWall_eq {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {x : ℝ}
    (hx : (0 : ℝ) < x) (hW : G.sizeWall Q s = ENNReal.ofReal x)
    (hs : PricedGrammars.BranchingGap.sizeTransform G Q x s ≠ ⊤) : G.sizeTiltExpectedSize Q
    x s = ⊤ := by
  classical
  by_contra hE
  have hfin := sizeTransform_ne_top_of_start hG hpre hQ hx hs
  have hne : ∀ S, sizeTransform G Q x S ≠ 0 := fun S => (sizeTransform_pos hG hQ hx S).ne'
  refine not_isSubcriticalLaw_sizeTiltRows_of_sizeWall_eq hG hpre hQ hx hW hs ?_
  refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre
    (isProperLaw_sizeTiltRows (fun R p => (hQ R p).le) hx.le hfin hne)
    (isPositiveLaw_sizeTiltRows hQ hx hfin hne) (tsum_ofReal_prob_sizeTiltRows hx.le hfin hne) ?_
  rw [← sizeTiltExpectedSize_eq_tsum hx.le hfin hne]
  exact hE

/-- **Finite expected size from every rule makes proper rows subcritical**: at proper rows whose
derivation masses sum to one from every rule, a finite expected size `Σ_τ |τ|·Q(τ)` from every
rule forces the mean matrix to have spectral radius below one. -/
theorem isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q)
    (hmass : ∀ (T : V), ∑' (τ : G.Derivation T),
      ENNReal.ofReal (PricedGrammars.Skeleton.Derivation.prob Q τ) =
        (1 : ENNReal))
    (hsize : ∀ (T : V), ∑' (τ : G.Derivation T),
      (↑(PricedGrammars.DerivationLaw.nodeCount τ) : ENNReal) *
        ENNReal.ofReal (PricedGrammars.Skeleton.Derivation.prob Q τ) ≠ ⊤) :
    G.IsSubcriticalLaw Q := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact isSubcriticalLaw_of_isEmpty G Q
  set L := G.rowsLaw Q hQ with hL
  have hcons : ∀ T, DerivationLaw.mass L T = 1 := fun T => by
    rw [DerivationLaw.mass]
    simp_rw [hL, weight_rowsLaw]
    exact hmass T
  unfold IsSubcriticalLaw
  rw [DerivationLaw.spectralRadius_lt_one_iff_tsum_ne_top hQ.1 fun R => hQ.2 R]
  intro R
  have hexp := CriticalSize.expect_derivSize_of_consistent L hcons R
  rw [PMF.expect_def] at hexp
  simp_rw [CriticalSize.derivPMFOfConsistent_apply, ProgenyMoments.derivSize_eq_nodeCount,
    hL, weight_rowsLaw] at hexp
  rw [← G.rowsLaw_eq_ofAssignment hQ, ← hL, ← hexp]
  simpa [mul_comm] using hsize R

end Skeleton

end PricedGrammars
