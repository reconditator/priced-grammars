/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Countable.BoundedChargeChart
import PricedGrammars.Countable.ConditionedLawContraction
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.NamedLaw

/-!
# The conditioned law in the chart: one exact profile, and the limit of the height conditionals

For a law `Q` on a countable skeleton with finishing probabilities `q`, the conditioned law
`Q_fin(p|R) = Q(p|R)·Π_S q(S)^{c_p(S)}/q(R)` (`CountableSkeleton.extinctionDualRows`) gives a
finite derivation `τ` from `s` the mass `Q(τ)/q(s)`. This module reads it in two ways.

* In the chart: in class D with a bounded Perron vector of radius above one, a strictly positive
  law has a conditioned law of finite expected size bounded uniformly in the rule; at a charge with
  a floor and a bound the conditioned law therefore lies in the laws of finite expected charge, and
  it is the pricing output of exactly one exact profile.
* As the limit of the height conditionals: `Q(· | height ≤ K)` on the finite derivations from `s`
  tends to `Q_fin` in total variation, the summed absolute difference being exactly
  `2·(1 − Q(height ≤ K)/q(s))`, which falls monotonically to zero as `Q(height ≤ K) ↑ q(s)`; the
  expected charge given height at most `K` tends to the expected charge of `Q_fin`, in `[0, ∞]`. The
  conditioned law is the law itself exactly when the law finishes, which is the case at every
  pricing output of a share profile under a charge floor on a productive skeleton; there the height
  conditionals tend to the law itself (stated in
  `PricedGrammars.Countable.ProductiveRestrictionDerivations`).

## Main results

* `CountableSkeleton.existsUnique_isExactProfile_chart_eq_extinctionDualRows` — class D, a
  bounded Perron vector of radius above one, `Q` strictly positive, a charge with a floor and a
  bound: exactly one exact share profile has the conditioned rows as its pricing output.
* `CountableSkeleton.monotone_heightMass`, `CountableSkeleton.tendsto_heightMass` — `Q(height ≤ K)`
  increases to `q` (every row function).
* `CountableSkeleton.tsum_heightConditioned_absDiff_eq` — the summed absolute difference between
  `Q(· | height ≤ K)` and `Q(·)/q(s)` is `2·(1 − Q(height ≤ K)/q(s))` (every row function, `q(s)`
  positive and finite, `Q(height ≤ K) > 0`).
* `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff` — the total-variation limit
  `Q(· | height ≤ K) → Q_fin` (a law, `q` positive at every rule).
* `CountableSkeleton.tendsto_tsum_heightConditioned_mul_accumulatedCharge` — the expected charge
  given height at most `K` tends to the expected charge of the conditioned law, in `[0, ∞]` (a law,
  `q` positive at every rule).
* `CountableSkeleton.extinctionDualRows_eq_iff_isFinishing` — `Q_fin = Q` iff `Q` finishes
  (a law, `q` positive at every rule).
* The height conditionals of the pricing output of a share profile under a charge floor,
  `CountableSkeleton.tendsto_tsum_heightConditioned_absDiff_of_isShareProfile`, are in
  `PricedGrammars.Countable.ProductiveRestrictionDerivations`.

## Modeling decisions

* The total-variation distance of two mass functions `a`, `b` on the finite derivations is written
  `Σ_τ ((a τ − b τ) + (b τ − a τ))` in `[0, ∞]`, truncated subtraction, which is `Σ_τ |a τ − b τ|`;
  no summability side condition is hidden.
* The height conditional is written inline as `(if τ.height ≤ K then Q(τ) else 0)/Q(height ≤ K)`,
  with `Q(height ≤ K)` `CountableSkeleton.heightMass`; the conditioned law's mass is the
  derivation mass of `CountableSkeleton.extinctionDualRows`. The expected charge of the conditioned
  law is its `CountableSkeleton.expectedCharge`, which equals the mean accumulated charge of its
  derivations because it finishes.
* "Charges in `[γ_min, γ_max]`" is read as a charge with a floor (`HasChargeFloor`) and a bound
  (`IsBoundedCharge`).

## Scope

* The exact-profile statement needs `Q` strictly positive: a pricing output is strictly positive and
  `Q_fin(p|R) > 0` iff `Q(p|R) > 0`. Class D is used through boundedly many references per
  production, the bounded Perron vector of radius above one, the finishing floor and the Doeblin
  condition only.
* The start row of the exact depth limit grammar (its shares as the cap grows) is not stated here;
  only the conditional law on the finite derivations and its expected charge are.
* The limit statements need no finiteness of the productions at a rule, strict positivity or
  productivity: only `q` positive (and finite) where the conditioned law is read.

## Tags

conditioned law, exact profile, chart, total variation, height truncation, finishing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### One exact profile -/

/-- A rule with positive finishing probability is productive. -/
theorem isProductive_of_extinctionVector_ne_zero {Q : ∀ R, G.Production R → ℝ≥0∞} {R : V}
    (h : G.extinctionVector Q R ≠ 0) : G.IsProductive R := by
  by_contra hR
  have hE : IsEmpty (G.Derivation R) := not_nonempty_iff.mp fun hn =>
    hR ((nonempty_derivation_iff G R).mp hn)
  exact h (by rw [← tsum_derivMass, tsum_empty])

/-- **In class D the conditioned law is the pricing output of exactly one exact profile**: for a
strictly positive law in class D with a bounded Perron vector of radius above one, at a charge with
a floor and a bound, exactly one exact share profile has the conditioned rows as its pricing
output. -/
theorem existsUnique_isExactProfile_chart_eq_extinctionDualRows {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) (hbd : G.IsBoundedCharge γ) {Q : G.ProperLaw}
    (hpos : IsPositiveLaw Q) (hD : G.IsClassD Q.rows)
    (v : (G.meanMatrix Q.rows).BoundedPerronVector) (hv : 1 < v.radius) :
    ∃! m, (G.IsShareProfile m ∧ G.IsExactProfile γ m) ∧
      G.chart γ m = G.extinctionDualRows Q.rows := by
  have hq : ∀ R, 0 < G.extinctionVector Q.rows R :=
    extinctionVector_pos_of_hasFinishingFloor hD.2.2.2.1
  have hG : G.Productive := fun R => isProductive_of_extinctionVector_ne_zero (hq R).ne'
  obtain ⟨C, hC⟩ := hbd
  have hFS := hasFiniteExpectedSize_extinctionDualRows hD.2.2.1 Q v hv hD.2.2.2.1 hD.2.2.2.2
  have hmem : Q.conditionedLaw hq ∈ G.lawsOfFiniteExpectedCharge γ := by
    refine ⟨ProperLaw.isPositiveLaw_conditionedLaw hpos hq, fun R => ?_⟩
    have hle := expectedCharge_le_smul (γ := G.unitCharge) (γ' := γ) (c := C)
      (fun R p => by simpa [unitCharge] using hC R p) (Q.conditionedLaw hq).rows R
    rw [expectedCharge_unitCharge, Pi.smul_apply, smul_eq_mul] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hFS R)) hle
  exact existsUnique_isExactProfile_chart_eq hG hfl hmem

/-! ### The height conditionals -/

/-- The mass of the derivations of height at most `K` increases with `K`. -/
theorem monotone_heightMass (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    Monotone fun K => G.heightMass Q K R := by
  intro a b hab
  refine ENNReal.tsum_le_tsum fun τ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans hab) h2
  · exact zero_le
  · exact le_rfl

/-- `Q(height ≤ K)` tends to the finishing probability as `K` grows. -/
theorem tendsto_heightMass (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    Tendsto (fun K => G.heightMass Q K R) atTop (𝓝 (G.extinctionVector Q R)) := by
  have h : ⨆ K, G.heightMass Q K R = G.extinctionVector Q R := by
    simp only [heightMass]
    rw [← ENNReal.tsum_iSup_of_monotone, ← tsum_derivMass]
    · refine tsum_congr fun τ => le_antisymm (iSup_le fun K => ?_) ?_
      · split_ifs <;> simp
      · exact le_iSup_of_le τ.height (by simp)
    · intro τ a b hab
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · exact zero_le
      · exact le_rfl
  rw [← h]
  exact tendsto_atTop_iSup (monotone_heightMass Q R)

/-- **The total-variation distance of the height conditional to the conditioned masses**: for any
row function with `q(s)` positive and finite and `Q(height ≤ K) > 0`, the summed absolute
difference between `Q(τ | height ≤ K)` and `Q(τ)/q(s)` over the finite derivations from `s` is
`2·(1 − Q(height ≤ K)/q(s))`. -/
theorem tsum_heightConditioned_absDiff_eq (Q : ∀ R, G.Production R → ℝ≥0∞) {s : V}
    (hq0 : G.extinctionVector Q s ≠ 0) (hqt : G.extinctionVector Q s ≠ ⊤) {K : ℕ}
    (hH : G.heightMass Q K s ≠ 0) :
    ∑' τ : G.Derivation s,
        (((if τ.height ≤ K then G.derivMass Q τ else 0) / G.heightMass Q K s -
            G.derivMass Q τ / G.extinctionVector Q s) +
          (G.derivMass Q τ / G.extinctionVector Q s -
            (if τ.height ≤ K then G.derivMass Q τ else 0) / G.heightMass Q K s)) =
      2 * (1 - G.heightMass Q K s / G.extinctionVector Q s) := by
  set q := G.extinctionVector Q s with hqdef
  set H := G.heightMass Q K s with hHdef
  have hHq : H ≤ q := by
    rw [hHdef, hqdef, heightMass, ← tsum_derivMass]
    exact ENNReal.tsum_le_tsum fun τ => by split_ifs <;> simp
  have hHt : H ≠ ⊤ := ne_top_of_le_ne_top hqt hHq
  set DK : G.Derivation s → ℝ≥0∞ := fun τ => if τ.height ≤ K then G.derivMass Q τ else 0
  have hDK : ∑' τ, DK τ = H := rfl
  have hD : ∑' τ, G.derivMass Q τ = q := tsum_derivMass Q s
  have hDKle : ∀ τ, DK τ ≤ G.derivMass Q τ := fun τ => by
    simp only [DK]; split_ifs <;> simp
  -- the pointwise form
  have hpt : ∀ τ, ((DK τ / H - G.derivMass Q τ / q) + (G.derivMass Q τ / q - DK τ / H)) =
      (DK τ / H - DK τ / q) + (G.derivMass Q τ - DK τ) / q := by
    intro τ
    simp only [DK]
    split_ifs with h
    · have : G.derivMass Q τ / q ≤ G.derivMass Q τ / H := ENNReal.div_le_div_left hHq _
      rw [tsub_eq_zero_of_le this, tsub_self, ENNReal.zero_div, add_zero]
    · simp
  rw [tsum_congr hpt, ENNReal.tsum_add]
  have hdivq : ∀ f : G.Derivation s → ℝ≥0∞, ∑' τ, f τ / q = (∑' τ, f τ) / q := fun f => by
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  have hdivH : ∑' τ, DK τ / H = 1 := by
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [hDK, ENNReal.mul_inv_cancel hH hHt]
  have hsum1 : ∑' τ, DK τ / q ≠ ⊤ := by
    rw [hdivq, hDK]; exact ENNReal.div_ne_top hHt hq0
  rw [ENNReal.tsum_sub_of_le hsum1 (fun τ => ENNReal.div_le_div_left hHq _), hdivH, hdivq, hDK,
    hdivq, ENNReal.tsum_sub_of_le (by rw [hDK]; exact hHt) hDKle, hD, hDK, ENNReal.sub_div
      (fun _ _ => hq0), ENNReal.div_self hq0 hqt, two_mul]

/-- **The height conditionals tend to the conditioned law in total variation**: for a law whose
finishing probabilities are positive at every rule, the summed absolute difference between
`Q(τ | height ≤ K)` and the conditioned law's mass `Q_fin(τ)` over the finite derivations from `s`
tends to zero. Once `Q(height ≤ K) > 0` the sum is `2·(1 − Q(height ≤ K)/q(s))`
(`tsum_heightConditioned_absDiff_eq`), nonincreasing in `K` by `monotone_heightMass`. -/
theorem tendsto_tsum_heightConditioned_absDiff (Q : G.ProperLaw)
    (hq : ∀ R, G.extinctionVector Q.rows R ≠ 0) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (((if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s -
            G.derivMass (G.extinctionDualRows Q.rows) τ) +
          (G.derivMass (G.extinctionDualRows Q.rows) τ -
            (if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s)))
      atTop (𝓝 0) := by
  have hqt : ∀ R, G.extinctionVector Q.rows R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)
  have hlim := tendsto_heightMass Q.rows s
  have hev : ∀ᶠ K in atTop, G.heightMass Q.rows K s ≠ 0 :=
    hlim.eventually_ne (hq s)
  have hT : Tendsto (fun K => 2 * (1 - G.heightMass Q.rows K s / G.extinctionVector Q.rows s))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun K => G.heightMass Q.rows K s / G.extinctionVector Q.rows s) atTop
        (𝓝 1) := by
      rw [← ENNReal.div_self (hq s) (hqt s)]
      exact ENNReal.Tendsto.div_const hlim (Or.inl (hq s))
    have h2 : Tendsto (fun K => 1 - G.heightMass Q.rows K s / G.extinctionVector Q.rows s)
        atTop (𝓝 0) := by
      rw [← tsub_self (1 : ℝ≥0∞)]
      exact ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofNat_ne_top)
  refine hT.congr' ?_
  filter_upwards [hev] with K hK
  simp only [derivMass_extinctionDualRows Q.rows hq hqt]
  exact (tsum_heightConditioned_absDiff_eq Q.rows (hq s) (hqt s) hK).symm

/-- **The expected charge given height at most `K` tends to the expected charge of the conditioned
law**, in `[0, ∞]`: for a law whose finishing probabilities are positive at every rule, at every
charge. -/
theorem tendsto_tsum_heightConditioned_mul_accumulatedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : G.ProperLaw) (hq : ∀ R, 0 < G.extinctionVector Q.rows R) (s : V) :
    Tendsto (fun K => ∑' τ : G.Derivation s,
        (if τ.height ≤ K then G.derivMass Q.rows τ else 0) / G.heightMass Q.rows K s *
          τ.accumulatedCharge γ)
      atTop (𝓝 (G.expectedCharge γ (G.extinctionDualRows Q.rows) s)) := by
  have hq0 : ∀ R, G.extinctionVector Q.rows R ≠ 0 := fun R => (hq R).ne'
  have hqt : ∀ R, G.extinctionVector Q.rows R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)
  set q := G.extinctionVector Q.rows s
  -- the target as a mean over the finite derivations
  have hfin : G.extinctionVector (Q.conditionedLaw hq).rows s = 1 := by
    have := isFinishing_extinctionDualRows Q.rows hq0 hqt
    exact congrFun this s
  have htarget : G.expectedCharge γ (G.extinctionDualRows Q.rows) s =
      (∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ) * q⁻¹ := by
    rw [show G.extinctionDualRows Q.rows = (Q.conditionedLaw hq).rows from rfl,
      ← tsum_derivMass_mul_accumulatedCharge_eq γ (Q.conditionedLaw hq) hfin]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun τ => ?_
    change G.derivMass (G.extinctionDualRows Q.rows) τ * _ = _
    rw [derivMass_extinctionDualRows Q.rows hq0 hqt, div_eq_mul_inv]
    ring
  -- numerator increases to the full mean; denominator to `q`
  have hnum : Tendsto (fun K => ∑' τ : G.Derivation s,
      (if τ.height ≤ K then G.derivMass Q.rows τ else 0) * τ.accumulatedCharge γ) atTop
      (𝓝 (∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ)) := by
    have hmono : ∀ τ : G.Derivation s, Monotone fun K =>
        (if τ.height ≤ K then G.derivMass Q.rows τ else 0) * τ.accumulatedCharge γ := by
      intro τ a b hab
      refine mul_le_mul_left ?_ _
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans hab) h2
      · exact zero_le
      · exact le_rfl
    have hsup : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ =
        ⨆ K, ∑' τ : G.Derivation s,
          (if τ.height ≤ K then G.derivMass Q.rows τ else 0) * τ.accumulatedCharge γ := by
      rw [← ENNReal.tsum_iSup_of_monotone hmono]
      refine tsum_congr fun τ => le_antisymm ?_ (iSup_le fun K => ?_)
      · exact le_iSup_of_le τ.height (by simp)
      · split_ifs <;> simp
    rw [hsup]
    exact tendsto_atTop_iSup fun a b hab => ENNReal.tsum_le_tsum fun τ => hmono τ hab
  have hden : Tendsto (fun K => (G.heightMass Q.rows K s)⁻¹) atTop (𝓝 q⁻¹) :=
    tendsto_inv_iff.mpr (tendsto_heightMass Q.rows s)
  rw [htarget]
  have hprod := ENNReal.Tendsto.mul hnum (Or.inr (ENNReal.inv_ne_top.mpr (hq0 s))) hden
    (Or.inr (ENNReal.inv_ne_zero.mpr (hqt s)) |>.symm.elim Or.inl Or.inr)
  refine hprod.congr fun K => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ => ?_
  rw [div_eq_mul_inv]
  ring

/-- **The conditioned law is the law itself exactly when the law finishes**: for a law whose
finishing probabilities are positive at every rule, `Q_fin = Q` (as row functions) iff `q ≡ 1`. -/
theorem extinctionDualRows_eq_iff_isFinishing (Q : G.ProperLaw)
    (hq : ∀ R, G.extinctionVector Q.rows R ≠ 0) :
    G.extinctionDualRows Q.rows = Q.rows ↔ G.IsFinishing Q.rows := by
  have hqt : ∀ R, G.extinctionVector Q.rows R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (extinctionVector_le_one Q R)
  constructor
  · intro h
    have := isFinishing_extinctionDualRows Q.rows hq hqt
    rwa [h] at this
  · intro h
    funext R p
    rw [extinctionDualRows_apply, h]
    simp

end CountableSkeleton

end PricedGrammars
