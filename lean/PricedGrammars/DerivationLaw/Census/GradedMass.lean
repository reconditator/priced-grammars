/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Convex.ConvexPressure
public import PricedGrammars.DerivationLaw.BranchingProcess.GradedStrata
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Calculus.DataRate
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.Convex.GradedPressure
import PricedGrammars.Classical.Order.TsumMax
import PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup

/-!
# Total mass against the growth rate of the strata, and the abscissa of finiteness

A family graded by a size parameter carries two summaries of the same data: the
*strata*, one number `S n ∈ [0, ∞]` per size, and the *total mass* `Σ_n S n`.
This file relates the sign of the exponential growth rate of the strata to
finiteness of the total mass, and then locates the exponent at which the total
mass first becomes finite. It also collects several growth-rate and
`[0, ∞]`-summation facts used alongside: the growth rate read off a radius of
convergence, polynomially bounded sequences, the power-mean comparison of two
orders, and lower semicontinuity of sums.

## Main definitions

* `derivMass` — the total `β`-power mass of the complete derivations from a symbol.
* `derivMassAt` — the same total restricted to derivations of height at most `n`.

## Main results

### The dichotomy, abstractly

For `u : ℕ → ℝ≥0∞` write `expGrowthSup u` for the `limsup` of `log (u n) / n`.

The rate facts for sequences are in `PricedGrammars.Classical.SingularityAnalysis.ExpGrowthSup`: a
strictly negative rate with every term finite makes the total finite
(`ExpGrowth.tsum_ne_top_of_expGrowthSup_neg`), a strictly positive one makes it infinite with no
hypothesis on the terms (`ExpGrowth.tsum_eq_top_of_expGrowthSup_pos`), and a power multiplies the
rate (`ExpGrowth.expGrowthSup_rpow`).

### The dichotomy for the strata of a branching law

`derivMass L β R` is the total `β`-power mass of the complete derivations from `R`, and
`derivMass_eq_tsum_gradedSum` decomposes it over the strata of the total progeny.
Transporting the abstract dichotomy along that decomposition gives
`derivMass_ne_top_of_gradedPressure_neg` (which keeps the hypothesis that every
stratum `gradedSum L β n R` is finite) and `derivMass_eq_top_of_gradedPressure_pos`.

Every derivation has mass at most `1`, so the strata, the growth rate and
the total mass are non-increasing in the exponent: `gradedSum_antitone`,
`gradedPressure_antitone`, `derivMass_antitone`; hence finiteness of the total
mass passes from an exponent to every larger one (`derivMass_ne_top_of_le`).

`iSup_derivMassAt` — the height-truncated masses increase to the total mass, for
every real `β`; `derivMassAt_succ` gives their one-step recursion
at a rule, for `β ≥ 0`.

### The abscissa

For a function `P` satisfying `ConvexPressure.IsPressure` (convex, non-increasing and continuous on
`[0, ∞)`, positive at `0`, negative at `1`), the root `rootAt P 0` lies in `(0, 1)`
(`ConvexPressure.rootAt_zero_mem_Ioo`).

* `apply_pos_of_lt_rootAt_zero` — `P β > 0` for `0 ≤ β` strictly below the root
  (by one convexity inequality through the root and `1`).
* `isGLB_finiteMassSet`, `sInf_finiteMassSet_eq_rootAt_zero` — for any
  `Y : ℝ → ℝ≥0∞` with `P β < 0 → Y β ≠ ⊤` and `0 < P β → Y β = ⊤`, the root is
  the greatest lower bound (and the infimum) of the nonnegative exponents at
  which `Y` is finite.

### Growth rates of series and of grade sums

* `PathClassPressure.expGrowthSup_eq_log_of_tsum` — for finite terms, if the
  power series `∑ zⁿ u n` is finite for `0 < z < 1/r` and infinite for
  `z > 1/r` (with `r > 0`), then `expGrowthSup u = log r`.
* `PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly` — a sequence bounded by
  `C (n + 1)^K` with `C` finite has growth rate at most `0`.
* `PressureSlopeRatio.gradedSum_le_rpow_gradedSum`,
  `PressureSlopeRatio.gradedPressure_le_mul_div` — for `0 < β₁ ≤ β₂`,
  `S_n(β₂) ≤ S_n(β₁)^{β₂/β₁}` at every grade, and so
  `𝒫(β₂) ≤ (β₂/β₁)·𝒫(β₁)`.

### Sums in `[0, ∞]` under termwise convergence

* `BranchingCeiling.tsum_le_of_continuousWithinAt` — the Fatou-type consequence: a bound `K` on
  the sum over a set `s` passes to a point of the closure of `s` at which every term is
  continuous within `s`.

## Modeling decisions

* Strata and totals live in `ℝ≥0∞`, so every sum exists and an infinite stratum
  is a value rather than a failure of summability; growth rates live in `EReal`
  (`ExpGrowth.expGrowthSup`), so vanishing and infinite strata need no side
  conditions in the definition.
* `derivMass L β R` and `gradedSum L β n R` raise the mass `derivMass L w` of each
  complete derivation (the product of its production probabilities under the offspring
  law `L`) to the real power `β`; only complete (finite) derivations are summed.
  The grade of a derivation is its total progeny `nodeCount`.
* The abscissa results do not refer to `gradedPressure`: `P` is an abstract real
  function satisfying `ConvexPressure.IsPressure`, and the mass function `Y` is
  tied to `P` only by the two sign implications, so they apply to any
  presentation of the strata whose growth rate has these properties.
* Monotonicity in the exponent assumes every derivation from `R` has mass at most
  `1` (true for any probability law), stated as an explicit hypothesis.

## Scope

* The dichotomy is strict on both sides: at growth rate exactly `0` no statement
  is made.
* `derivMass_ne_top_of_gradedPressure_neg` assumes every stratum is finite; whether that hypothesis
  can be weakened is not
  addressed here.
* The abscissa identification assumes the `IsPressure` package and the two sign
  implications as hypotheses; this file does not prove that `gradedPressure` of
  any particular law satisfies them.
* The power-mean comparison and `ExpGrowth.expGrowthSup_rpow` need a positive (respectively
  nonnegative) order; negative orders are not covered.

## Tags

branching law, graded family, total mass, exponential growth rate, abscissa of
convergence, pressure, convexity
-/

@[expose] public section

open Filter Set

open scoped ENNReal Topology BigOperators

open ExpGrowth
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace GradedMass

/-! ### The total mass of a branching law at an exponent -/

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **total `β`-power mass** carried by the complete derivations from `R`. At
`β = 1` this is the total mass of the complete derivations; the graded strata refine it
by total progeny. -/
noncomputable def derivMass (L : ProperLaw G) (β : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, (DerivationLaw.derivMass L w) ^ β

/-- **The strata exhaust the total mass.** Each derivation lands in exactly one
stratum, namely the one indexed by its total progeny. -/
theorem derivMass_eq_tsum_gradedSum (L : ProperLaw G) (β : ℝ) (R : V) :
    derivMass L β R = ∑' n : ℕ, gradedSum L β n R := by
  rw [derivMass]
  simp only [gradedSum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun w => ?_
  rw [tsum_eq_single (nodeCount w) fun n hn => if_neg (fun hc => hn hc.symm)]
  simp

/-- **Finite total mass from a strictly negative growth rate of the strata**, every stratum being
finite. -/
theorem derivMass_ne_top_of_gradedPressure_neg (L : ProperLaw G) {β : ℝ} {R : V}
    (hfin : ∀ n, gradedSum L β n R ≠ ⊤) (h : gradedPressure L β R < 0) :
    derivMass L β R ≠ ⊤ := by
  rw [derivMass_eq_tsum_gradedSum]
  exact tsum_ne_top_of_expGrowthSup_neg hfin h

/-- **Infinite total mass from a strictly positive growth rate of the strata.** -/
theorem derivMass_eq_top_of_gradedPressure_pos (L : ProperLaw G) {β : ℝ} {R : V}
    (h : 0 < gradedPressure L β R) : derivMass L β R = ⊤ := by
  rw [derivMass_eq_tsum_gradedSum]
  exact tsum_eq_top_of_expGrowthSup_pos h

/-! ### Monotonicity in the exponent -/

/-- **The strata are non-increasing in the exponent**: no derivation carries weight above `1`,
so raising the exponent shrinks every term. -/
theorem gradedSum_antitone (L : ProperLaw G) {R : V} (n : ℕ) :
    Antitone fun β => gradedSum L β n R := by
  intro β₁ β₂ hβ
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hc : nodeCount w = n
  · rw [if_pos hc, if_pos hc]
    exact ENNReal.rpow_le_rpow_of_exponent_ge (DerivationLaw.weight_le_one L w) hβ
  · rw [if_neg hc, if_neg hc]

/-- **The growth rate is non-increasing in the exponent**, no derivation carrying weight
above `1`. -/
theorem gradedPressure_antitone (L : ProperLaw G) {R : V} :
    Antitone fun β => gradedPressure L β R := by
  intro β₁ β₂ hβ
  exact expGrowthSup_monotone fun n => gradedSum_antitone L n hβ

/-- **The total mass is non-increasing in the exponent**, no derivation carrying weight
above `1`. -/
theorem derivMass_antitone (L : ProperLaw G) {R : V} :
    Antitone fun β => derivMass L β R := by
  intro β₁ β₂ hβ
  exact ENNReal.tsum_le_tsum fun w =>
    ENNReal.rpow_le_rpow_of_exponent_ge (DerivationLaw.weight_le_one L w) hβ

/-- **Finiteness of the total mass is inherited upwards in the exponent**, no derivation
carrying weight above `1`. -/
theorem derivMass_ne_top_of_le (L : ProperLaw G) {β₁ β₂ : ℝ} {R : V} (hβ : β₁ ≤ β₂)
    (h : derivMass L β₁ R ≠ ⊤) : derivMass L β₂ R ≠ ⊤ :=
  ne_top_of_le_ne_top h (derivMass_antitone L hβ)

/-! ### The graded mass of the derivations of bounded height -/

/-- **The graded mass of the derivations of bounded height**: the total of the `β`-th powers of
the weights of the complete derivations from `R` whose height is at most `n`. It is the graded
sibling of the truncated mass `DerivationLaw.massAt`, which is the case `β = 1`. -/
noncomputable def derivMassAt (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, if DerivationLaw.height w ≤ n then (DerivationLaw.derivMass L w) ^ β else 0

/-- A rule has no derivation of height zero, so no mass at that height bound. -/
lemma derivMassAt_zero (L : ProperLaw G) (β : ℝ) {R : V} :
    derivMassAt L β 0 R = 0 := by
  have hz : ∀ w : G.Derivation R,
      (if DerivationLaw.height w ≤ 0 then (DerivationLaw.derivMass L w) ^ β else 0) = (0 : ℝ≥0∞)
          := by
    intro w
    cases w with
    | node p ch => exact if_neg (DerivationLaw.height_node_ne_zero p ch)
  rw [derivMassAt, tsum_congr hz, tsum_zero]

/-- **The truncated graded mass obeys the one-step recursion**, at every real order at least
zero: a derivation of height at most `n + 1` is a production at the root whose subderivations all
have height at most `n`. -/
lemma derivMassAt_succ (L : ProperLaw G) {β : ℝ} (hβ : 0 ≤ β) {R : V}
    (n : ℕ) :
    derivMassAt L β (n + 1) R =
      ∑ p : G.Production R,
        (L.productionLaw R p) ^ β * ∏ S : V, (derivMassAt L β n S) ^ (G.mult R p S) := by
  refine DerivationLaw.tsum_derivation _
    (fun _ w => if DerivationLaw.height w ≤ n then (DerivationLaw.derivMass L w) ^ β else 0)
    (fun p => (L.productionLaw R p) ^ β) ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), DerivationLaw.height (ch c.1 c.2) ≤ n
  · rw [if_pos ((DerivationLaw.height_node_le_succ p ch n).mpr H)]
    change (L.productionLaw R p * ∏ c : Σ S : V, Fin (G.mult R p S),
      DerivationLaw.derivMass L (ch c.1 c.2)) ^ β = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ, ← ENNReal.prod_rpow_of_nonneg hβ]
    exact congrArg _ (Finset.prod_congr rfl fun c _ => (if_pos (H c)).symm)
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((DerivationLaw.height_node_le_succ p ch n).mp hle c),
      Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

/-- A height bound carries no more than the whole graded mass. -/
lemma derivMassAt_le_derivMass (L : ProperLaw G) (β : ℝ) (n : ℕ) (R : V) :
    derivMassAt L β n R ≤ derivMass L β R := by
  rw [derivMassAt, derivMass]
  refine ENNReal.tsum_le_tsum fun w => ?_
  by_cases hw : DerivationLaw.height w ≤ n
  · rw [if_pos hw]
  · rw [if_neg hw]
    exact _root_.zero_le

/-- **The height bounds exhaust the graded mass.** Every derivation has a finite height, so every
finite part of the total is already captured at some height bound. -/
theorem iSup_derivMassAt (L : ProperLaw G) (β : ℝ) (R : V) :
    ⨆ n : ℕ, derivMassAt L β n R = derivMass L β R := by
  classical
  refine le_antisymm (iSup_le fun n => derivMassAt_le_derivMass L β n R) ?_
  rw [derivMass, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ w ∈ s, (DerivationLaw.derivMass L w) ^ β
      = ∑ w ∈ s, (if DerivationLaw.height w ≤ s.sup DerivationLaw.height then
          (DerivationLaw.derivMass L w) ^ β else 0) :=
        Finset.sum_congr rfl fun w hw => (if_pos (Finset.le_sup hw)).symm
    _ ≤ derivMassAt L β (s.sup DerivationLaw.height) R := ENNReal.sum_le_tsum s
    _ ≤ ⨆ n : ℕ, derivMassAt L β n R :=
        le_iSup (fun n : ℕ => derivMassAt L β n R) (s.sup DerivationLaw.height)

/-! ### The abscissa of finiteness -/

open ConvexPressure

variable {P : ℝ → ℝ}

/-- **Strict positivity strictly below the root.** For `P` satisfying `IsPressure` and
`0 ≤ β < rootAt P 0`, `0 < P β`, by convexity through the root and `1`, where `P` is
strictly negative. -/
theorem apply_pos_of_lt_rootAt_zero (h : IsPressure P) {β : ℝ} (hβ0 : 0 ≤ β)
    (hlt : β < rootAt P 0) : 0 < P β := by
  obtain ⟨hγ0, hγ1⟩ := ConvexPressure.rootAt_zero_mem_Ioo h
  set γ := rootAt P 0 with hγdef
  have hβ1 : β < 1 := hlt.trans hγ1
  set t : ℝ := (1 - γ) / (1 - β) with htdef
  have hden : (0 : ℝ) < 1 - β := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by
    rw [htdef, div_lt_one hden]; linarith
  have hkey : t * (1 - β) = 1 - γ := by
    rw [htdef, div_mul_cancel₀ _ (ne_of_gt hden)]
  have hcomb : t * β + (1 - t) * 1 = γ := by linear_combination -hkey
  have hconv := h.convexOn.2 (Set.mem_Ici.2 hβ0) (Set.mem_Ici.2 zero_le_one) ht0.le
    (by linarith : (0:ℝ) ≤ 1 - t) (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hcomb] at hconv
  have hroot : P γ = 0 := ConvexPressure.P_rootAt_zero_eq_zero h
  have hone : P 1 < 0 := h.apply_one_neg
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : t * P β ≤ 0 := by nlinarith
  have h2 : (1 - t) * P 1 < 0 := mul_neg_of_pos_of_neg (by linarith) hone
  linarith

/-- **The root is the greatest lower bound of the exponents with finite mass.** For `P` convex,
non-increasing and continuous on `[0, ∞)`, positive at `0` and negative at `1`, the root
`rootAt P 0` is the greatest lower bound of the nonnegative `β` at which the mass function `Y` is
finite, where `Y β` is finite when `P β < 0` and infinite when `0 < P β`. The mass function is tied
to the exponent only through these two sign implications, so the statement applies to any
presentation of the strata. -/
theorem isGLB_finiteMassSet (h : IsPressure P) {Y : ℝ → ℝ≥0∞}
    (hneg : ∀ β, P β < 0 → Y β ≠ ⊤) (hpos : ∀ β, 0 < P β → Y β = ⊤) :
    IsGLB {β : ℝ | 0 ≤ β ∧ Y β ≠ ⊤} (rootAt P 0) := by
  obtain ⟨hγ0, hγ1⟩ := ConvexPressure.rootAt_zero_mem_Ioo h
  set γ := rootAt P 0 with hγdef
  have hmem : ∀ β : ℝ, γ < β → β ≤ 1 → β ∈ {β : ℝ | 0 ≤ β ∧ Y β ≠ ⊤} := by
    intro β hγβ hβ1
    refine ⟨(hγ0.trans hγβ).le, hneg β ?_⟩
    exact ConvexPressure.P_neg_of_rootAt_zero_lt ⟨(hγ0.trans hγβ).le, hβ1⟩ hγβ
  constructor
  · rintro β ⟨hβ0, hβne⟩
    by_contra hcon
    exact hβne (hpos β (apply_pos_of_lt_rootAt_zero h hβ0 (not_le.1 hcon)))
  · intro c hc
    by_contra hcon
    obtain ⟨d, hγd, hdlt⟩ := exists_between (lt_min (not_le.1 hcon) hγ1)
    exact absurd (hc (hmem d hγd (le_of_lt (lt_of_lt_of_le hdlt (min_le_right _ _)))))
      (not_le.2 (lt_of_lt_of_le hdlt (min_le_left _ _)))

/-- **The root is the abscissa of finite mass**: for `P` convex, non-increasing and continuous on
`[0, ∞)`, positive at `0` and negative at `1`, under the same two sign implications as
`isGLB_finiteMassSet`, the infimum of the nonnegative exponents with finite mass is the root. -/
theorem sInf_finiteMassSet_eq_rootAt_zero (h : IsPressure P) {Y : ℝ → ℝ≥0∞}
    (hneg : ∀ β, P β < 0 → Y β ≠ ⊤) (hpos : ∀ β, 0 < P β → Y β = ⊤) :
    sInf {β : ℝ | 0 ≤ β ∧ Y β ≠ ⊤} = rootAt P 0 :=
  (isGLB_finiteMassSet h hneg hpos).csInf_eq
    ⟨1, zero_le_one, hneg 1 h.apply_one_neg⟩

end GradedMass

namespace PathClassPressure

/-- **The growth rate from the radius of convergence.** A sequence in `[0, ∞)` whose power series
converges strictly below a positive threshold's reciprocal and diverges strictly above it grows
exponentially at the logarithm of that threshold. -/
theorem expGrowthSup_eq_log_of_tsum {u : ℕ → ℝ≥0∞} (hu : ∀ n, u n ≠ ⊤) {r : ℝ} (hr : 0 < r)
    (hconv : ∀ z : ℝ, 0 < z → z * r < 1 → ∑' n : ℕ, ENNReal.ofReal z ^ n * u n ≠ ⊤)
    (hdiv : ∀ z : ℝ, 0 < z → 1 < z * r → ∑' n : ℕ, ENNReal.ofReal z ^ n * u n = ⊤) :
    ExpGrowth.expGrowthSup u = ((Real.log r : ℝ) : EReal) := by
  have hlog : ∀ z : ℝ, 0 < z → (ENNReal.ofReal z).log = ((Real.log z : ℝ) : EReal) := by
    intro z hz
    rw [ENNReal.log_ofReal, if_neg (by linarith)]
  have hfun : ∀ z : ℝ, (fun n : ℕ => ENNReal.ofReal z ^ n) * u
      = fun n : ℕ => ENNReal.ofReal z ^ n * u n := fun _ => funext fun _ => rfl
  have hup : ∀ z : ℝ, 0 < z → z * r < 1 →
      ExpGrowth.expGrowthSup u ≤ ((-Real.log z : ℝ) : EReal) := by
    intro z hz hzr
    have h0 : ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal z ^ n * u n) ≤ 0 :=
      ExpGrowth.expGrowthSup_le_zero_of_tsum_ne_top (hconv z hz hzr)
    have h1 : ((Real.log z : ℝ) : EReal) + ExpGrowth.expGrowthSup u
        ≤ ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal z ^ n * u n) := by
      rw [← hfun z, ← hlog z hz, ← ExpGrowth.expGrowthInf_pow]
      exact ExpGrowth.le_expGrowthSup_mul'
    have h2 := add_le_add_left (h1.trans h0) ((-Real.log z : ℝ) : EReal)
    rwa [add_right_comm, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add,
      zero_add] at h2
  have hlow : ∀ z : ℝ, 0 < z → 1 < z * r →
      ((-Real.log z : ℝ) : EReal) ≤ ExpGrowth.expGrowthSup u := by
    intro z hz hzr
    have hne : ∀ n : ℕ, ENNReal.ofReal z ^ n * u n ≠ ⊤ :=
      fun n => ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (hu n)
    have h0 : ¬ ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal z ^ n * u n) < 0 :=
      fun h => ExpGrowth.tsum_ne_top_of_expGrowthSup_neg hne h (hdiv z hz hzr)
    have h1 : ExpGrowth.expGrowthSup (fun n : ℕ => ENNReal.ofReal z ^ n * u n)
        ≤ ((Real.log z : ℝ) : EReal) + ExpGrowth.expGrowthSup u := by
      rw [← hfun z, ← hlog z hz]
      refine le_trans (ExpGrowth.expGrowthSup_mul_le ?_ ?_) ?_
      · exact Or.inl (by rw [ExpGrowth.expGrowthSup_pow, hlog z hz]; exact EReal.coe_ne_bot _)
      · exact Or.inl (by rw [ExpGrowth.expGrowthSup_pow, hlog z hz]; exact EReal.coe_ne_top _)
      · rw [ExpGrowth.expGrowthSup_pow]
    have h2 := add_le_add_left ((not_lt.1 h0).trans h1) ((-Real.log z : ℝ) : EReal)
    rwa [add_right_comm, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add,
      zero_add] at h2
  refine le_antisymm ?_ ?_
  · by_contra hcon
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcon)
    have hz : (0 : ℝ) < Real.exp (-t) := Real.exp_pos _
    have hlt : r < Real.exp t := by
      calc r = Real.exp (Real.log r) := (Real.exp_log hr).symm
        _ < Real.exp t := Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 ht1)
    have hzr : Real.exp (-t) * r < 1 := by
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-t))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have := hup _ hz hzr
    rw [Real.log_exp] at this
    simp only [neg_neg] at this
    exact absurd (lt_of_lt_of_le ht2 this) (lt_irrefl _)
  · by_contra hcon
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcon)
    have hz : (0 : ℝ) < Real.exp (-t) := Real.exp_pos _
    have hlt : Real.exp t < r := by
      calc Real.exp t < Real.exp (Real.log r) := Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 ht2)
        _ = r := Real.exp_log hr
    have hzr : 1 < Real.exp (-t) * r := by
      have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (-t))
      rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    have := hlow _ hz hzr
    rw [Real.log_exp] at this
    simp only [neg_neg] at this
    exact absurd (lt_of_lt_of_le ht1 this) (lt_irrefl _)

end PathClassPressure

/-! ### A sequence bounded by a polynomial has exponential growth rate at most zero -/

namespace PolynomialExpGrowth

/-- **The linear sequence grows subexponentially**: `log n / n` tends to zero. -/
theorem expGrowthSup_natCast : expGrowthSup (fun n : ℕ => (n : ℝ≥0∞)) = 0 := by
  rw [expGrowthSup]
  refine Filter.Tendsto.limsup_eq ?_
  have hcongr : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (n : ℝ≥0∞) / (n : EReal) = ((Real.log n / n : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : ((n : ℝ≥0∞)) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    have hntop : ((n : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top n
    rw [ENNReal.log_pos_real hn0 hntop, ENNReal.toReal_natCast, EReal.coe_div]
    rfl
  rw [Filter.tendsto_congr' hcongr]
  exact EReal.tendsto_coe.mpr Real.tendsto_log_div_natCast

/-- **A polynomially bounded sequence has growth rate at most zero.** -/
theorem expGrowthSup_le_zero_of_le_poly {u : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (K : ℕ)
    (h : ∀ n, u n ≤ C * ((n : ℝ≥0∞) + 1) ^ K) : expGrowthSup u ≤ 0 := by
  have hev : ∀ᶠ n : ℕ in atTop, u n ≤ (C * 2 ^ K) * (n : ℝ≥0∞) ^ K := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (h n).trans ?_
    have hle : ((n : ℝ≥0∞) + 1) ≤ 2 * (n : ℝ≥0∞) := by
      have : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
      calc (n : ℝ≥0∞) + 1 ≤ (n : ℝ≥0∞) + (n : ℝ≥0∞) := by gcongr
        _ = 2 * (n : ℝ≥0∞) := by ring
    calc C * ((n : ℝ≥0∞) + 1) ^ K ≤ C * (2 * (n : ℝ≥0∞)) ^ K := by gcongr
      _ = C * 2 ^ K * (n : ℝ≥0∞) ^ K := by rw [mul_pow, mul_assoc]
  refine le_trans (expGrowthSup_le_of_eventually_le
    (b := C * 2 ^ K) (ENNReal.mul_ne_top hC (ENNReal.pow_ne_top (by simp))) hev) ?_
  have hpow : (fun n : ℕ => (n : ℝ≥0∞) ^ K) = fun n : ℕ => (n : ℝ≥0∞) ^ (K : ℝ) := by
    funext n
    rw [ENNReal.rpow_natCast]
  rw [hpow, ExpGrowth.expGrowthSup_rpow (by positivity), expGrowthSup_natCast, mul_zero]

end PolynomialExpGrowth

namespace PressureSlopeRatio

open PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The power-mean monotonicity of a grade sum -/

/-- **A grade's census at a higher order is dominated by a power of its census at a lower order**:
`S_n(β₂) ≤ S_n(β₁)^{β₂/β₁}` for `0 < β₁ ≤ β₂`, an instance of `ENNReal.tsum_rpow_le_rpow_tsum`
applied to the grade's `β₁`-power masses. -/
theorem gradedSum_le_rpow_gradedSum (L : ProperLaw G) {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : β₁ ≤ β₂)
    (n : ℕ) (R : V) : gradedSum L β₂ n R ≤ gradedSum L β₁ n R ^ (β₂ / β₁) := by
  have hc : 1 ≤ β₂ / β₁ := (one_le_div h₁).2 h₂
  refine le_trans (le_of_eq ?_)
    (ENNReal.tsum_rpow_le_rpow_tsum
      (fun w : G.Derivation R => if nodeCount w = n then DerivationLaw.derivMass L w ^ β₁ else 0)
          hc)
  refine tsum_congr fun w => ?_
  by_cases hw : nodeCount w = n
  · rw [if_pos hw, if_pos hw, ← ENNReal.rpow_mul]
    congr 1
    field_simp
  · rw [if_neg hw, if_neg hw, ENNReal.zero_rpow_of_pos (by linarith)]

/-- **The growth rate per unit order is non-increasing**, in the form
`𝒫(β₂) ≤ (β₂/β₁)·𝒫(β₁)` for `0 < β₁ ≤ β₂` (in `EReal`), from the power-mean bound on every grade
and the scaling of a growth rate by a real power. -/
theorem gradedPressure_le_mul_div (L : ProperLaw G) {β₁ β₂ : ℝ} (h₁ : 0 < β₁) (h₂ : β₁ ≤ β₂)
    (R : V) : gradedPressure L β₂ R ≤ ((β₂ / β₁ : ℝ) : EReal) * gradedPressure L β₁ R := by
  have hc : (0 : ℝ) ≤ β₂ / β₁ := div_nonneg (by linarith) h₁.le
  calc gradedPressure L β₂ R
      = ExpGrowth.expGrowthSup (fun n => gradedSum L β₂ n R) := rfl
    _ ≤ ExpGrowth.expGrowthSup (fun n => gradedSum L β₁ n R ^ (β₂ / β₁)) :=
        ExpGrowth.expGrowthSup_monotone fun n => gradedSum_le_rpow_gradedSum L h₁ h₂ n R
    _ = ((β₂ / β₁ : ℝ) : EReal) * gradedPressure L β₁ R :=
        ExpGrowth.expGrowthSup_rpow hc _

end PressureSlopeRatio
end PricedGrammars

namespace PricedGrammars.BranchingCeiling

open Topology in
/-- **A Fatou bound in a parameter.** A sum of `[0, ∞]`-valued terms, each continuous within a set
`s` at a point `a` of its closure, is at most `K` at `a` when it is at most `K` on `s`. -/
theorem tsum_le_of_continuousWithinAt {α : Type*} {ι : Type*} [TopologicalSpace α]
    {f : ι → α → ENNReal} {s : Set α} {a : α} (hf : ∀ (i : ι), ContinuousWithinAt (f i) s a)
    (ha : a ∈ closure s) {K : ENNReal} (hK : ∀ x ∈ s, ∑' (i : ι), f i x ≤ K) :
    ∑' (i : ι), f i a ≤ K := by
  by_contra h
  push Not at h
  have := mem_closure_iff_nhdsWithin_neBot.1 ha
  have hev := ENNReal.eventually_lt_tsum_of_tendsto (l := 𝓝[s] a)
    (f := fun x i => f i x) (fun i => hf i) h
  obtain ⟨x, hx, hxs⟩ := (hev.and self_mem_nhdsWithin).exists
  exact (hx.trans_le (hK x hxs)).false

end PricedGrammars.BranchingCeiling
