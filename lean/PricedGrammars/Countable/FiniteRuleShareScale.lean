/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Classical.NonnegMatrix.CondensationSpectralRadius
public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Components
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.FiniteRuleFamily
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The chart at a share scale, and the spectral radius as the least share scale: finitely many rules

On a countable skeleton with finitely many rules (each rule may have countably
many productions), under a per-rule charge floor, this module reads the proper strictly positive
laws `Q` whose mean matrix `M_Q` has finite entries and whose charge per node `d^γ_Q` is finite
through unnormalised shares of a constant share scale. The *chart at share scale `𝔰`* prices `𝔰·sp`
for a share profile `sp`; its *read-off* at `Q` is the family point `sp^y/𝔰` at the discounted
expected charge `y = Γ̄^{γ,𝔰}_Q`. On a productive skeleton, for every `𝔰 ∈ (0, ∞)`, the chart at
share scale `𝔰` is a bijection from the share profiles onto these laws with `ρ(M_Q) < 𝔰`, inverted
by the read-off, with least fixed point `Γ̄^{γ,𝔰}_Q`; the images increase with `𝔰` and exhaust these
laws. The spectral radius of `M_Q` restricted to a component `C` lies strictly below the largest
share scale on `C` of any shares pricing `Q`, and is the infimum of these largest share scales. Such
a law is safe iff `ρ(M_Q) < 1`; what the share scales of the shares pricing a law say of its safety
is in `PricedGrammars.Countable.FiniteRuleShareScalePricedLaw`.

## Main definitions

* `CountableSkeleton.shareScaleChart` — the chart at share scale `𝔰`: `sp ↦ P_{𝔰·sp}`.
* `CountableSkeleton.shareScaleReadOff` — its read-off: `sp^y/𝔰` at `y = Γ̄^{γ,𝔰}_Q`.

## Main results

Throughout: finitely many rules (`[Finite V]`, or `[Fintype V]` with `[DecidableEq V]` where the
radius is read), `ρ` the finite library's `Matrix.realRadius` of `NonnegKernel.toMatrix`, and a
share scale `𝔰 ∈ (0, ∞)`.
* `CountableSkeleton.discountedExpectedCharge_ne_top_iff_of_finite` — positive charge, a law with
  `M_Q` and `d^γ_Q` finite: `Γ̄^{γ,𝔰}_Q` is finite at every rule iff `ρ(M_Q) < 𝔰`;
  `CountableSkeleton.exists_shareScale_lawFamily_eq_iff_of_finite` — so some point of the family
  has share scale `𝔰` at every rule iff `ρ(M_Q) < 𝔰`: no constant share scale `𝔰 ≤ ρ(M_Q)` has one.
* `CountableSkeleton.shareScaleChart_mem_of_finite`,
  `CountableSkeleton.shareScaleReadOff_shareScaleChart_of_finite`,
  `CountableSkeleton.image_shareScaleChart_of_finite`,
  `CountableSkeleton.bijOn_shareScaleChart_of_finite` — productive, a per-rule charge floor: the
  chart at share scale `𝔰` is a bijection from the share profiles onto the proper strictly
  positive laws with `M_Q`, `d^γ_Q` finite and `ρ(M_Q) < 𝔰`, inverted by the read-off.
* `CountableSkeleton.shareScaleChart_shareScaleReadOff_of_finite_of_isPositiveLaw`,
  `CountableSkeleton.chargedLfp_smul_eq_discountedExpectedCharge_of_chart_eq_rows` — on every
  countable skeleton with finitely many rules: under a per-rule charge floor, at a strictly positive
  law with `M_Q`, `d^γ_Q` finite and `ρ(M_Q) < 𝔰`, the chart at the read-off returns the law; and at
  a positive charge, where the chart at share scale `𝔰` of a share profile `sp` is the law `Q`, the
  least fixed point at `𝔰·sp` is `Γ̄^{γ,𝔰}_Q`.
* `CountableSkeleton.image_shareScaleChart_mono_of_finite`,
  `CountableSkeleton.exists_mem_image_shareScaleChart_of_finite` — productive, a per-rule charge
  floor: the images increase with `𝔰` and exhaust the strictly positive laws with `M_Q` and `d^γ_Q`
  finite; `CountableSkeleton.shareScaleChart_one`, `CountableSkeleton.shareScaleReadOff_one` — at
  `𝔰 = 1` the chart and the exact read-off (no hypothesis).
* `CountableSkeleton.isSolvedCharge_chargedLfp_of_tsum_chart_eq_one`,
  `CountableSkeleton.isSolvedCharge_chargedLfp_of_chart_eq_rows` — unnormalised shares whose chart
  has row mass one at every rule (the rows of a proper law) have a solved charge at their least
  fixed point, on every countable skeleton at every charge;
  `CountableSkeleton.chargedLfp_lawFamily_of_finite_of_isPositiveLaw` — at a positive charge, a
  strictly positive law and `y ∈ (0, ∞)^V`, the family point's least fixed point is `y` under (RF)
  at the family point.
* `CountableSkeleton.exists_componentRadius_lt_shareScale_of_chart_eq_rows` — positive charge, any
  proper `Q`: all unnormalised shares pricing `Q` exceed the radius of `M_Q` on the component `C`
  of any rule at some rule of `C`;
  `CountableSkeleton.IsSolvedCharge.exists_componentRadius_lt_shareScale_of_finite` — the same
  at any solved charge of any shares.
* `CountableSkeleton.componentRadius_isInf_shareScale_of_finite_of_isPositiveLaw` — a per-rule
  charge floor, a strictly positive law with `M_Q`, `d^γ_Q` finite: for every `ε > 0` some shares
  pricing `Q` have share scale below `ρ(M_Q|_C) + ε` on all of `C`; so `ρ(M_Q|_C)` is the infimum,
  never attained.
* `CountableSkeleton.isSafeLaw_iff_realRadius_lt_one_of_finite` — a strictly positive law with `M_Q`
  finite is safe iff `ρ(M_Q) < 1`.
* The (RF) forms, with a positive charge in place of the per-rule floor:
  `CountableSkeleton.shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor`,
  `CountableSkeleton.shareScaleReadOff_shareScaleChart_of_finite_of_hasPositiveRuleFloor`
  — (RF) at the profile `sp`;
  `CountableSkeleton.shareScaleChart_shareScaleReadOff_of_finite_of_hasPositiveRuleFloor` — (RF)
  at the read-off; `CountableSkeleton.image_shareScaleChart_of_finite_of_hasPositiveRuleFloor`,
  `CountableSkeleton.bijOn_shareScaleChart_of_finite_of_hasPositiveRuleFloor`,
  `CountableSkeleton.image_shareScaleChart_mono_of_finite_of_hasPositiveRuleFloor` — the chart
  from the profiles with (RF) onto the laws whose read-off has (RF);
  `CountableSkeleton.exists_mem_image_shareScaleChart_of_finite_of_hasPositiveRuleFloor`,
  `exists_shareScale_lt_componentRadius_add_of_isPositiveLaw_of_hasPositiveRuleFloor`,
  `CountableSkeleton.componentRadius_isInf_shareScale_of_isPositiveLaw_of_hasPositiveRuleFloor` —
  (RF) at one point of the law's family, which with finitely many rules is (RF) at every point
  (`CountableSkeleton.hasPositiveRuleFloor_lawFamily_of_finite`) and at the read-off at every
  share scale above the radius
  (`CountableSkeleton.hasPositiveRuleFloor_shareScaleReadOff_iff_of_finite`). The per-rule floor
  forms are their corollaries.
* The safe-law criterion by shares of share scale at most one, the share scale of a law that is
  not safe, and the attained share scales above one are in
  `PricedGrammars.Countable.FiniteRuleShareScalePricedLaw`, on any countable skeleton with
  finitely many rules.

## Modeling decisions

* **Pricing coordinates.** Every law here is given and read: "shares `m` price `Q`" is
  `G.chart γ m = Q.rows` at unnormalised shares `m` (the pricing output at the least fixed
  point), as in the finite library; the read-off is a family point, and nothing installs
  unnormalised shares or a law reached at a share scale other than one.
* **Share scales in `[0, ∞]`.** A share scale `s` is an element of `[0, ∞]` and every chart
  statement carries `s ≠ 0` and `s ≠ ⊤`; the comparison with the radius is `ENNReal.ofReal ρ < s`.
* **The radius.** `ρ(M_Q)` is `Matrix.realRadius (NonnegKernel.toMatrix M_Q)`, which reads an
  infinite entry as `0`; so the finiteness of `M_Q` is a separate hypothesis wherever the reading
  must be faithful, and the image of the chart is stated with it.
* **Components.** `ρ(M_Q|_C)` is the radius of the zero-padded block `Matrix.blockOn` of
  `toMatrix M_Q` on the component `CountableSkeleton.component G R` of a rule, the countable form
  of `Matrix.componentRadius`; "the infimum, never attained" is the strict bound at all shares
  pricing `Q` together with, for every `ε > 0`, shares pricing `Q` within `ε` of it on all of `C`.

## Scope

* The bijection of the chart at a share scale, its image and the inversion by the read-off assume a
  productive skeleton; on one that is not productive the chart need not be injective
  (`CountableSkeleton.PhantomReceiverWitness.phantomSkeleton_chart_not_injective`).
* Every statement that reads a spectral radius or the chart at a share scale needs finitely many
  rules; with infinitely many rules none of them is made (only the definitions, the identities at
  share scale one and the helpers on scaled shares and on a solved least fixed point are general).
* The laws are strictly positive with `M_Q` and `d^γ_Q` finite where the chart and the infimum
  are read; laws with an infinite charge per node or an infinite mean entry (whose family has
  share scale `⊤` at a rule) are not covered by them.
* The per-rule charge floor is used only through (RF) at shares of finite share scale (and for
  the positivity of the charge); each statement also has a form under (RF) at the shares it reads.
  The strict lower bound per component needs neither.
* The reading of `Γ̄^{γ,𝔰}_Q` by generation, the thinned grammar and the limits of the read-off as
  `𝔰` tends to the radius or to infinity are not stated here.

## Tags

countable skeleton, finitely many rules, countably many productions at each rule, share scale,
chart, read-off, discounted expected charge, spectral radius, component, Collatz–Wielandt, safe law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}

/-! ### The chart at a share scale and its read-off -/

variable (G) in
/-- **The chart at share scale `𝔰`** `χ^𝔰_γ : sp ↦ P_{𝔰·sp}`: the chart read at the unnormalised
shares `𝔰·sp`, the pricing output at their least fixed point. -/
def shareScaleChart (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0∞)
    (sp : ∀ R, G.Production R → ℝ≥0∞) : ∀ R, G.Production R → ℝ≥0∞ :=
  G.chart γ (s • sp)

variable (G) in
/-- **The read-off at share scale `𝔰`** of a law `Q`: the family point `sp^y_p/𝔰` at the discounted
expected charge `y = Γ̄^{γ,𝔰}_Q`, that is `Q(p|R)·Γ̄^{γ,𝔰}_Q(p)/(𝔰·Γ̄^{γ,𝔰}_Q(R))`. The entries of a
rule `R` with `Γ̄^{γ,𝔰}_Q(R) = ∞` are `0`. -/
def shareScaleReadOff (γ : ∀ R, G.Production R → ℝ≥0) (s : ℝ≥0∞) (Q : G.ProperLaw) :
    ∀ R, G.Production R → ℝ≥0∞ :=
  fun R p => G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s) R p / s

/-- **At share scale one the chart at a share scale is the chart.** -/
theorem shareScaleChart_one (γ : ∀ R, G.Production R → ℝ≥0) :
    G.shareScaleChart γ 1 = G.chart γ := by
  funext sp
  rw [shareScaleChart, one_smul]

/-- **At share scale one the read-off is the exact read-off.** -/
theorem shareScaleReadOff_one (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) :
    G.shareScaleReadOff γ 1 Q = G.chartInv γ Q := by
  funext R p
  rw [shareScaleReadOff, discountedExpectedCharge_one, div_one, chartInv]

/-- Scaling unnormalised shares by `𝔰 ∈ (0, ∞)` gives unnormalised shares. -/
theorem isUnnormalizedShares_smul {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    G.IsUnnormalizedShares (s • m) := fun R p =>
  ⟨ENNReal.mul_pos hs0 (hm R p).1.ne', ENNReal.mul_ne_top hs (hm R p).2⟩

/-- Scaling shares by `𝔰` scales their share scale by `𝔰`. -/
theorem shareScale_smul (s : ℝ≥0∞) (m : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.shareScale (s • m) R = s * G.shareScale m R := by
  rw [shareScale_apply, shareScale_apply]
  exact ENNReal.tsum_mul_left

/-- **The positive rule floor (RF) is unchanged by scaling the shares** by `𝔰 ∈ (0, ∞)`. -/
theorem hasPositiveRuleFloor_smul_iff {m : ∀ R, G.Production R → ℝ≥0∞} {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) : G.HasPositiveRuleFloor γ (s • m) ↔ G.HasPositiveRuleFloor γ m := by
  refine forall_congr' fun R => ?_
  have h : ∑' p, (s • m) R p / (γ R p : ℝ≥0∞) = s * ∑' p, m R p / (γ R p : ℝ≥0∞) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun p => by rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [h]
  simp [ENNReal.mul_eq_top, hs0, hs]

/-- **The positive rule floor (RF) along the family of a law does not depend on the point**, with
finitely many rules: for `y, y' ∈ (0, ∞)^V`, (RF) at the family point `sp^{y'}` gives (RF) at
`sp^y`. -/
theorem hasPositiveRuleFloor_lawFamily_of_finite [Finite V] (Q : G.ProperLaw) {y y' : V → ℝ≥0∞}
    (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) (hpos' : ∀ R, 0 < y' R)
    (hfin' : ∀ R, y' R ≠ ⊤) (h : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y')) :
    G.HasPositiveRuleFloor γ (G.lawFamily γ Q y) := by
  have := Fintype.ofFinite V
  set c : ℝ≥0∞ := ∑ S, y S / y' S with hc
  set e : ℝ≥0∞ := ∑ S, y' S / y S with he
  have hct : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun S _ => ENNReal.div_ne_top (hfin S) (hpos' S).ne'
  have het : e ≠ ⊤ := ENNReal.sum_ne_top.2 fun S _ => ENNReal.div_ne_top (hfin' S) (hpos S).ne'
  set C : ℝ≥0∞ := max 1 c with hC
  have hCt : C ≠ ⊤ := max_ne_top ENNReal.one_ne_top hct
  have hle : y ≤ c • y' := fun S => by
    rw [Pi.smul_apply, smul_eq_mul]
    exact (ENNReal.div_le_iff (hpos' S).ne' (hfin' S)).1
      (Finset.single_le_sum (f := fun S => y S / y' S) (fun _ _ => zero_le) (Finset.mem_univ S))
  have hinv : ∀ R, (y R)⁻¹ ≤ e * (y' R)⁻¹ := fun R => by
    have h1 : y' R / y R ≤ e :=
      Finset.single_le_sum (f := fun S => y' S / y S) (fun _ _ => zero_le) (Finset.mem_univ R)
    calc (y R)⁻¹ = y' R / y R * (y' R)⁻¹ := by
          rw [div_eq_mul_inv, mul_comm (y' R), mul_assoc,
            ENNReal.mul_inv_cancel (hpos' R).ne' (hfin' R), mul_one]
      _ ≤ e * (y' R)⁻¹ := by gcongr
  intro R
  have hterm : ∀ p : G.Production R, G.lawFamily γ Q y R p / (γ R p : ℝ≥0∞) ≤
      (C * e) * (G.lawFamily γ Q y' R p / (γ R p : ℝ≥0∞)) := fun p => by
    have hγ : G.prodCharge γ y p ≤ C * G.prodCharge γ y' p := by
      calc G.prodCharge γ y p ≤ G.prodCharge γ (c • y') p := prodCharge_mono γ hle p
        _ = γ R p + c * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y' S :=
          prodCharge_smul_eq γ c y' p
        _ ≤ C * γ R p + C * ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * y' S := by
          gcongr
          · exact le_mul_of_one_le_left zero_le (le_max_left 1 c)
          · exact le_max_right 1 c
        _ = C * G.prodCharge γ y' p := by rw [prodCharge, mul_add]
    simp only [lawFamily_apply, div_eq_mul_inv]
    calc Q.productionLaw R p * G.prodCharge γ y p * (y R)⁻¹ * (γ R p : ℝ≥0∞)⁻¹
        ≤ Q.productionLaw R p * (C * G.prodCharge γ y' p) * (e * (y' R)⁻¹) *
            (γ R p : ℝ≥0∞)⁻¹ := by gcongr; exact hinv R
      _ = C * e * (Q.productionLaw R p * G.prodCharge γ y' p * (y' R)⁻¹ *
            (γ R p : ℝ≥0∞)⁻¹) := by ring
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCt het) (h R))
    ((ENNReal.tsum_le_tsum hterm).trans_eq ENNReal.tsum_mul_left)

/-! ### The discounted expected charge with finitely many rules -/

/-- **The discounted expected charge is finite exactly below the share scale**: with finitely many
rules, at a positive charge, for a law with finite mean matrix and finite charge per node and `𝔰 ∈
(0, ∞)`, `Γ̄^{γ,𝔰}_Q` is finite at every rule iff `ρ(M_Q) < 𝔰`. -/
theorem discountedExpectedCharge_ne_top_iff_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    (∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤) ↔
      ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s :=
  NonnegKernel.potential_inv_smul_ne_top_iff hM (fun R => (chargePerNode_pos hγ Q R).ne') hd hs0 hs

/-- **A constant share scale along the family exactly above the radius**: with finitely many rules,
at a positive charge, for a law with finite mean matrix and finite charge per node and `𝔰 ∈ (0, ∞)`,
some `y ∈ (0, ∞)^V` gives the family share scale `𝔰` at every rule iff `ρ(M_Q) < 𝔰`. -/
theorem exists_shareScale_lawFamily_eq_iff_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    (∃ y : V → ℝ≥0∞, (∀ R, 0 < y R) ∧ (∀ R, y R ≠ ⊤) ∧
        ∀ R, G.shareScale (G.lawFamily γ Q y) R = s) ↔
      ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s := by
  rw [← discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs]
  constructor
  · rintro ⟨y, hpos, hfin, h⟩
    exact (exists_shareScale_lawFamily_le_iff hγ Q hs0 hs).1
      ⟨y, fun R => ⟨hpos R, hfin R⟩, fun R => (h R).le⟩
  · intro hfin
    exact ⟨_, discountedExpectedCharge_pos hγ Q hs, hfin,
      shareScale_lawFamily_discountedExpectedCharge hγ Q hs0 hs hfin⟩

/-! ### The chart at a share scale -/

/-- **Unnormalised shares whose chart has row mass one have a solved charge at their least fixed
point**, on every countable skeleton at every charge: where the least fixed point were `∞` each
entry of the row would be `0` or `∞`, and where it were `0` each entry would be `0`. -/
theorem isSolvedCharge_chargedLfp_of_tsum_chart_eq_one {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (h : ∀ R, ∑' p, G.chart γ m R p = 1) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) where
  pos R := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have h1 := h R
    have hz : ∀ p, G.chart γ m R p = 0 := fun p => by
      rw [chart_apply, pricingOutput_apply, h0, mul_zero, ENNReal.zero_div]
    simp only [hz, tsum_zero] at h1
    exact zero_ne_one h1
  ne_top R := by
    intro htop
    have h1 := h R
    obtain ⟨p, hp⟩ : ∃ p, G.chart γ m R p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp only [hcon, tsum_zero] at h1
      exact zero_ne_one h1
    have hp' : G.chart γ m R p = ⊤ := by
      rw [chart_apply, pricingOutput_apply, htop, ENNReal.mul_top (hm R p).1.ne'] at hp ⊢
      by_cases hc : G.prodCharge γ (G.chargedLfp γ m) p = ⊤
      · rw [hc, ENNReal.div_top] at hp
        exact absurd rfl hp
      · exact ENNReal.top_div_of_ne_top hc
    have hle : G.chart γ m R p ≤ ∑' q, G.chart γ m R q := ENNReal.le_tsum p
    rw [hp', h1, top_le_iff] at hle
    exact ENNReal.one_ne_top hle
  fixed := chargedPhiAtShares_chargedLfp γ m

/-- **Unnormalised shares pricing a proper law have a solved charge at their least fixed point**, on
every countable skeleton at every charge. -/
theorem isSolvedCharge_chargedLfp_of_chart_eq_rows {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) {Q : G.ProperLaw} (h : G.chart γ m = Q.rows) :
    G.IsSolvedCharge γ m (G.chargedLfp γ m) :=
  isSolvedCharge_chargedLfp_of_tsum_chart_eq_one hm fun R => by rw [h]; exact Q.tsum_rows R

/-- **The family point's least fixed point is `y`**, with finitely many rules, at a positive charge
and a strictly positive law, under the positive rule floor (RF) at the family point, on every
countable skeleton: (RF) and the solved charge `y` make the least fixed point a solved charge, and
with finitely many rules a solved charge is unique. Here `y` is finite and positive at every rule.
-/
theorem chargedLfp_lawFamily_of_finite_of_isPositiveLaw [Finite V] (hγ : G.IsPositiveCharge γ)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R)
    (hfin : ∀ R, y R ≠ ⊤) (hrf : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y)) :
    G.chargedLfp γ (G.lawFamily γ Q y) = y := by
  have hs := (lawFamily_prices hγ hQ hpos hfin).1
  exact (isSolvedCharge_chargedLfp_of_isSolvedCharge hrf hs.solved
    ).eq_of_finite_of_isUnnormalizedShares hγ hs.shares hs.solved

/-- **The chart at share scale `𝔰` prices a profile into the laws below the scale, under the
positive rule floor (RF) at the profile**: with finitely many rules, productive, a positive charge,
`𝔰 ∈ (0, ∞)` and a share profile `sp` with (RF) at `sp`, the chart at share scale `𝔰` is the rows of
a strictly positive law `Q` with `M_Q` and `d^γ_Q` finite and `ρ(M_Q) < 𝔰`, whose read-off at share
scale `𝔰` is `sp`, and the least fixed point at `𝔰·sp` is `Γ̄^{γ,𝔰}_Q`. -/
theorem shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor [Fintype V] [DecidableEq V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (hRF : G.HasPositiveRuleFloor γ sp) :
    ∃ Q : G.ProperLaw, Q.rows = G.shareScaleChart γ s sp ∧ IsPositiveLaw Q ∧
      (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧ (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
      ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s ∧
      G.shareScaleReadOff γ s Q = sp ∧
      G.chargedLfp γ (s • sp) = G.discountedExpectedCharge γ Q.rows s := by
  have hm := isUnnormalizedShares_smul hsp.1 hs0 hs
  have hms : ∀ R, G.shareScale (s • sp) R = s := fun R => by
    rw [shareScale_smul, hsp.2 R, mul_one]
  have hmst : ∀ R, G.shareScale (s • sp) R ≠ ⊤ := fun R => by rw [hms R]; exact hs
  have hx := isSolvedCharge_chargedLfp hG hm ((hasPositiveRuleFloor_smul_iff hs0 hs).2 hRF)
  set x := G.chargedLfp γ (s • sp) with hx_def
  set Q := hx.pricedLaw with hQ_def
  have hrows : Q.rows = G.pricingOutput γ (s • sp) x := hx.pricedLaw_rows
  have hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R S => by
    rw [hrows]
    exact hx.meanMatrix_apply_ne_top (hmst R) S
  have hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤ := fun R => by
    rw [hrows]
    exact hx.chargePerNode_ne_top (hmst R)
  have hsol : G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • x = s • x := by
    funext R
    rw [hrows, hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R, hms R]
    rfl
  have hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hx.ne_top R) ((isLeast_discountedExpectedCharge γ Q.rows hs0 hs).2 hsol R)
  have hρ := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs).1 hfin
  have hfam : G.lawFamily γ Q x = s • sp := hx.lawFamily_pricedLaw hγ
  have hxeq : x = G.discountedExpectedCharge γ Q.rows s := by
    have hmem : x ∈ {y : V → ℝ≥0∞ | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧
        ∀ R, G.shareScale (G.lawFamily γ Q y) R = s} :=
      ⟨fun R => ⟨hx.pos R, hx.ne_top R⟩, fun R => by rw [hfam, hms R]⟩
    rw [shareScale_lawFamily_eq_set hγ Q hs0 hs hfin] at hmem
    obtain ⟨h, ⟨hh, hhfin⟩, hxh⟩ := hmem
    rw [← hxh, NonnegKernel.eq_zero_of_isScaledHarmonic_of_ofReal_realRadius_lt hM hs hρ hh hhfin]
    exact add_zero _
  refine ⟨Q, rfl, hx.isPositiveLaw_pricedLaw hm, hM, hd, hρ, ?_, hxeq⟩
  funext R p
  rw [shareScaleReadOff, ← hxeq, hfam, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right hs0 hs]

/-- **The chart at share scale `𝔰` prices a profile into the laws below the scale**: with finitely
many rules, productive, a per-rule charge floor, `𝔰 ∈ (0, ∞)` and a share profile `sp`, the chart
at share scale `𝔰` is the rows of a strictly positive law `Q` with `M_Q` and `d^γ_Q` finite and
`ρ(M_Q) < 𝔰`, whose read-off at share scale `𝔰` is `sp`, and the least fixed point at `𝔰·sp` is
`Γ̄^{γ,𝔰}_Q`. -/
theorem shareScaleChart_mem_of_finite [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) :
    ∃ Q : G.ProperLaw, Q.rows = G.shareScaleChart γ s sp ∧ IsPositiveLaw Q ∧
      (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧ (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
      ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s ∧
      G.shareScaleReadOff γ s Q = sp ∧
      G.chargedLfp γ (s • sp) = G.discountedExpectedCharge γ Q.rows s :=
  shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor hG hfl.isPositiveCharge hs0 hs hsp
    (hfl.hasPositiveRuleFloor_of_isShareProfile hsp)

/-- The read-off at share scale `𝔰 ∈ (0, ∞)`, scaled by `𝔰`, is the family point at the discounted
expected charge. -/
theorem smul_shareScaleReadOff {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) (Q : G.ProperLaw) :
    s • G.shareScaleReadOff γ s Q = G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s) := by
  funext R p
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, shareScaleReadOff, ENNReal.mul_div_cancel hs0 hs]

/-- **The positive rule floor (RF) at the read-off at share scale `𝔰` is (RF) along the family**:
with finitely many rules, at a positive charge, for a law with `M_Q`, `d^γ_Q` finite and `ρ(M_Q) < 𝔰
∈ (0, ∞)`, (RF) at the read-off holds iff it holds at the family point `sp^y` of any `y ∈ (0, ∞)^V`.
-/
theorem hasPositiveRuleFloor_shareScaleReadOff_iff_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s)
    {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R) (hfin : ∀ R, y R ≠ ⊤) :
    G.HasPositiveRuleFloor γ (G.shareScaleReadOff γ s Q) ↔
      G.HasPositiveRuleFloor γ (G.lawFamily γ Q y) := by
  have hDfin := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs).2 hρ
  have hDpos := discountedExpectedCharge_pos hγ Q hs
  rw [← hasPositiveRuleFloor_smul_iff hs0 hs, smul_shareScaleReadOff hs0 hs]
  exact ⟨hasPositiveRuleFloor_lawFamily_of_finite Q hpos hfin hDpos hDfin,
    hasPositiveRuleFloor_lawFamily_of_finite Q hDpos hDfin hpos hfin⟩

/-- **The read-off at share scale `𝔰` inverts the chart there, under the positive rule floor (RF) at
the read-off**: with finitely many rules, a positive charge, a strictly positive law with `M_Q` and
`d^γ_Q` finite and `ρ(M_Q) < 𝔰 ∈ (0, ∞)`, with (RF) at its read-off at share scale `𝔰`: the read-off
is a share profile and the chart at share scale `𝔰` returns `Q`. -/
theorem shareScaleChart_shareScaleReadOff_of_finite_of_hasPositiveRuleFloor [Fintype V]
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s)
    (hRF : G.HasPositiveRuleFloor γ (G.shareScaleReadOff γ s Q)) :
    G.IsShareProfile (G.shareScaleReadOff γ s Q) ∧
      G.shareScaleChart γ s (G.shareScaleReadOff γ s Q) = Q.rows := by
  have hfin := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs).2 hρ
  have hpos := discountedExpectedCharge_pos hγ Q hs
  refine ⟨isShareProfile_lawFamily_div hγ hQ hs0 hs hfin, ?_⟩
  have hrf : G.HasPositiveRuleFloor γ
      (G.lawFamily γ Q (G.discountedExpectedCharge γ Q.rows s)) := by
    rw [← smul_shareScaleReadOff hs0 hs]
    exact (hasPositiveRuleFloor_smul_iff hs0 hs).2 hRF
  rw [shareScaleChart, smul_shareScaleReadOff hs0 hs, chart,
    chargedLfp_lawFamily_of_finite_of_isPositiveLaw hγ hQ hpos hfin hrf]
  exact pricingOutput_lawFamily hγ Q hpos hfin

/-- **The read-off at share scale `𝔰` inverts the chart there**, on every countable skeleton with
finitely many rules: under a per-rule charge floor, at a strictly positive law with `M_Q` and
`d^γ_Q` finite and `ρ(M_Q) < 𝔰 ∈ (0, ∞)`, the read-off is a share profile and the chart at share
scale `𝔰` returns `Q`. -/
theorem shareScaleChart_shareScaleReadOff_of_finite_of_isPositiveLaw [Fintype V] [DecidableEq V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    (hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s) :
    G.IsShareProfile (G.shareScaleReadOff γ s Q) ∧
      G.shareScaleChart γ s (G.shareScaleReadOff γ s Q) = Q.rows := by
  have hγ := hfl.isPositiveCharge
  have hfin := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs).2 hρ
  exact shareScaleChart_shareScaleReadOff_of_finite_of_hasPositiveRuleFloor hγ hQ hM hd hs0 hs
    hρ (hfl.hasPositiveRuleFloor_of_isShareProfile (isShareProfile_lawFamily_div hγ hQ hs0 hs hfin))

/-- **The chart at share scale `𝔰` is inverted by its read-off, under the positive rule floor (RF)
at the profile**: with finitely many rules, productive, a positive charge and `𝔰 ∈ (0, ∞)`, if the
chart at share scale `𝔰` of a share profile `sp` with (RF) at `sp` is the law `Q`, the read-off of
`Q` at share scale `𝔰` is `sp`. -/
theorem shareScaleReadOff_shareScaleChart_of_finite_of_hasPositiveRuleFloor [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    (hRF : G.HasPositiveRuleFloor γ sp) {Q : G.ProperLaw}
    (h : G.shareScaleChart γ s sp = Q.rows) : G.shareScaleReadOff γ s Q = sp := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨Q', hQ', -, -, -, -, hread, -⟩ :=
    shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs hsp hRF
  rw [← ProperLaw.rows_injective (hQ'.trans h)]
  exact hread

/-- **The chart at share scale `𝔰` is inverted by its read-off**: with finitely many rules,
productive, a per-rule charge floor and `𝔰 ∈ (0, ∞)`, if the chart at share scale `𝔰` of a share
profile `sp` is the law `Q`, the read-off of `Q` at share scale `𝔰` is `sp`. -/
theorem shareScaleReadOff_shareScaleChart_of_finite [Finite V]
    (hG : G.Productive) (hfl : G.HasPerRuleChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs : s ≠ ⊤) {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp)
    {Q : G.ProperLaw} (h : G.shareScaleChart γ s sp = Q.rows) :
    G.shareScaleReadOff γ s Q = sp :=
  shareScaleReadOff_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hfl.isPositiveCharge hs0
    hs hsp (hfl.hasPositiveRuleFloor_of_isShareProfile hsp) h

/-- **The least fixed point at `𝔰·sp` is the discounted expected charge**, on every countable
skeleton with finitely many rules: at a positive charge and `𝔰 ∈ (0, ∞)`, if the chart at share
scale `𝔰` of a share profile `sp` is the law `Q`, then `Γ̄_{γ,𝔰·sp} = Γ̄^{γ,𝔰}_Q`. -/
theorem chargedLfp_smul_eq_discountedExpectedCharge_of_chart_eq_rows [Finite V]
    (hγ : G.IsPositiveCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    {sp : ∀ R, G.Production R → ℝ≥0∞} (hsp : G.IsShareProfile sp) {Q₀ : G.ProperLaw}
    (h : G.shareScaleChart γ s sp = Q₀.rows) :
    G.chargedLfp γ (s • sp) = G.discountedExpectedCharge γ Q₀.rows s := by
  have := Fintype.ofFinite V
  classical
  have hm := isUnnormalizedShares_smul hsp.1 hs0 hs
  have hms : ∀ R, G.shareScale (s • sp) R = s := fun R => by
    rw [shareScale_smul, hsp.2 R, mul_one]
  have hmst : ∀ R, G.shareScale (s • sp) R ≠ ⊤ := fun R => by rw [hms R]; exact hs
  have hx := isSolvedCharge_chargedLfp_of_chart_eq_rows hm h
  set x := G.chargedLfp γ (s • sp) with hx_def
  set Q := hx.pricedLaw with hQ_def
  have hrows : Q.rows = G.pricingOutput γ (s • sp) x := hx.pricedLaw_rows
  have hQQ : Q = Q₀ := ProperLaw.rows_injective (hrows.trans h)
  have hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ := fun R S => by
    rw [hrows]
    exact hx.meanMatrix_apply_ne_top (hmst R) S
  have hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤ := fun R => by
    rw [hrows]
    exact hx.chargePerNode_ne_top (hmst R)
  have hsol : G.chargePerNode γ Q.rows + G.meanMatrix Q.rows • x = s • x := by
    funext R
    rw [hrows, hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul R, hms R]
    rfl
  have hfin : ∀ R, G.discountedExpectedCharge γ Q.rows s R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top (hx.ne_top R) ((isLeast_discountedExpectedCharge γ Q.rows hs0 hs).2 hsol R)
  have hρ := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q hM hd hs0 hs).1 hfin
  have hfam : G.lawFamily γ Q x = s • sp := hx.lawFamily_pricedLaw hγ
  have hmem : x ∈ {y : V → ℝ≥0∞ | (∀ R, 0 < y R ∧ y R ≠ ⊤) ∧
      ∀ R, G.shareScale (G.lawFamily γ Q y) R = s} :=
    ⟨fun R => ⟨hx.pos R, hx.ne_top R⟩, fun R => by rw [hfam, hms R]⟩
  rw [shareScale_lawFamily_eq_set hγ Q hs0 hs hfin] at hmem
  obtain ⟨hh0, ⟨hh, hhfin⟩, hxh⟩ := hmem
  rw [← hQQ, ← hxh, NonnegKernel.eq_zero_of_isScaledHarmonic_of_ofReal_realRadius_lt hM hs hρ hh
    hhfin]
  exact add_zero _

/-- **The image of the chart at share scale `𝔰`**: with finitely many rules, productive, a per-rule
charge floor and `𝔰 ∈ (0, ∞)`, the laws priced by the chart at share scale `𝔰` over the share
profiles are exactly the strictly positive laws with `M_Q` and `d^γ_Q` finite and `ρ(M_Q) < 𝔰`. -/
theorem image_shareScaleChart_of_finite [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    G.shareScaleChart γ s '' {sp | G.IsShareProfile sp} =
      ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
          ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s} := by
  ext P
  constructor
  · rintro ⟨sp, hsp, rfl⟩
    obtain ⟨Q, hQ, hpos, hM, hd, hρ, -, -⟩ := shareScaleChart_mem_of_finite hG hfl hs0 hs hsp
    exact ⟨Q, ⟨hpos, hM, hd, hρ⟩, hQ⟩
  · rintro ⟨Q, ⟨hpos, hM, hd, hρ⟩, rfl⟩
    obtain ⟨h1, h2⟩ := shareScaleChart_shareScaleReadOff_of_finite_of_isPositiveLaw hfl hpos hM hd
      hs0 hs hρ
    exact ⟨_, h1, h2⟩

/-- **The chart at share scale `𝔰` is a bijection**: with finitely many rules and countably many
productions at each rule, productive, a per-rule charge floor and `𝔰 ∈ (0, ∞)`, the chart at share
scale `𝔰` is a bijection from the share profiles onto the strictly positive laws with `M_Q` and
`d^γ_Q` finite and `ρ(M_Q) < 𝔰`. -/
theorem bijOn_shareScaleChart_of_finite [Fintype V] [DecidableEq V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    Set.BijOn (G.shareScaleChart γ s) {sp | G.IsShareProfile sp}
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
          ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s}) := by
  rw [← image_shareScaleChart_of_finite hG hfl hs0 hs]
  refine ⟨fun sp hsp => ⟨sp, hsp, rfl⟩, fun sp₁ h₁ sp₂ h₂ heq => ?_, fun _ hP => hP⟩
  obtain ⟨Q, hQ, -, -, -, -, hread, -⟩ := shareScaleChart_mem_of_finite hG hfl hs0 hs h₁
  rw [← hread]
  exact shareScaleReadOff_shareScaleChart_of_finite hG hfl hs0 hs h₂ (heq.symm.trans hQ.symm)

/-- **The images increase with the share scale**: with finitely many rules, productive, a per-rule
charge floor and `0 < 𝔰 ≤ 𝔰' < ∞`, every law priced by the chart at share scale `𝔰` is priced by
the chart at share scale `𝔰'`. -/
theorem image_shareScaleChart_mono_of_finite [Finite V] (hG : G.Productive)
    (hfl : G.HasPerRuleChargeFloor γ) {s s' : ℝ≥0∞} (hs0 : s ≠ 0) (hs' : s' ≠ ⊤)
    (hss : s ≤ s') :
    G.shareScaleChart γ s '' {sp | G.IsShareProfile sp} ⊆
      G.shareScaleChart γ s' '' {sp | G.IsShareProfile sp} := by
  have := Fintype.ofFinite V
  classical
  rw [image_shareScaleChart_of_finite hG hfl hs0 (ne_top_of_le_ne_top hs' hss),
    image_shareScaleChart_of_finite hG hfl ((pos_iff_ne_zero.2 hs0).trans_le hss).ne' hs']
  rintro P ⟨Q, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact ⟨Q, ⟨h1, h2, h3, h4.trans_le hss⟩, rfl⟩

/-- **The images exhaust the laws**: with finitely many rules, productive and a per-rule charge
floor, every strictly positive law with `M_Q` and `d^γ_Q` finite is priced by the chart at some
share scale `𝔰 ∈ (0, ∞)`. -/
theorem exists_mem_image_shareScaleChart_of_finite [Finite V]
    (hG : G.Productive) (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) :
    ∃ s : ℝ≥0∞, s ≠ 0 ∧ s ≠ ⊤ ∧ Q.rows ∈ G.shareScaleChart γ s '' {sp | G.IsShareProfile sp} := by
  have := Fintype.ofFinite V
  classical
  set s := ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius + 1
  have hs0 : s ≠ 0 := by simp [s]
  have hs : s ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  refine ⟨s, hs0, hs, ?_⟩
  rw [image_shareScaleChart_of_finite hG hfl hs0 hs]
  exact ⟨Q, ⟨hQ, hM, hd, ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero⟩, rfl⟩

/-- **The image of the chart at share scale `𝔰`, under the positive rule floor (RF) at the shares**:
with finitely many rules, productive, a positive charge and `𝔰 ∈ (0, ∞)`, the laws priced by the
chart at share scale `𝔰` over the share profiles with (RF) are exactly the strictly positive laws
with `M_Q` and `d^γ_Q` finite and `ρ(M_Q) < 𝔰` whose read-off at share scale `𝔰` has (RF). -/
theorem image_shareScaleChart_of_finite_of_hasPositiveRuleFloor [Fintype V] [DecidableEq V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    G.shareScaleChart γ s '' {sp | G.IsShareProfile sp ∧ G.HasPositiveRuleFloor γ sp} =
      ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
          ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s ∧
            G.HasPositiveRuleFloor γ (G.shareScaleReadOff γ s Q)} := by
  ext P
  constructor
  · rintro ⟨sp, ⟨hsp, hRF⟩, rfl⟩
    obtain ⟨Q, hQ, hpos, hM, hd, hρ, hread, -⟩ :=
      shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs hsp hRF
    exact ⟨Q, ⟨hpos, hM, hd, hρ, hread ▸ hRF⟩, hQ⟩
  · rintro ⟨Q, ⟨hpos, hM, hd, hρ, hRF⟩, rfl⟩
    obtain ⟨h1, h2⟩ := shareScaleChart_shareScaleReadOff_of_finite_of_hasPositiveRuleFloor hγ
      hpos hM hd hs0 hs hρ hRF
    exact ⟨_, ⟨h1, hRF⟩, h2⟩

/-- **The chart at share scale `𝔰` is a bijection, under the positive rule floor (RF) at the
shares**: with finitely many rules, productive, a positive charge and `𝔰 ∈ (0, ∞)`, the chart at
share scale `𝔰` is a bijection from the share profiles with (RF) onto the strictly positive laws
with `M_Q` and `d^γ_Q` finite and `ρ(M_Q) < 𝔰` whose read-off at share scale `𝔰` has (RF). -/
theorem bijOn_shareScaleChart_of_finite_of_hasPositiveRuleFloor [Fintype V] [DecidableEq V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤) :
    Set.BijOn (G.shareScaleChart γ s) {sp | G.IsShareProfile sp ∧ G.HasPositiveRuleFloor γ sp}
      (ProperLaw.rows '' {Q | IsPositiveLaw Q ∧ (∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) ∧
        (∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) ∧
          ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s ∧
            G.HasPositiveRuleFloor γ (G.shareScaleReadOff γ s Q)}) := by
  rw [← image_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs]
  refine ⟨fun sp hsp => ⟨sp, hsp, rfl⟩, fun sp₁ h₁ sp₂ h₂ heq => ?_, fun _ hP => hP⟩
  obtain ⟨Q, hQ, -, -, -, -, hread, -⟩ :=
    shareScaleChart_mem_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs h₁.1 h₁.2
  rw [← hread]
  exact shareScaleReadOff_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs h₂.1 h₂.2
    (heq.symm.trans hQ.symm)

/-- **The images increase with the share scale, under the positive rule floor (RF) at the shares**:
with finitely many rules, productive, a positive charge and `0 < 𝔰 ≤ 𝔰' < ∞`, every law priced by
the chart at share scale `𝔰` at a share profile with (RF) is priced by the chart at share scale `𝔰'`
at a share profile with (RF). -/
theorem image_shareScaleChart_mono_of_finite_of_hasPositiveRuleFloor [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {s s' : ℝ≥0∞} (hs0 : s ≠ 0)
    (hs' : s' ≠ ⊤) (hss : s ≤ s') :
    G.shareScaleChart γ s '' {sp | G.IsShareProfile sp ∧ G.HasPositiveRuleFloor γ sp} ⊆
      G.shareScaleChart γ s' '' {sp | G.IsShareProfile sp ∧ G.HasPositiveRuleFloor γ sp} := by
  have := Fintype.ofFinite V
  classical
  have hs := ne_top_of_le_ne_top hs' hss
  have hs0' := ((pos_iff_ne_zero.2 hs0).trans_le hss).ne'
  rw [image_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs,
    image_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hγ hs0' hs']
  rintro P ⟨Q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
  have h4' := h4.trans_le hss
  have hpos := discountedExpectedCharge_pos hγ Q hs
  have hfin := (discountedExpectedCharge_ne_top_iff_of_finite hγ Q h2 h3 hs0 hs).2 h4
  refine ⟨Q, ⟨h1, h2, h3, h4', ?_⟩, rfl⟩
  rw [hasPositiveRuleFloor_shareScaleReadOff_iff_of_finite hγ h2 h3 hs0' hs' h4' hpos hfin]
  rw [← hasPositiveRuleFloor_smul_iff hs0 hs, smul_shareScaleReadOff hs0 hs] at h5
  exact h5

/-- **The images exhaust the laws, under the positive rule floor (RF) at the shares**: with finitely
many rules, productive and a positive charge, every strictly positive law with `M_Q` and `d^γ_Q`
finite and (RF) at the family point `sp^y` of some `y ∈ (0, ∞)^V` is priced by the chart at some
share scale `𝔰 ∈ (0, ∞)` at a share profile with (RF). -/
theorem exists_mem_image_shareScaleChart_of_finite_of_hasPositiveRuleFloor [Finite V]
    (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {y : V → ℝ≥0∞} (hpos : ∀ R, 0 < y R)
    (hfin : ∀ R, y R ≠ ⊤) (hRF : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y)) :
    ∃ s : ℝ≥0∞, s ≠ 0 ∧ s ≠ ⊤ ∧ Q.rows ∈
      G.shareScaleChart γ s '' {sp | G.IsShareProfile sp ∧ G.HasPositiveRuleFloor γ sp} := by
  have := Fintype.ofFinite V
  classical
  set s := ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius + 1
  have hs0 : s ≠ 0 := by simp [s]
  have hs : s ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hρ : ENNReal.ofReal (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < s :=
    ENNReal.lt_add_right ENNReal.ofReal_ne_top one_ne_zero
  refine ⟨s, hs0, hs, ?_⟩
  rw [image_shareScaleChart_of_finite_of_hasPositiveRuleFloor hG hγ hs0 hs]
  exact ⟨Q, ⟨hQ, hM, hd, hρ,
    (hasPositiveRuleFloor_shareScaleReadOff_iff_of_finite hγ hM hd hs0 hs hρ hpos hfin).2 hRF⟩,
    rfl⟩

/-! ### The spectral radius as the least share scale, per component -/

/-- **At every solved charge the share scale exceeds the block radius somewhere on each component**:
with finitely many rules, at a positive charge, at a solved charge `x` of any shares `m`, on the
component `C` of any rule some `T ∈ C` has `ρ(M_P|_C) < ms_T(m)`, where `P` is the pricing output at
`x`. -/
theorem IsSolvedCharge.exists_componentRadius_lt_shareScale_of_finite [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hx : G.IsSolvedCharge γ m x) (R : V) :
    ∃ T ∈ G.component R, ENNReal.ofReal ((NonnegKernel.toMatrix
      (G.meanMatrix (G.pricingOutput γ m x))).blockOn (G.component R)).realRadius <
        G.shareScale m T := by
  classical
  by_cases htop : ∃ T ∈ G.component R, G.shareScale m T = ⊤
  · obtain ⟨T, hT, h⟩ := htop
    exact ⟨T, hT, h ▸ ENNReal.ofReal_lt_top⟩
  have hfinC : ∀ T ∈ G.component R, G.shareScale m T ≠ ⊤ := fun T hT h =>
    htop ⟨T, hT, h⟩
  set P := G.pricingOutput γ m x with hP
  set C := G.component R with hC
  set A := NonnegKernel.toMatrix (G.meanMatrix P) with hA
  have hAnn : ∀ i j, 0 ≤ A i j := NonnegKernel.toMatrix_nonneg _
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ∈ C))
    (fun T => G.shareScale m T) ⟨R, Finset.mem_filter.2 ⟨Finset.mem_univ _, self_mem_component R⟩⟩
  replace hT : T ∈ C := (Finset.mem_filter.1 hT).2
  have hTmax' : ∀ U ∈ C, G.shareScale m U ≤ G.shareScale m T := fun U hU =>
    hTmax U (Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩)
  have hTfin := hfinC T hT
  have hdP : ∀ U, 0 < G.chargePerNode γ P U := fun U => by
    have h := chargePerNode_pos hγ hx.pricedLaw U
    rwa [hx.pricedLaw_rows] at h
  have hTpos : 0 < (G.shareScale m T).toReal := by
    refine ENNReal.toReal_pos (fun h0 => ?_) hTfin
    have hid := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul T
    rw [h0, zero_mul, Pi.add_apply] at hid
    exact (hdP T).ne' (le_antisymm (hid ▸ le_self_add) bot_le)
  set u : V → ℝ := fun S => (x S).toReal with hu
  have hupos : ∀ S, 0 < u S := fun S => ENNReal.toReal_pos (hx.pos S).ne' (hx.ne_top S)
  have key : (A.blockOn C).realRadius < (G.shareScale m T).toReal := by
    refine (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt (Matrix.blockOn_nonneg hAnn C)
      hTpos).2 ⟨u, hupos, fun U => ?_⟩
    by_cases hU : U ∈ C
    · have hUfin := hfinC U hU
      have hid := hx.chargePerNode_add_meanMatrix_smul_eq_shareScale_mul U
      rw [Pi.add_apply] at hid
      have hMx : (G.meanMatrix P • x) U ≠ ⊤ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hUfin (hx.ne_top U)) (hid ▸ le_add_self)
      have hdfin : G.chargePerNode γ P U ≠ ⊤ := ne_top_of_le_ne_top
        (ENNReal.mul_ne_top hUfin (hx.ne_top U)) (hid ▸ le_self_add)
      have hdpos : 0 < (G.chargePerNode γ P U).toReal := ENNReal.toReal_pos (hdP U).ne' hdfin
      have hterm : ∀ S, G.meanMatrix P U S * x S ≠ ⊤ := fun S =>
        ENNReal.mul_ne_top (NonnegKernel.ne_top_of_smul_ne_top hMx (hx.pos S).ne') (hx.ne_top S)
      have hrow : (A.mulVec u) U = ((G.meanMatrix P • x) U).toReal := by
        rw [NonnegKernel.smul_apply, tsum_fintype, ENNReal.toReal_sum fun S _ => hterm S]
        simp only [Matrix.mulVec, dotProduct, hA, NonnegKernel.toMatrix_apply, hu,
          ENNReal.toReal_mul]
      have hblock : ((A.blockOn C).mulVec u) U ≤ (A.mulVec u) U := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_right (Matrix.blockOn_le hAnn C U S) (hupos S).le
      have hreal := congrArg ENNReal.toReal hid
      rw [ENNReal.toReal_add hdfin hMx, ENNReal.toReal_mul] at hreal
      have hmono : (G.shareScale m U).toReal ≤ (G.shareScale m T).toReal :=
        ENNReal.toReal_mono hTfin (hTmax' U hU)
      have hu0 := hupos U
      nlinarith
    · have h0 : ((A.blockOn C).mulVec u) U = 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.blockOn_of_notMem_left hU, zero_mul,
          Finset.sum_const_zero]
      rw [h0]
      exact mul_pos hTpos (hupos U)
  refine ⟨T, hT, ?_⟩
  calc ENNReal.ofReal (A.blockOn C).realRadius
      < ENNReal.ofReal (G.shareScale m T).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Matrix.realRadius_nonneg _)).2 key
    _ = G.shareScale m T := ENNReal.ofReal_toReal hTfin

/-- **All shares pricing a proper law exceed the block radius somewhere on each component**: with
finitely many rules, at a positive charge, on every countable skeleton, if unnormalised shares `m`
price `Q` then on the component `C` of any rule some `T ∈ C` has `ρ(M_Q|_C) < ms_T(m)`. -/
theorem exists_componentRadius_lt_shareScale_of_chart_eq_rows [Fintype V] [DecidableEq V]
    (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw} {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsUnnormalizedShares m) (hchart : G.chart γ m = Q.rows) (R : V) :
    ∃ T ∈ G.component R, ENNReal.ofReal ((NonnegKernel.toMatrix
      (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius < G.shareScale m T := by
  have h := (isSolvedCharge_chargedLfp_of_chart_eq_rows hm hchart
    ).exists_componentRadius_lt_shareScale_of_finite hγ R
  rwa [← chart, hchart] at h

/-- **Shares within `ε` of the block radius on a whole component, under the positive rule floor (RF)
along the family**, on every countable skeleton: with finitely many rules, a positive charge, a
strictly positive law with `M_Q` and `d^γ_Q` finite and (RF) at one family point `sp^{y₀}`, `y₀ ∈
(0, ∞)^V`: for every rule `R` and `ε > 0` some unnormalised shares pricing `Q` have `ms_T(m) <
ρ(M_Q|_C) + ε` at every `T` of the component `C` of `R`. -/
theorem exists_shareScale_lt_componentRadius_add_of_isPositiveLaw_of_hasPositiveRuleFloor
    [Fintype V] [DecidableEq V] (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {y₀ : V → ℝ≥0∞} (hpos₀ : ∀ R, 0 < y₀ R)
    (hfin₀ : ∀ R, y₀ R ≠ ⊤) (hRF : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y₀)) (R : V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧ G.chart γ m = Q.rows ∧
      ∀ T ∈ G.component R, G.shareScale m T < ENNReal.ofReal (((NonnegKernel.toMatrix
        (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius + ε) := by
  classical
  set A := NonnegKernel.toMatrix (G.meanMatrix Q.rows) with hA
  set C := G.component R with hC
  set ρC := (A.blockOn C).realRadius with hρC
  have hAnn : ∀ i j, 0 ≤ A i j := NonnegKernel.toMatrix_nonneg _
  have hρC0 : 0 ≤ ρC := Matrix.realRadius_nonneg _
  have hσ : 0 < ρC + ε / 2 := by linarith
  obtain ⟨v, hv, hlt⟩ := (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt
    (Matrix.blockOn_nonneg hAnn C) hσ).1 (by linarith)
  set dR : V → ℝ := fun T => (G.chargePerNode γ Q.rows T).toReal with hdR
  set Kr : V → ℝ := fun T => ∑ S, A T S with hKr
  have hdR0 : ∀ T, 0 ≤ dR T := fun _ => ENNReal.toReal_nonneg
  have hKr0 : ∀ T, 0 ≤ Kr T := fun T => Finset.sum_nonneg fun S _ => hAnn T S
  set B : ℝ := ∑ T, (dR T + Kr T) / v T with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun T _ => div_nonneg (add_nonneg (hdR0 T) (hKr0 T))
    (hv T).le
  set t : ℝ := (B + 1) / (ε / 2) with ht
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have het : ε / 2 * t = B + 1 := by rw [ht]; field_simp
  set yR : V → ℝ := fun S => if S ∈ C then t * v S else 1 with hyR
  have hyR0 : ∀ S, 0 < yR S := fun S => by
    by_cases hS : S ∈ C
    · simp only [hyR, if_pos hS]; exact mul_pos ht0 (hv S)
    · simp only [hyR, if_neg hS]; exact one_pos
  set y : V → ℝ≥0∞ := fun S => ENNReal.ofReal (yR S) with hy
  have hpos : ∀ S, 0 < y S := fun S => ENNReal.ofReal_pos.2 (hyR0 S)
  have hfin : ∀ S, y S ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  refine ⟨G.lawFamily γ Q y, (lawFamily_prices hγ hQ hpos hfin).1.shares, ?_, fun T hT => ?_⟩
  · rw [chart, chargedLfp_lawFamily_of_finite_of_isPositiveLaw hγ hQ hpos hfin
      (hasPositiveRuleFloor_lawFamily_of_finite Q hpos hfin hpos₀ hfin₀ hRF)]
    exact pricingOutput_lawFamily hγ Q hpos hfin
  have hyreal : (fun S => (y S).toReal) = yR := funext fun S => ENNReal.toReal_ofReal (hyR0 S).le
  have hMy : (G.meanMatrix Q.rows • y) T = ENNReal.ofReal ((A.mulVec yR) T) := by
    rw [NonnegKernel.smul_eq_ofReal_mulVec hM hfin]
    simp only [hyreal]
    rfl
  have hAy0 : 0 ≤ (A.mulVec yR) T := Matrix.mulVec_nonneg hAnn (fun S => (hyR0 S).le) T
  rw [shareScale_lawFamily, Pi.add_apply, hMy, ← ENNReal.ofReal_toReal (hd T),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg hAy0, hy,
    ← ENNReal.ofReal_div_of_pos (hyR0 T), ENNReal.ofReal_lt_ofReal_iff (by linarith)]
  have hyT : yR T = t * v T := by simp only [hyR, if_pos hT]
  have hsplit : (A.mulVec yR) T ≤ t * ((A.blockOn C).mulVec v) T + Kr T := by
    simp only [Matrix.mulVec, dotProduct, hKr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS : S ∈ C
    · simp only [hyR, if_pos hS, Matrix.blockOn_of_mem hT hS]
      nlinarith [hAnn T S]
    · simp only [hyR, if_neg hS, Matrix.blockOn_of_notMem_right hS, zero_mul, mul_zero,
        zero_add, mul_one, le_refl]
  have hKv : dR T + Kr T ≤ B * v T := by
    have h := Finset.single_le_sum (f := fun T => (dR T + Kr T) / v T)
      (fun i _ => div_nonneg (add_nonneg (hdR0 i) (hKr0 i)) (hv i).le) (Finset.mem_univ T)
    exact (div_le_iff₀ (hv T)).1 (hB ▸ h)
  have hvT := hv T
  have hltT := hlt T
  rw [hyT, div_lt_iff₀ (mul_pos ht0 hvT)]
  nlinarith

/-- **The spectral radius as the least share scale, on every component, under the positive rule
floor (RF) along the family**, on every countable skeleton with finitely many rules: at a positive
charge, a strictly positive law with `M_Q` and `d^γ_Q` finite and (RF) at one family point
`sp^{y₀}`, all unnormalised shares pricing `Q` have, on the component `C` of each rule, some `T ∈
C` with `ρ(M_Q|_C) < ms_T(m)`; and for every `ε > 0` some unnormalised shares pricing `Q` keep
`ms_T(m) < ρ(M_Q|_C) + ε` on all of `C`. -/
theorem componentRadius_isInf_shareScale_of_isPositiveLaw_of_hasPositiveRuleFloor [Fintype V]
    [DecidableEq V] (hγ : G.IsPositiveCharge γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) {y₀ : V → ℝ≥0∞} (hpos₀ : ∀ R, 0 < y₀ R)
    (hfin₀ : ∀ R, y₀ R ≠ ⊤) (hRF : G.HasPositiveRuleFloor γ (G.lawFamily γ Q y₀)) :
    (∀ R, ∀ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m → G.chart γ m = Q.rows →
      ∃ T ∈ G.component R, ENNReal.ofReal ((NonnegKernel.toMatrix
        (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius < G.shareScale m T) ∧
    ∀ R, ∀ ε : ℝ, 0 < ε → ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q.rows ∧ ∀ T ∈ G.component R, G.shareScale m T < ENNReal.ofReal
        (((NonnegKernel.toMatrix (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius + ε) :=
  ⟨fun R _ hm hchart => exists_componentRadius_lt_shareScale_of_chart_eq_rows hγ hm hchart R,
    fun R _ hε => exists_shareScale_lt_componentRadius_add_of_isPositiveLaw_of_hasPositiveRuleFloor
      hγ hQ hM hd hpos₀ hfin₀ hRF R hε⟩

/-- **The spectral radius as the least share scale, on every component**, on every countable
skeleton with finitely many rules: under a per-rule charge floor, at a strictly positive law with
`M_Q` and `d^γ_Q` finite, all unnormalised shares pricing `Q` have, on the component `C` of each
rule, some `T ∈ C` with `ρ(M_Q|_C) < ms_T(m)`; and for every `ε > 0` some unnormalised shares
pricing `Q` keep `ms_T(m) < ρ(M_Q|_C) + ε` on all of `C`. -/
theorem componentRadius_isInf_shareScale_of_finite_of_isPositiveLaw [Fintype V] [DecidableEq V]
    (hfl : G.HasPerRuleChargeFloor γ) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤)
    (hd : ∀ R, G.chargePerNode γ Q.rows R ≠ ⊤) :
    (∀ R, ∀ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m → G.chart γ m = Q.rows →
      ∃ T ∈ G.component R, ENNReal.ofReal ((NonnegKernel.toMatrix
        (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius < G.shareScale m T) ∧
    ∀ R, ∀ ε : ℝ, 0 < ε → ∃ m : ∀ R, G.Production R → ℝ≥0∞, G.IsUnnormalizedShares m ∧
      G.chart γ m = Q.rows ∧ ∀ T ∈ G.component R, G.shareScale m T < ENNReal.ofReal
        (((NonnegKernel.toMatrix (G.meanMatrix Q.rows)).blockOn (G.component R)).realRadius + ε) :=
  componentRadius_isInf_shareScale_of_isPositiveLaw_of_hasPositiveRuleFloor hfl.isPositiveCharge
    hQ hM hd (y₀ := fun _ => 1) (fun _ => one_pos) (fun _ => ENNReal.one_ne_top)
    (hfl.hasPositiveRuleFloor (shareScale_lawFamily_ne_top_of_finite hM hd (fun _ => one_pos)
      (fun _ => ENNReal.one_ne_top)))

/-! ### Safety read off the share scale -/

/-- **Safety is the radius below one** with finitely many rules: a strictly positive law whose
mean matrix has finite entries is safe iff `ρ(M_Q) < 1`. -/
theorem isSafeLaw_iff_realRadius_lt_one_of_finite [Fintype V] [DecidableEq V] {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) :
    G.IsSafeLaw Q ↔ (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 := by
  have h := hasFiniteExpectedCharge_iff_of_finite (G.isPositiveCharge_unitCharge) Q
  rw [HasFiniteExpectedCharge, expectedCharge_unitCharge, chargePerNode_unitCharge] at h
  simp only [Pi.one_apply, ne_eq, ENNReal.one_ne_top, not_false_eq_true, implies_true,
    and_true] at h
  rw [IsSafeLaw, HasFiniteExpectedSize, h]
  exact ⟨fun h' => h'.2.2, fun h' => ⟨hQ, hM, h'⟩⟩

/-- With finitely many rules, for a strictly positive law with `M_Q` finite, the strongly
connected class of a rule in the digraph of `toMatrix M_Q` lies in its component. -/
theorem condensationClass_toMatrix_meanMatrix_subset_component [Fintype V] [DecidableEq V]
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hM : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤) (R : V) :
    Matrix.condensationClass (NonnegKernel.toMatrix (G.meanMatrix Q.rows)) R ⊆ G.component R := by
  intro S hS
  have hreach : ∀ {a b : V}, Matrix.Reachable (NonnegKernel.toMatrix (G.meanMatrix Q.rows)) a b →
      G.Reach a b := fun h =>
    (NonnegKernel.reflTransGen_of_reachable_toMatrix hM h).lift id fun a b hab =>
      (meanMatrix_ne_zero_iff_refs hQ a b).1 hab
  obtain ⟨h1, h2⟩ := (Matrix.reachFinset_eq_iff (NonnegKernel.toMatrix_nonneg _)).1
    (Matrix.mem_sccClass.1 hS)
  refine ⟨?_, ?_⟩
  · rcases h2 with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact hreach h
  · rcases h1 with rfl | h
    · exact Relation.ReflTransGen.refl
    · exact hreach h

end CountableSkeleton

end PricedGrammars

end
