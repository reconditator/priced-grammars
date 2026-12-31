/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.CappedSampler
public import PricedGrammars.Pricing.ChartCoordinates
public import PricedGrammars.Solver.ExpectedChargeCertificates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingCriterion
import PricedGrammars.Estimation.CertifiedFlag
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# Certified decisions on a confidence box: margin, flag, abstention and sizing

An external proper law `Q` on a skeleton `G` is known only through a confidence box: empirical rows
`P̂` and radii `h ≥ 0`, with the event that every row of `Q` at a rule lies in its box. On that
event this file proves the three certified outcomes of the decision layer, phrased in the pricing
coordinates of `PricedGrammars.Solver.ExpectedChargeCertificates` at a general charge `γ` at which
`G` is admissible from a start, on a skeleton `H` priced either as `G` itself or as its cut skeleton
(`Skeleton.cutIf`).

* **The margin.** A strictly positive `u` with `Φ^up(u) ≤ u` (the upper corner operator, checked at
  radii `h' ≥ h`) makes `u` a supersolution of the law's operator `Φ_Q` (the affine map
  `y ↦ d^γ_Q + M_Q·y` whose fixed point is `Γ̄^γ_Q`): hence `Q` is subcritical, its expected charge
  `Γ̄^γ_Q` is at most `u`, its spectral radius is at most `1 − γ_min/max u` for any lower bound
  `γ_min ≥ 0` of the charge, and the shares the chart reads off `Q` lie in the share enclosure over
  the box and the expected-charge bracket `[(Φ^dn)^k(0), u]`.
* **The matrix margin.** `M_up·u ≤ g·u` with `u > 0` gives `ρ(M_Q) ≤ g`.
* **The flag.** `M_dn·u ≥ g·u` with `u ≥ 0`, `u ≠ 0` and `g > 1` gives `ρ(M_Q) > 1`; then no
  share vector at any positive charge prices to `Q`, and the Kleene extinction vector of `Q` is
  below one at every rule that reaches, through productions of positive probability, a rule where
  `u` is positive (such a rule itself included). On an environment with `ρ(M_Q) ≤ 1` the flag fires
  only off the box event.
* **Abstention.** Neither margin arm can fire together with the flag on a common box, and the
  band `ρ(M_up) − ρ(M_dn)` closes as the radii tend to zero, for empirical rows that may move.
* **Sizing.** The telescoped radius at a visit count `v ≥ 2` is within constant factors of
  `√(ln v / v)`.

## Main results

* `CertifiedDecisions.expectedChargeMargin_certificate` — the margin and the matrix
  margin.
* `CertifiedDecisions.flag_certificate` — the flag and its three consequences.
* `CertifiedDecisions.flag_falsePositive_le` — the false-positive bound.
* `CertifiedDecisions.decision_exclusive_and_band` — exclusivity and the closing band.
* `CertifiedDecisions.radius_sizing` — the two-sided size of the telescoped radius, and the trace
  bound of the capped protocol.

The five statements assemble steps proved elsewhere: the door-operator comparisons, the corner
iterates, the radius bound and the extinction bound of `ExpectedChargeCertificates`, the passage of
a finishing probability below one back along the references (`FinishingCriterion`), the share
enclosure of the shares the chart reads off (`PooledEstimateConsistency`), and the entrywise radius
limit `Matrix.tendsto_realRadius_sub_of_entries` of `RealRadiusContinuity`.

## Modeling decisions

* **Rows are data.** The law `Q` and the empirical rows are read, never edited; every conclusion
  is about the law's mean matrix, its accumulated charge, or the shares the chart reads off it.
* **Two skeletons.** The margin, the corner operators, the accumulated charge and the shares the
  chart reads off are those of the priced skeleton `G.cutIf cut`; the spectral radius, the box and
  the corner matrices are read on `G`. The two radii agree for a nonnegative law
  (`Skeleton.spectralRadius_meanMatrix_cutGraph_eq`).
* **The flag's vector may vanish at some rules.** A rule none of whose productions references a rule
  has a zero row in `M_dn`, where a flag vector `u ≥ 0` is zero; so `u` is asked to be nonnegative
  and nonzero. Reaching through productions of positive probability is `CountFlow.UsedReaches`,
  which holds of a rule and itself.
* **Extinction as a Kleene supremum.** The flag's extinction clause bounds the `extinctionVector`
  (the real supremum of the generating-map iterates from `0`) by the total
  mass of the offspring law of `Q`, which the survival certificate places below one.

## Scope

The radius bound `1 − γ_min/max u` is proved for a lower bound `γ_min ≥ 0` of the charge; for
`γ_min < 0` the bound exceeds one and follows from subcriticality. The band closes with no rate. No
claim is made that the corner operators are tight or that the enclosure is the smallest one.

## Tags

confidence box, margin, certified flag, abstention, extinction, telescoped radius
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal Topology Uniformity

open Filter MeasureTheory

namespace PricedGrammars

namespace CertifiedDecisions

open ProbabilityTheory.ConfidenceBox CornerTransfer Dinkelbach Skeleton

variable {V : Type*} [Fintype V]

/-! ### The margin on a general skeleton -/

/-! ### The margin arms -/

/-- **The margin and the matrix margin.** On the box event at radii `h`, with the certificates
checked at outward radii `h' ≥ h`: a margin `u` on the priced skeleton certifies that `Q` is
subcritical, bounds its expected charge by `u`, bounds its spectral radius by `1 − cmin/umax` for
any lower bound `cmin` of the charge and any upper bound `umax` of `u`, and encloses the shares the
chart reads off it between the share enclosures over the box and the bracket `[(Φ^dn)^k(0), u]`; a
matrix certificate `M_up·u ≤ g·u` with `u` strictly positive certifies `ρ(M_Q) ≤ g`. Here `G` is
admissible from `s` at the charge `γ`, `Q` is proper, every row of the estimate `P̂` is a
probability row and every radius `h R` is nonnegative. -/
theorem expectedChargeMargin_certificate [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (Phat : G.ProdFun) (h h' u : V → ℝ)
    (hrow : ∀ R, ProbabilityTheory.ConfidenceBox.IsRow (Phat R)) (hh : ∀ R, 0 ≤ h R)
    (hround : ∀ R, h R ≤ h' R) (hbox : G.RowsInBox Phat h Q) :
    ((G.cutIf cut).IsExpectedChargeMargin γ Phat h' u →
      G.IsSubcriticalLaw Q ∧
      (∀ R, (G.cutIf cut).expectedCharge γ Q R ≤ u R) ∧
      (∀ cmin umax : ℝ, (∀ R (p : G.Production R), cmin ≤ γ R p) → (∀ R, u R ≤ umax) →
        spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ ENNReal.ofReal (1 - cmin / umax)) ∧
      (∀ (k : ℕ) (R : V) (p : G.Production R),
        (G.cutIf cut).shareEnclosureDn γ Phat h'
            (((G.cutIf cut).expectedChargeCornerDn γ Phat h')^[k] 0) u R p ≤
          (G.cutIf cut).chartInv γ Q R p ∧
        (G.cutIf cut).chartInv γ Q R p ≤
          (G.cutIf cut).shareEnclosureUp γ Phat h'
            (((G.cutIf cut).expectedChargeCornerDn γ Phat h')^[k] 0) u R p)) ∧
    (∀ g : ℝ, (∀ R, 0 < u R) →
      (∀ R, (CornerTransfer.cornerUp G Phat h' *ᵥ u) R ≤ g * u R) →
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ ENNReal.ofReal g) := by
  have : Nonempty V := ⟨s⟩
  have hρ : spectralRadius ℂ (((G.cutIf cut).meanMatrix Q).map Complex.ofReal) =
      spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) := by
    cases cut
    · rfl
    · exact spectralRadius_meanMatrix_cutGraph_eq G hQ.1
  let H := G.cutIf cut
  have hγ : H.IsPositiveCharge γ := fun R p => hadm.charge_pos R p
  have hQH : H.IsProperLaw Q := hQ
  have hh' : ∀ R, 0 ≤ h' R := fun R => (hh R).trans (hround R)
  have hbox' : H.RowsInBox Phat h' Q := fun R => box_mono (hround R) (hbox R)
  have hrowH : ∀ R, IsRow (Phat R) := hrow
  refine ⟨fun hm => ?_, fun g hu hwit => ?_⟩
  · have hdoor := sum_mul_prodChargeFun_le_of_isExpectedChargeMargin hbox' hm
    obtain ⟨hsubH, hEu⟩ := (H.expectedCharge_supersolution_and_coherence γ hγ Q hQH u
      (fun R => (hm.1 R).le)).1 hdoor
    have hsub : G.IsSubcriticalLaw Q := by
      have h1 : spectralRadius ℂ ((H.meanMatrix Q).map Complex.ofReal) < 1 := hsubH
      rw [hρ] at h1
      exact h1
    refine ⟨hsub, hEu, fun cmin umax hc humax => ?_, fun k R p => ?_⟩
    · rcases le_or_gt 0 cmin with hcmin | hcmin
      · rw [← hρ]
        exact spectralRadius_meanMatrix_le_of_sum_mul_prodChargeFun_le hQH hm.1 hdoor hc humax
            hcmin
      · refine (le_of_lt hsub).trans ?_
        rw [ENNReal.one_le_ofReal]
        have humax0 : 0 < umax := (hm.1 s).trans_le (humax s)
        have : cmin / umax < 0 := div_neg_of_neg_of_pos hcmin humax0
        linarith
    · have hγ0 : ∀ R p, 0 ≤ γ R p := fun R p => (hγ R p).le
      have hlo : ∀ S, 0 ≤ (H.expectedChargeCornerDn γ Phat h')^[k] 0 S := fun S =>
        expectedChargeCornerDn_iterate_nonneg (H := H) (γ := γ) (Phat := Phat) (h :=
            h') hγ0 hrowH
          hh' k S
      have hloE : ∀ S,
          (H.expectedChargeCornerDn γ Phat h')^[k] 0 S ≤ H.expectedCharge γ Q S := fun S =>
        expectedChargeCornerDn_iterate_le_expectedCharge (H := H) (γ := γ) (Q := Q) (Phat :=
            Phat) (h := h')
          hγ hQH.1 hsubH hbox' k S
      exact chartInv_mem_shareEnclosure (H := H) hγ0 hlo hsubH (hbox' R) hloE
        (fun S => hEu S) p
  · have hg0 : 0 ≤ g := by
      have h1 := hwit s
      have h2 : 0 ≤ (cornerUp G Phat h' *ᵥ u) s :=
        Finset.sum_nonneg fun S _ =>
          mul_nonneg (cornerUp_nonneg hrow hh' s S) (hu S).le
      by_contra hneg
      have : g * u s < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (hu s)
      linarith
    exact CertifiedFlag.spectralRadius_le_of_cornerUp_le
      (fun R => box_mono (hround R) (hbox R))
      (Matrix.spectralRadius_le_of_mulVec_le (cornerUp_nonneg hrow hh') hu hg0
        hwit)

/-! ### The flag -/

/-- **The certified flag.** At an admissible grammar, for probability rows `P̂` and radii `h ≥ 0`,
on the box event, `u ≥ 0`, not zero, and a rational `g > 1` with `M_dn·u ≥ g·u` certify
`ρ(M_Q) > 1`; then no share vector at any positive charge prices to `Q` on either arm, and the
extinction vector of `Q` is below one at every rule that reaches a rule where `u` is positive
through productions of positive probability, every rule where `u` is positive among them. Here `Q`
is proper. -/
theorem flag_certificate [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (Phat : G.ProdFun) (h u : V → ℝ) (hrow : ∀ R, ProbabilityTheory.ConfidenceBox.IsRow (Phat R))
    (hh : ∀ R, 0 ≤ h R) (hbox : G.RowsInBox Phat h Q) (hu : ∀ R, 0 ≤ u R) (hu0 : u ≠ 0) (g : ℚ)
    (hg : 1 < g) (hflag : ∀ R, (g : ℝ) * u R ≤ (CornerTransfer.cornerDn G Phat h *ᵥ u) R) :
    1 < spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ∧
    (∀ (cut : Bool) (γ' m : G.ProdFun), G.IsPositiveCharge γ' → G.IsShareVector m →
      G.drawnChart cut γ' m ≠ Q) ∧
    ∀ R T, CountFlow.UsedReaches G (fun A p => 0 < Q A p) R T → 0 < u T →
      G.extinctionVector Q R < 1 := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hρ : 1 < spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) :=
    CertifiedFlag.one_lt_spectralRadius_of_mul_le_mulVec hrow hh
      hbox hu hu0 hg' hflag
  refine ⟨hρ, fun cut γ' m hγ' hm heq => ?_, fun R T hRT hT =>
    extinctionVector_lt_one_of_usedReaches hQ hRT
      (extinctionVector_lt_one_of_flag hQ hbox hu hg' hflag hT)⟩
  have hadm' : G.IsAdmissibleGrammar s γ' :=
    ⟨hadm.preconditioned, hadm.productive, hγ'.isActiveCharge s⟩
  have hsub := (drawnChart_safe hadm' cut hm).2.2
  rw [heq] at hsub
  exact lt_asymm hρ hsub

/-- **False positives of the flag.** For an environment with `ρ(M_Q) ≤ 1`, the flag (some `u ≥ 0`,
not zero, and a rational `g > 1` with `M_dn·u ≥ g·u`) fires only off the box event, so its
probability is at most the failure probability of the box. Here `G` is admissible from `s` at the
charge `γ`, `Q` is proper, every row of the estimate `Phat ω` is a probability row and every radius
`h ω R` is nonnegative. -/
theorem flag_falsePositive_le [DecidableEq V] (G : Skeleton V)
    (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Phat : Ω → G.ProdFun) (h : Ω → V → ℝ)
    (hrow : ∀ ω R, ProbabilityTheory.ConfidenceBox.IsRow (Phat ω R)) (hh : ∀ ω R, 0
        ≤ h ω R)
    (δ : ℝ) (hbox : P {ω | ¬ G.RowsInBox (Phat ω) (h ω) Q} ≤ ENNReal.ofReal δ) :
    P {ω | ∃ (u : V → ℝ) (g : ℚ), (∀ R, 0 ≤ u R) ∧ u ≠ 0 ∧ 1 < g ∧
      ∀ R, (g : ℝ) * u R ≤ (CornerTransfer.cornerDn G (Phat ω) (h ω) *ᵥ u) R} ≤
      ENNReal.ofReal δ := by
  refine le_trans (measure_mono fun ω hω => ?_) hbox
  obtain ⟨u, g, hu, hu0, hg, hflag⟩ := hω
  intro hin
  have := (flag_certificate G s γ hadm Q hQ (Phat ω) (h ω) u (hrow ω) (hh ω) hin hu hu0 g
    hg hflag).1
  exact absurd hρ (not_le.2 this)

/-! ### Abstention -/

/-- **Exclusivity and the closing band.** On a common box, a flag (`u' ≥ 0`, not zero, and `g' > 1`
with `M_dn·u' ≥ g'·u'`) excludes both margin arms (the
margin on the priced skeleton and the matrix arm `g < 1`); and the band `ρ(M_up) − ρ(M_dn)` tends to
zero as the radii tend to zero at every rule, for empirical rows that may move with the data. Here
`G` is admissible from `s` at the charge `γ`, every empirical row is a probability row and every
radius is nonnegative. -/
theorem decision_exclusive_and_band [DecidableEq V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) :
    (∀ (Phat : G.ProdFun) (h : V → ℝ), (∀ R, ProbabilityTheory.ConfidenceBox.IsRow (Phat R)) →
      (∀ R, 0 ≤ h R) → ∀ (u u' : V → ℝ) (g g' : ℝ),
        (∀ R, 0 ≤ u' R) → u' ≠ 0 → 1 < g' →
        (∀ R, g' * u' R ≤ (CornerTransfer.cornerDn G Phat h *ᵥ u') R) →
        ¬ (G.cutIf cut).IsExpectedChargeMargin γ Phat h u ∧
        ¬ ((∀ R, 0 < u R) ∧ g < 1 ∧ ∀ R, (CornerTransfer.cornerUp G Phat h *ᵥ u) R ≤ g * u R)) ∧
    (∀ (Phat : ℕ → G.ProdFun) (hs : ℕ → V → ℝ),
      (∀ n R, ProbabilityTheory.ConfidenceBox.IsRow (Phat n R)) → (∀ n R, 0 ≤ hs n R) →
      (∀ R, Tendsto (fun n => hs n R) atTop (𝓝 0)) →
      Tendsto (fun n => Matrix.realRadius (CornerTransfer.cornerUp G (Phat n) (hs n)) -
          Matrix.realRadius (CornerTransfer.cornerDn G (Phat n) (hs n))) atTop (𝓝 0)) := by
  have : Nonempty V := ⟨s⟩
  refine ⟨fun Phat h hrow hh u u' g g' hu' hu0 hg' hflag => ?_, fun Phat hs hrow hnn hlim => ?_⟩
  · have hQ : G.IsProperLaw Phat :=
      ⟨fun R p => (hrow R).1 p, fun R => (hrow R).2⟩
    have hbox : G.RowsInBox Phat h Phat := fun R => self_mem_box (hrow R) (hh R)
    have hρ : 1 < spectralRadius ℂ ((G.meanMatrix Phat).map Complex.ofReal) :=
      CertifiedFlag.one_lt_spectralRadius_of_mul_le_mulVec hrow hh hbox hu' hu0 hg' hflag
    have hcert := expectedChargeMargin_certificate G s γ hadm cut Phat hQ Phat h h u hrow hh
      (fun R => le_rfl) hbox
    refine ⟨fun hm => lt_asymm hρ (hcert.1 hm).1, fun ⟨hu, hg, hwit⟩ => ?_⟩
    have h1 := hcert.2 g hu hwit
    have h2 : ENNReal.ofReal g < 1 := ENNReal.ofReal_lt_one.2 hg
    exact lt_asymm hρ (h1.trans_lt h2)
  · set c : V → V → ℝ := fun R S => ∑ p : G.Production R, (G.mult R p S : ℝ)
    have hc0 : ∀ R S, 0 ≤ c R S := fun R S =>
      Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
    have hA : ∀ n R S, G.meanMatrix (Phat n) R S ≤ c R S := fun n R S => by
      rw [meanMatrix_apply]
      refine Finset.sum_le_sum fun p _ => ?_
      simpa using mul_le_mul_of_nonneg_right ((hrow n R).le_one p)
        (Nat.cast_nonneg (G.mult R p S))
    have hup : ∀ n R S, |cornerUp G (Phat n) (hs n) R S - G.meanMatrix (Phat n) R S| ≤
        hs n R * c R S := fun n R S =>
      abs_cornerUp_sub_le (hrow n) (hnn n) R S
    have hdn : ∀ n R S, |cornerDn G (Phat n) (hs n) R S - G.meanMatrix (Phat n) R S| ≤
        hs n R * c R S := fun n R S =>
      abs_cornerDn_sub_le (hrow n) (hnn n) R S
    have hsmall : ∀ᶠ n in atTop, ∀ R, hs n R ≤ 1 := by
      rw [eventually_all]
      exact fun R => (hlim R).eventually (Iic_mem_nhds zero_lt_one)
    have hUle : ∀ n, (∀ R, hs n R ≤ 1) → ∀ R S, cornerUp G (Phat n) (hs n) R S ≤ 2 * c R S :=
      fun n hn R S => by
        have h1 := (abs_le.1 (hup n R S)).2
        have h2 := mul_le_mul_of_nonneg_right (hn R) (hc0 R S)
        linarith [hA n R S]
    refine Matrix.tendsto_realRadius_sub_of_entries (fun R S => 2 * c R S) ?_ ?_ fun R S => ?_
    · filter_upwards [hsmall] with n hn
      exact fun R S => ⟨cornerUp_nonneg (hrow n) (hnn n) R S,
        hUle n hn R S⟩
    · filter_upwards [hsmall] with n hn
      exact fun R S => ⟨cornerDn_nonneg (hrow n) (hnn n) R S,
        (cornerDn_le_cornerUp (hrow n) (hnn n) R S).trans
          (hUle n hn R S)⟩
    · refine squeeze_zero_norm (a := fun n => 2 * hs n R * c R S) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs]
        have h1 := abs_sub_le (cornerUp G (Phat n) (hs n) R S) (G.meanMatrix (Phat n) R S)
          (cornerDn G (Phat n) (hs n) R S)
        rw [abs_sub_comm (G.meanMatrix (Phat n) R S)] at h1
        linarith [hup n R S, hdn n R S]
      · simpa using ((hlim R).const_mul 2).mul_const (c R S)

/-! ### Sizing -/

/-- **The size of the telescoped radius.** At `n_tot ≥ 1` and `δ ∈ (0, 1]` the telescoped radius
is within constant factors of `√(ln v / v)` for `v ≥ 2`; under the capped protocol the total
visit count of a trace of length at most `N·v_cap` is at most `N·v_cap`. -/
theorem radius_sizing [DecidableEq V] :
    (∀ ntot δ : ℝ, 1 ≤ ntot → 0 < δ → δ ≤ 1 → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ v : ℕ, 2 ≤ v →
      C₁ * Real.sqrt (Real.log v / v) ≤ ProbabilityTheory.ConfidenceBox.radiusTel ntot δ v ∧
        ProbabilityTheory.ConfidenceBox.radiusTel ntot δ v ≤ C₂ * Real.sqrt (Real.log v / v)) ∧
    (∀ (T : CappedSampler.Trace V) (N vcap : ℕ), T.length ≤ N * vcap →
      ∑ R, CappedSampler.visits T R ≤ N * vcap) := by
  refine ⟨fun ntot δ hn hδ0 hδ => ?_, fun T N vcap hT => CappedSampler.sum_visits_le T hT⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hB : 1 ≤ 2 * ntot / δ := by
    rw [le_div_iff₀ hδ0]
    linarith
  set K := Real.log (2 * ntot / δ) / Real.log 2 with hK
  have hK0 : 0 ≤ K := div_nonneg (Real.log_nonneg hB) hlog2.le
  have hsq : ∀ C : ℝ, 0 ≤ C → ∀ x : ℝ, C * Real.sqrt x = Real.sqrt (C ^ 2 * x) :=
    fun C hC x => by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  refine ⟨1 / 2, K + 3, by norm_num, by linarith, fun v hv => ?_⟩
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  have hv0 : (0 : ℝ) < v := by linarith
  have hlogv : Real.log 2 ≤ Real.log v := Real.log_le_log two_pos hv2
  have hA : 2 * ntot * (v : ℝ) * ((v : ℝ) + 1) / δ = 2 * ntot / δ * v * ((v : ℝ) + 1) := by ring
  have hlogA : Real.log (2 * ntot * (v : ℝ) * ((v : ℝ) + 1) / δ) =
      Real.log (2 * ntot / δ) + Real.log v + Real.log ((v : ℝ) + 1) := by
    rw [hA, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity)]
  have hlogv1 : Real.log ((v : ℝ) + 1) ≤ 2 * Real.log v := by
    rw [← Real.log_rpow hv0]
    refine Real.log_le_log (by positivity) ?_
    rw [show (v : ℝ) ^ (2 : ℝ) = v * v by norm_num [sq]]
    nlinarith
  have hlogB : Real.log (2 * ntot / δ) ≤ K * Real.log v := by
    have : Real.log (2 * ntot / δ) = K * Real.log 2 := by
      rw [hK, div_mul_cancel₀ _ hlog2.ne']
    rw [this]
    exact mul_le_mul_of_nonneg_left hlogv hK0
  have hlogB0 : 0 ≤ Real.log (2 * ntot / δ) := Real.log_nonneg hB
  have hlogv0 : 0 ≤ Real.log (v : ℝ) := hlog2.le.trans hlogv
  have hlogv1' : 0 ≤ Real.log ((v : ℝ) + 1) := Real.log_nonneg (by linarith)
  unfold ProbabilityTheory.ConfidenceBox.radiusTel
  constructor
  · rw [hsq _ (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    rw [hlogA]
    have e1 : (1 / 2 : ℝ) ^ 2 * (Real.log v / v) = Real.log v / (4 * v) := by
      field_simp
      ring
    rw [e1]
    have e2 : Real.log v / (4 * v) ≤ Real.log v / (2 * v) :=
      div_le_div_of_nonneg_left hlogv0 (by positivity) (by linarith)
    refine e2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith
  · rw [hsq _ (by linarith)]
    refine Real.sqrt_le_sqrt ?_
    rw [hlogA]
    have hnum : Real.log (2 * ntot / δ) + Real.log v + Real.log ((v : ℝ) + 1) ≤
        (K + 3) * Real.log v := by nlinarith
    have hK3 : (K + 3) / 2 ≤ (K + 3) ^ 2 := by nlinarith
    calc (Real.log (2 * ntot / δ) + Real.log v + Real.log ((v : ℝ) + 1)) / (2 * v)
        ≤ (K + 3) * Real.log v / (2 * v) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (K + 3) / 2 * (Real.log v / v) := by field_simp
      _ ≤ (K + 3) ^ 2 * (Real.log v / v) :=
          mul_le_mul_of_nonneg_right hK3 (div_nonneg hlogv0 hv0.le)

end CertifiedDecisions

end PricedGrammars
