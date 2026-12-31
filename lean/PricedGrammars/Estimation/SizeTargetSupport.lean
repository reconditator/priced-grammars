/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.Estimation.CountConditions
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.Classical.NonnegMatrix.NeumannSolvePruning
import PricedGrammars.DerivationLaw.BranchingProcess.PointwiseDerivationLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Visitation.PointedDerivations
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CountTargetAttainment
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Estimation.ShareEMRounds
import PricedGrammars.Estimation.SizeTargetFit
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.StructureChange.RefinementForgetting
import PricedGrammars.Sweep.CutSkeletonLaw
import PricedGrammars.Sweep.SizeCutDiscovery

/-!
# Fitting at a size target on the observed support

Let `m` be shares on the priced skeleton of either arm whose re-priced output
`P = (G.cutIf cut).repricedOutput γ m` is a proper subcritical law, for instance the plug-in
estimate of a corpus, whose output (the plug-in fit) vanishes at the productions the corpus never
uses. Fix `x` strictly between `0` and the radius of convergence of the size series of `P` from the
start `s`, and let
`L = n̄_P(x)` be the expected size of the size-tilted reading `G.sizeTiltRows P x`. The size
transforms `Z^x_R` are finite and positive at the rules that the support of `P` reaches from `s`,
but may be infinite at the other rules, where the tilted rows then read `0`. This module shows that
the size-tilted reading is nevertheless the pricing of a gated closed share vector `m^cl` with the
support of `P`: `m^cl` is the chart's read-off of the tilt at every reached rule, it is priced by
its support mask, its law is the pointwise law of the tilt, its expected uses meet the size
conditions `Σ N ≤ L`, `−Σ N ≤ −L`, its law is at least as close to the law of `m` in relative
entropy as the law of every gated closed share vector meeting them, and the tilt's log-ratio to `P`
at the reached productions of the support is an exponential form with net multiplier `−ln x`.

## Main results

* `Skeleton.repricedOutput_sizeTilt_support`: at an admissible grammar, on either arm, for any
  shares `m` whose re-priced output `P` is proper and subcritical, and `0 < x` below the radius of
  convergence of `P` from `s` with `n̄_P(x) = L`: there is a gated closed share vector `m^cl` of the
  priced skeleton, equal to `chartInv γ (G.sizeTiltRows P x)` at every rule the support of `P`
  reaches from `s`, with the support of `P`, priced by its support mask, whose law is the pointwise
  law of the tilt, whose expected uses meet the size conditions, whose law is at most as far from
  the law of `m` as that of every gated closed share vector meeting them, and with
  `ln(P^{(x)}(p|R)/P(p|R)) = −Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)`, `ζ ≥ 0`, `ζ₀ − ζ₁ = −ln x`,
  at every reached production of positive `P`.
* `Skeleton.sizeTiltRows_reach_supportMask`: for a proper subcritical law `P` on a grammar
  and `0 < x` below its radius of convergence from `s`, the transform `Z^x_R` is finite and
  positive at every rule the support of `P` reaches from `s`, and the mean matrix of the tilt has a
  nonnegative supersolution `1 + M e ≤ e` at those rules.
* `Skeleton.expectedCharge_congr_of_closed`, `Skeleton.chartInv_congr_of_closed`: the
  expected charges and the read-off shares of two row assignments agree on a set of rules that
  contains the references of every production of nonzero row and on which the rows agree.
* `Skeleton.usesMeetCountConditions_size_iff`: for `L ≥ 0`, the expected uses of a law meet the
  size conditions exactly when its expected size is `L`.

## Modeling decisions

* **The reached support** is the reach along the support of `P`,
  `CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s`: the rules reached from the start
  through productions of positive `P`. No masked grammar of the support is formed for it. On it
  the tilted rows are proper and have the support of `P`; elsewhere they are not read.
* **Priced by its support mask** is stated on the masked grammar of the support of `m^cl` as a
  kept set (`supportOf`), from the proof that `m^cl` is a gated closed share vector, which the
  statement names.
* **The share vector** `m^cl` is the chart's read-off `chartInv γ` on the priced skeleton of the
  rows equal to the tilt on the reached support and to `P` on the other rules; those rows are proper
  and subcritical (`Skeleton.isSubcriticalLaw_ite_of_supersolution` of
  `PricedGrammars.Pricing.PreconditionPricing`), so the read-off is a gated
  closed share vector whose re-priced output they are. At the unreached rules its shares are the
  read-off of those rows, positive exactly where `P` is; nothing else is asked of them there.
* **Laws.** The law of a closed share vector is `cutRepricedMeasure` or `repricedMeasure` on the
  two arms; the tilt's law is taken pointwise, `Σ_τ P^{(x)}(τ) δ_τ`; relative entropy is
  `InformationTheory.discreteRelEntropy`.
* **Size conditions** are the count conditions `a₀ = 𝟙` with bound `L` and `a₁ = −𝟙` with bound
  `−L` on the expected uses of a law (`UsesMeetCountConditions`).
* **Pricing coordinates.** The tilted rows are named by their formula and enter only through the
  chart's read-off; nothing here edits a probability or installs a law.

## Scope

* The base `P` must be the re-priced output of shares `m` and proper and subcritical; the
  parameter is strictly inside the radius of convergence from the start; nothing is said at the
  radius.
* The closest-pricing clause compares with gated closed share vectors of the priced skeleton
  meeting the size conditions; the comparison among all laws of expected size `L` is
  `Skeleton.sizeTiltLaw_closest`. Uniqueness of the closest share vector is not stated, and the
  shares of `m^cl` at the unreached rules are one choice among many.
* The exponential form is stated at the reached productions of positive `P` only.

## Tags

size target, size tilt, observed support, closed share vector, support mask, count conditions,
relative entropy
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap InformationTheory

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The expected charge reads the rows only on a closed set**: if `D` contains the references
of every production of nonzero row `Q` at its rules, and `Q = Q'` on `D`, the expected charges of
`Q` and `Q'` agree on `D`, at every charge. -/
theorem expectedCharge_congr_of_closed {γ Q Q' : G.ProdFun} {D : Finset V}
    (hcl : ∀ R ∈ D, ∀ p : G.Production R, Q R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → S ∈ D)
    (heq : ∀ R ∈ D, ∀ p : G.Production R, Q R p = Q' R p) :
    ∀ R ∈ D, G.expectedCharge γ Q R = G.expectedCharge γ Q' R := by
  intro R hR
  refine Matrix.neumannSolve_eq_of_eqOn_of_closed (fun T hT S hS => ?_)
    (fun T hT S => ?_) (fun T hT => ?_) hR
  · rw [meanMatrix_apply] at hS
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    exact hcl T hT p (left_ne_zero_of_mul hp) S (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hp))
  · simp only [meanMatrix_apply, heq T hT]
  · simp only [chargePerNode_apply, heq T hT]

/-- **The read-off shares read the rows only on a closed set**: if `D` is a set of rules containing
the references of every production of nonzero row `Q` at its rules, and `Q = Q'` on `D`, the shares
the chart reads off `Q` and `Q'` agree at every production of every rule of `D`, at every charge. -/
theorem chartInv_congr_of_closed {γ Q Q' : G.ProdFun} {D : Finset V}
    (hcl : ∀ R ∈ D, ∀ p : G.Production R, Q R p ≠ 0 → ∀ S, G.mult R p S ≠ 0 → S ∈ D)
    (heq : ∀ R ∈ D, ∀ p : G.Production R, Q R p = Q' R p) :
    ∀ R ∈ D, ∀ p : G.Production R, G.chartInv γ Q R p = G.chartInv γ Q' R p := by
  intro R hR p
  have hW := expectedCharge_congr_of_closed (γ := γ) hcl heq
  rw [chartInv_apply, chartInv_apply, ← heq R hR p, hW R hR]
  by_cases hp : Q R p = 0
  · simp [hp]
  · rw [prodChargeAtExpected_apply, prodChargeAtExpected_apply]
    congr 3
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : G.mult R p S = 0
    · rw [hS, Nat.cast_zero, zero_mul, zero_mul]
    · rw [hW S (hcl R hR p hp S hS)]

/-- **The size conditions on expected uses are the expected size**: for `L ≥ 0`, the expected uses
of a law meet `Σ N ≤ L` and `−Σ N ≤ −L` (finite uses included) exactly when its expected size
`∫ |τ|` is `L`. -/
theorem usesMeetCountConditions_size_iff {s : V} (μ : Measure (G.Derivation s)) {L : ℝ}
    (hL : 0 ≤ L) :
    G.UsesMeetCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1)
        ![L, -L] μ ↔ ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ = ENNReal.ofReal L := by
  have hsum : ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂μ =
      ∑ R, ∑ p : G.Production R, ∫⁻ τ, derivProductionCount G p τ ∂μ := by
    rw [lintegral_nodeCount_eq_sum_lintegral_useCount, Fintype.sum_sigma]
    simp only [VisitationNeumann.useCount_cast]
  have htr : (∀ R (p : G.Production R), ∫⁻ τ, derivProductionCount G p τ ∂μ ≠ ⊤) →
      ∑ R, ∑ p : G.Production R, (∫⁻ τ, derivProductionCount G p τ ∂μ).toReal =
        (∑ R, ∑ p : G.Production R, ∫⁻ τ, derivProductionCount G p τ ∂μ).toReal := by
    intro h
    rw [ENNReal.toReal_sum fun R _ => ENNReal.sum_ne_top.2 fun p _ => h R p]
    exact Finset.sum_congr rfl fun R _ => (ENNReal.toReal_sum fun p _ => h R p).symm
  rw [usesMeetCountConditions_iff, meetsCountConditions_size_iff]
  simp only [expectedCountsUnder_apply]
  constructor
  · rintro ⟨hfin, hL'⟩
    rw [hsum, ← hL', htr hfin, ENNReal.ofReal_toReal
      (ENNReal.sum_ne_top.2 fun R _ => ENNReal.sum_ne_top.2 fun p _ => hfin R p)]
  · intro h
    have hne : ∑ R, ∑ p : G.Production R, ∫⁻ τ, derivProductionCount G p τ ∂μ ≠ ⊤ := by
      rw [← hsum, h]
      exact ENNReal.ofReal_ne_top
    have hfin : ∀ R (p : G.Production R), ∫⁻ τ, derivProductionCount G p τ ∂μ ≠ ⊤ :=
      fun R p => ENNReal.sum_ne_top.1 (ENNReal.sum_ne_top.1 hne R (Finset.mem_univ R)) p
        (Finset.mem_univ p)
    refine ⟨hfin, ?_⟩
    rw [htr hfin, ← hsum, h, ENNReal.toReal_ofReal hL]

/-- **The size tilt on the reached support.** For a proper subcritical law `P` on a grammar
and `0 < x` below its radius of convergence from `s`: at every rule the support of `P`
reaches from `s` the transform `Z^x_R` is finite and positive, and there is `e ≥ 0` with
`1 + Σ_S M(R,S)·e(S) ≤ e(R)` at those rules, `M` the mean matrix of the tilt. -/
theorem sizeTiltRows_reach_supportMask {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall P s) :
    (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R →
      sizeTransform G P x R ≠ ⊤ ∧ 0 < sizeTransform G P x R) ∧
    ∃ e : V → ℝ, 0 ≤ e ∧ ∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R →
      1 + ∑ S, G.meanMatrix (G.sizeTiltRows P x) R S * e S ≤ e R := by
  have hpart : ∀ S, NamedLaw.treeTotal P S ≠ 0 := fun S => by
    have h1 := hasSum_prob_one hP hPsub S
    rw [NamedLaw.treeTotal_eq_sizeTransform P hP.1, sizeTransform_one,
      ← ENNReal.ofReal_tsum_of_nonneg (fun τ => Derivation.prob_nonneg hP.1 τ) h1.summable,
      h1.tsum_eq, ENNReal.ofReal_one]
    exact one_ne_zero
  have hlive : G.liveTableWeight P = P := by
    funext R p
    unfold liveTableWeight
    rw [if_pos fun S _ => hpart S]
  refine ⟨fun R hR => ?_, ?_⟩
  · have h := sizeTransform_liveTable_of_lt_sizeWall hP.1 (hpart s) x hx hxw R
      (by rw [hlive]; exact hR)
    exact ⟨h.1, h.2.1⟩
  have hk := isMaskProductive_liveTable hP.1 (hpart s)
  have hsub := (sizeTiltRows_liveTable_door P hP.1 s (hpart s) x hx hxw).2.2.2.2.2.2.1
  simp only [liveTableSkeleton, liveTableRead] at hsub
  set K := G.supportMask (G.liveTableWeight P) with hKdef
  set T := G.sizeTiltRows P x with hTdef
  set F := G.keptReachSet K s hk with hFdef
  have hKP : ∀ R (p : G.Production R), p ∈ K R ↔ 0 < P R p := fun R p => by
    rw [hKdef, hlive, mem_supportMask]
  have hgen : ∀ R, G.IsMaskProductive K R := by
    rw [hKdef, hlive]
    exact NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw hP hPsub
  have hmask : ∀ R (p : G.Production R), p ∈ G.keptProductiveMask K R ↔ 0 < P R p :=
    fun R p => by
      rw [mem_keptProductiveMask, hKP]
      exact ⟨fun h => h.1, fun h => ⟨h, fun S _ => hgen S⟩⟩
  have hT0 : ∀ R (p : G.Production R), 0 ≤ T R p := G.sizeTiltRows_nonneg hP.1 hx.le
  have hTzero : ∀ R (p : G.Production R), ¬ 0 < P R p → T R p = 0 := fun R p h => by
    rw [hTdef, sizeTiltRows_apply, le_antisymm (not_lt.1 h) (hP.1 R p)]
    simp
  obtain ⟨y, hy0, hy⟩ := (isSubcriticalLaw_iff_exists_one_add_mulVec_le
    (G := G.restrictToKept K s hk) (Q := G.keptProdFun K s hk T)
    (fun R p => hT0 R.1 p.1)).1 hsub
  refine ⟨fun R => if h : R ∈ F then y ⟨R, h⟩ else 0, fun R => ?_, fun R hR => ?_⟩
  · simp only [Pi.zero_apply]
    split_ifs
    exacts [hy0 _, le_rfl]
  have hRF : R ∈ F := by
    rw [hFdef, mem_keptReachSet]
    exact hR.mono fun T q hq => (hmask T q).2 ((mem_supportMask _ _ q).1 hq)
  have hrow : ∀ S : {S : V // S ∈ F},
      (G.restrictToKept K s hk).meanMatrix (G.keptProdFun K s hk T) ⟨R, hRF⟩ S =
        G.meanMatrix T R S.1 := fun S => by
    rw [meanMatrix_apply, meanMatrix_apply]
    change ∑ p : {p : G.Production R // p ∈ G.keptProductiveMask K R},
        T R p.1 * (G.mult R p.1 S.1 : ℝ) = _
    rw [Finset.sum_coe_sort (G.keptProductiveMask K R)
      (fun p => T R p * (G.mult R p S.1 : ℝ))]
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    rw [hTzero R p fun h => hp ((hmask R p).2 h), zero_mul]
  have h := hy ⟨R, hRF⟩
  simp only [Matrix.mulVec, dotProduct, hrow] at h
  simp only [dif_pos hRF]
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ F) fun S _ hS => by
    simp only [dif_neg hS, mul_zero], ← Finset.sum_coe_sort F]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [dif_pos S.2]

/-- **The size transform is positive and finite on the reached rules.** For proper subcritical rows
`P`, `0 < x` below the radius of convergence of `P` from `s`, and a rule `R` that the support of `P`
reaches from `s`, the size transform of `P` at `x` has a positive real value at `R`. -/
theorem sizeTransform_toReal_pos_of_usedReaches {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall P s) {R : V}
    (hR : CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R) :
    0 < (sizeTransform G P x R).toReal := by
  have h := (sizeTiltRows_reach_supportMask hP hPsub hx hxw).1 R hR
  exact ENNReal.toReal_pos h.2.ne' h.1

/-- **A proper subcritical law equal to the size tilt on the reached rules.** For proper subcritical
rows `P` and `0 < x` below the radius of convergence of `P` from `s`, there are proper subcritical
rows `Q` that equal `G.sizeTiltRows P x` at every rule the support of `P` reaches from `s`, have the
support of `P`, and whose law from `s` is the tilt's pointwise law. -/
theorem exists_isProperLaw_eq_sizeTiltRows_of_reached {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {s : V} {x : ℝ} (hx : 0 < x)
    (hxw : ENNReal.ofReal x < G.sizeWall P s) :
    ∃ Q : G.ProdFun, ∃ hQ : G.IsProperLaw Q, G.IsSubcriticalLaw Q ∧
      (∀ R, CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R →
        ∀ p : G.Production R, Q R p = G.sizeTiltRows P x R p) ∧
      (∀ R (p : G.Production R), 0 < Q R p ↔ 0 < P R p) ∧
      (Measure.sum fun τ : G.Derivation s =>
          ENNReal.ofReal (τ.prob (G.sizeTiltRows P x)) • Measure.dirac τ) =
        G.derivationMeasure Q hQ s := by
  set T := G.sizeTiltRows P x with hTdef
  classical
  set F := Finset.univ.filter fun R =>
    CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R with hFdef
  have hF : ∀ R, R ∈ F ↔ CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R :=
    fun R => by simp [hFdef]
  obtain ⟨-, e, he0, he⟩ := sizeTiltRows_reach_supportMask hP hPsub hx hxw
  have hcl : ∀ R ∈ F, ∀ p : G.Production R, 0 < P R p → ∀ S, G.mult R p S ≠ 0 → S ∈ F := by
    intro R hR p hp S hS
    exact (hF S).2 (((hF R).1 hR).step p ((mem_supportMask _ _ p).2 hp) hS)
  have hT0 : ∀ R (p : G.Production R), 0 ≤ T R p := G.sizeTiltRows_nonneg hP.1 hx.le
  have hTzero : ∀ R (p : G.Production R), P R p = 0 → T R p = 0 := fun _ _ =>
    sizeTiltRows_eq_zero_of_eq_zero
  have hZr : ∀ R ∈ F, 0 < (sizeTransform G P x R).toReal := fun R hR =>
    sizeTransform_toReal_pos_of_usedReaches hP hPsub hx hxw ((hF R).1 hR)
  have hTpos : ∀ R ∈ F, ∀ p : G.Production R, 0 < P R p → 0 < T R p := fun R hR p hp => by
    have hprod : 0 < ∏ S, (sizeTransform G P x S).toReal ^ G.mult R p S := by
      refine Finset.prod_pos fun S _ => ?_
      by_cases hS : G.mult R p S = 0
      · rw [hS, pow_zero]
        exact one_pos
      · exact pow_pos (hZr S (hcl R hR p hp S hS)) _
    rw [hTdef, sizeTiltRows_apply]
    exact div_pos (mul_pos (mul_pos hp hx) hprod) (hZr R hR)
  have hTpos_iff : ∀ R ∈ F, ∀ p : G.Production R, 0 < T R p ↔ 0 < P R p := fun R hR p =>
    ⟨fun h => lt_of_le_of_ne (hP.1 R p) fun h0 => h.ne' (hTzero R p h0.symm), hTpos R hR p⟩
  have hTne : ∀ R ∈ F, ∀ p : G.Production R, T R p ≠ 0 → 0 < P R p := fun R hR p h =>
    (hTpos_iff R hR p).1 (lt_of_le_of_ne (hT0 R p) (Ne.symm h))
  have hTsum : ∀ R ∈ F, ∑ p : G.Production R, T R p = 1 := fun R hR =>
    sum_sizeTiltRows hP.1 hx.le (ENNReal.toReal_pos_iff.1 (hZr R hR)).2.ne
      (ENNReal.toReal_pos_iff.1 (hZr R hR)).1.ne'
  set Q : G.ProdFun := fun R p => if R ∈ F then T R p else P R p with hQdef
  have hQF : ∀ R ∈ F, ∀ p : G.Production R, Q R p = T R p := fun R hR p => if_pos hR
  have hQ : G.IsProperLaw Q := by
    refine ⟨fun R p => ?_, fun R => ?_⟩
    · by_cases hR : R ∈ F
      · rw [hQF R hR]
        exact hT0 R p
      · simp only [hQdef, if_neg hR]
        exact hP.1 R p
    · by_cases hR : R ∈ F
      · simp only [hQdef, if_pos hR]
        exact hTsum R hR
      · simp only [hQdef, if_neg hR]
        exact hP.2 R
  have hMcl : ∀ R ∈ F, ∀ S, G.meanMatrix T R S ≠ 0 → S ∈ F := by
    intro R hR S hS
    rw [meanMatrix_apply] at hS
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    exact hcl R hR p (hTne R hR p (left_ne_zero_of_mul hp)) S
      (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hp))
  have hQsub : G.IsSubcriticalLaw Q :=
    isSubcriticalLaw_ite_of_supersolution hT0 hP.1 hPsub hMcl he0
      fun R hR => he R ((hF R).1 hR)
  have hprobQ : ∀ τ : G.Derivation s, τ.prob T = τ.prob Q := fun τ =>
    prob_congr_of_closed (D := fun R => R ∈ F)
      (fun R hR p hp S hS => hcl R hR p (hTne R hR p hp) S hS)
      (fun R hR p => (hQF R hR p).symm) τ ((hF s).2 .refl)
  refine ⟨Q, hQ, hQsub, fun R hR p => hQF R ((hF R).2 hR) p, fun R p => ?_, ?_⟩
  · by_cases hR : R ∈ F
    · rw [hQF R hR p]
      exact hTpos_iff R hR p
    · simp only [hQdef, if_neg hR]
  · rw [derivationMeasure_eq_sum_smul_dirac hQ hQsub]
    simp_rw [hprobQ]

/-- **The size tilt of a fit with zeros is the pricing of a closed share vector on its support.** At
an admissible grammar, on either arm, let `m` be any shares whose re-priced output `P` is a proper
subcritical law, and `0 < x` below the radius of convergence of `P` from `s` with `n̄_P(x) = L`.
There is a gated closed share vector `m^cl` of the priced skeleton that equals the read-off of the
tilt `G.sizeTiltRows P x` at every rule the support of `P` reaches from `s`, has the support of `P`,
is priced by its support mask, has the tilt's pointwise law as its law, meets the size conditions
`Σ N ≤ L` and `−Σ N ≤ −L` (coefficients `a₀ = 𝟙`, `a₁ = −𝟙`) with its expected uses, and whose law
is at most as far from the law of `m`, in relative entropy, as the law of every gated closed share
vector meeting them; at the reached productions of positive `P` the log-ratio of the tilt to `P` is
`−Σ_i ζ_i a_i(p) + Σ_S c_p(S) π(S) − π(R)` for some `ζ ≥ 0` with `ζ₀ − ζ₁ = −ln x` and some real
function `π` of the rules, `c_p(S)` counting the references of `p` to `S`. -/
theorem repricedOutput_sizeTilt_support {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m : G.ProdFun)
    (hP : G.IsProperLaw ((G.cutIf cut).repricedOutput γ m))
    (hPsub : G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ m)) (L x : ℝ)
    (hx : 0 < x ∧ ENNReal.ofReal x < G.sizeWall ((G.cutIf cut).repricedOutput γ m) s ∧
      G.sizeTiltExpectedSize ((G.cutIf cut).repricedOutput γ m) x s = ENNReal.ofReal L) :
    ∃ mcl : G.ProdFun,
      (∀ R, CountFlow.UsedReaches G
          (fun T q => q ∈ G.supportMask ((G.cutIf cut).repricedOutput γ m) T) s R →
        ∀ p : G.Production R, mcl R p =
          (G.cutIf cut).chartInv γ (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x) R p) ∧
      ∃ hgate : (G.cutIf cut).IsGatedClosedShare mcl,
      G.supportMask mcl = G.supportMask ((G.cutIf cut).repricedOutput γ m) ∧
      (((G.cutIf cut).maskSub ((G.cutIf cut).supportOf mcl
          hgate.share.isKeptSet_supportMask)).Productive ∧
        ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf mcl
          hgate.share.isKeptSet_supportMask)).IsNonnegFixedPoint
          ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf mcl
            hgate.share.isKeptSet_supportMask))
          ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf mcl
              hgate.share.isKeptSet_supportMask)
            ((G.cutIf cut).faceShares mcl hgate.share.isKeptSet_supportMask))
          ((G.cutIf cut).repricedChargedLfp γ mcl) ∧
        G.IsProperLaw ((G.cutIf cut).repricedOutput γ mcl) ∧
        (∀ R (p : G.Production R), 0 < mcl R p → 0 < (G.cutIf cut).repricedOutput γ mcl R p) ∧
        G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ mcl)) ∧
      (bif cut then G.cutRepricedMeasure γ mcl s else G.repricedMeasure γ mcl s) =
        (Measure.sum fun τ : G.Derivation s => ENNReal.ofReal
          (τ.prob (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x)) • Measure.dirac τ) ∧
      G.UsesMeetCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1)
        ![L, -L] (bif cut then G.cutRepricedMeasure γ mcl s else G.repricedMeasure γ mcl s) ∧
      (∀ m' : G.ProdFun, (G.cutIf cut).IsGatedClosedShare m' →
        G.UsesMeetCountConditions (fun i : Fin 2 => fun _ _ => if i = 0 then (1 : ℝ) else -1)
          ![L, -L] (bif cut then G.cutRepricedMeasure γ m' s else G.repricedMeasure γ m' s) →
        discreteRelEntropy
            (bif cut then G.cutRepricedMeasure γ mcl s else G.repricedMeasure γ mcl s)
            (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) ≤
          discreteRelEntropy
            (bif cut then G.cutRepricedMeasure γ m' s else G.repricedMeasure γ m' s)
            (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s)) ∧
      ∃ (ζ : Fin 2 → ℝ) (π : V → ℝ), (∀ i, 0 ≤ ζ i) ∧
        (∀ R, CountFlow.UsedReaches G
            (fun T q => q ∈ G.supportMask ((G.cutIf cut).repricedOutput γ m) T) s R →
          ∀ p : G.Production R, 0 < (G.cutIf cut).repricedOutput γ m R p →
          Real.log (G.sizeTiltRows ((G.cutIf cut).repricedOutput γ m) x R p /
              (G.cutIf cut).repricedOutput γ m R p) =
            -∑ i, ζ i * (if i = 0 then (1 : ℝ) else -1) + ∑ S, (G.mult R p S : ℝ) * π S - π R) ∧
        ζ 0 - ζ 1 = -Real.log x := by
  set P : G.ProdFun := (G.cutIf cut).repricedOutput γ m with hPdef
  set T := G.sizeTiltRows P x with hTdef
  classical
  set F := Finset.univ.filter fun R =>
    CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R with hFdef
  have hF : ∀ R, R ∈ F ↔ CountFlow.UsedReaches G (fun T q => q ∈ G.supportMask P T) s R :=
    fun R => by simp [hFdef]
  have hcl : ∀ R ∈ F, ∀ p : G.Production R, 0 < P R p → ∀ S, G.mult R p S ≠ 0 → S ∈ F := by
    intro R hR p hp S hS
    exact (hF S).2 (((hF R).1 hR).step p ((mem_supportMask _ _ p).2 hp) hS)
  have hTzero : ∀ R (p : G.Production R), P R p = 0 → T R p = 0 := fun _ _ =>
    sizeTiltRows_eq_zero_of_eq_zero
  have hZr : ∀ R ∈ F, 0 < (sizeTransform G P x R).toReal := fun R hR =>
    sizeTransform_toReal_pos_of_usedReaches hP hPsub hx.1 hx.2.1 ((hF R).1 hR)
  have hTne : ∀ R ∈ F, ∀ p : G.Production R, T R p ≠ 0 → 0 < P R p := fun R _ p h =>
    (hP.1 R p).lt_of_ne fun h0 => h (hTzero R p h0.symm)
  obtain ⟨Q, hQ, hQsub, hQreach, hQpos, hlawT⟩ :=
    exists_isProperLaw_eq_sizeTiltRows_of_reached hP hPsub (s := s) hx.1 hx.2.1
  rw [← hTdef] at hlawT
  have hQF : ∀ R ∈ F, ∀ p : G.Production R, Q R p = T R p := fun R hR p =>
    hQreach R ((hF R).1 hR) p
  have hQsubc := isSubcriticalLaw_cutIf G cut hQ.1 hQsub
  obtain ⟨hgate, hout⟩ := isGatedClosedShare_chartInv_and_repricedOutput_eq (G := G.cutIf cut)
    hadm.charge_pos hQ hQsubc
  set mcl : G.ProdFun := (G.cutIf cut).chartInv γ Q with hmcl
  have hlaw : (bif cut then G.cutRepricedMeasure γ mcl s else G.repricedMeasure γ mcl s) =
      Measure.sum fun τ : G.Derivation s => ENNReal.ofReal (τ.prob T) • Measure.dirac τ := by
    rw [arm_repricedMeasure_eq_rowsMeasure, hout, G.rowsMeasure_of_isProperLaw _ s hQ, hlawT]
  have hbase : (bif cut then G.cutRepricedMeasure γ m s else G.repricedMeasure γ m s) =
      G.derivationMeasure P hP s := by
    rw [arm_repricedMeasure_eq_rowsMeasure, G.rowsMeasure_of_isProperLaw _ s hP]
  obtain ⟨hν, hνsize, -, hclose⟩ := sizeTiltLaw_closest hP hPsub (s := s) ⟨hx.1, hx.2.1⟩
  have hL1 : 1 ≤ L := by
    have h := one_le_lintegral_nodeCount (Measure.sum fun τ : G.Derivation s =>
      ENNReal.ofReal (τ.prob T) • Measure.dirac τ)
    rw [hνsize, hx.2.2] at h
    exact ENNReal.one_le_ofReal.1 h
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  refine ⟨mcl, fun R hR p => ?_, hgate, ?_,
    repricedOutput_pricing_of_isGatedClosedShare G hadm cut hgate, hlaw, ?_,
    fun m' hm' hu => ?_, ?_⟩
  · refine chartInv_congr_of_closed (G := G.cutIf cut) (D := F) (fun R hR p hp S hS => ?_) hQF R
      ((hF R).2 hR) p
    refine hcl R hR p (hTne R hR p (by rwa [← hQF R hR p])) S fun h0 => hS ?_
    exact Nat.eq_zero_of_le_zero (h0 ▸ cutIf_mult_le G cut p S)
  · funext R
    ext p
    rw [mem_supportMask, mem_supportMask, ← cutIf_repricedOutput_pos_iff hadm cut hgate R p, hout]
    exact hQpos R p
  · rw [hlaw, usesMeetCountConditions_size_iff _ hL0, hνsize, hx.2.2]
  · obtain ⟨hQ', hQ'sub, -, hrow⟩ := exists_rowsMeasure_repricedOutput_eq_derivationMeasure G hadm
      cut hm'
    have hlaw' : (bif cut then G.cutRepricedMeasure γ m' s else G.repricedMeasure γ m' s) =
        G.derivationMeasure _ hQ' s := by
      rw [arm_repricedMeasure_eq_rowsMeasure, hrow]
    have hprob := isProbabilityMeasure_derivationMeasure hQ' hQ'sub s
    rw [hlaw', usesMeetCountConditions_size_iff _ hL0] at hu
    rw [hlaw, hbase, hlaw']
    exact (hclose _ hprob (hu.trans hx.2.2.symm)).1
  · refine ⟨![max (-Real.log x) 0, max (Real.log x) 0],
      fun S => Real.log (sizeTransform G P x S).toReal, ?_, fun R hR p hp => ?_, ?_⟩
    · intro i
      fin_cases i <;> simp
    · have hRF : R ∈ F := (hF R).2 hR
      rw [hTdef, log_sizeTiltRows_div_eq hx.1.ne' hp.ne' (hZr R hRF).ne' fun S hS =>
        (hZr S (hcl R hRF p hp S hS)).ne']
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

end Skeleton

end PricedGrammars
