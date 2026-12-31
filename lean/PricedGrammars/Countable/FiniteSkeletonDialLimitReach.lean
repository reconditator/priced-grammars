/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DialLimit
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Pricing.PoleOrder
import PricedGrammars.Countable.FiniteSkeletonChart
import PricedGrammars.Countable.FiniteSkeletonDialLimit
import PricedGrammars.Countable.FiniteSkeletonGlobalRateReach
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Countable.SecantWalkPreconditionAgreement
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.CyclicBlockRadius
import PricedGrammars.Pricing.PoleLimit
import PricedGrammars.Pricing.PreconditionPricing
import PricedGrammars.Pricing.RadiusZeroLimit
import PricedGrammars.Pricing.WallDirections
import PricedGrammars.Skeleton.ReachAcyclicDerivations
import PricedGrammars.StructureChange.DuplicationMergeBase

/-!
# The dial limit at every rule of a finite skeleton

A finite skeleton is read as a countable skeleton (`Skeleton.toCountableSkeleton`), a positive
charge as a charge of it (`Skeleton.toCountableCharge`) and a proper law as a law of it
(`Skeleton.toProperLaw`). At a proper strictly positive law this module computes, at EVERY rule `R`,
the global rate and the dial limit (`CountableSkeleton.IsDialLimitAt`: the dial limit set at `R` is
one point). Both read only the rules reachable from `R`: the skeleton preconditioned at `R`
(`Skeleton.precondition`, its start `Skeleton.reachStart`, the law and the charge restricted by
`Skeleton.restrictProdFun`). The global rate at `R` is the real spectral radius `ρ_K` of the mean
matrix on that reach, which is the largest block radius among the cyclic components `R` reaches (`0`
if it reaches none); the dial limit at `R` exists and is the end, as `𝔰 ↓ ρ_K`, of the finite
read-off of the reach at its start (at `ρ_K = 0` that it is this end is proved in another module,
`Skeleton.exists_isDialLimitAt_precondition_and_tendsto_of_realRadius_eq_zero`). At a rule of a
cyclic component whose block radius is largest among the cyclic components the rule reaches, the
dial limit is the component's size-biased share vector, whatever the charge.

## Main results

* `Skeleton.isDialLimitAt_toCountableSkeleton_iff_precondition` — at any proper
  law and any real function in place of the charge, `L` is the dial limit at `R` iff it is the dial
  limit at the start of the skeleton preconditioned at `R`; the global rate, the discounted
  expected charge and the read-off agree likewise
  (`Skeleton.globalRate_toCountableSkeleton_precondition`,
  `Skeleton.discountedExpectedCharge_toCountableSkeleton_precondition`,
  `Skeleton.shareScaleReadOff_toCountableSkeleton_precondition`).
* `Skeleton.globalRate_toProperLaw_eq_realRadius_precondition` — at a proper
  strictly positive law, at every rule `R`, `ρ_glob(R) = ρ_K`, the real spectral radius of the
  mean matrix of the skeleton preconditioned at `R`;
  `Skeleton.globalRate_toProperLaw_eq_sup_componentRadius` — the same rate is the largest block
  radius `ρ(M_Q|_C)` over the cyclic components `C` with a rule reachable from `R` (`0` if none).
* `Skeleton.isDialLimitAt_toCountableSkeleton_precondition` — at a positive charge, at a rule `R`
  with `ρ_K > 0`, the dial limit at `R` is the limit of `Skeleton.tendsto_shareScaleReadOff_nhdsGT`
  on the reach at its start, read as `m ↦ m / n_R`;
  `Skeleton.exists_isDialLimitAt_toCountableSkeleton_precondition_of_realRadius_eq_zero` — at
  `ρ_K = 0` it is a closed share vector of the reach at its start (that it can be chosen as the end
  of the read-off as `𝔰 ↓ 0` is proved in another module);
  `Skeleton.hasDialLimitAt_toCountableSkeleton` — the dial limit exists at every rule.
* `Skeleton.isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach` — at a positive charge, at a
  rule `R` of a cyclic component `C` whose block radius is at least that of every cyclic component
  `R` reaches, the dial limit at `R` is `m^sb_C(Q)` at `R` read as `m ↦ m / n_R`.
* `Skeleton.isDialLimitAt_toCountableSkeleton_of_tendsto` — at a rule whose global rate is
  `ρ(M_Q)`, a limit of the finite read-off as `𝔰 ↓ ρ(M_Q)` is the dial limit there.

## Modeling decisions

* The reach of `R` is the library's preconditioned skeleton at `R`: the rules reachable from `R`
  with their productions and references; its productions at a rule are the skeleton's, so a share
  vector at `R` on it is a share vector at `R` on the skeleton, with no transport.
* Locality is proved on the countable side: from a rule of the reach the countable mean matrix puts
  no mass outside the reach, so its powers applied to a vector, the potential of the discounted
  charge and the row sums read only the reach
  (`NonnegKernel.pow_smul_apply_eq_restrict_of_noExit`). The finite read-off is then used on the
  reach, where every share scale above `ρ_K` lies above its whole radius
  (`Skeleton.shareScaleReadOff_toCountableSkeleton`).
* The limit at `ρ_K > 0` is stated in the form of `Skeleton.tendsto_shareScaleReadOff_nhdsGT` on
  the reach, with the pole orders `Skeleton.poleOrder` and leading coefficients
  `Skeleton.leadingCoeff` of the reach; they are those of the reach, not of the skeleton.
* The countable read-off is normalised per production, so a finite share vector `m` is read as
  `m / n_R`, as in `Skeleton.toCountableShares`.

## Scope

* The global rate and the dial limit are computed at a proper strictly positive law, and the dial
  limit at a positive charge; `Skeleton.isDialLimitAt_toCountableSkeleton_iff_precondition` and
  `Skeleton.isDialLimitAt_toCountableSkeleton_of_tendsto` ask less. Productivity, criticality and
  irreducibility are not assumed.
* Off the rules of a cyclic component of largest block radius within its reach, the dial limit is
  given here as the limit of the read-off on the reach (at `ρ_K > 0` in terms of the reach's pole
  orders and leading coefficients); no closed form in the charge and the law beyond that is given
  here.

## Tags

wall, dial limit, global rate, reach, preconditioned skeleton, size-biased shares, block radius
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The countable reading sees only the reach -/

/-- From a rule reachable from `s`, the countable mean matrix of any rows puts no mass on a rule
`s` does not reach. -/
theorem meanMatrix_toCountableSkeleton_eq_zero_of_mem_reachSet
    (P : ∀ R, G.Production R → ℝ≥0∞) {s T S : V} (hT : T ∈ G.reachSet s)
    (hS : S ∉ G.reachSet s) : (G.toCountableSkeleton).meanMatrix P T S = 0 := by
  rw [CountableSkeleton.meanMatrix_apply]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  have hm : G.mult T p S = 0 := by
    by_contra hm
    exact hS ((G.mem_reachSet).2 (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 hT) p hm))
  simp [hm]

/-- The discounted expected charge of the preconditioned skeleton at `s` is that of the skeleton,
at every rule of the reach and every share scale. -/
theorem discountedExpectedCharge_toCountableSkeleton_precondition {s : V}
    (γ : G.ProdFun) (P : ∀ R, G.Production R → ℝ≥0∞)
    (t : ℝ≥0∞) (T : {R : V // R ∈ G.reachSet s}) :
    ((G.precondition s).toCountableSkeleton).discountedExpectedCharge
        ((G.precondition s).toCountableCharge (G.restrictProdFun s γ)) (fun T p => P T.1 p) t T =
      (G.toCountableSkeleton).discountedExpectedCharge (G.toCountableCharge γ) P t T.1 := by
  simp only [CountableSkeleton.discountedExpectedCharge, NonnegKernel.potential_apply]
  refine tsum_congr fun n => ?_
  have hC : ∀ a b, a ∈ (↑(G.reachSet s) : Set V) → b ∉ (↑(G.reachSet s) : Set V) →
      (t⁻¹ • (G.toCountableSkeleton).meanMatrix P) a b = 0 := by
    intro a b ha hb
    change t⁻¹ * _ = 0
    rw [meanMatrix_toCountableSkeleton_eq_zero_of_mem_reachSet P ha hb, mul_zero]
  rw [NonnegKernel.pow_smul_apply_eq_restrict_of_noExit hC _ n T]
  rfl

/-- The global rate of the preconditioned skeleton at `s`, at the rows read on the reach, is that
of the skeleton at every rule of the reach. -/
theorem globalRate_toCountableSkeleton_precondition {s : V}
    (P : ∀ R, G.Production R → ℝ≥0∞)
    (T : {R : V // R ∈ G.reachSet s}) :
    ((G.precondition s).toCountableSkeleton).globalRate (fun T p => P T.1 p) T =
      (G.toCountableSkeleton).globalRate P T.1 := by
  have hC : ∀ a b, a ∈ (↑(G.reachSet s) : Set V) → b ∉ (↑(G.reachSet s) : Set V) →
      (G.toCountableSkeleton).meanMatrix P a b = 0 := fun a b ha hb =>
    meanMatrix_toCountableSkeleton_eq_zero_of_mem_reachSet P ha hb
  simp only [CountableSkeleton.globalRate, NonnegKernel.rowGrowthRate]
  congr 1
  funext n
  rw [NonnegKernel.pow_smul_apply_eq_restrict_of_noExit hC _ n T]
  rfl

/-- The read-off at every share scale of the preconditioned skeleton at `s`, at a proper law `Q`
read on the reach, is that of the skeleton at every rule of the reach. -/
theorem shareScaleReadOff_toCountableSkeleton_precondition {s : V}
    (γ : G.ProdFun) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQK : (G.precondition s).IsProperLaw (G.restrictProdFun s Q)) (t : ℝ≥0∞)
    (T : {R : V // R ∈ G.reachSet s}) :
    ((G.precondition s).toCountableSkeleton).shareScaleReadOff
        ((G.precondition s).toCountableCharge (G.restrictProdFun s γ)) t
        ((G.precondition s).toProperLaw (G.restrictProdFun s Q) hQK) T =
      (G.toCountableSkeleton).shareScaleReadOff (G.toCountableCharge γ) t
        (G.toProperLaw Q hQ) T.1 := by
  have hy : ((G.precondition s).toCountableSkeleton).discountedExpectedCharge
      ((G.precondition s).toCountableCharge (G.restrictProdFun s γ))
      ((G.precondition s).toProperLaw (G.restrictProdFun s Q) hQK).rows t =
      fun T' => (G.toCountableSkeleton).discountedExpectedCharge (G.toCountableCharge γ)
        (G.toProperLaw Q hQ).rows t T'.1 :=
    funext fun T' => discountedExpectedCharge_toCountableSkeleton_precondition γ
      (G.toProperLaw Q hQ).rows t T'
  funext p
  simp only [CountableSkeleton.shareScaleReadOff, CountableSkeleton.lawFamily_apply,
    CountableSkeleton.prodCharge_eq_tsum, hy]
  congr 4
  refine (tsum_subtype_eq_of_support_subset (s := (↑(G.reachSet s) : Set V))
    (f := fun S => ((G.mult T.1 p S : ℕ) : ℝ≥0∞) *
      (G.toCountableSkeleton).discountedExpectedCharge (G.toCountableCharge γ)
        (G.toProperLaw Q hQ).rows t S) ?_).trans ?_
  · intro S hS
    by_contra hSr
    have hm : G.mult T.1 p S = 0 := by
      by_contra hm
      exact hSr ((G.mem_reachSet).2
        (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 T.2) p hm))
    exact hS (by simp [hm])
  · refine (tsum_eq_sum fun S hS => ?_).trans rfl
    rw [Finsupp.notMem_support_iff] at hS
    change ((G.mult T.1 p S : ℕ) : ℝ≥0∞) * _ = 0
    rw [show G.mult T.1 p S = 0 from hS, Nat.cast_zero, zero_mul]

/-- The global rate of a proper law read on the countable skeleton is finite at every rule. -/
theorem globalRate_toProperLaw_ne_top {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (R : V) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQ).rows R ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top ?_ (NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ R)
  change (G.toCountableSkeleton).boundedSpectralRadius (fun R p => ENNReal.ofReal (Q R p)) ≠ ⊤
  rw [boundedSpectralRadius_toCountableSkeleton hQ.1]
  exact ENNReal.ofReal_ne_top

/-- **The dial limit reads only the reach.** At a proper law, the
dial limit at a rule `R` of the law read on the countable skeleton is the dial limit at the start
of the skeleton preconditioned at `R`, at the charge and the law read on the reach. -/
theorem isDialLimitAt_toCountableSkeleton_iff_precondition
    (γ : G.ProdFun) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V)
    (hQK : (G.precondition R).IsProperLaw (G.restrictProdFun R Q))
    (L : G.Production R → ℝ≥0∞) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQ)
        R L ↔
      ((G.precondition R).toCountableSkeleton).IsDialLimitAt
        ((G.precondition R).toCountableCharge (G.restrictProdFun R γ))
        ((G.precondition R).toProperLaw (G.restrictProdFun R Q) hQK) (G.reachStart R) L := by
  have hrate : ((G.precondition R).toCountableSkeleton).globalRate
      ((G.precondition R).toProperLaw (G.restrictProdFun R Q) hQK).rows (G.reachStart R) =
      (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQ).rows R :=
    globalRate_toCountableSkeleton_precondition (G.toProperLaw Q hQ).rows _
  have hread : (fun t => ((G.precondition R).toCountableSkeleton).shareScaleReadOff
      ((G.precondition R).toCountableCharge (G.restrictProdFun R γ)) t
      ((G.precondition R).toProperLaw (G.restrictProdFun R Q) hQK) (G.reachStart R)) =
      fun t => (G.toCountableSkeleton).shareScaleReadOff (G.toCountableCharge γ) t
        (G.toProperLaw Q hQ) R :=
    funext fun t => shareScaleReadOff_toCountableSkeleton_precondition γ hQ hQK t _
  have hfin := globalRate_toProperLaw_ne_top hQ R
  rw [CountableSkeleton.isDialLimitAt_iff_tendsto _ hfin]
  refine Iff.trans ?_ (CountableSkeleton.isDialLimitAt_iff_tendsto _ (hrate ▸ hfin) L).symm
  rw [hrate, hread]
  exact Iff.rfl

/-! ### The rate at a rule -/

section Rate

variable [DecidableEq V]

/-- **The global rate at a rule reaching every rule is the spectral radius.** At a proper
strictly positive law, at a rule `r` from which every rule is
reachable, the global rate at `r` of the law read on the countable skeleton is `ρ(M_Q)`: at most
the bounded spectral radius, and at least the block radius of a cyclic component of largest block
radius, which `r` reaches (`0` when there is no cyclic component). -/
theorem globalRate_toProperLaw_of_isPreconditioned {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) {r : V} (hr : G.IsPreconditioned r) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows r =
      ENNReal.ofReal (G.meanMatrix Q).realRadius := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQp.1
  refine le_antisymm ?_ ?_
  · calc (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows r
        ≤ (G.toCountableSkeleton).boundedSpectralRadius (G.toProperLaw Q hQp).rows :=
          NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ r
      _ = ENNReal.ofReal (G.meanMatrix Q).realRadius := by
          rw [rows_toProperLaw]; exact boundedSpectralRadius_toCountableSkeleton hQp.1
  by_cases hne : (Condensation.cycComponents G).Nonempty
  · obtain ⟨C, hC, hCρ⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQ hne
    obtain ⟨S, hS⟩ : C.Nonempty :=
      Finset.coe_nonempty.1 (PoweredComponent.nonempty_of_mem_cycComponents hC)
    obtain ⟨k, hk⟩ := Matrix.exists_pow_pos_of_reachesPos hM
      (CountFlow.UsedReaches.reachesPos_meanMatrix G hQp.1 (fun T q _ => hQ T q) (hr S))
    rw [← hCρ]
    exact ofReal_componentRadius_le_globalRate_toProperLaw hQp hQ hC hS hk
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty hQp.1 hne, ENNReal.ofReal_zero]
    exact bot_le

/-- **The global rate at a rule is the spectral radius of what it reaches.** At a proper
strictly positive law, at every rule `R`, the global rate at `R` of the
law read on the countable skeleton is the real spectral radius of the mean matrix of the skeleton
preconditioned at `R` (the rules reachable from `R`), at the law read on it. -/
theorem globalRate_toProperLaw_eq_realRadius_precondition {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (R : V) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R =
      ENNReal.ofReal ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
  refine (globalRate_toCountableSkeleton_precondition (G.toProperLaw Q hQp).rows
    (G.reachStart R)).symm.trans ?_
  exact globalRate_toProperLaw_of_isPreconditioned (hQp.restrictProdFun R)
    (fun T p => hQ T.1 p) (G.isPreconditioned_precondition R)

/-- **The block radius of a component is the same in the preconditioned skeleton.** For a rule
`S` reachable from `s`, the block radius of the mean matrix of the skeleton preconditioned at `s`
on the component of `S` is that of the mean matrix of the skeleton on the component of `S`. -/
theorem componentRadius_component_precondition {s : V} (Q : G.ProdFun)
    (S : {R : V // R ∈ G.reachSet s}) :
    ((G.precondition s).meanMatrix (G.restrictProdFun s Q)).componentRadius
        (Condensation.component (G.precondition s) S) =
      (G.meanMatrix Q).componentRadius (Condensation.component G S.1) := by
  have hin : ∀ y ∈ Condensation.component G S.1, y ∈ G.reachSet s := fun y hy =>
    (G.mem_reachSet).2 (((G.mem_reachSet).1 S.2).trans
      ((Condensation.mem_component_iff_reach_and_reach G).1 hy).1)
  let e : ↥(Condensation.component G S.1) ≃ ↥(Condensation.component (G.precondition s) S) :=
    { toFun := fun y => ⟨⟨y.1, hin y.1 y.2⟩,
        (G.mem_component_precondition_iff s S ⟨y.1, hin y.1 y.2⟩).2 y.2⟩
      invFun := fun x => ⟨x.1.1, (G.mem_component_precondition_iff s S x.1).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Matrix.componentRadius_eq_of_equiv _ _ _ _ e fun i j => ?_
  rw [ImportedLaw.meanMatrix_precondition]
  rfl

/-- A component of positive block radius at nonnegative rows is a cyclic component. -/
theorem component_mem_cycComponents_of_componentRadius_pos {Q : G.ProdFun}
    (hQ : ∀ R p, 0 ≤ Q R p) {S : V}
    (h : 0 < (G.meanMatrix Q).componentRadius (Condensation.component G S)) :
    Condensation.component G S ∈ Condensation.cycComponents G :=
  (Condensation.mem_cycComponents G _).2 ⟨S, fun hS => h.ne'
    (componentRadius_component_eq_zero_of_isAcyclicComponent hQ hS), rfl⟩

open Classical in
/-- **The global rate at a rule is the largest block radius it reaches.** At a proper
strictly positive law, at every rule `R`, the global rate at `R` of the law read
on the countable skeleton is the largest block radius `ρ(M_Q|_C)` among the cyclic components `C`
that `R` reaches (some rule of `C` reachable from `R`), and `0` when `R` reaches none. -/
theorem globalRate_toProperLaw_eq_sup_componentRadius {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (R : V) :
    (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R =
      ((Condensation.cycComponents G).filter fun C => ∃ S ∈ C, G.Reach R S).sup
        fun C => ENNReal.ofReal ((G.meanMatrix Q).componentRadius C) := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg hQp.1
  refine le_antisymm ?_ (Finset.sup_le fun C hC => ?_)
  · rw [globalRate_toProperLaw_eq_realRadius_precondition hQp hQ R]
    have hQK : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p => hQ T.1 p
    by_cases hne : (Condensation.cycComponents (G.precondition R)).Nonempty
    · obtain ⟨C', hC', hC'ρ⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQK hne
      obtain ⟨S', hS'⟩ : C'.Nonempty :=
        Finset.coe_nonempty.1 (PoweredComponent.nonempty_of_mem_cycComponents hC')
      have hpos := componentRadius_meanMatrix_pos hQK hC'
      rw [← CensusShape.component_eq_of_mem_cycComponents hC' hS',
        componentRadius_component_precondition] at hC'ρ hpos
      rw [← hC'ρ]
      refine Finset.le_sup (f := fun C => ENNReal.ofReal ((G.meanMatrix Q).componentRadius C))
        (Finset.mem_filter.2 ⟨component_mem_cycComponents_of_componentRadius_pos hQp.1 hpos,
          S'.1, Condensation.mem_component_self G S'.1, (G.mem_reachSet).1 S'.2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [realRadius_meanMatrix_eq_zero_of_cycComponents_eq_empty (Q := G.restrictProdFun R Q)
        (fun T p => hQp.1 T.1 p) hne, ENNReal.ofReal_zero]
      exact bot_le
  · obtain ⟨hCc, S, hS, hRS⟩ := Finset.mem_filter.1 hC
    obtain ⟨k, hk⟩ := Matrix.exists_pow_pos_of_reachesPos hM
      (CountFlow.UsedReaches.reachesPos_meanMatrix G hQp.1 (fun T q _ => hQ T q) hRS)
    exact ofReal_componentRadius_le_globalRate_toProperLaw hQp hQ hCc hS hk

end Rate

/-! ### The dial limit at a rule -/

section DialLimit

variable [DecidableEq V]

/-- **A limit of the finite read-off at the spectral radius is the dial limit.** At a
nonnegative function in place of the charge and a proper law, at a rule `R`
whose global rate on the countable skeleton is `ρ(M_Q)`: if the finite read-off at `R` tends to
`L` as `𝔰 ↓ ρ(M_Q)`, the dial limit at `R` is `L` read as `m ↦ m / n_R`. -/
theorem isDialLimitAt_toCountableSkeleton_of_tendsto {γ : G.ProdFun}
    (hγ : ∀ R p, 0 ≤ γ R p) {Q : G.ProdFun} (hQp : G.IsProperLaw Q) {R : V}
    (hrate : (G.toCountableSkeleton).globalRate (G.toProperLaw Q hQp).rows R =
      ENNReal.ofReal (G.meanMatrix Q).realRadius) {L : G.Production R → ℝ}
    (hL : ∀ p, Tendsto (fun 𝔰 => G.shareScaleReadOff γ 𝔰 Q R p)
      (𝓝[>] (G.meanMatrix Q).realRadius) (𝓝 (L p))) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQp)
      R (fun p => ENNReal.ofReal (L p) / G.n R) := by
  set ρ := (G.meanMatrix Q).realRadius with hρdef
  have hρ0 : 0 ≤ ρ := Matrix.realRadius_nonneg _
  rw [CountableSkeleton.isDialLimitAt_iff_tendsto _ (hrate ▸ ENNReal.ofReal_ne_top), hrate,
    tendsto_pi_nhds]
  intro p
  have hIoo : Set.Ioo (ENNReal.ofReal ρ) ⊤ ∈ 𝓝[>] ENNReal.ofReal ρ :=
    Ioo_mem_nhdsGT ENNReal.ofReal_lt_top
  have hlt : ∀ s ∈ Set.Ioo (ENNReal.ofReal ρ) ⊤, ρ < s.toReal := fun s hs =>
    (ENNReal.ofReal_lt_iff_lt_toReal hρ0 hs.2.ne).1 hs.1
  have htoReal : Tendsto ENNReal.toReal (𝓝[>] ENNReal.ofReal ρ) (𝓝[>] ρ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset hIoo fun s hs => hlt s hs⟩
    have h := (ENNReal.tendsto_toReal (ENNReal.ofReal_ne_top (r := ρ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (ENNReal.ofReal ρ)))
    rwa [ENNReal.toReal_ofReal hρ0] at h
  have hlim := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal ((hL p).comp htoReal))
    (b := (G.n R : ℝ≥0∞)) (Or.inr (Nat.cast_ne_zero.2 (G.n_ne_zero R)))
  refine hlim.congr' (mem_of_superset hIoo fun s hs => ?_)
  have h := shareScaleReadOff_toCountableSkeleton hγ hQp (hlt s hs)
  rw [ENNReal.ofReal_toReal hs.2.ne] at h
  change _ = (G.toCountableSkeleton).shareScaleReadOff (G.toCountableCharge γ) s
    (G.toProperLaw Q hQp) R p
  rw [h]
  rfl

/-- **The dial limit at every rule, at a positive radius of the reach.** At a positive charge and a
proper strictly positive law, at a rule `R` whose reach (the skeleton `K` preconditioned at `R`,
with the charge and the law read on it) has a mean matrix of positive real spectral radius `ρ_K`:
the dial limit at `R` of the law read on the countable skeleton exists and is the end of the finite
read-off on `K` at its start as `𝔰 ↓ ρ_K`,
`n_R Q(p|R) (Σ_{S : ord(S) = ord(R)} c_p(S) lc(S) + [ord(R) = 0]·γ(p)) / (ρ_K·lc(R))` with the pole
orders and leading coefficients of `K`, read as `m ↦ m / n_R` (that the finite read-off tends to it
is proved in another module, `Skeleton.tendsto_shareScaleReadOff_nhdsGT`, applied on `K`). -/
theorem isDialLimitAt_toCountableSkeleton_precondition {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (R : V)
    (hρ : 0 < ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQp)
      R (fun p => ENNReal.ofReal (((G.precondition R).n (G.reachStart R) : ℝ) *
        G.restrictProdFun R Q (G.reachStart R) p *
        ((∑ S ∈ Finset.univ.filter (fun S => (G.precondition R).poleOrder (G.restrictProdFun R Q)
            S = (G.precondition R).poleOrder (G.restrictProdFun R Q) (G.reachStart R)),
            ((G.precondition R).mult (G.reachStart R) p S : ℝ) *
              (G.precondition R).leadingCoeff (G.restrictProdFun R γ) (G.restrictProdFun R Q) S) +
          if (G.precondition R).poleOrder (G.restrictProdFun R Q) (G.reachStart R) = 0 then
            G.restrictProdFun R γ (G.reachStart R) p else 0) /
        (((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius *
          (G.precondition R).leadingCoeff (G.restrictProdFun R γ) (G.restrictProdFun R Q)
            (G.reachStart R))) / G.n R) := by
  have hQK := hQp.restrictProdFun R
  have hQ' : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p => hQ T.1 p
  rw [isDialLimitAt_toCountableSkeleton_iff_precondition γ hQp R hQK]
  exact isDialLimitAt_toCountableSkeleton_of_tendsto (G := G.precondition R)
    (fun T p => (hγ T.1 p).le) hQK
    (globalRate_toProperLaw_of_isPreconditioned hQK hQ' (G.isPreconditioned_precondition R))
    (tendsto_shareScaleReadOff_nhdsGT (G.precondition R) (G.restrictProdFun R γ)
      (fun T p => hγ T.1 p) (G.restrictProdFun R Q) hQK hQ' hρ _)

/-- **The dial limit at every rule, at radius zero of the reach.** At a positive charge and a proper
strictly positive law, at a rule `R` whose reach `K` has a nilpotent mean matrix (real spectral
radius `0`): the dial limit at `R` of the law read on the countable skeleton exists and is a closed
share vector `L` of `K` at its start, read as `m ↦ m / n_R`; that such an `L` can be chosen as the
end of the finite read-off on `K` as `𝔰 ↓ 0` is proved in another module
(`Skeleton.exists_isDialLimitAt_precondition_and_tendsto_of_realRadius_eq_zero`). -/
theorem exists_isDialLimitAt_toCountableSkeleton_precondition_of_realRadius_eq_zero
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun}
    (hQp : G.IsProperLaw Q) (hQ : G.IsPositiveLaw Q) (R : V)
    (hρ : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius = 0) :
    ∃ L : (G.precondition R).ProdFun, (G.precondition R).IsClosedShare L ∧
      (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ)
        (G.toProperLaw Q hQp) R (fun p => ENNReal.ofReal (L (G.reachStart R) p) / G.n R) := by
  have hQK := hQp.restrictProdFun R
  have hQ' : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p => hQ T.1 p
  obtain ⟨L, hL, hlim, -⟩ := exists_tendsto_shareScaleReadOff_of_realRadius_eq_zero
    (G.precondition R) (fun T p => γ T.1 p) (fun T p => hγ T.1 p) _ hQK hQ' hρ
  refine ⟨L, hL, ?_⟩
  rw [isDialLimitAt_toCountableSkeleton_iff_precondition γ hQp R hQK]
  refine isDialLimitAt_toCountableSkeleton_of_tendsto (G := G.precondition R)
    (fun T p => (hγ T.1 p).le) hQK
    (globalRate_toProperLaw_of_isPreconditioned hQK hQ' (G.isPreconditioned_precondition R))
    fun p => ?_
  rw [hρ]
  exact hlim _ p

/-- The component of a rule `S` reachable from `s` in the skeleton preconditioned at `s`, mapped
into the rules, is the component of `S` in the skeleton. -/
theorem map_component_precondition {s : V} (S : {R : V // R ∈ G.reachSet s}) :
    (Condensation.component (G.precondition s) S).map (Function.Embedding.subtype _) =
      Condensation.component G S.1 := by
  ext x
  simp only [Finset.mem_map, Function.Embedding.coe_subtype]
  refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (G.mem_component_precondition_iff s S y).1 hy, fun hx => ?_⟩
  have hxs : x ∈ G.reachSet s := (G.mem_reachSet).2 (((G.mem_reachSet).1 S.2).trans
    ((Condensation.mem_component_iff_reach_and_reach G).1 hx).1)
  exact ⟨⟨x, hxs⟩, (G.mem_component_precondition_iff s S ⟨x, hxs⟩).2 hx, rfl⟩

/-- **The size-biased share vector is the same in the preconditioned skeleton.** At a strictly
positive law, at a rule `R` of a cyclic component `C`, the size-biased share vector of the
skeleton preconditioned at `R`, on the component of its start, is `m^sb_C(Q)` at `R`. -/
theorem sizeBiasedShares_precondition {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) (p : G.Production R) :
    (G.precondition R).sizeBiasedShares (G.restrictProdFun R Q)
        (Condensation.component (G.precondition R) (G.reachStart R)) (G.reachStart R) p =
      G.sizeBiasedShares Q C R p := by
  have hCR : Condensation.component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hR
  set C' := Condensation.component (G.precondition R) (G.reachStart R) with hC'def
  have hmap : C'.map (Function.Embedding.subtype _) = C := (map_component_precondition _).trans hCR
  have hrad : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).componentRadius C' =
      (G.meanMatrix Q).componentRadius C := (componentRadius_component_precondition Q _).trans
    (congrArg _ hCR)
  have hQ' : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p => hQ T.1 p
  have hC' : C' ∈ Condensation.cycComponents (G.precondition R) :=
    component_mem_cycComponents_of_componentRadius_pos (fun T p => (hQ' T p).le)
      (hrad ▸ componentRadius_meanMatrix_pos hQ hC)
  set v := G.rightPerronVector Q C
  have hv := isRightPerronVectorOn_rightPerronVector hQ hC
  have hsum : ∀ f : V → ℝ, ∑ S ∈ C', f S.1 = ∑ S ∈ C, f S := fun f => by
    rw [← hmap, Finset.sum_map]
    rfl
  have hmemC : ∀ T ∈ C', T.1 ∈ C := fun T hT => hmap ▸ Finset.mem_map_of_mem _ hT
  have hv' : (G.precondition R).IsRightPerronVectorOn (G.restrictProdFun R Q) C'
      (fun T => v T.1) := by
    refine ⟨fun T hT => hv.1 T.1 (hmemC T hT), fun T hT => ?_⟩
    rw [hrad, ← hv.2 T.1 (hmemC T hT), ← hsum fun S => G.meanMatrix Q T.1 S * v S]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ImportedLaw.meanMatrix_precondition]
    rfl
  simp only [sizeBiasedShares]
  rw [sizeBiasedLaw_eq hQ' hC' hv' (Condensation.mem_component_self _ _) p,
    sizeBiasedLaw_eq hQ hC hv hR p, hrad]
  have h2 : ∑ S ∈ C', ((G.precondition R).mult (G.reachStart R) p S : ℝ) * v S.1 =
      ∑ S ∈ C, (G.mult R p S : ℝ) * v S := hsum fun S => (G.mult R p S : ℝ) * v S
  rw [h2]
  rfl

/-- **At a component of largest block radius within the reach, the dial limit is the
size-biased share vector.** At a positive charge and a proper
strictly positive law, at every rule `R` of a cyclic component `C` whose block radius is at least
that of every cyclic component `R` reaches: the dial limit at `R` of the law read on the countable
skeleton is the share vector `m^sb_C(Q)` of the size-biased production law at `R`, read as
`m ↦ m / n_R`, whatever the charge. -/
theorem isDialLimitAt_toCountableSkeleton_of_mem_of_forall_reach
    {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    {R : V} (hR : R ∈ C)
    (hmax : ∀ C' ∈ Condensation.cycComponents G, (∃ S ∈ C', G.Reach R S) →
      (G.meanMatrix Q).componentRadius C' ≤ (G.meanMatrix Q).componentRadius C) :
    (G.toCountableSkeleton).IsDialLimitAt (G.toCountableCharge γ) (G.toProperLaw Q hQp)
      R (G.toCountableShares (G.sizeBiasedShares Q C) R) := by
  have hQK := hQp.restrictProdFun R
  have hQ' : (G.precondition R).IsPositiveLaw (G.restrictProdFun R Q) := fun T p => hQ T.1 p
  have hCR : Condensation.component G R = C := CensusShape.component_eq_of_mem_cycComponents hC hR
  set C' := Condensation.component (G.precondition R) (G.reachStart R) with hC'def
  have hrad : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).componentRadius C' =
      (G.meanMatrix Q).componentRadius C := (componentRadius_component_precondition Q _).trans
    (congrArg _ hCR)
  have hC' : C' ∈ Condensation.cycComponents (G.precondition R) :=
    component_mem_cycComponents_of_componentRadius_pos (fun T p => (hQ' T p).le)
      (hrad ▸ componentRadius_meanMatrix_pos hQ hC)
  have hCρ : ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).componentRadius C' =
      ((G.precondition R).meanMatrix (G.restrictProdFun R Q)).realRadius := by
    refine le_antisymm (Matrix.componentRadius_le_realRadius
      ((G.precondition R).meanMatrix_nonneg fun T p => (hQ' T p).le) C') ?_
    have hne : (Condensation.cycComponents (G.precondition R)).Nonempty := ⟨C', hC'⟩
    obtain ⟨D, hD, hDρ⟩ := exists_mem_cycComponents_componentRadius_eq_realRadius hQ' hne
    obtain ⟨S, hS⟩ : D.Nonempty :=
      Finset.coe_nonempty.1 (PoweredComponent.nonempty_of_mem_cycComponents hD)
    have hpos := componentRadius_meanMatrix_pos hQ' hD
    rw [← CensusShape.component_eq_of_mem_cycComponents hD hS,
      componentRadius_component_precondition] at hDρ hpos
    rw [hrad, ← hDρ]
    exact hmax _ (component_mem_cycComponents_of_componentRadius_pos hQp.1 hpos)
      ⟨S.1, Condensation.mem_component_self G S.1, (G.mem_reachSet).1 S.2⟩
  have hL : (G.precondition R).toCountableShares
      ((G.precondition R).sizeBiasedShares (G.restrictProdFun R Q) C') (G.reachStart R) =
      G.toCountableShares (G.sizeBiasedShares Q C) R := by
    funext p
    exact congrArg (fun x => ENNReal.ofReal x / (G.n R : ℝ≥0∞))
      (sizeBiasedShares_precondition hQ hC hR p)
  rw [isDialLimitAt_toCountableSkeleton_iff_precondition γ hQp R hQK, ← hL]
  exact isDialLimitAt_toCountableSkeleton_of_mem (G := G.precondition R)
    (fun T p => hγ T.1 p) hQK hQ' hC' hCρ
    (Condensation.mem_component_self _ (G.reachStart R))

end DialLimit

/-- **The dial limit exists at every rule.** At a positive charge and a proper strictly positive
law, the dial limit set of the law read on the countable skeleton is one point at every rule: the
end of the finite read-off on the reach of the rule
(`isDialLimitAt_toCountableSkeleton_precondition` at a positive radius of the reach,
`Skeleton.exists_isDialLimitAt_precondition_and_tendsto_of_realRadius_eq_zero` at radius zero). -/
theorem hasDialLimitAt_toCountableSkeleton {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (R : V) :
    (G.toCountableSkeleton).HasDialLimitAt (G.toCountableCharge γ)
      (G.toProperLaw Q hQp) R := by
  classical
  rcases (Matrix.realRadius_nonneg
    ((G.precondition R).meanMatrix (G.restrictProdFun R Q))).eq_or_lt with h | h
  · obtain ⟨L, -, hL⟩ :=
      exists_isDialLimitAt_toCountableSkeleton_precondition_of_realRadius_eq_zero hγ hQp hQ R
        h.symm
    exact ⟨_, hL⟩
  · exact ⟨_, isDialLimitAt_toCountableSkeleton_precondition hγ hQp hQ R h⟩

end Skeleton

end PricedGrammars
