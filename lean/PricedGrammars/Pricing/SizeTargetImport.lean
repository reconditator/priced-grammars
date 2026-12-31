/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedSupportRestriction
public import PricedGrammars.Pricing.SizeTargetReading
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ConditionedImport
import PricedGrammars.Pricing.ConditionedKeptTransport
import PricedGrammars.Pricing.ConditionedSkeleton
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.Pricing.NamedLawSupport
import PricedGrammars.Pricing.SizeTargetParameter
import PricedGrammars.StructureChange.NamedLawInstancesConditional

/-!
# The recast of a proper law at scale one: the exact cases and the odds

A proper law `Q` on a grammar `G` is a weight table, and its size-tilted reading at `x = 1` is its
named-law reading; its rows are the recast table at scale one, which IMPORT reads exactly. This
module identifies that reading in the two cases where it is exact. When `Q` is subcritical on its
preconditioned support `G_Q`, the radius of convergence exceeds `1` and the reading at `1` is `Q`
itself on the live support, so the recast table is `Q`'s own rows and the share vector installed is
the one the chart reads off `Q`. In general the reading at `1` has the rows of the law conditioned
on finishing, `Q(p|R)·Π_S q_S^{c_p(S)} / q_R` (`Skeleton.extinctionDualRows`), and when that
conditioned law is subcritical on its conditioned skeleton the radius of convergence again exceeds
`1`. The odds of `Q` determine the law when `q_s > 0`
(`Skeleton.eq_ofReal_prob_div_extinctionVector_of_odds`): a mass function of total mass one on the
derivations from `s` that agrees with `Q` on every odds is `Q/q_s`. That law is the law of the
conditioned rows with finite expected size when the conditioned law is subcritical. When the
conditioned law is not subcritical, no proper law subcritical on its own preconditioned support
keeps every odds of `Q`.

## Main results

* `Skeleton.one_lt_sizeWall_of_isSubcriticalLaw_restrict`,
  `Skeleton.sizeTiltRows_one_of_isSubcriticalLaw_restrict` — for a proper law subcritical on
  its preconditioned support: the radius of convergence exceeds `1`, `n̄_Q(1)` is finite, and on the
  live support the reading at `1` is `Q`, with the same shares read off by the chart at every
  charge; the live support is formed there because the start is live
  (`Skeleton.treeTotal_ne_zero_of_isSubcriticalLaw_restrict`).
* `Skeleton.sizeTiltRows_one_eq_extinctionDualRows` — the reading at `1` of a proper law has
  the rows of its conditioned law, on all of `G`.
* `Skeleton.one_lt_sizeWall_of_isSubcriticalLaw_conditioned`,
  `Skeleton.sizeTiltRows_one_of_isSubcriticalLaw_conditioned` — when the conditioned law is
  subcritical on the conditioned skeleton, the radius of convergence exceeds `1` and `n̄_Q(1)` is
  finite.
* The odds determine the law — at `q_s > 0`, a mass function of total mass one agreeing with `Q`
  on every odds is `Q/q_s`: `Skeleton.eq_ofReal_prob_div_extinctionVector_of_odds` of
  `PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability`.
* `Skeleton.conditioned_keepsOdds` — at `q_s > 0`, with the conditioned law subcritical,
  `Q/q_s` has total mass one, keeps every odds, is the law of the conditioned rows, and has finite
  expected size.
* `Skeleton.not_exists_isSubcriticalLaw_odds` — when the conditioned law is not subcritical,
  no proper law subcritical on its preconditioned support agrees with `Q` on every odds from `s`.
* `Skeleton.sizeTransform_one_eq_one_of_isSubcriticalLaw_restrict` — the unit weighted
  series on the support of a subcritical restriction.

The general lemmas the proofs read live beside their neighbours: the expected size of a proper
subcritical law as its expected charge at the unit charge
(`Skeleton.tsum_nodeCount_mul_ofReal_prob_eq_expectedCharge` of
`PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize`), the sums over the preconditioned
support of a proper law (`Skeleton.tsum_precondition_maskSub_supportOf` of
`PricedGrammars.Pricing.ConditionedImport`) and over the conditioned skeleton
(`Skeleton.tsum_restrictToKept_keptConditionedRows` of
`PricedGrammars.Pricing.ConditionedSkeleton`), the tree total on a restriction along a family
(`TreeSystem.treeTotal_restrictToKept` of
`PricedGrammars.StructureChange.NamedLawInstancesConditional`) and the total mass of `Q/q_s`
(`Skeleton.tsum_ofReal_prob_div_extinctionVector` of
`PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability`).

## Modeling decisions

* **The supports are those of the exact import.** `G_Q` is
  `(G.maskSub hQ.support).precondition s` (a proper law keeps a production at every rule) with
  `Q` read there; the conditioned skeleton is the restriction along the support of `Q` at `s`
  with the conditioned rows `Skeleton.keptConditionedRows` (the rules reached from the
  start through productions of positive weight whose every child can finish), formed exactly
  when `q_s > 0`; the live support of the table `Q` is that of
  `PricedGrammars.Pricing.SizeTargetReading`.
* **"The conditioned law is subcritical"** is read wherever the conditioned skeleton is formed:
  `∀ hq0 : 0 < q_s, …`. At `q_s = 0` it holds vacuously, and there the radius of convergence is
  infinite (every derivation from `s` has likelihood zero), so the two exact-case statements keep
  that case.
* **A law on the derivations** is any mass function `μ` with total mass one; odds are multiplied out
  (`μ(τ)·Q(τ′) = μ(τ′)·Q(τ)`), so derivations of zero weight need no division.
* **A subcritical law** in the refusal is a proper law `P` on `G` subcritical on its own
  preconditioned support: only the part of `P` the start reaches through positive rows carries mass
  on the derivations from `s`.
* **Finishing probabilities** (the extinction probabilities of the branching process) are
  `Skeleton.extinctionVector`; the weighted series of a proper
  law at a rule is its finishing probability there.

## Scope

* Every statement carries a proper `Q`.
* The odds lemma assumes `q_s > 0`; the refusal needs no bound on `q_s` (its hypothesis, that
  the conditioned law is not subcritical where it is formed, gives `q_s > 0`).
* The exact case at a subcritical law is stated under subcriticality on `G_Q`, not only on the live
  support; the conditioned case under subcriticality on the conditioned skeleton.
* The expected size at `1` is proved finite in both exact cases, not computed; the parameter rule
  itself is `PricedGrammars.Pricing.SizeTargetParameter`.

## Tags

import, conditioned law, finishing probability, odds, size tilt, subcritical, chart
-/
@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

open DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The exact case at a subcritical proper law -/

/-- **At a proper law subcritical on its preconditioned support, every rule of the support has
weighted series one.** -/
theorem sizeTransform_one_eq_one_of_isSubcriticalLaw_restrict [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hsub : ((G.maskSub hQ.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask)))
    (R : {R : V // R ∈ (G.maskSub hQ.support).reachSet s}) :
    sizeTransform G Q 1 R.1 = 1 := by
  have hP := ImportedLaw.isProperLaw_restrict hQ s
  rw [← NamedLaw.treeTotal_eq_sizeTransform Q hQ.1,
    ← treeTotal_restrict_supportMask hQ s (w := Q) (fun _ _ h => le_antisymm (not_lt.1 h)
      (hQ.1 _ _)) R, NamedLaw.treeTotal_eq_sizeTransform _ hP.1, sizeTransform_one]
  exact tsum_ofReal_prob_eq_one hP hsub R

/-- **A proper law subcritical on its preconditioned support is live at the start**: its tree total
at `s` is not zero. -/
theorem treeTotal_ne_zero_of_isSubcriticalLaw_restrict [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hsub : ((G.maskSub hQ.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask))) :
    NamedLaw.treeTotal Q s ≠ 0 := by
  have h : sizeTransform G Q 1 s = 1 := sizeTransform_one_eq_one_of_isSubcriticalLaw_restrict
    hQ hsub ((G.maskSub hQ.support).reachStart s)
  rw [NamedLaw.treeTotal_eq_sizeTransform Q hQ.1, h]
  exact one_ne_zero

/-- **A proper law subcritical on its preconditioned support has its radius of convergence beyond
`1`**: the size generating function of the restricted law converges past `1`, and it is the
transform of `Q`. -/
theorem one_lt_sizeWall_of_isSubcriticalLaw_restrict [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hsub : ((G.maskSub hQ.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask))) :
    1 < G.sizeWall Q s := by
  have hP := ImportedLaw.isProperLaw_restrict hQ s
  obtain ⟨y, hy, hfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hP hsub
  have h := tsum_precondition_maskSub_supportOf hQ s (fun n => ENNReal.ofReal y ^ n)
  have hZ : sizeTransform G Q y s ≠ ⊤ := by
    have := hfin ((G.maskSub hQ.support).reachStart s)
    rwa [sizeTransform, h] at this
  have hy0 : 0 < y := zero_lt_one.trans hy
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal y := (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
    _ ≤ G.sizeWall Q s := ofReal_le_sizeWall hy0 hZ

/-- **The exact case at a subcritical proper law is the exact import**: for a proper law `Q`
subcritical on its preconditioned support, the radius of convergence exceeds `1`, the expected size
at `1` is finite, and on the live support the reading at `1` is `Q` itself, so it installs the
shares the chart reads off `Q`. -/
theorem sizeTiltRows_one_of_isSubcriticalLaw_restrict [DecidableEq V]
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (hsub : ((G.maskSub hQ.support).precondition s).IsSubcriticalLaw
      ((G.maskSub hQ.support).restrictProdFun s
        (G.supportRestrict Q Q hQ.isKeptSet_supportMask))) :
    1 < G.sizeWall Q s ∧ G.sizeTiltExpectedSize Q 1 s ≠ ⊤ ∧
    G.liveTableRead Q (G.sizeTiltRows Q 1) s (isMaskProductive_liveTable hQ.1
        (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub)) =
      G.liveTableRead Q Q s (isMaskProductive_liveTable hQ.1
        (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub)) ∧
    ∀ γ : (G.liveTableSkeleton Q s (isMaskProductive_liveTable hQ.1
        (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub))).ProdFun,
      (G.liveTableSkeleton Q s (isMaskProductive_liveTable hQ.1
          (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub))).chartInv γ
          (G.liveTableRead Q (G.sizeTiltRows Q 1) s (isMaskProductive_liveTable hQ.1
            (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub))) =
        (G.liveTableSkeleton Q s (isMaskProductive_liveTable hQ.1
          (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub))).chartInv γ
          (G.liveTableRead Q Q s (isMaskProductive_liveTable hQ.1
            (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub))) := by
  have hwall := one_lt_sizeWall_of_isSubcriticalLaw_restrict hQ hsub
  have h1 : (1 : ℝ) ∈ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < G.sizeWall Q s} :=
    ⟨one_pos, by rwa [ENNReal.ofReal_one]⟩
  set hk := isMaskProductive_liveTable hQ.1
    (treeTotal_ne_zero_of_isSubcriticalLaw_restrict hQ hsub) with hhk
  have hsupp : ∀ R (p : G.Production R),
      p ∈ G.keptProductiveMask (G.supportMask (G.liveTableWeight Q)) R →
      p ∈ hQ.support R := fun R p hp => by
    have h := (G.mem_supportMask _ p).1 ((G.mem_keptProductiveMask _).1 hp).1
    rw [(liveTableWeight_of_pos h).2] at h
    exact (G.mem_supportMask _ p).2 h
  have hone : ∀ T : V, CountFlow.UsedReaches G
      (fun T q => q ∈ G.keptProductiveMask (G.supportMask (G.liveTableWeight Q)) T) s T →
      (sizeTransform G Q 1 T).toReal = 1 := fun T hT => by
    have hreach : (G.maskSub hQ.support).Reach s T := by
      have h2 := hT.mono hsupp
      clear hT
      induction h2 with
      | refl => exact CountFlow.UsedReaches.refl
      | step _ q hq hm ih => exact CountFlow.UsedReaches.step ih ⟨q, hq⟩ trivial hm
    rw [sizeTransform_one_eq_one_of_isSubcriticalLaw_restrict hQ hsub
      ⟨T, (G.maskSub _).mem_reachSet.2 hreach⟩, ENNReal.toReal_one]
  have hrows : G.liveTableRead Q (G.sizeTiltRows Q 1) s hk = G.liveTableRead Q Q s hk := by
    funext R p
    have hR := (G.mem_keptReachSet _ hk).1 R.2
    change G.sizeTiltRows Q 1 R.1 p.1 = Q R.1 p.1
    rw [sizeTiltRows_apply, hone R.1 hR, div_one, mul_one,
      Finset.prod_eq_one fun S _ => ?_, mul_one]
    by_cases hm : G.mult R.1 p.1 S = 0
    · rw [hm, pow_zero]
    · rw [hone S (hR.step p.1 p.2 hm), one_pow]
  exact ⟨hwall, sizeTiltExpectedSize_ne_top_of_mem_belowWall hQ.1 h1, hrows,
    fun γ => by rw [hrows]⟩

/-! ### The exact case at a supercritical proper law -/

/-- **The reading at `1` of a proper law is its law conditioned on finishing**: its rows are
`Q(p|R)·Π_S q_S^{c_p(S)}/q_R`. -/
theorem sizeTiltRows_one_eq_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) : G.sizeTiltRows Q 1 = G.extinctionDualRows Q := by
  have hZ : ∀ T, (sizeTransform G Q 1 T).toReal = G.extinctionVector Q T := fun T => by
    rw [sizeTransform_one, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ T,
      ENNReal.toReal_ofReal (extinctionVector_mem_Icc hQ T).1]
  funext R p
  rw [sizeTiltRows_apply, extinctionDualRows_apply, mul_one]
  simp only [hZ]

/-- **The conditioned law has its radius of convergence beyond `1` when it is subcritical**: the
conditioned law dominates `Q` derivation by derivation, and its size generating function converges
past `1`. The conditioned skeleton (the restriction along the support of `Q` at `s`) is formed when
the start finishes with positive probability, and subcriticality is asked there; when the start
finishes with probability zero, `Q` gives every derivation from `s` likelihood zero and the radius
is infinite. Here `Q` is proper. -/
theorem one_lt_sizeWall_of_isSubcriticalLaw_conditioned [DecidableEq V]
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    (hsub : ∀ hq0 : 0 < G.extinctionVector Q s,
      (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    1 < G.sizeWall Q s := by
  rcases (extinctionVector_mem_Icc hQ s).1.eq_or_lt with h0 | hq0
  · have hp : NamedLaw.treeTotal Q s = 0 := by
      rw [NamedLaw.treeTotal_eq_sizeTransform Q hQ.1, sizeTransform_one,
        tsum_ofReal_prob_eq_ofReal_extinctionVector hQ s, ← h0, ENNReal.ofReal_zero]
    rw [sizeWall_eq_top_of_treeTotal_eq_zero hQ.1 hp]
    exact ENNReal.one_lt_top
  have hP := isProperLaw_precondition_extinctionDualRows hQ hq0
  obtain ⟨y, hy, hfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hP (hsub hq0)
  have hy0 : 0 < y := zero_lt_one.trans hy
  have h := tsum_restrictToKept_keptConditionedRows hQ hq0 (fun n => ENNReal.ofReal y ^ n)
  have hZf : sizeTransform G (G.extinctionDualRows Q) y s ≠ ⊤ := by
    have := hfin (G.keptStart (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))
    rwa [sizeTransform, h] at this
  have hle : sizeTransform G Q y s ≤ sizeTransform G (G.extinctionDualRows Q) y s := by
    refine ENNReal.tsum_le_tsum fun τ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    rw [← prob_extinctionDualRows_mul hQ τ]
    exact mul_le_of_le_one_right (Derivation.prob_nonneg (extinctionDualRows_nonneg hQ) τ)
      (extinctionVector_mem_Icc hQ s).2
  calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ < ENNReal.ofReal y := (ENNReal.ofReal_lt_ofReal_iff hy0).2 hy
    _ ≤ G.sizeWall Q s := ofReal_le_sizeWall hy0 (ne_top_of_le_ne_top hZf hle)

/-- **The exact case at the law conditioned on finishing**: for a proper law `Q`, when the
conditioned law is subcritical on the conditioned skeleton, the radius of convergence exceeds `1`,
the expected size at `1` is finite, and the reading at `1` has the rows of the conditioned law.
Subcriticality is asked wherever the conditioned skeleton is formed (a start that finishes with
positive probability). -/
theorem sizeTiltRows_one_of_isSubcriticalLaw_conditioned [DecidableEq V]
    (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (s : V)
    (hsub : ∀ hq0 : 0 < G.extinctionVector Q s,
      (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    1 < G.sizeWall Q s ∧ G.sizeTiltExpectedSize Q 1 s ≠ ⊤ ∧
    G.sizeTiltRows Q 1 = G.extinctionDualRows Q := by
  have hwall := one_lt_sizeWall_of_isSubcriticalLaw_conditioned hQ hsub
  exact ⟨hwall, sizeTiltExpectedSize_ne_top_of_mem_belowWall hQ.1
    ⟨one_pos, by rwa [ENNReal.ofReal_one]⟩, sizeTiltRows_one_eq_extinctionDualRows hQ⟩

/-! ### The odds determine the law -/

/-- **When the conditioned law is subcritical, it keeps every odds**: for a proper law `Q` with `q_s
> 0`, `Q/q_s` has total mass one on the derivations from `s`, keeps every odds of `Q`, is the law of
the conditioned rows, and has finite expected size. -/
theorem conditioned_keepsOdds [DecidableEq V] (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V) (hq0 : 0 < G.extinctionVector Q s)
    (hsub : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) = 1 ∧
    (∀ τ τ' : G.Derivation s,
      ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) * ENNReal.ofReal (τ'.prob Q) =
        ENNReal.ofReal (τ'.prob Q / G.extinctionVector Q s) * ENNReal.ofReal (τ.prob Q)) ∧
    (∀ τ : G.Derivation s,
      τ.prob (G.extinctionDualRows Q) = τ.prob Q / G.extinctionVector Q s) ∧
    ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) *
      ENNReal.ofReal (τ.prob Q / G.extinctionVector Q s) ≠ ⊤ := by
  have hw : ∀ {R : V} (τ : G.Derivation R), 0 ≤ τ.prob Q := fun τ =>
    Derivation.prob_nonneg hQ.1 τ
  refine ⟨tsum_ofReal_prob_div_extinctionVector hQ hq0, fun τ τ' => ?_,
    fun τ => prob_extinctionDualRows hQ τ, ?_⟩
  · rw [← ENNReal.ofReal_mul (div_nonneg (hw τ) hq0.le),
      ← ENNReal.ofReal_mul (div_nonneg (hw τ') hq0.le)]
    congr 1
    ring
  · have h := tsum_restrictToKept_keptConditionedRows hQ hq0 (fun n => (n : ℝ≥0∞))
    have hfin := tsum_nodeCount_precondition_extinctionDualRows_ne_top hQ s hq0 hsub
    rw [h] at hfin
    simp_rw [← prob_extinctionDualRows hQ]
    exact hfin

/-- **When the conditioned law is not subcritical, no subcritical law keeps every odds**: a proper
law subcritical on its preconditioned support and agreeing with the proper law `Q` on every odds
from `s` would be the conditioned law there, with finite expected size from the start of the
conditioned skeleton, which makes the conditioned law subcritical. "The conditioned law is
subcritical" is read, as in `sizeTiltRows_one_of_isSubcriticalLaw_conditioned`, wherever the
conditioned skeleton is formed (a start that finishes with positive probability), so `hcrit` forces
`0 < q_s`. -/
theorem not_exists_isSubcriticalLaw_odds [DecidableEq V] (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (s : V)
    (hcrit : ¬ ∀ hq0 : 0 < G.extinctionVector Q s,
      (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)).IsSubcriticalLaw
        (G.keptConditionedRows Q (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0))) :
    ¬ ∃ P : G.ProdFun, ∃ hP : G.IsProperLaw P,
      ((G.maskSub hP.support).precondition s).IsSubcriticalLaw
        ((G.maskSub hP.support).restrictProdFun s
          (G.supportRestrict P P hP.isKeptSet_supportMask)) ∧
      ∀ τ τ' : G.Derivation s, τ.prob P * τ'.prob Q = τ'.prob P * τ.prob Q := by
  rintro ⟨P, hP, hPsub, hodds⟩
  apply hcrit
  intro hq0
  set hs := (extinctionVector_pos_iff_isMaskProductive hQ).1 hq0 with hhs
  set Ĝ := G.restrictToKept (G.supportMask Q) s hs with hĜ
  have hQf0 := extinctionDualRows_nonneg hQ
  obtain ⟨hpre, hG⟩ := G.restrictToKept_isPreconditioned_productive _ hs
  have hPr := ImportedLaw.isProperLaw_restrict hP s
  -- `P` has mass one and finite expected size from `s`
  have hPmass : ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob P) = 1 := by
    have h := tsum_precondition_maskSub_supportOf hP s (fun _ => 1)
    simp only [one_mul] at h
    rw [← h]
    exact tsum_ofReal_prob_eq_one hPr hPsub _
  have hPsize : ∑' τ : G.Derivation s, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob P) ≠ ⊤ := by
    rw [← tsum_precondition_maskSub_supportOf hP s (fun n => (n : ℝ≥0∞))]
    exact tsum_nodeCount_mul_ofReal_prob_ne_top hPr hPsub _
  -- `P` is the conditioned law from `s`
  have hPeq : ∀ τ : G.Derivation s, τ.prob P = τ.prob (G.extinctionDualRows Q) := by
    intro τ
    have h := eq_ofReal_prob_div_extinctionVector_of_odds hQ hq0
      (fun τ => ENNReal.ofReal (τ.prob P)) hPmass (fun τ τ' => by
        rw [← ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ),
          ← ENNReal.ofReal_mul (Derivation.prob_nonneg hP.1 τ'), hodds]) τ
    rw [prob_extinctionDualRows hQ τ]
    exact (ENNReal.ofReal_eq_ofReal_iff (Derivation.prob_nonneg hP.1 τ)
      (div_nonneg (Derivation.prob_nonneg hQ.1 τ) hq0.le)).1 h
  -- the conditioned skeleton has finite expected size from its start
  have hsize0 : NamedLaw.sizeTotal (G.keptConditionedRows Q (G.supportMask Q) s hs)
      (G.keptStart (G.supportMask Q) s hs) ≠ ⊤ := by
    unfold NamedLaw.sizeTotal
    rw [tsum_restrictToKept_keptConditionedRows hQ hq0 (fun n => (n : ℝ≥0∞))]
    simp_rw [← hPeq]
    exact hPsize
  have hpos : ∀ R (p : Ĝ.Production R), 0 < G.keptConditionedRows Q (G.supportMask Q) s hs R p :=
    keptConditionedRows_pos hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) hs
  -- the conditioned rows have tree total one at every rule of the conditioned skeleton
  have hrowsK : G.keptConditionedRows Q (G.supportMask Q) s hs =
      G.keptProdFun (G.supportMask Q) s hs (G.extinctionDualRows Q) :=
    funext fun R => funext fun p =>
      keptConditionedRows_supportMask_eq_extinctionDualRows hQ hq0 R p
  classical
  have hmask : (fun T (q : G.Production T) => if q ∈ G.supportMask Q T then
      ENNReal.ofReal (G.extinctionDualRows Q T q) else 0) =
      fun T q => ENNReal.ofReal (G.extinctionDualRows Q T q) := by
    funext T q
    split_ifs with hq
    · rfl
    · rw [le_antisymm (not_lt.1 fun h => hq ((G.mem_supportMask Q q).2
        (pos_of_extinctionDualRows_pos hQ h))) (hQf0 T q), ENNReal.ofReal_zero]
  have hlive : ∀ R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s hs},
      NamedLaw.treeTotal (G.keptConditionedRows Q (G.supportMask Q) s hs) R = 1 := by
    intro R
    have h := TreeSystem.treeTotal_restrictToKept (G.supportMask Q) s hs
      (fun T p => ENNReal.ofReal (G.extinctionDualRows Q T p)) R
    rw [hmask] at h
    have h' : NamedLaw.treeTotal (G.keptProdFun (G.supportMask Q) s hs
        (G.extinctionDualRows Q)) R = NamedLaw.treeTotal (G.extinctionDualRows Q) R.1 := h
    rw [hrowsK, h', NamedLaw.treeTotal_eq_sizeTransform _ hQf0, sizeTransform_one]
    simp_rw [prob_extinctionDualRows hQ]
    exact tsum_ofReal_prob_div_extinctionVector hQ (extinctionVector_pos_of_mem_reachSet
      hQ hq0 R)
  have hsizeAll := NamedLaw.door_of_start hG hpre hpos hsize0
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top
    (isProperLaw_precondition_extinctionDualRows hQ hq0) (fun T => ?_) hsizeAll
  have h := hlive T
  rwa [NamedLaw.treeTotal_eq_sizeTransform _ (fun R p => (hpos R p).le), sizeTransform_one] at h

end Skeleton

end PricedGrammars
