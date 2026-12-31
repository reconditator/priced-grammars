/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.BranchingDivergenceWitness
public import PricedGrammars.Estimation.CountShareDifferentiability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import PricedGrammars.DerivationLaw.Moments.AccumulatedRewardMoments
import PricedGrammars.DerivationLaw.Moments.ProgenyMoments
import PricedGrammars.Estimation.PerTreeRatioWitness
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Estimation.PooledEfficiency
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Estimation.ShareFisherInformation
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# A strict efficiency gap: the pooled estimate on the branching grammar

On the branching grammar `A → ε | ⟨A⟩⟨A⟩` (`BranchingDivergence.treeSkeleton`) at unit charge, on
the full skeleton, at every share vector `m_true` and all base shares, the limit variance of the
terminal share is strictly larger for the pooled estimate than for the plug-in estimate.

The excess is `∂_x𝔪·Var(ξ)·∂_x𝔪ᵀ` (the efficiency gap of the pooled estimate): the share map at
counts moves with the state it reads, and the score residual `ξ` of the influence function of the
pooled subtree charge is not almost surely zero, because two derivations with the same
production counts (hence the same score) carry different accumulated subtree charges: the complete
tree with three doublings and the chain of three doublings.

## Main results

* `PooledGapWitness.uses_bushyTree_eq_uses_chainTree` — the two derivations apply the same
  productions.
* `PooledGapWitness.accumulated_bushyTree_ne_chainTree` — their accumulated subtree charges differ.
* `PooledGapWitness.covariance_scoreResidual_pos` — the score residual of the pooled subtree
  charge has positive variance.
* `PooledGapWitness.fderiv_shareAtCounts_chargedLfp_ne_zero` — the share map at counts moves
  with the state it reads.
* `PooledGapWitness.plugIn_lt_pooled_terminal` — the strict gap at the terminal production.

## Modeling decisions

* **Shares only.** The two estimates are the count system solve and pooled share map at
  counts; the gap is read in the delta-method covariances of the two share maps.

## Scope

* One grammar, unit charge, the full skeleton; the numerical value of the gap is not computed.
* This module is a sharpness witness: a hand-built grammar showing that the excess of the pooled
  covariance over the plug-in covariance in `Skeleton.pooled_sub_inv_fisher`, positive
  semidefinite in general, can be strictly positive (at the terminal production); nothing here is
  a result about every admissible grammar.

## Tags

witness
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix ENNReal

namespace PricedGrammars

namespace PooledGapWitness

open Skeleton BranchingDivergence

/-- **The one-node derivation** of the branching grammar: the terminal production. -/
def leafTree : treeSkeleton.Derivation () :=
  .node false fun _ i => absurd i.2 (by simp [treeSkeleton])

/-- **A doubling above two derivations** of the branching grammar. -/
def doubleTree (l r : treeSkeleton.Derivation ()) : treeSkeleton.Derivation () :=
  .node true fun _ i => if (i : ℕ) = 0 then l else r

/-- **The complete tree with three doublings** of the branching grammar: a doubling above two
cherries. -/
def bushyTree : treeSkeleton.Derivation () :=
  doubleTree (doubleTree leafTree leafTree) (doubleTree leafTree leafTree)

/-- **The chain of three doublings** of the branching grammar: a doubling above a doubling above a
cherry and a leaf, and a leaf. -/
def chainTree : treeSkeleton.Derivation () :=
  doubleTree (doubleTree (doubleTree leafTree leafTree) leafTree) leafTree

/-- The applications of a doubling in the branching grammar: the doubling and those of its two
subtrees. -/
theorem uses_doubleTree (l r : treeSkeleton.Derivation ()) :
    (doubleTree l r).uses = ⟨(), true⟩ ::ₘ (l.uses + r.uses) := by
  unfold doubleTree
  erw [Derivation.uses_node]
  congr 1
  rw [Fintype.sum_sigma, Fintype.sum_unique]
  change ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  rfl

/-- **The complete tree and the chain of three doublings of the branching grammar apply the same
productions.** -/
theorem uses_bushyTree_eq_uses_chainTree : bushyTree.uses = chainTree.uses := by
  simp only [bushyTree, chainTree, uses_doubleTree, Multiset.cons_add, Multiset.add_cons,
    Multiset.add_assoc]

/-- The size of a doubling in the branching grammar: one more than the sizes of its two subtrees.
-/
theorem nodeCount_doubleTree (l r : treeSkeleton.Derivation ()) :
    DerivationLaw.nodeCount (doubleTree l r) =
      1 + DerivationLaw.nodeCount l + DerivationLaw.nodeCount r := by
  unfold doubleTree
  erw [DerivationLaw.nodeCount]
  rw [Fintype.sum_sigma, Fintype.sum_unique, add_assoc]
  congr 1

/-- The fringe total of a doubling in the branching grammar: its own term and the totals of its
two subtrees. -/
theorem derivFringeTotal_doubleTree (χ : ∀ T : Unit, treeSkeleton.Derivation T → ℝ≥0∞)
    (l r : treeSkeleton.Derivation ()) :
    DerivationLaw.derivFringeTotal χ () (doubleTree l r) =
      χ () (doubleTree l r) + DerivationLaw.derivFringeTotal χ () l +
        DerivationLaw.derivFringeTotal χ () r := by
  unfold doubleTree
  erw [DerivationLaw.derivFringeTotal_node]
  rw [if_pos rfl, Fintype.sum_sigma, Fintype.sum_unique, add_assoc]
  congr 1
  change ∑ i : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  rfl

/-- The fringe total of the one-node derivation of the branching grammar is its own term. -/
theorem derivFringeTotal_leafTree (χ : ∀ T : Unit, treeSkeleton.Derivation T → ℝ≥0∞) :
    DerivationLaw.derivFringeTotal χ () leafTree = χ () leafTree := by
  unfold leafTree
  erw [DerivationLaw.derivFringeTotal_node]
  rw [if_pos rfl, Fintype.sum_sigma, Fintype.sum_unique]
  change _ + ∑ i : Fin 0, _ = _
  simp

/-- At unit charge the accumulated charge of a derivation of the branching grammar is its size. -/
theorem accumulatedCharge_unitCharge (w : treeSkeleton.Derivation ()) :
    treeSkeleton.accumulatedCharge treeSkeleton.unitCharge () w =
      (DerivationLaw.nodeCount w : ℝ≥0∞) := by
  rw [accumulatedCharge_apply, AccumulatedRewardMoments.derivTotalStat_eq_derivAccum]
  have hone : DerivationLaw.chargeStat (G := treeSkeleton) treeSkeleton.unitCharge =
      fun _ _ => 1 := by
    funext T q
    simp [DerivationLaw.chargeStat, unitCharge]
  rw [hone, ProgenyMoments.derivAccum_const_one_eq_nodeCount]

/-- **The complete tree and the chain of three doublings of the branching grammar carry different
accumulated subtree charges** at unit charge. -/
theorem accumulated_bushyTree_ne_chainTree :
    (DerivationLaw.derivFringeTotal (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge)
        () bushyTree).toReal ≠
      (DerivationLaw.derivFringeTotal
        (treeSkeleton.accumulatedCharge treeSkeleton.unitCharge) () chainTree).toReal := by
  have hleaf : DerivationLaw.nodeCount leafTree = 1 := rfl
  simp only [bushyTree, chainTree, derivFringeTotal_doubleTree, derivFringeTotal_leafTree,
    accumulatedCharge_unitCharge, nodeCount_doubleTree, hleaf]
  norm_num

/-- A quadratic form `D·C·Dᵀ` takes the same diagonal value at two rows of `D` that are opposite. -/
theorem mul_mul_transpose_apply_eq_of_neg {ι κ : Type*} [Fintype κ] (D : Matrix ι κ ℝ)
    (C : Matrix κ κ ℝ) {a b : ι} (h : ∀ j, D a j = -D b j) :
    (D * C * Dᵀ) a a = (D * C * Dᵀ) b b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, neg_mul, mul_neg, neg_neg,
    Finset.sum_neg_distrib]

/-- A sum over the two productions of the rule of the branching grammar has the terms of the
doubling and of the terminal production. -/
theorem sum_production_eq {M : Type*} [AddCommMonoid M] (f : treeSkeleton.Production () → M) :
    ∑ p, f p = f true + f false :=
  Fintype.sum_bool f

/-- **Opposite rows**: a map into the shares of the branching grammar, differentiable at a point,
whose two shares sum to the out-degree near that point has derivative rows that are opposite there.
-/
theorem fderiv_false_eq_neg_true {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → treeSkeleton.ProdFun} {x : E} (hF : DifferentiableAt ℝ F x)
    (hc : ∀ᶠ y in 𝓝 x, ∀ R, ∑ p, F y R p = treeSkeleton.n R) (v : E) :
    fderiv ℝ F x v () false = -fderiv ℝ F x v () true := by
  have h := sum_fderiv_apply_eq_zero hF hc v ()
  rw [sum_production_eq] at h
  linarith

/-- Every derivation of the branching grammar has positive mass under the law at a share vector,
at the unit charge on the full skeleton. -/
theorem shareLaw_singleton_pos {mstar : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector mstar) (τ : treeSkeleton.Derivation ()) :
    0 < treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar () {τ} := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe PooledWitness.isAdmissibleGrammar_unitCharge false hm
  rw [treeSkeleton.shareLaw_of_isProperLaw false _ mstar () hQ,
    RootConditioning.derivationMeasure_singleton treeSkeleton hQ hsub τ, ENNReal.ofReal_pos,
    Derivation.prob_eq_prod_pow_useCount]
  exact Finset.prod_pos fun T _ => Finset.prod_pos fun p _ => pow_pos (hpos T p) _

/-- **The score residual of the pooled subtree charge separates the complete tree from the
chain.** At a share vector of the branching grammar at unit charge, on the full skeleton, the two
derivations have the same score and the same counts but different accumulated subtree charges, so
the score residual of the influence function of the pooled subtree charge differs on them.
-/
theorem scoreResidual_bushyTree_ne_chainTree {mstar : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector mstar) :
    treeSkeleton.scoreResidual false treeSkeleton.unitCharge mstar () (fun τ S =>
        (perTreeStats false treeSkeleton.unitCharge τ (Sum.inr S) -
            (treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar S *
              (Corpus.unweighted ![τ]).ruleCount S) /
          ∫ t, (Corpus.unweighted ![t]).ruleCount S
            ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ()) bushyTree () ≠
      treeSkeleton.scoreResidual false treeSkeleton.unitCharge mstar () (fun τ S =>
        (perTreeStats false treeSkeleton.unitCharge τ (Sum.inr S) -
            (treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar S *
              (Corpus.unweighted ![τ]).ruleCount S) /
          ∫ t, (Corpus.unweighted ![t]).ruleCount S
            ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ()) chainTree () := by
  have hadm := PooledWitness.isAdmissibleGrammar_unitCharge
  have := isProbabilityMeasure_shareLaw hadm false hm ()
  set μ := treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar () with hμ
  have hscore : treeSkeleton.score false treeSkeleton.unitCharge mstar bushyTree =
      treeSkeleton.score false treeSkeleton.unitCharge mstar chainTree := by
    funext b
    rw [score_eq_pathStat hadm false hm, score_eq_pathStat hadm false hm,
      Derivation.pathStat_eq, Derivation.pathStat_eq, uses_bushyTree_eq_uses_chainTree]
  have hrc : (Corpus.unweighted ![bushyTree]).ruleCount () =
      (Corpus.unweighted ![chainTree]).ruleCount () := by
    simp only [Corpus.ruleCount_apply, count_unweighted_single]
    unfold Derivation.useCount
    rw [uses_bushyTree_eq_uses_chainTree]
  have hv : ∫ t, (Corpus.unweighted ![t]).ruleCount () ∂μ ≠ 0 := by
    obtain ⟨hvpos, -, -⟩ := meanPerTreeStats_structure hadm false hm
    have hmem : ∀ j, MemLp (fun τ => perTreeStats false treeSkeleton.unitCharge τ j) 2 μ :=
      fun j => memLp_perTreeStats hadm false hm j
    have h : ∫ t, (Corpus.unweighted ![t]).ruleCount () ∂μ = treeSkeleton.ruleMass
        (fun R p => meanPerTreeStats false treeSkeleton.unitCharge mstar () (Sum.inl ⟨R, p⟩)) ()
            := by
      simp only [Corpus.ruleCount_apply, ruleMass_apply]
      rw [integral_finsetSum _ (fun p _ => (show Integrable
        (fun t' : treeSkeleton.Derivation () => (Corpus.unweighted ![t']).count () p) μ from
          (hmem (Sum.inl ⟨(), p⟩)).integrable one_le_two))]
      rfl
    rw [h]
    exact (hvpos ()).ne'
  have hT := accumulated_bushyTree_ne_chainTree
  rw [scoreResidual_eq, scoreResidual_eq, hscore]
  simp only [Pi.sub_apply]
  intro heq
  have h1 := sub_left_injective heq
  rw [hrc] at h1
  have h2 := sub_left_injective ((div_left_inj' hv).1 h1)
  rw [perTreeStats_inr, perTreeStats_inr] at h2
  exact hT h2

/-- **The score residual of the pooled subtree charge has positive variance** at every
share vector of the branching grammar at unit charge, on the full skeleton. -/
theorem covariance_scoreResidual_pos {mstar : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector mstar) :
    0 < covariance (fun t => treeSkeleton.scoreResidual false treeSkeleton.unitCharge mstar ()
        (fun τ S => (perTreeStats false treeSkeleton.unitCharge τ (Sum.inr S) -
            (treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar S *
              (Corpus.unweighted ![τ]).ruleCount S) /
          ∫ t, (Corpus.unweighted ![t]).ruleCount S
            ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ()) t ())
      (fun t => treeSkeleton.scoreResidual false treeSkeleton.unitCharge mstar ()
        (fun τ S => (perTreeStats false treeSkeleton.unitCharge τ (Sum.inr S) -
            (treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar S *
              (Corpus.unweighted ![τ]).ruleCount S) /
          ∫ t, (Corpus.unweighted ![t]).ruleCount S
            ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ()) t ())
      (treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ()) := by
  have hadm := PooledWitness.isAdmissibleGrammar_unitCharge
  have := isProbabilityMeasure_shareLaw hadm false hm ()
  set μ := treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar () with hμ
  set ξ := fun t => treeSkeleton.scoreResidual false treeSkeleton.unitCharge mstar ()
    (fun τ S => (perTreeStats false treeSkeleton.unitCharge τ (Sum.inr S) -
        (treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar S *
          (Corpus.unweighted ![τ]).ruleCount S) /
      ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ) t () with hξ
  have hmem : MemLp ξ 2 μ := memLp_scoreResidual_pooledCharge hadm false hm ()
  have hne : ξ bushyTree ≠ ξ chainTree := scoreResidual_bushyTree_ne_chainTree hm
  rw [covariance_self hmem.aemeasurable]
  refine lt_of_le_of_ne (variance_nonneg _ _) fun h0 => ?_
  rw [variance] at h0
  have hev : evariance ξ μ = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).1 h0.symm with h | h
    · exact h
    · exact absurd h hmem.evariance_ne_top
  have hae := (evariance_eq_zero_iff hmem.aemeasurable).1 hev
  have hatom : ∀ τ, ξ τ = ∫ t, ξ t ∂μ := by
    intro τ
    by_contra hτ
    have h1 : μ {x | ¬ ξ x = ∫ t, ξ t ∂μ} = 0 := ae_iff.1 hae
    have h2 : μ {τ} ≤ μ {x | ¬ ξ x = ∫ t, ξ t ∂μ} :=
      measure_mono (Set.singleton_subset_iff.2 hτ)
    have h3 := shareLaw_singleton_pos hm τ
    rw [h1] at h2
    exact absurd (le_antisymm h2 zero_le) h3.ne'
  exact hne ((hatom bushyTree).trans (hatom chainTree).symm)

/-- **The share map at counts moves with the state it reads.** At a share vector of the branching
grammar at unit charge, on the full skeleton, for any base shares, the derivative of every share of
the share map at the mean counts in the state, at the solved charge, does not
vanish. -/
theorem fderiv_shareAtCounts_chargedLfp_ne_zero {mstar : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector mstar) (m0 : treeSkeleton.ProdFun)
    (q : treeSkeleton.Production ()) :
    fderiv ℝ (fun y => (treeSkeleton.cutIf false).shareAtCounts treeSkeleton.unitCharge m0 y
        (fun R p => meanPerTreeStats false treeSkeleton.unitCharge mstar () (Sum.inl ⟨R, p⟩)))
      ((treeSkeleton.cutIf false).chargedLfp treeSkeleton.unitCharge mstar)
      (Pi.single () 1) () q ≠ 0 := by
  have hadm := PooledWitness.isAdmissibleGrammar_unitCharge
  set γ := treeSkeleton.unitCharge with hγ
  set N0 : (Σ R : Unit, treeSkeleton.Production R) → ℝ :=
    fun a => meanPerTreeStats false γ mstar () (Sum.inl a) with hN0
  change fderiv ℝ (fun y => treeSkeleton.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩))
    (treeSkeleton.chargedLfp γ mstar) (Pi.single () 1) () q ≠ 0
  set Γ := treeSkeleton.chargedLfp γ mstar with hΓdef
  set F : (Unit → ℝ) → treeSkeleton.ProdFun :=
    fun y => treeSkeleton.shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩) with hF
  have hFd : HasFDerivAt F (fderiv ℝ F Γ) Γ := by
    have hpair : DifferentiableAt ℝ
        (fun q : (Unit → ℝ) × ((Σ R : Unit, treeSkeleton.Production R) → ℝ) =>
        treeSkeleton.shareAtCounts γ m0 q.1 (fun R p => q.2 ⟨R, p⟩)) (Γ, N0) :=
      differentiableAt_shareAtCounts_pair hadm false hm m0
    have h := HasFDerivAt.comp Γ hpair.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) Γ N0)
    exact h.differentiableAt.hasFDerivAt
  set e : Unit → ℝ := Pi.single () 1 with he
  have hline : HasDerivAt (fun r : ℝ => Γ + r • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add Γ
  have hF0 : HasFDerivAt F (fderiv ℝ F Γ) (Γ + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]; exact hFd
  have hcoord := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hF0.comp_hasDerivAt (0 : ℝ) hline) ()) q
  -- positivity of the counts and the solved charge
  have hQpos := (drawnChart_safe hadm false hm).2.1
  have hvpos := drawnTreeLawVisitation_pos hadm false hm
  have hN : ∀ p : treeSkeleton.Production (), 0 < N0 ⟨(), p⟩ := fun p => by
    rw [hN0]
    simp only
    rw [meanPerTreeStats_inl_eq hadm false hm ⟨(), p⟩]
    exact mul_pos (hvpos ()) (hQpos () p)
  have hΓ : 0 < Γ () := by
    obtain ⟨hQ, -, hsub⟩ := ChargedChartBijection.chart_mem (G := treeSkeleton)
      hadm.productive hadm.charge_pos hm
    rw [hΓdef, ← treeSkeleton.expectedCharge_chart hadm.productive hadm.charge_pos hm]
    exact ChargedChartBijection.expectedCharge_pos hadm.charge_pos hQ hsub ()
  set a := N0 ⟨(), false⟩ with ha
  set b := N0 ⟨(), true⟩ with hb
  have ha0 := hN false
  have hb0 := hN true
  -- the explicit share along the line
  have hmass : ∀ y : Unit → ℝ, 0 < treeSkeleton.ruleMass (fun R p => N0 ⟨R, p⟩) () := fun _ => by
    rw [ruleMass_apply]
    rw [sum_production_eq]
    linarith
  set m : ℝ := (treeSkeleton.mult () q () : ℝ) with hm'
  have hn2 : (treeSkeleton.n () : ℝ) = 2 := by exact_mod_cast treeSkeleton_n
  have hexpl : ∀ r : ℝ, F (Γ + r • e) () q =
      2 * N0 ⟨(), q⟩ * (1 + m * (Γ () + r)) / (b * (1 + 2 * (Γ () + r)) + a) := by
    intro r
    simp only [hF]
    rw [treeSkeleton.shareAtCounts_of_pos γ m0 _ _ (hmass (Γ + r • e)) q, rowShareAt_apply, hn2]
    simp only [sum_production_eq, prodChargeFun_apply, Fintype.sum_unique,
        Pi.add_apply, Pi.smul_apply,
      he, Pi.single_eq_same, smul_eq_mul, mul_one, hγ, unitCharge, hm', ha, hb]
    have hd : (default : Unit) = () := rfl
    rw [hd, treeSkeleton_mult true, treeSkeleton_mult false]
    norm_num
  -- its derivative at the solved charge
  have hnum : HasDerivAt (fun r : ℝ => 2 * N0 ⟨(), q⟩ * (1 + m * (Γ () + r)))
      (2 * N0 ⟨(), q⟩ * m) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_add (Γ ())).const_mul m).const_add 1
    simpa using this.const_mul (2 * N0 ⟨(), q⟩)
  have hden : HasDerivAt (fun r : ℝ => b * (1 + 2 * (Γ () + r)) + a) (b * 2) 0 := by
    have h1 := ((((hasDerivAt_id (0 : ℝ)).const_add (Γ ())).const_mul 2).const_add 1).const_mul b
    simpa using h1.add_const a
  have hDpos : 0 < b * (1 + 2 * Γ ()) + a := by
    have : 0 < 1 + 2 * Γ () := by linarith
    positivity
  have hD : b * (1 + 2 * (Γ () + 0)) + a ≠ 0 := by rw [add_zero]; exact hDpos.ne'
  have hdiv := hnum.fun_div hden hD
  have hcongr : (fun r : ℝ => F (Γ + r • e) () q) = fun r =>
      2 * N0 ⟨(), q⟩ * (1 + m * (Γ () + r)) / (b * (1 + 2 * (Γ () + r)) + a) := funext hexpl
  have huniq := hcoord.unique (hcongr ▸ hdiv)
  change fderiv ℝ F Γ e () q ≠ 0
  rw [huniq, add_zero]
  refine div_ne_zero ?_ (pow_ne_zero _ hDpos.ne')
  cases q
  · have hm0 : m = 0 := by rw [hm', treeSkeleton_mult]; simp
    rw [hm0]
    have : 0 < 2 * a * (1 + 0 * Γ ()) * (b * 2) := by positivity
    have h' : 2 * a * 0 * (b * (1 + 2 * Γ ()) + a) - 2 * a * (1 + 0 * Γ ()) * (b * 2) =
        -(2 * a * (1 + 0 * Γ ()) * (b * 2)) := by ring
    rw [h']
    exact neg_ne_zero.2 this.ne'
  · have hm2 : m = 2 := by rw [hm', treeSkeleton_mult]; simp
    rw [hm2]
    have h' : 2 * b * 2 * (b * (1 + 2 * Γ ()) + a) - 2 * b * (1 + 2 * Γ ()) * (b * 2) =
        4 * a * b := by ring
    rw [h']
    positivity

open Classical in
/-- **The pooled estimate is strictly less efficient at the terminal production.** On the
branching grammar at unit charge, on the full skeleton, at every share vector `m_true` and for any
base shares, the delta-method variance of the terminal share is strictly smaller for the plug-in
estimate (`D𝔣_pl·Cov(cnt)·D𝔣_plᵀ`) than for the pooled estimate (`D𝔣_loc·Cov(X)·D𝔣_locᵀ`). -/
theorem plugIn_lt_pooled_terminal {mstar : treeSkeleton.ProdFun}
    (hm : treeSkeleton.IsShareVector mstar) (m0 : treeSkeleton.ProdFun) :
    ((Matrix.of fun (a j : Σ R : Unit, treeSkeleton.Production R) =>
          fderiv ℝ (countShareMap false treeSkeleton.unitCharge m0)
            (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2
              ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())
            (Pi.single j 1) a.1 a.2) *
        (Matrix.of fun i j : Σ R : Unit, treeSkeleton.Production R =>
          covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
            (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2)
            (treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())) *
        (Matrix.of fun (a j : Σ R : Unit, treeSkeleton.Production R) =>
          fderiv ℝ (countShareMap false treeSkeleton.unitCharge m0)
            (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2
              ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())
            (Pi.single j 1) a.1 a.2)ᵀ) ⟨(), false⟩ ⟨(), false⟩ <
      ((Matrix.of fun (a : Σ R : Unit, treeSkeleton.Production R)
            (j : (Σ R : Unit, treeSkeleton.Production R) ⊕ Unit) =>
          fderiv ℝ (pooledShareMap false treeSkeleton.unitCharge m0)
            (fun j => ∫ τ, perTreeStats false treeSkeleton.unitCharge τ j
              ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())
            (Pi.single j 1) a.1 a.2) *
        (Matrix.of fun i j : (Σ R : Unit, treeSkeleton.Production R) ⊕ Unit =>
          covariance (fun τ => perTreeStats false treeSkeleton.unitCharge τ i)
            (fun τ => perTreeStats false treeSkeleton.unitCharge τ j)
            (treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())) *
        (Matrix.of fun (a : Σ R : Unit, treeSkeleton.Production R)
            (j : (Σ R : Unit, treeSkeleton.Production R) ⊕ Unit) =>
          fderiv ℝ (pooledShareMap false treeSkeleton.unitCharge m0)
            (fun j => ∫ τ, perTreeStats false treeSkeleton.unitCharge τ j
              ∂treeSkeleton.shareLaw false treeSkeleton.unitCharge mstar ())
            (Pi.single j 1) a.1 a.2)ᵀ) ⟨(), false⟩ ⟨(), false⟩ := by
  have hadm := PooledWitness.isAdmissibleGrammar_unitCharge
  set γ := treeSkeleton.unitCharge with hγ
  set μ := treeSkeleton.shareLaw false γ mstar () with hμ
  set Dpl : Matrix (Σ R : Unit, treeSkeleton.Production R) (Σ R : Unit, treeSkeleton.Production R) ℝ
      :=
    Matrix.of fun a j => fderiv ℝ (countShareMap false γ m0)
      (fun j => ∫ τ, (Corpus.unweighted ![τ]).count j.1 j.2 ∂μ) (Pi.single j 1) a.1 a.2 with hDpl
  set Cpl : Matrix (Σ R : Unit, treeSkeleton.Production R) (Σ R : Unit, treeSkeleton.Production R) ℝ
      :=
    Matrix.of fun i j => covariance (fun τ => (Corpus.unweighted ![τ]).count i.1 i.2)
      (fun τ => (Corpus.unweighted ![τ]).count j.1 j.2) μ with hCpl
  set Dloc : Matrix (Σ R : Unit, treeSkeleton.Production R) ((Σ R : Unit, treeSkeleton.Production R)
      ⊕ Unit)
      ℝ := Matrix.of fun a j => fderiv ℝ (pooledShareMap false γ m0)
      (fun j => ∫ τ, perTreeStats false γ τ j ∂μ) (Pi.single j 1) a.1 a.2 with hDloc
  set Cloc : Matrix ((Σ R : Unit, treeSkeleton.Production R) ⊕ Unit)
      ((Σ R : Unit, treeSkeleton.Production R) ⊕ Unit) ℝ :=
    Matrix.of fun i j => covariance (fun τ => perTreeStats false γ τ i)
      (fun τ => perTreeStats false γ τ j) μ with hCloc
  -- the coordinate gap
  have hcoord := (pooled_sub_inv_fisher hadm false hm m0).1.trans
    (limitCovariance_pooled_sub_eq hadm false hm m0)
  rw [← pooled_covariance_coords hadm false hm m0, ← plugIn_covariance_coords hadm false hm m0]
    at hcoord
  -- the non-pivot coordinate
  have h0 : Nonempty (treeSkeleton.Production ()) := ⟨false⟩
  set p1 : treeSkeleton.Production () := !(Classical.choice h0 : Bool) with hp1
  have hp1np : ¬ treeSkeleton.IsPivot p1 := by
    intro hp
    have : (Classical.choice (inferInstance : Nonempty (treeSkeleton.Production ())) :
        treeSkeleton.Production ()) = Classical.choice h0 := rfl
    unfold Skeleton.IsPivot at hp
    rw [this, hp1] at hp
    exact Bool.not_ne_self _ hp
  set c : treeSkeleton.CoordIdx := ⟨⟨(), p1⟩, hp1np⟩ with hc
  have hentry := congrArg (fun M : Matrix treeSkeleton.CoordIdx treeSkeleton.CoordIdx ℝ => M c c)
    hcoord
  simp only [Matrix.sub_apply, Matrix.of_apply] at hentry
  change (Dloc * Cloc * Dlocᵀ) c.1 c.1 - (Dpl * Cpl * Dplᵀ) c.1 c.1 = _ at hentry
  -- the right-hand side is `K(c)²·Var(ξ)`
  set K : Matrix treeSkeleton.CoordIdx Unit ℝ :=
    (treeSkeleton.cutIf false).countShareJacobian γ m0
      (fun R p => ∫ t, (Corpus.unweighted ![t]).count R p ∂μ)
      ((treeSkeleton.cutIf false).chargedLfp γ mstar) with hK
  set Cx : ℝ := covariance (fun t => treeSkeleton.scoreResidual false γ mstar ()
      (fun τ S => (perTreeStats false γ τ (Sum.inr S) -
          (treeSkeleton.cutIf false).chargedLfp γ mstar S *
            (Corpus.unweighted ![τ]).ruleCount S) /
        ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ) t ())
    (fun t => treeSkeleton.scoreResidual false γ mstar ()
      (fun τ S => (perTreeStats false γ τ (Sum.inr S) -
          (treeSkeleton.cutIf false).chargedLfp γ mstar S *
            (Corpus.unweighted ![τ]).ruleCount S) /
        ∫ t, (Corpus.unweighted ![t]).ruleCount S ∂μ) t ()) μ with hCx
  have hrhs : (Dloc * Cloc * Dlocᵀ) c.1 c.1 - (Dpl * Cpl * Dplᵀ) c.1 c.1 =
      K c () * Cx * K c () := by
    have h2 : ∀ (K' : Matrix treeSkeleton.CoordIdx Unit ℝ) (C' : Matrix Unit Unit ℝ),
        (K' * C' * K'ᵀ) c c = K' c () * C' () () * K' c () := by
      intro K' C'
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_unique]
    rw [hentry]
    exact h2 K _
  have hCx : 0 < Cx := covariance_scoreResidual_pos hm
  -- the Jacobian entry does not vanish
  have hKc : K c () ≠ 0 := by
    set Γ := (treeSkeleton.cutIf false).chargedLfp γ mstar with hΓdef
    set N0 : (Σ R : Unit, treeSkeleton.Production R) → ℝ :=
      fun a => meanPerTreeStats false γ mstar () (Sum.inl a) with hN0
    set F : (Unit → ℝ) → treeSkeleton.ProdFun := fun y =>
      (treeSkeleton.cutIf false).shareAtCounts γ m0 y (fun R p => N0 ⟨R, p⟩) with hF
    have hFd : HasFDerivAt F (fderiv ℝ F Γ) Γ := by
      have hpair := differentiableAt_shareAtCounts_pair hadm false hm m0
      have h := HasFDerivAt.comp Γ hpair.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) Γ N0)
      exact h.differentiableAt.hasFDerivAt
    set Ls : treeSkeleton.ProdFun →L[ℝ] (treeSkeleton.CoordIdx → ℝ) :=
      ContinuousLinearMap.pi fun a : treeSkeleton.CoordIdx =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : treeSkeleton.Production a.1.1 => ℝ)
            a.1.2).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun R => treeSkeleton.Production R → ℝ) a.1.1)
      with hLs
    have hLF : fderiv ℝ (fun y => treeSkeleton.simplexCoords (F y)) Γ = Ls.comp (fderiv ℝ F Γ) :=
      (Ls.hasFDerivAt.comp Γ hFd).fderiv
    have hne := fderiv_shareAtCounts_chargedLfp_ne_zero hm m0 p1
    change fderiv ℝ (fun y => treeSkeleton.simplexCoords (F y)) Γ (Pi.single () 1) c ≠ 0
    rw [hLF]
    exact hne
  have hpos : 0 < (Dloc * Cloc * Dlocᵀ) c.1 c.1 - (Dpl * Cpl * Dplᵀ) c.1 c.1 := by
    rw [hrhs]
    have : 0 < K c () * K c () := mul_self_pos.2 hKc
    nlinarith
  -- the terminal production has the value of the coordinate
  obtain ⟨-, hpd, hpsum⟩ := pooledShareMap_meanPerTreeStats hadm false hm m0
  obtain ⟨-, hcd, hcsum⟩ := countShareMap_meanPerTreeStats hadm false hm m0
  have hloc : (Dloc * Cloc * Dlocᵀ) ⟨(), false⟩ ⟨(), false⟩ = (Dloc * Cloc * Dlocᵀ) c.1 c.1 := by
    cases hq : p1
    · have : c.1 = ⟨(), false⟩ := by rw [hc]; simp only; rw [hq]
      rw [this]
    · have : c.1 = ⟨(), true⟩ := by rw [hc]; simp only; rw [hq]
      rw [this]
      exact mul_mul_transpose_apply_eq_of_neg Dloc Cloc fun j =>
        fderiv_false_eq_neg_true hpd hpsum (Pi.single j 1)
  have hpl : (Dpl * Cpl * Dplᵀ) ⟨(), false⟩ ⟨(), false⟩ = (Dpl * Cpl * Dplᵀ) c.1 c.1 := by
    cases hq : p1
    · have : c.1 = ⟨(), false⟩ := by rw [hc]; simp only; rw [hq]
      rw [this]
    · have : c.1 = ⟨(), true⟩ := by rw [hc]; simp only; rw [hq]
      rw [this]
      exact mul_mul_transpose_apply_eq_of_neg Dpl Cpl fun j =>
        fderiv_false_eq_neg_true hcd hcsum (Pi.single j 1)
  rw [hloc, hpl]
  linarith

end PooledGapWitness

end PricedGrammars
