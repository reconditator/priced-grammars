/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NaturalDomain
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.LawVisitsFinishing
import PricedGrammars.DerivationLaw.BranchingProcess.ReducibleSurvival
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Visitation.ComponentOccupancyClosedForm
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.SizeTargetImport
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The interior and the boundary of the natural domain

The natural domain `D_s` of a grammar is the set of log-weight tables `θ` whose tree total
`Z_s(θ)` from the start `s` is finite (`NaturalDomain.natDomain`). This module identifies its
interior and the rest of it through the law each table names. On a productive skeleton
preconditioned at `s`, every table of `D_s` names the law of its named rows
`Skeleton.namedRows (expTable θ)`, which are proper and strictly positive; the table is
interior exactly when those rows are subcritical, and otherwise they are critical (spectral
radius one). Conversely every proper, strictly positive law of radius at most one is named by its
own log table `log Q`, interior when subcritical and on the boundary when critical. A proper,
strictly positive supercritical law `P` is not named by `log P`: that table names `P` conditioned
on finishing. When no rule below `s` lies in a branching component, `D_s` is open.

## Main results

* `NaturalDomain.treeTotal_mono` — the tree total is monotone in the table (no hypothesis).
* `NaturalDomain.mem_interior_natDomain_iff` — a table is interior exactly when raising every
  log-weight by some positive constant keeps it in `D_s` (no hypothesis).
* `NaturalDomain.treeTotal_add_smul_one` — raising every log-weight by `c` gives the size
  transform of the weight table at `e^c`.
* `NaturalDomain.treeTotal_ne_top_of_reach` — on a productive skeleton a finite tree total at a
  rule makes it finite at every rule that rule reaches.
* `NaturalDomain.namedRows_of_mem_natDomain` — productive, preconditioned at `s`: a
  table of `D_s` names, from `s`, the law of proper strictly positive rows.
* `NaturalDomain.mem_interior_natDomain_iff_isSubcriticalLaw` — under the same hypotheses a table
  of `D_s` is interior exactly when its named rows are subcritical.
* `NaturalDomain.namedRows_critical_of_not_mem_interior` — under the same hypotheses a table of
  `D_s` outside the interior names rows of spectral radius exactly one.
* `NaturalDomain.treeTotal_eq_one_of_spectralRadius_le_one` — productive: proper
  strictly positive rows of spectral radius at most one have tree total `1` at every rule,
  and `NaturalDomain.namedRows_eq_self_of_spectralRadius_le_one` they are their own
  named rows.
* `NaturalDomain.shareLogits_mem_interior_of_safe`,
  `NaturalDomain.shareLogits_mem_boundary_of_critical` — productive, preconditioned at `s`: a proper
  strictly positive law is named by its log table, interior when subcritical, in `D_s` outside the
  interior when of radius one.
* `NaturalDomain.extinctionVector_lt_one_of_one_lt_realRadius`,
  `NaturalDomain.shareLogits_of_one_lt_realRadius` — productive (the second), preconditioned at `s`,
  for proper strictly positive rows of radius above one: finishing probability below one from `s`,
  and `log P` lies in `D_s` with tree total the finishing probability, naming the conditioned rows
  `Skeleton.extinctionDualRows P ≠ P`.
* `NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent` — productive,
  no branching component: every proper strictly positive law is subcritical.
* `NaturalDomain.interior_natDomain_eq_safe`, `NaturalDomain.natDomain_diff_interior_eq_critical` —
  productive, preconditioned at `s`, the two assembled statements: the interior is the safe laws
  (with the share vector that prices each, at every positive charge), the rest of `D_s` the strictly
  positive critical laws, and `D_s` is open when no rule below `s` is in a branching component.

## Modeling decisions

* **The law of a table** is `NaturalDomain.logLinearLaw θ s`; "names the rows `Q`" means that this
  law gives every derivation from `s` its probability under `Q`. The rows are the
  rows of the named law of the weight table `e^θ`, read at every rule.
* **Interior and boundary** are read in `G.ProdFun` with the product topology. The interior test
  `NaturalDomain.mem_interior_natDomain_iff` is a cube argument: a uniform raise dominates every
  nearby table, by monotonicity of the tree total.
* **Subcritical and critical.** Subcriticality is `Skeleton.IsSubcriticalLaw` (complex spectral
  radius below one); criticality is `Matrix.realRadius = 1` of the mean matrix; the two are related
  by `Matrix.realRadius_lt_one_iff` and `Matrix.realRadius_le_iff_spectralRadius_le`.
* **Standing hypotheses.** Statements that read rows at every rule assume productivity and
  preconditioning at `s` (every rule reachable from `s`); the spread of finiteness needs only
  productivity. The linear clause reads "no rule of `Condensation.downClosure G s` lies in a
  branching component".
* **Laws are read, not moved.** Every statement reads the law a table names; nothing here sets a
  row of a law or steps a table.

## Scope

* Without preconditioning the row statements are not claimed; finiteness from `s`
  says nothing about rules `s` does not reach.
* For a supercritical law the module does not decide whether `log P` is interior: that depends on
  whether the conditioned rows are subcritical (`NaturalDomain.shareLogits_mem_interior_iff`).
* Openness of `D_s` is proved only when no rule below `s` lies in a branching component; that the
  boundary meets `D_s` on some branching grammar is a witness elsewhere
  (`NaturalDomainWitness.boundary_in_domain_witness`).

## Tags

natural domain, interior, subcritical, critical, supercritical, log-weights
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The tree total is monotone in the log-weight table. -/
theorem treeTotal_mono {θ θ' : G.ProdFun} (h : θ ≤ θ') (s : V) :
    treeTotal θ s ≤ treeTotal θ' s := by
  rw [treeTotal_eq_treeTotal_expTable, treeTotal_eq_treeTotal_expTable, NamedLaw.treeTotal,
      NamedLaw.treeTotal]
  exact TreeSystem.treeTotal_mono
    (fun T p => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (h T p))) s

/-- Raising every log-weight by `c` multiplies the weight table by `e^c`. -/
theorem expTable_add_smul_one (θ : G.ProdFun) (c : ℝ) :
    expTable (θ + c • (1 : G.ProdFun)) = fun T p => Real.exp c * expTable θ T p := by
  funext T p
  simp [expTable, Real.exp_add, mul_comm]

/-- Raising every log-weight by `c` gives the size transform of the weight table at `e^c`. -/
theorem treeTotal_add_smul_one (θ : G.ProdFun) (c : ℝ) (s : V) :
    treeTotal (θ + c • (1 : G.ProdFun)) s = sizeTransform G (expTable θ) (Real.exp c) s := by
  rw [treeTotal_eq_treeTotal_expTable, expTable_add_smul_one,
    NamedLaw.treeTotal_mul_eq_sizeTransform _ (fun T p => (expTable_pos θ T p).le)
      (Real.exp_pos c).le]

/-- **The interior of the natural domain, by a uniform raise**: a table lies in the interior
of `D_s` exactly when raising every log-weight by some positive constant stays in `D_s`. -/
theorem mem_interior_natDomain_iff {θ : G.ProdFun} {s : V} :
    θ ∈ interior (natDomain s) ↔ ∃ c : ℝ, 0 < c ∧ θ + c • (1 : G.ProdFun) ∈ natDomain s := by
  constructor
  · intro h
    have hc : Continuous fun t : ℝ => θ + t • (1 : G.ProdFun) := by fun_prop
    have h0 : ∀ᶠ t in 𝓝 (0 : ℝ), θ + t • (1 : G.ProdFun) ∈ natDomain s := by
      refine hc.continuousAt.preimage_mem_nhds ?_
      simpa using mem_interior_iff_mem_nhds.1 h
    obtain ⟨t, ht, hpos⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨t, hpos, ht⟩
  · rintro ⟨c, hc, hmem⟩
    rw [mem_interior]
    refine ⟨{η | ∀ R p, η R p < θ R p + c}, fun η hη => ?_, ?_, fun R p => by linarith⟩
    · refine ne_top_of_le_ne_top hmem (treeTotal_mono (fun R p => ?_) s)
      simpa using (hη R p).le
    · simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun R => isOpen_iInter_of_finite fun p =>
        isOpen_lt (by fun_prop) continuous_const

/-- On a productive skeleton the tree total is positive at every rule. -/
theorem treeTotal_ne_zero (hG : G.Productive) (θ : G.ProdFun) (R : V) : treeTotal θ R ≠ 0 := by
  rw [treeTotal_eq_treeTotal_expTable]
  exact (NamedLaw.treeTotal_pos hG (expTable_pos θ) R).ne'

/-- **A finite tree total spreads along references**: on a productive skeleton, a finite tree
total at a rule makes it finite at every rule that rule reaches. -/
theorem treeTotal_ne_top_of_reach (hG : G.Productive) {θ : G.ProdFun} {s R : V}
    (h : G.Reach s R) (hs : treeTotal θ s ≠ ⊤) : treeTotal θ R ≠ ⊤ := by
  classical
  induction h with
  | refl => exact hs
  | @step T S _ q _ hm ih =>
    intro hS
    apply ih
    have hpos : ∀ U, NamedLaw.treeTotal (expTable θ) U ≠ 0 := fun U => by
      rw [← treeTotal_eq_treeTotal_expTable]
      exact treeTotal_ne_zero hG θ U
    rw [treeTotal_eq_treeTotal_expTable] at hS ⊢
    simp only [NamedLaw.treeTotal] at hS hpos ⊢
    rw [← TreeSystem.treeStep_treeTotal, TreeSystem.treeStep_apply _ _]
    refine eq_top_mono (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ q)) ?_
    rw [ENNReal.mul_eq_top]
    refine Or.inl ⟨by simp [expTable_pos θ T q], ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ S), hS, ENNReal.top_pow hm,
      ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun U _ => pow_ne_zero _ (hpos U))]

/-- **A finite tree total from the start spreads to every rule**, on a productive skeleton
preconditioned at `s`. -/
theorem treeTotal_ne_top_of_start (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s)
    {θ : G.ProdFun} (hθ : θ ∈ natDomain s) (R : V) : treeTotal θ R ≠ ⊤ :=
  treeTotal_ne_top_of_reach hG (hpre R) hθ

/-- The spread of finiteness, read on the tree total of the weight table `e^θ`: on a productive
skeleton preconditioned at `s`, at a table `θ` of the natural domain `D_s`, it is finite at every
rule. -/
theorem treeTotal_expTable_ne_top (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s)
    {θ : G.ProdFun} (hθ : θ ∈ natDomain s) (R : V) : NamedLaw.treeTotal (expTable θ) R ≠ ⊤ := by
  rw [← treeTotal_eq_treeTotal_expTable]
  exact treeTotal_ne_top_of_start hG hpre hθ R

/-- **A table of the domain names the law of proper, strictly positive rows**: on a
productive skeleton preconditioned at `s`, the rows of the named law of `e^θ` are proper and
strictly positive, and the law of `θ` from `s` is their derivation law. -/
theorem namedRows_of_mem_natDomain (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {θ : G.ProdFun} (hθ : θ ∈ natDomain s) :
    G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      ∀ τ : G.Derivation s, logLinearLaw θ s τ = τ.prob (G.namedRows (expTable θ)) := by
  have hfin := treeTotal_expTable_ne_top hG hpre hθ
  have hne : ∀ R, NamedLaw.treeTotal (expTable θ) R ≠ 0 := fun R =>
    (NamedLaw.treeTotal_pos hG (expTable_pos θ) R).ne'
  obtain ⟨hP, hpos, -, -⟩ :=
    NamedLaw.normalizable (fun T p => (expTable_pos θ T p).le) hfin hne
  exact ⟨hP, fun R p => hpos R p (expTable_pos θ R p),
    fun τ => logLinearLaw_eq_prob_namedRows hfin hne τ⟩

/-- **The interior of the domain is where the named rows are subcritical**: on a
productive skeleton preconditioned at `s`, a table of `D_s` lies in the interior of `D_s` exactly
when the rows of the named law of `e^θ` are subcritical. -/
theorem mem_interior_natDomain_iff_isSubcriticalLaw [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {θ : G.ProdFun}
    (hθ : θ ∈ natDomain s) :
    θ ∈ interior (natDomain s) ↔ G.IsSubcriticalLaw (G.namedRows (expTable θ)) := by
  have h0 : ∀ T (p : G.Production T), 0 ≤ expTable θ T p := fun T p => (expTable_pos θ T p).le
  have htfae := NamedLaw.sizeTotal_ne_top_tfae hG (expTable_pos θ)
    (treeTotal_expTable_ne_top hG hpre hθ)
  have h12 : G.IsSubcriticalLaw (G.namedRows (expTable θ)) ↔
      ∃ x : ℝ, 1 < x ∧ ∀ R, NamedLaw.treeTotal (fun T p => x * expTable θ T p) R ≠ ⊤ :=
    htfae.out 1 2
  rw [h12, mem_interior_natDomain_iff]
  constructor
  · rintro ⟨c, hc, hmem⟩
    refine ⟨Real.exp c, Real.one_lt_exp_iff.2 hc, fun R => ?_⟩
    rw [NamedLaw.treeTotal_mul_eq_sizeTransform _ h0 (Real.exp_pos c).le]
    refine sizeTransform_ne_top_of_start hG hpre (expTable_pos θ) (Real.exp_pos c) ?_ R
    rw [← treeTotal_add_smul_one]
    exact hmem
  · rintro ⟨x, hx, hZ⟩
    refine ⟨Real.log x, Real.log_pos hx, ?_⟩
    rw [mem_natDomain, treeTotal_add_smul_one, Real.exp_log (zero_lt_one.trans hx),
      ← NamedLaw.treeTotal_mul_eq_sizeTransform _ h0 (zero_lt_one.trans hx).le]
    exact hZ s

/-- **Outside the interior the named law is critical**: on a productive skeleton
preconditioned at `s`, a table of `D_s` outside its interior names proper, strictly positive rows
whose mean matrix has spectral radius exactly one. -/
theorem namedRows_critical_of_not_mem_interior [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {θ : G.ProdFun}
    (hθ : θ ∈ natDomain s \ interior (natDomain s)) :
    G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      Matrix.realRadius (G.meanMatrix (G.namedRows (expTable θ))) = 1 := by
  obtain ⟨hθd, hθi⟩ := hθ
  obtain ⟨hP, hpos, -⟩ := namedRows_of_mem_natDomain hG hpre hθd
  have h0 : ∀ T (p : G.Production T), 0 ≤ expTable θ T p := fun T p => (expTable_pos θ T p).le
  have hfin1 : sizeTransform G (expTable θ) 1 s ≠ ⊤ := by
    rw [← NamedLaw.treeTotal_eq_sizeTransform _ h0, ← treeTotal_eq_treeTotal_expTable]
    exact hθd
  have hwall : G.sizeWall (expTable θ) s = ENNReal.ofReal 1 := by
    refine le_antisymm (not_lt.1 fun hlt => hθi ?_) (ofReal_le_sizeWall one_pos hfin1)
    obtain ⟨x, -, h1x, hxw⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hx : 1 < x := by
      by_contra hx
      exact (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 hx))) h1x
    rw [mem_interior_natDomain_iff]
    refine ⟨Real.log x, Real.log_pos hx, ?_⟩
    rw [mem_natDomain, treeTotal_add_smul_one, Real.exp_log (zero_lt_one.trans hx)]
    exact sizeTransform_ne_top_of_lt_sizeWall hxw
  obtain ⟨-, hρ⟩ := spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hG hpre
    (expTable_pos θ) one_pos hwall hfin1
  have hrows : G.sizeTiltRows (expTable θ) 1 = G.namedRows (expTable θ) := by
    rw [sizeTiltRows_eq_namedRows _ zero_le_one]
    simp only [one_mul]
  rw [hrows] at hρ
  refine ⟨hP, hpos, le_antisymm ?_ (not_lt.1 fun hlt => ?_)⟩
  · rw [Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, hρ, ENNReal.ofReal_one]
  · have := (Matrix.realRadius_lt_one_iff _).1 hlt
    rw [hρ] at this
    exact lt_irrefl _ this

/-- **A law of radius at most one has tree total one**: on a productive skeleton, proper strictly
positive rows whose mean matrix has spectral radius at most one finish with probability one, so
their tree total is `1` at every rule. -/
theorem treeTotal_eq_one_of_spectralRadius_le_one [DecidableEq V]
    (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1) (R : V) :
    NamedLaw.treeTotal Q R = 1 := by
  have hq : ∀ R, ENNReal.ofReal (G.extinctionVector Q R) = NamedLaw.treeTotal Q R :=
    fun R => TreeSystem.ofReal_extinctionVector_eq_treeTotal Q hQ R
  have hm : ∀ R, mass (G.rowsLaw Q hQ) R ≠ 0 := fun R h => by
    have := NamedLaw.treeTotal_pos hG hpos R
    rw [← hq, extinctionVector_eq_toReal_mass hQ, h] at this
    simp at this
  have h1 := mass_eq_one_of_spectralRadius_le_one (G.rowsLaw Q hQ)
    (by rwa [meanMatrix_prodProb_rowsLaw]) hm R
  rw [← hq, extinctionVector_eq_toReal_mass hQ, h1]
  simp

/-- At proper strictly positive rows of spectral radius at most one, on a productive
skeleton, the named rows are the rows themselves. -/
theorem namedRows_eq_self_of_spectralRadius_le_one [DecidableEq V]
    (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1) :
    G.namedRows Q = Q := by
  funext R p
  rw [namedRows_apply]
  simp only [← NamedLaw.treeTotal_eq_sizeTransform Q hQ.1,
    treeTotal_eq_one_of_spectralRadius_le_one hG hQ hpos hρ]
  simp

/-- **A law of radius at most one is named by its log-weight table**: on a productive
skeleton, proper strictly positive rows `Q` of spectral radius at most one have `log Q` in every
natural domain, with named rows `Q` itself. -/
theorem shareLogits_mem_natDomain_of_spectralRadius_le_one [DecidableEq V]
    (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1) (s : V) :
    G.shareLogits Q ∈ natDomain s ∧ G.namedRows (expTable (G.shareLogits Q)) = Q := by
  rw [expTable_shareLogits hpos, shareLogits_mem_natDomain_iff hpos,
    treeTotal_eq_one_of_spectralRadius_le_one hG hQ hpos hρ]
  exact ⟨ENNReal.one_ne_top, namedRows_eq_self_of_spectralRadius_le_one hG hQ hpos hρ⟩

/-- **Every safe law is named by an interior table**: on a productive skeleton
preconditioned at `s`, a proper, strictly positive, subcritical law `Q` has `log Q` in the
interior of `D_s`, with named rows `Q`. -/
theorem shareLogits_mem_interior_of_safe [DecidableEq V] (hG : G.Productive)
    {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    G.shareLogits Q ∈ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q := by
  obtain ⟨hmem, hrows⟩ :=
    shareLogits_mem_natDomain_of_spectralRadius_le_one hG hQ hpos hsub.le s
  refine ⟨?_, hrows⟩
  rw [mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hmem, hrows]
  exact hsub

/-- **Every strictly positive critical law is named by a boundary table**: on a
productive skeleton preconditioned at `s`, proper strictly positive rows `Q` of radius one have
`log Q` in `D_s` but not in its interior, with named rows `Q`. -/
theorem shareLogits_mem_boundary_of_critical [DecidableEq V]
    (hG : G.Productive) {s : V} (hpre : G.IsPreconditioned s) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hρ : Matrix.realRadius (G.meanMatrix Q) = 1) :
    G.shareLogits Q ∈ natDomain s \ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q := by
  have hle : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one, hρ]
  obtain ⟨hmem, hrows⟩ := shareLogits_mem_natDomain_of_spectralRadius_le_one hG hQ hpos hle s
  refine ⟨⟨hmem, fun hint => ?_⟩, hrows⟩
  rw [mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hmem, hrows,
    IsSubcriticalLaw, ← Matrix.realRadius_lt_one_iff, hρ] at hint
  exact lt_irrefl _ hint

/-- **A supercritical law fails to finish from the start**: on a skeleton
preconditioned at `s`, proper strictly positive rows of radius above one have finishing
probability below one from `s`. -/
theorem extinctionVector_lt_one_of_one_lt_realRadius [DecidableEq V] {s : V}
    (hpre : G.IsPreconditioned s) {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hpos : G.IsPositiveLaw P) (hsup : 1 < Matrix.realRadius (G.meanMatrix P)) :
    G.extinctionVector P s < 1 := by
  have : Nonempty V := ⟨s⟩
  have hsr : 1 < spectralRadius ℂ ((G.meanMatrix (prodProb (G.rowsLaw P hP))).map
      Complex.ofReal) := by
    rw [meanMatrix_prodProb_rowsLaw]
    by_contra h
    rw [not_lt, ← ENNReal.ofReal_one,
      ← Matrix.realRadius_le_iff_spectralRadius_le _ zero_le_one] at h
    exact (not_le.2 hsup) h
  obtain ⟨R₀, hm⟩ := exists_mass_lt_one_of_spectralRadius (G.rowsLaw P hP) hsr
  have hR₀ : G.extinctionVector P R₀ < 1 := by
    rw [extinctionVector_eq_toReal_mass hP]
    exact ENNReal.toReal_lt_of_lt_ofReal (by simpa using hm)
  refine lt_of_le_of_ne (extinctionVector_mem_Icc hP s).2 fun hs => ?_
  have key : ∀ R, G.Reach s R → G.extinctionVector P R = 1 := by
    intro R h
    induction h with
    | refl => exact hs
    | step _ q _ hm ih => exact extinctionVector_eq_one_of_mult_ne_zero hP ih (hpos _ q) hm
  exact (ne_of_lt hR₀) (key R₀ (hpre R₀))

/-- **A supercritical table**: on a productive skeleton preconditioned at `s`, for
proper strictly positive rows `P` of radius above one, `log P` lies in `D_s`, its tree total is
the finishing probability `q_s < 1`, and it names the rows of `P` conditioned on finishing, which
differ from `P`. -/
theorem shareLogits_of_one_lt_realRadius [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) (P : G.ProdFun)
    (hP : G.IsProperLaw P) (hpos : G.IsPositiveLaw P)
    (hsup : 1 < Matrix.realRadius (G.meanMatrix P)) :
    G.shareLogits P ∈ natDomain s ∧
    treeTotal (G.shareLogits P) s = ENNReal.ofReal (G.extinctionVector P s) ∧
    G.extinctionVector P s < 1 ∧
    G.namedRows (expTable (G.shareLogits P)) = G.extinctionDualRows P ∧
    (∀ τ : G.Derivation s,
      logLinearLaw (G.shareLogits P) s τ = τ.prob (G.extinctionDualRows P)) ∧
    G.namedRows (expTable (G.shareLogits P)) ≠ P := by
  have htot : treeTotal (G.shareLogits P) s = ENNReal.ofReal (G.extinctionVector P s) := by
    rw [← treeTotal_eq_treeTotal_shareLogits hpos, TreeSystem.ofReal_extinctionVector_eq_treeTotal P
        hP s]
    rfl
  have hmem : G.shareLogits P ∈ natDomain s := by
    rw [mem_natDomain, htot]
    exact ENNReal.ofReal_ne_top
  have hlt := extinctionVector_lt_one_of_one_lt_realRadius hpre hP hpos hsup
  have hrows : G.namedRows (expTable (G.shareLogits P)) = G.extinctionDualRows P := by
    rw [expTable_shareLogits hpos, ← sizeTiltRows_one_eq_extinctionDualRows hP,
      sizeTiltRows_eq_namedRows _ zero_le_one]
    simp only [one_mul]
  obtain ⟨-, -, hlaw⟩ := namedRows_of_mem_natDomain hG hpre hmem
  refine ⟨hmem, htot, hlt, hrows, fun τ => by rw [hlaw τ, hrows], fun h => ?_⟩
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hG s)
  have hτ := prob_extinctionDualRows hP τ
  rw [← hrows, h] at hτ
  have hp := RootConditioning.prob_pos hpos τ
  have hq : 0 < G.extinctionVector P s := by
    rcases (extinctionVector_mem_Icc hP s).1.lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, div_zero] at hτ
      exact absurd hτ hp.ne'
  rw [eq_div_iff hq.ne'] at hτ
  have : G.extinctionVector P s = 1 := by
    have := mul_left_cancel₀ hp.ne' (hτ.trans (mul_one _).symm)
    exact this
  exact (ne_of_lt hlt) this

/-! ### Linear reaches -/

section Linear

variable [DecidableEq V]

/-- **On a grammar with no branching component every strictly positive proper law is
subcritical** (productive). -/
theorem isSubcriticalLaw_of_forall_not_isBranchingComponent
    (hG : G.Productive) {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hlin : ∀ x, ¬ Condensation.IsBranchingComponent G x) : G.IsSubcriticalLaw Q := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact G.isSubcriticalLaw_of_isEmpty Q
  · exact G.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component hQ.1
      fun x => spectralRadius_blockOn_component_lt_one hG hQ hpos x (hlin x)

end Linear

/-! ### The interior and the boundary, assembled -/

/-- **The interior of the natural domain is the safe laws.** On a productive skeleton
preconditioned at `s`: every table of `D_s` names, from `s`, the law of its named
rows, which are proper and strictly positive; a table of `D_s` is interior exactly when those rows
are subcritical; every proper, strictly positive, subcritical law `Q` is named by the interior
table `log Q`, whose rows are `Q`; and the rows named by an interior table are, at every positive
charge, the pricing output of exactly one share vector. -/
theorem interior_natDomain_eq_safe [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ θ ∈ natDomain (G := G) s, G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      ∀ τ : G.Derivation s, logLinearLaw θ s τ = τ.prob (G.namedRows (expTable θ))) ∧
    (∀ θ ∈ natDomain (G := G) s, θ ∈ interior (natDomain s) ↔
      G.IsSubcriticalLaw (G.namedRows (expTable θ))) ∧
    (∀ Q : G.ProdFun, (G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q) →
      G.shareLogits Q ∈ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q) ∧
    ∀ θ ∈ interior (natDomain (G := G) s), ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = G.namedRows (expTable θ) := by
  refine ⟨fun θ hθ => namedRows_of_mem_natDomain hG hpre hθ,
    fun θ hθ => mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hθ,
    fun Q hQ => shareLogits_mem_interior_of_safe hG hpre hQ.1 hQ.2.1 hQ.2.2,
    fun θ hθ γ hγ => ?_⟩
  have hθd : θ ∈ natDomain s := interior_subset hθ
  obtain ⟨hP, hpos, -⟩ := namedRows_of_mem_natDomain hG hpre hθd
  exact existsUnique_chart_eq_of_isSubcriticalLaw hG hP hpos
    ((mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hθd).1 hθ) hγ

/-- **The rest of the natural domain is the critical laws.** On a productive skeleton
preconditioned at `s`: a table of `D_s` outside its interior names proper strictly positive rows
of radius one; every proper strictly positive law of radius one is named by `log Q`, a table of
`D_s` outside its interior, with rows `Q`; and when no rule below `s` lies in a branching
component, `D_s` is open. -/
theorem natDomain_diff_interior_eq_critical [DecidableEq V] (G : Skeleton V)
    (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    (∀ θ ∈ natDomain (G := G) s \ interior (natDomain s),
      G.IsProperLaw (G.namedRows (expTable θ)) ∧
      G.IsPositiveLaw (G.namedRows (expTable θ)) ∧
      Matrix.realRadius (G.meanMatrix (G.namedRows (expTable θ))) = 1) ∧
    (∀ Q : G.ProdFun,
      (G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ Matrix.realRadius (G.meanMatrix Q) = 1) →
      G.shareLogits Q ∈ natDomain s \ interior (natDomain s) ∧
      G.namedRows (expTable (G.shareLogits Q)) = Q) ∧
    ((∀ R ∈ Condensation.downClosure G s, ¬ Condensation.IsBranchingComponent G R) →
      IsOpen (natDomain (G := G) s)) := by
  refine ⟨fun θ hθ => namedRows_critical_of_not_mem_interior hG hpre hθ,
    fun Q hQ => shareLogits_mem_boundary_of_critical hG hpre hQ.1 hQ.2.1 hQ.2.2,
    fun hlin => ?_⟩
  have hall : ∀ x, ¬ Condensation.IsBranchingComponent G x := fun x => by
    refine hlin x ?_
    rw [Condensation.mem_downClosure, ← reach_iff_eq_or_reach]
    exact hpre x
  refine interior_eq_iff_isOpen.1 (interior_subset.antisymm fun θ hθ => ?_)
  obtain ⟨hP, hpos, -⟩ := namedRows_of_mem_natDomain hG hpre hθ
  exact (mem_interior_natDomain_iff_isSubcriticalLaw hG hpre hθ).2
    (isSubcriticalLaw_of_forall_not_isBranchingComponent hG hP hpos hall)

end NaturalDomain

end PricedGrammars
