/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NaturalDomain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.NaturalDomainInterior

/-!
# Faces of the natural domain at minus infinity

Rows `P` that vanish on some productions are named by no table of finite log-weights. This module
shows that they are limits of the natural domain: put `log P` on the productions `P` uses and a
depth `t` on the others (`NaturalDomain.faceTable`). For proper subcritical rows `P`, the table
lies in the interior of `D_s` for every depth below some threshold, and as `t → −∞` the law it
names from `s` tends to the derivation law of `P`, derivation by derivation. Rows that price an
admissible mask are covered whenever they are proper and subcritical on the whole skeleton.

## Main definitions

* `NaturalDomain.faceTable` — the table equal to `log P` where `P` is positive and to `t`
  elsewhere.

## Main results

* `NaturalDomain.exists_faceTable_mem_interior` — proper subcritical rows: every face table at a
  depth below some `t₁` is interior.
* `NaturalDomain.tendsto_logLinearLaw_faceTable` — proper subcritical rows: the named law tends to
  the derivation law of `P` as `t → −∞`, at every derivation from `s`.
* `NaturalDomain.faceTable_limit` — the two assembled, with the table written out.
* `PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw`'s `NaturalDomain.pathStat_mono` — the
  score of a derivation is monotone in the table.

## Modeling decisions

* **Interior by a margin.** Subcriticality gives a finite size transform at some `y > 1`, hence a
  real supersolution `b ≥ 1` of the tree system of `y·P`; for `1 < x < y` and `e^t` small the
  same `b` is a supersolution at `x·e^{θ_t}`, so `θ_t + (log x)·𝟙` lies in `D_s` and `θ_t` is
  interior.
* **The limit** is dominated convergence for the series of the tree total, bounded by the face
  table at the threshold depth, and termwise convergence of finite products.
* **Hypotheses.** Only properness and subcriticality of `P` on the whole skeleton are read; no
  productivity or preconditioning hypothesis is needed.

## Scope

* The limit is pointwise on the derivations from `s`; no uniform or total-variation rate is
  claimed.
* Rows that are proper but not subcritical are not covered.

## Tags

natural domain, face, mask, limit, dominated convergence
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw BranchingGap

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **face table** of rows `P` at depth `t`: `log P` on the productions `P` uses and `t` on
the others. -/
noncomputable def faceTable (P : G.ProdFun) (t : ℝ) : G.ProdFun :=
  fun R p => if 0 < P R p then Real.log (P R p) else t

/-- The weight table of a face table: `P` where `P` is positive, `e^t` elsewhere. -/
theorem expTable_faceTable_apply (P : G.ProdFun) (t : ℝ) (R : V) (p : G.Production R) :
    expTable (faceTable P t) R p = if 0 < P R p then P R p else Real.exp t := by
  rw [expTable_apply, faceTable]
  split_ifs with h
  · exact Real.exp_log h
  · rfl

/-- The weight table of a face table is at most `P + e^t` (nonnegative `P`). -/
theorem expTable_faceTable_le {P : G.ProdFun} (hP0 : ∀ R (p : G.Production R), 0 ≤ P R p)
    (t : ℝ) (R : V) (p : G.Production R) :
    expTable (faceTable P t) R p ≤ P R p + Real.exp t := by
  rw [expTable_faceTable_apply]
  split_ifs
  · linarith [Real.exp_pos t]
  · linarith [hP0 R p]

/-- Face tables increase with the depth. -/
theorem faceTable_mono (P : G.ProdFun) {t t' : ℝ} (h : t ≤ t') : faceTable P t ≤ faceTable P t' :=
  fun R p => by
    unfold faceTable
    split_ifs
    · exact le_rfl
    · exact h

variable [DecidableEq V]

/-- **Deep face tables are interior**: for proper subcritical rows `P`, every face table at a
depth below some `t₁` lies in the interior of `D_s`. -/
theorem exists_faceTable_mem_interior {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) :
    ∃ t₁ : ℝ, ∀ t ≤ t₁, faceTable P t ∈ interior (natDomain s) := by
  obtain ⟨y, hy, hfin⟩ := exists_sizeTransform_ne_top_of_isSubcriticalLaw hP hsub
  have hy0 : 0 < y := by linarith
  set w : ∀ T : V, G.Production T → ℝ≥0∞ := fun T p => ENNReal.ofReal (y * P T p) with hwdef
  have hw : ∀ T p, w T p ≠ ⊤ := fun _ _ => ENNReal.ofReal_ne_top
  have hwfin : ∀ S, TreeSystem.treeTotal w S ≠ ⊤ := fun S => by
    rw [hwdef, ← TreeSystem.sizeTransform_eq_treeTotal P hP.1 hy0.le]
    exact hfin S
  set b : V → ℝ := fun S => (TreeSystem.treeTotal w S).toReal with hbdef
  have hwreal : (fun T (p : G.Production T) => (w T p).toReal) = fun T p => y * P T p := by
    funext T p
    exact ENNReal.toReal_ofReal (mul_nonneg hy0.le (hP.1 T p))
  have hbfix : ∀ R, weightedTreeOp G (fun T p => y * P T p) b R = b R := fun R => by
    rw [← hwreal]
    exact TreeSystem.weightedTreeOp_toReal_treeTotal w hw hwfin R
  have hb1 : ∀ S, 1 ≤ b S := by
    intro S
    have h1 : TreeSystem.treeTotal (fun T p => ENNReal.ofReal (P T p)) S = 1 := by
      rw [← TreeSystem.tsum_ofReal_prob_eq_treeTotal P hP.1]
      exact tsum_ofReal_prob_eq_one hP hsub S
    have h2 : TreeSystem.treeTotal (fun T p => ENNReal.ofReal (P T p)) S ≤ TreeSystem.treeTotal w S
        :=
      TreeSystem.treeTotal_mono (fun T p => ENNReal.ofReal_le_ofReal
        (le_mul_of_one_le_left (hP.1 T p) hy.le)) S
    rw [h1] at h2
    have h3 := ENNReal.toReal_mono (hwfin S) h2
    simpa using h3
  have hb0 : ∀ S, 0 ≤ b S := fun S => zero_le_one.trans (hb1 S)
  have hprod0 : ∀ R (p : G.Production R), 0 ≤ ∏ S, b S ^ G.mult R p S := fun R p =>
    Finset.prod_nonneg fun S _ => pow_nonneg (hb0 S) _
  set K : ℝ := ∑ R, ∑ p : G.Production R, ∏ S, b S ^ G.mult R p S with hKdef
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => hprod0 R p
  have hKle : ∀ R, ∑ p : G.Production R, ∏ S, b S ^ G.mult R p S ≤ K := fun R =>
    Finset.single_le_sum (f := fun R => ∑ p : G.Production R, ∏ S, b S ^ G.mult R p S)
      (fun R _ => Finset.sum_nonneg fun p _ => hprod0 R p) (Finset.mem_univ R)
  set x : ℝ := (1 + y) / 2 with hxdef
  have hx1 : 1 < x := by rw [hxdef]; linarith
  have hxy : x < y := by rw [hxdef]; linarith
  have hx0 : 0 < x := by linarith
  have hgap : 0 < 1 - x / y := by
    rw [sub_pos, div_lt_one hy0]
    exact hxy
  set ε : ℝ := (1 - x / y) / (x * (K + 1)) with hεdef
  have hε : 0 < ε := div_pos hgap (mul_pos hx0 (by linarith))
  have hεK : x * ε * K ≤ 1 - x / y := by
    rw [hεdef, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx0 (by linarith))]
    nlinarith
  refine ⟨Real.log ε, fun t ht => ?_⟩
  have het : Real.exp t ≤ ε := by
    rw [← Real.exp_log hε]
    exact Real.exp_le_exp.2 ht
  rw [mem_interior_natDomain_iff]
  refine ⟨Real.log x, Real.log_pos hx1, ?_⟩
  rw [mem_natDomain, treeTotal_add_smul_one, Real.exp_log hx0,
    TreeSystem.sizeTransform_eq_treeTotal _ (fun T p => (expTable_pos _ T p).le) hx0.le]
  refine TreeSystem.treeTotal_ne_top_of_postfixed _ (fun _ _ => ENNReal.ofReal_ne_top) hb0
    (fun R => ?_) s
  have hre : (fun T (p : G.Production T) =>
      (ENNReal.ofReal (x * expTable (faceTable P t) T p)).toReal) =
      fun T p => x * expTable (faceTable P t) T p := by
    funext T p
    exact ENNReal.toReal_ofReal (mul_nonneg hx0.le (expTable_pos _ T p).le)
  rw [hre]
  have hfixR := hbfix R
  rw [weightedTreeOp_apply _ _ _] at hfixR ⊢
  calc ∑ p, x * expTable (faceTable P t) R p * ∏ S, b S ^ G.mult R p S
      ≤ ∑ p, (x / y * (y * P R p * ∏ S, b S ^ G.mult R p S) +
          x * ε * ∏ S, b S ^ G.mult R p S) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have he := (expTable_faceTable_le hP.1 t R p).trans (by linarith : P R p + Real.exp t ≤
          P R p + ε)
        have hxy' : x / y * (y * P R p) = x * P R p := by field_simp
        calc x * expTable (faceTable P t) R p * ∏ S, b S ^ G.mult R p S
            ≤ x * (P R p + ε) * ∏ S, b S ^ G.mult R p S := by
              gcongr
          _ = x / y * (y * P R p * ∏ S, b S ^ G.mult R p S) +
              x * ε * ∏ S, b S ^ G.mult R p S := by
              rw [← mul_assoc, hxy']
              ring
    _ = x / y * b R + x * ε * ∑ p, ∏ S, b S ^ G.mult R p S := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfixR]
    _ ≤ x / y * b R + x * ε * K := by
        have := hKle R
        gcongr
    _ ≤ x / y * b R + (1 - x / y) * b R := by
        have := hb1 R
        nlinarith
    _ = b R := by ring

/-- **The named law of a deep face table tends to the rows**: for proper subcritical rows `P`,
the law named from `s` by the face table at depth `t` tends to the derivation law of `P` as
`t → −∞`, derivation by derivation. -/
theorem tendsto_logLinearLaw_faceTable {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) (s : V) (τ : G.Derivation s) :
    Tendsto (fun t => logLinearLaw (faceTable P t) s τ) atBot (𝓝 (τ.prob P)) := by
  obtain ⟨t₁, ht₁⟩ := exists_faceTable_mem_interior hP hsub s
  have hnum : ∀ σ : G.Derivation s,
      Tendsto (fun t => Real.exp (σ.pathStat (faceTable P t))) atBot (𝓝 (σ.prob P)) := by
    intro σ
    simp only [← prob_expTable, Derivation.prob_eq_prod_pow_useCount]
    refine tendsto_finsetProd _ fun T _ => tendsto_finsetProd _ fun p _ => Tendsto.pow ?_ _
    simp only [expTable_faceTable_apply]
    by_cases hp : 0 < P T p
    · simp only [hp, if_true]
      exact tendsto_const_nhds
    · simp only [hp, if_false]
      rw [le_antisymm (not_lt.1 hp) (hP.1 T p)]
      exact Real.tendsto_exp_atBot
  have hden : Tendsto (fun t => (treeTotal (faceTable P t) s).toReal) atBot (𝓝 1) := by
    simp only [toReal_treeTotal]
    rw [← tsum_prob_eq_one hP hsub s]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun σ => Real.exp (σ.pathStat (faceTable P t₁))) ?_ hnum ?_
    · exact (treeTotal_ne_top_iff_summable _ s).1 (interior_subset (ht₁ t₁ le_rfl))
    · refine Filter.eventually_atBot.2 ⟨t₁, fun t ht σ => ?_⟩
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (pathStat_mono (faceTable_mono P ht) σ)
  have h := (hnum τ).div hden one_ne_zero
  rw [div_one] at h
  exact h

/-- **A face at `−∞`.** For proper subcritical rows `P` (for instance rows that price an admissible
mask and are proper and subcritical on the whole skeleton), the table equal to `log P` on the
productions `P` uses and to `t` on the others lies eventually in the interior of `D_s` as
`t → −∞`, and the law it names from `s` tends to the derivation law of `P`, derivation by
derivation. -/
theorem faceTable_limit (G : Skeleton V) (s : V) (P : G.ProdFun) (hP : G.IsProperLaw P)
    (hsub : G.IsSubcriticalLaw P) :
    (∀ᶠ t in atBot, (fun R p => if 0 < P R p then Real.log (P R p) else t : G.ProdFun) ∈
      interior (natDomain s)) ∧
    ∀ τ : G.Derivation s, Tendsto
      (fun t : ℝ => logLinearLaw (G := G) (fun R p => if 0 < P R p then Real.log (P R p) else t)
        s τ) atBot (𝓝 (τ.prob P)) := by
  obtain ⟨t₁, ht₁⟩ := exists_faceTable_mem_interior hP hsub s
  exact ⟨Filter.eventually_atBot.2 ⟨t₁, ht₁⟩, tendsto_logLinearLaw_faceTable hP hsub s⟩

end NaturalDomain

end PricedGrammars
