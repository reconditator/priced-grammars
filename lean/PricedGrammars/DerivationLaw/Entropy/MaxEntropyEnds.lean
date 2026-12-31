/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import PricedGrammars.DerivationLaw.Census.ChargeCensusWall
import PricedGrammars.DerivationLaw.Census.CheapestDerivations

/-!
# The two ends of the maximum-entropy family

At an admissible grammar and a positive charge `γ`, the maximum-entropy rows
`Skeleton.maxEntropyRows γ θ` give a derivation `τ` from `s` the likelihood
`e^{−θΓ_γ(τ)}/Σ_σ e^{−θΓ_γ(σ)}`. Dividing numerator and denominator by `e^{−θΓ_min}` leaves
`e^{−θ(Γ_γ(τ) − Γ_min)}`, which tends to one at a cheapest derivation and to zero at every other as
`θ → ∞`; the denominator converges by dominated convergence to the number of cheapest derivations.
On a finite derivation set the same argument at the greatest accumulated charge gives the limit as
`θ → −∞`.

## Main results

* `Skeleton.tendsto_prob_maxEntropyRows_atTop` — as `θ → ∞`, the likelihood of every derivation
  tends to its likelihood under the uniform law on the cheapest derivations from `s`.
* `Skeleton.tendsto_prob_maxEntropyRows_atBot` — when the derivations from `s` are finitely many, as
  `θ → −∞` it tends to its likelihood under the uniform law on the dearest derivations.

## Modeling decisions

* The limits are pointwise on derivations; the limit laws are probability laws
  (`Skeleton.hasSum_uniform_cheapest`, `Skeleton.hasSum_uniform_dearest`).
* The least accumulated charge is `Skeleton.minDerivationCharge γ s`; the greatest is the supremum
  over the finite set of derivations.

## Scope

An admissible grammar at a positive charge. No rate is given; convergence in total variation is not
stated, and nothing is said of the rows at the limits.

## Tags

maximum entropy, limit, cheapest derivations, uniform law
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace Skeleton

/-- **As `θ → ∞` the maximum-entropy law tends to the uniform law on the cheapest derivations**,
derivation by derivation. Here `G` is admissible from `s` at the charge `γ`. -/
theorem tendsto_prob_maxEntropyRows_atTop {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (τ : G.Derivation s) :
    Tendsto (fun θ : ℝ => τ.prob (G.maxEntropyRows γ θ)) atTop
      (𝓝 (if τ.pathStat γ = G.minDerivationCharge γ s then
        1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = G.minDerivationCharge γ s} : ℝ)
        else 0)) := by
  classical
  set m := G.minDerivationCharge γ s with hmdef
  set N : ℝ := (Nat.card {σ : G.Derivation s // σ.pathStat γ = m} : ℝ) with hN
  have hm : ∀ σ : G.Derivation s, m ≤ σ.pathStat γ := fun σ =>
    minDerivationCharge_le G (fun T q => (hadm.charge_pos T q).le) σ
  have hu := (hasSum_uniform_cheapest hadm.productive hadm.charge_pos s).1
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 : (fun σ : G.Derivation s => if σ.pathStat γ = m then 1 / N else 0) = 0 := by
      funext σ; simp [h0]
    have h2 := hu
    change HasSum (fun σ : G.Derivation s => if σ.pathStat γ = m then 1 / N else 0) 1 at h2
    rw [h1] at h2
    exact one_ne_zero (h2.unique hasSum_zero)
  have hg : HasSum (fun σ : G.Derivation s => if σ.pathStat γ = m then (1 : ℝ) else 0) N := by
    have h2 := hu.mul_left N
    rw [mul_one] at h2
    change HasSum (fun σ : G.Derivation s => N * (if σ.pathStat γ = m then 1 / N else 0)) N at h2
    have h3 : (fun σ : G.Derivation s => N * (if σ.pathStat γ = m then 1 / N else 0))
        = fun σ => if σ.pathStat γ = m then (1 : ℝ) else 0 := by
      funext σ
      split_ifs
      · exact mul_one_div_cancel hN0
      · exact mul_zero N
    rwa [h3] at h2
  obtain ⟨θ₁, -, hθ₁⟩ := exists_chargeCensus_ne_top hadm.charge_pos s
  have hwall : ∀ θ, θ₁ < θ → G.chargeCensusWall γ s < (θ : EReal) := fun θ hθ =>
    chargeCensusWall_lt_iff.2 ⟨θ₁, hθ, hθ₁⟩
  have hS := summable_of_chargeCensus_ne_top hθ₁
  have hlim : ∀ σ : G.Derivation s, Tendsto (fun θ => Real.exp (-(θ * (σ.pathStat γ - m)))) atTop
      (𝓝 (if σ.pathStat γ = m then (1 : ℝ) else 0)) := by
    intro σ
    by_cases h : σ.pathStat γ = m
    · simp [h]
    · simp only [h, if_false]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (sub_pos.2 (lt_of_le_of_ne (hm σ) (Ne.symm h))))
  have hZ : Tendsto (fun θ => ∑' σ : G.Derivation s, Real.exp (-(θ * (σ.pathStat γ - m)))) atTop
      (𝓝 N) := by
    rw [← hg.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun σ : G.Derivation s => Real.exp (θ₁ * m) * Real.exp (-(θ₁ * σ.pathStat γ)))
      (hS.mul_left _) hlim ?_
    filter_upwards [eventually_ge_atTop θ₁] with θ hθ σ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [hm σ])
  have hq := (hlim τ).div hZ hN0
  have he : (if τ.pathStat γ = m then (1 : ℝ) else 0) / N
      = if τ.pathStat γ = m then 1 / N else 0 := by split_ifs <;> simp
  rw [he] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop θ₁] with θ hθ
  rw [prob_maxEntropyRows_eq_expSum hadm (chargeCensus_ne_top_of_wall_lt hadm (hwall θ hθ) s) τ]
  have hs : ∀ σ : G.Derivation s, Real.exp (-(θ * (σ.pathStat γ - m)))
      = Real.exp (θ * m) * Real.exp (-(θ * σ.pathStat γ)) := fun σ => by
    rw [← Real.exp_add]; ring_nf
  simp only [Pi.div_apply, hs, tsum_mul_left, InformationTheory.expSum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- **As `θ → −∞` the maximum-entropy law tends to the uniform law on the dearest derivations**,
when the start has finitely many derivations. Here `G` is admissible from `s` at the charge `γ`. -/
theorem tendsto_prob_maxEntropyRows_atBot {V : Type*} [Fintype V] (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) [Finite (G.Derivation s)]
    (τ : G.Derivation s) :
    Tendsto (fun θ : ℝ => τ.prob (G.maxEntropyRows γ θ)) atBot
      (𝓝 (if τ.pathStat γ = ⨆ σ : G.Derivation s, σ.pathStat γ then
        1 / (Nat.card {σ : G.Derivation s // σ.pathStat γ = ⨆ σ' : G.Derivation s, σ'.pathStat γ}
          : ℝ) else 0)) := by
  classical
  have := Fintype.ofFinite (G.Derivation s)
  set M := ⨆ σ : G.Derivation s, σ.pathStat γ with hMdef
  set N : ℝ := (Nat.card {σ : G.Derivation s // σ.pathStat γ = M} : ℝ) with hN
  have hM : ∀ σ : G.Derivation s, σ.pathStat γ ≤ M := fun σ =>
    le_ciSup (Set.finite_range _).bddAbove σ
  have hu := (hasSum_uniform_dearest hadm.productive γ s).1
  have hN0 : N ≠ 0 := by
    intro h0
    have h1 : (fun σ : G.Derivation s => if σ.pathStat γ = M then 1 / N else 0) = 0 := by
      funext σ; simp [h0]
    have h2 := hu
    change HasSum (fun σ : G.Derivation s => if σ.pathStat γ = M then 1 / N else 0) 1 at h2
    rw [h1] at h2
    exact one_ne_zero (h2.unique hasSum_zero)
  have hg : ∑ σ : G.Derivation s, (if σ.pathStat γ = M then (1 : ℝ) else 0) = N := by
    have h2 := (hu.mul_left N).tsum_eq
    rw [mul_one, tsum_fintype] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change _ = N * (if σ.pathStat γ = M then 1 / N else 0)
    split_ifs
    · exact (mul_one_div_cancel hN0).symm
    · exact (mul_zero N).symm
  have hlim : ∀ σ : G.Derivation s, Tendsto (fun θ => Real.exp (θ * (M - σ.pathStat γ))) atBot
      (𝓝 (if σ.pathStat γ = M then (1 : ℝ) else 0)) := by
    intro σ
    by_cases h : σ.pathStat γ = M
    · simp [h]
    · simp only [h, if_false]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.atBot_mul_const (sub_pos.2 (lt_of_le_of_ne (hM σ) h)))
  have hZ : Tendsto (fun θ => ∑ σ : G.Derivation s, Real.exp (θ * (M - σ.pathStat γ))) atBot
      (𝓝 N) := by
    rw [← hg]
    exact tendsto_finsetSum _ fun σ _ => hlim σ
  have hq := (hlim τ).div hZ hN0
  have he : (if τ.pathStat γ = M then (1 : ℝ) else 0) / N
      = if τ.pathStat γ = M then 1 / N else 0 := by split_ifs <;> simp
  rw [he] at hq
  refine hq.congr fun θ => ?_
  have hfin : G.chargeCensus γ θ s ≠ ⊤ := by
    have hbot := chargeCensusWall_eq_bot_of_finite γ (s := s) ‹Finite _›
    exact chargeCensus_ne_top_of_wall_lt hadm (by rw [hbot]; exact EReal.bot_lt_coe θ) s
  rw [prob_maxEntropyRows_eq_expSum hadm hfin τ]
  have hs : ∀ σ : G.Derivation s, Real.exp (θ * (M - σ.pathStat γ))
      = Real.exp (θ * M) * Real.exp (-(θ * σ.pathStat γ)) := fun σ => by
    rw [← Real.exp_add]; ring_nf
  simp only [Pi.div_apply, hs, ← Finset.mul_sum, InformationTheory.expSum, tsum_fintype]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end Skeleton

end PricedGrammars
