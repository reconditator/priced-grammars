/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.CountableGibbsMean
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import PricedGrammars.Classical.InformationTheory.Gibbs
import PricedGrammars.DerivationLaw.Census.ChargeCensusWall
import PricedGrammars.DerivationLaw.Census.CheapestDerivations
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Moments.DerivationStatisticBounds
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius

/-!
# Maximum entropy at a fixed expected charge

At an admissible grammar (`Skeleton.IsAdmissibleGrammar s γ`) and a positive charge `γ`, the
maximum-entropy rows `Q_θ = Skeleton.maxEntropyRows γ θ` give a derivation `τ` from `s` the
likelihood `e^{−θΓ_γ(τ)}/Z^γ_θ(s)` at every `θ` above the abscissa of convergence `θ_γ` of the
charge census (`Skeleton.chargeCensusWall`, the infimum of the `θ` at which the census from `s` is
finite). Among all laws on the derivations from `s` with a prescribed expected charge
`c`, the law of greatest entropy exists, is unique, and is the law of `Q_θ` at the unique `θ` whose
expected charge is `c`, whenever `Γ_min(s) < c < sup Γ_γ`. The rows `Q_θ` are a proper,
strictly positive, subcritical law, so they are the pricing output of exactly one share vector at
every positive charge, on the grammar and on its cut; at `γ` itself their expected charges are the
negated derivatives of the log-census, and their shares are read off by the chart.

## Main results

* `Skeleton.maxEntropy_gibbs` — above `θ_γ`, at an expected charge `c`: the
  law of `Q_θ` is a law of entropy `θc + ln Z^γ_θ(s)`, and every law of expected
  charge `c` has finite entropy at most that, with equality exactly at the law of `Q_θ`.
* `Skeleton.summable_prob_maxEntropyRows_mul_pathStat`,
  `Skeleton.continuousOn_maxEntropy_expectedCharge`,
  `Skeleton.strictAntiOn_maxEntropy_expectedCharge`,
  `Skeleton.tendsto_maxEntropy_expectedCharge_atTop`,
  `Skeleton.exists_tendsto_maxEntropy_expectedCharge_nhdsGT` — the expected
  charge `c(θ)` of `Q_θ`: finite above `θ_γ`, continuous there, strictly decreasing unless the
  accumulated charge is constant on the derivations, tending to `Γ_min(s)` at `∞` and, on an
  infinite derivation set, to `∞` as `θ` falls to `θ_γ`, which is then real.
* `Skeleton.maxEntropy_existsUnique` — for `Γ_min(s) < c < sup Γ_γ`, exactly one `θ` above
  `θ_γ` has expected charge `c`, and the Gibbs clauses at it.
* `Skeleton.isProperLaw_maxEntropyRows`, `Skeleton.isPositiveLaw_maxEntropyRows`,
  `Skeleton.isSubcriticalLaw_maxEntropyRows`,
  `Skeleton.existsUnique_cutGraph_chart_eq_maxEntropyRows`, `Skeleton.hasDerivAt_log_chargeCensus`,
  `Skeleton.chartInv_maxEntropyRows` — above `θ_γ` the rows `Q_θ` are proper, strictly positive and
  subcritical, so chart-defined at every positive charge on the grammar
  (`Skeleton.existsUnique_chart_eq_of_isSubcriticalLaw`) and on the cut; its expected charges at `γ`
  are `−∂_θ ln Z^γ_θ(R)`, and its shares at `γ` are `n_R·Q_θ(p|R)·(γ(p) + Σ_S c_p(S)·Γ̄(S))/Γ̄(R)`,
  with `Γ̄` those expected charges.
* `Skeleton.exists_lt_pathStat_of_infinite`,
  `Skeleton.exists_hasSum_maxEntropy_expectedCharge_eq` — on an infinite derivation set the
  accumulated charge is unbounded and every `c > Γ_min(s)` is attained above `θ_γ` (the law at a
  real `θ_γ` with finite census, critical and refused by the chart, is
  `Skeleton.maxEntropyRows_wall_critical` and its companions; `θ_γ` is zero exactly on a
  rigid reach, `Skeleton.chargeCensusWall_eq_zero_iff`).
* `Skeleton.prob_maxEntropyRows_zero_eq_inv_card` — on a finite derivation set `θ = 0` gives
  the uniform law (`θ_γ` is `⊥`, `Skeleton.chargeCensusWall_eq_bot_of_finite`).
* `Skeleton.existsUnique_chart_eq_maxEntropyRows` — above `θ_γ` the maximum-entropy rows have
  exactly one share vector at every positive charge.

## Modeling decisions

* **Laws on derivations are real functions** `q ≥ 0` with `HasSum q 1`; expected
  charges are `HasSum`s, entropies `tsum`s of `Real.negMulLog` carried with their summability.
* **The law of `Q_θ`** is `τ ↦ τ.prob (G.maxEntropyRows γ θ)`; the census is read in `ℝ` through
  `ENNReal.toReal`, which is its value above `θ_γ`.
* **No law is edited.** `Q_θ` is the named law of the weights `e^{−θγ}`
  (weights in the weighted-grammar sense); the object a pricing installs for it is the share vector
  `chartInv γ Q_θ`, the share vector the chart reads off `Q_θ` at `γ`, which the chart prices
  back to `Q_θ`.
* **Admissibility.** The hypothesis on the grammar is `G.IsAdmissibleGrammar s γ`; `θ > θ_γ`
  supplies a census finite at `s`.

## Scope

Everything is read from a start `s` at which the grammar is preconditioned; a reach-local form
(without `IsPreconditioned s`) is not stated. The expected-charge map is shown continuous and
strictly monotone, not analytic; no second derivative is computed. At a real `θ_γ` with an infinite
census there nothing beyond the divergence of the expected charge is claimed.

## Tags

maximum entropy, exponential family, charge census, abscissa of convergence, share vector, chart
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter

namespace PricedGrammars

open DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The set of real parameters above `θ_γ` is open. -/
theorem isOpen_setOf_chargeCensusWall_lt (γ : G.ProdFun) (s : V) :
    IsOpen {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)} :=
  isOpen_Ioi.preimage continuous_coe_real_ereal

/-- **The Gibbs clauses of the maximum-entropy law**, at an admissible grammar, above `θ_γ` and at
its expected charge `c`: its likelihoods are nonnegative, sum to one, and have entropy
`θc + ln Z^γ_θ(s)`; every law of expected charge `c` has a summable entropy series of sum at most
`θc + ln Z^γ_θ(s)`, with equality exactly at the law of `Q_θ`. -/
theorem maxEntropy_gibbs {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {θ c : ℝ}
    (hθ : G.chargeCensusWall γ s < (θ : EReal))
    (hc : HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c) :
    (∀ τ : G.Derivation s, 0 ≤ τ.prob (G.maxEntropyRows γ θ)) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ)) 1 ∧
      HasSum (fun τ : G.Derivation s => Real.negMulLog (τ.prob (G.maxEntropyRows γ θ)))
        (θ * c + Real.log (G.chargeCensus γ θ s).toReal) ∧
      ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
        HasSum (fun τ => q τ * τ.pathStat γ) c →
        Summable (fun τ => Real.negMulLog (q τ)) ∧
        ∑' τ, Real.negMulLog (q τ) ≤ θ * c + Real.log (G.chargeCensus γ θ s).toReal ∧
        (∑' τ, Real.negMulLog (q τ) = θ * c + Real.log (G.chargeCensus γ θ s).toReal ↔
          ∀ τ, q τ = τ.prob (G.maxEntropyRows γ θ)) := by
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  have hsum := summable_of_chargeCensus_ne_top hZ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  have hprob := fun τ : G.Derivation s => prob_maxEntropyRows_eq_expSum hadm hZ τ
  simp only [hprob, toReal_chargeCensus] at hc ⊢
  refine ⟨fun τ => (Real.exp_neg_mul_div_tsum_pos hsum τ).le, Real.hasSum_exp_neg_mul_div_tsum hsum,
    Real.hasSum_negMulLog_exp_neg_mul_div_tsum hsum hc, fun q hq0 hq hqc =>
      ⟨Real.summable_negMulLog_of_summable_exp_neg_mul hsum hq0 hq hqc,
        Real.tsum_negMulLog_le_mul_add_log_tsum_exp hsum hq0 hq hqc,
        (Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff hsum hq0 hq hqc).trans funext_iff⟩⟩

/-- **The expected charge of the maximum-entropy rows is the exponential-family mean**: above `θ_γ`,
`Γ̄^γ_{Q_θ}(R)` is the mean of the exponential family from `R`. Here `G` is admissible from `s` at
the charge `γ` and `G.maxEntropyRows γ θ` is proper and subcritical. -/
theorem expectedCharge_maxEntropyRows [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal))
    (hP : G.IsProperLaw (G.maxEntropyRows γ θ)) (hsub : G.IsSubcriticalLaw (G.maxEntropyRows γ θ))
    (R : V) :
    G.expectedCharge γ (G.maxEntropyRows γ θ) R =
      InformationTheory.expMean (fun τ : G.Derivation R => τ.pathStat γ) θ := by
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  have hγ0 : ∀ T (q : G.Production T), 0 ≤ γ T q := fun T q => (hadm.charge_pos T q).le
  obtain ⟨θ₀, hlt, hsum⟩ := exists_lt_summable_of_wall_lt hadm hθ
  have hN := InformationTheory.summable_mul_exp (fun τ : G.Derivation R =>
    pathStat_nonneg_of_pos hadm.charge_pos τ) (hsum R) hlt
  have hmean := InformationTheory.hasSum_expMean hN
  rw [← tsum_prob_maxEntropyRows_mul hadm hZ R] at hmean ⊢
  simp only [← prob_maxEntropyRows_eq_expSum hadm hZ] at hmean
  have hl := lintegral_accumulatedCharge_eq_expectedCharge G hγ0 hP hsub R
  rw [MeasureTheory.lintegral_countable'] at hl
  simp_rw [RootConditioning.derivationMeasure_singleton G hP hsub,
    accumulatedCharge_eq_ofReal_pathStat G hγ0] at hl
  have hq0 : ∀ τ : G.Derivation R, 0 ≤ τ.prob (G.maxEntropyRows γ θ) := fun τ => by
    rw [prob_maxEntropyRows_eq_expSum hadm hZ]
    exact div_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hterm : ∀ τ : G.Derivation R, ENNReal.ofReal (τ.pathStat γ) *
      ENNReal.ofReal (τ.prob (G.maxEntropyRows γ θ)) =
      ENNReal.ofReal (τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) := fun τ => by
    rw [← ENNReal.ofReal_mul (pathStat_nonneg_of_pos hadm.charge_pos τ), mul_comm]
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun τ => mul_nonneg (hq0 τ) (pathStat_nonneg_of_pos hadm.charge_pos τ))
    hmean.summable] at hl
  have hW0 := ChargedChartBijection.expectedCharge_nonneg (fun R p =>
      hadm.charge_pos R p) hP.1 R
  exact ((ENNReal.ofReal_eq_ofReal_iff hW0
    (tsum_nonneg fun τ => mul_nonneg (hq0 τ) (pathStat_nonneg_of_pos hadm.charge_pos τ))).1
    hl.symm)

/-- **The expected charge of the maximum-entropy law is finite above `θ_γ`**, at an
admissible grammar. -/
theorem summable_prob_maxEntropyRows_mul_pathStat {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (θ : ℝ)
    (hθ : G.chargeCensusWall γ s < (θ : EReal)) :
    Summable (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) := by
  set Γ : G.Derivation s → ℝ := fun τ => τ.pathStat γ with hΓdef
  have hΓ : ∀ τ, 0 ≤ Γ τ := fun τ => pathStat_nonneg_of_pos hadm.charge_pos τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  -- above `θ_γ` the expected charge is the exponential-family mean
  have hfeq : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → f θ = InformationTheory.expMean Γ θ :=
    fun θ hθ => tsum_prob_maxEntropyRows_mul hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s) s
  have hmargin : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      ∃ θ₀ : ℝ, θ₀ < θ ∧ Summable fun τ => Real.exp (-(θ₀ * Γ τ)) := fun θ hθ => by
    obtain ⟨θ₀, hlt, h⟩ := exists_lt_summable_of_wall_lt hadm hθ
    exact ⟨θ₀, hlt, h s⟩
  have hU := isOpen_setOf_chargeCensusWall_lt γ s
  have hcont : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → ContinuousAt f θ := fun θ hθ => by
    obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
    refine (InformationTheory.continuousAt_expMean hΓ h₀ hlt).congr ?_
    filter_upwards [hU.mem_nhds hθ] with θ' hθ' using (hfeq θ' hθ').symm
  obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  have := (InformationTheory.hasSum_expMean (InformationTheory.summable_mul_exp hΓ h₀
      hlt)).summable
  simpa only [prob_maxEntropyRows_eq_expSum hadm hZ] using this

/-- **The expected charge of the maximum-entropy law is continuous above `θ_γ`**, at
an admissible grammar. -/
theorem continuousOn_maxEntropy_expectedCharge {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) :
    ContinuousOn (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
      {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)} := by
  set Γ : G.Derivation s → ℝ := fun τ => τ.pathStat γ with hΓdef
  have hΓ : ∀ τ, 0 ≤ Γ τ := fun τ => pathStat_nonneg_of_pos hadm.charge_pos τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  -- above `θ_γ` the expected charge is the exponential-family mean
  have hfeq : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → f θ = InformationTheory.expMean Γ θ :=
    fun θ hθ => tsum_prob_maxEntropyRows_mul hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s) s
  have hmargin : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      ∃ θ₀ : ℝ, θ₀ < θ ∧ Summable fun τ => Real.exp (-(θ₀ * Γ τ)) := fun θ hθ => by
    obtain ⟨θ₀, hlt, h⟩ := exists_lt_summable_of_wall_lt hadm hθ
    exact ⟨θ₀, hlt, h s⟩
  have hU := isOpen_setOf_chargeCensusWall_lt γ s
  have hcont : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → ContinuousAt f θ := fun θ hθ => by
    obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
    refine (InformationTheory.continuousAt_expMean hΓ h₀ hlt).congr ?_
    filter_upwards [hU.mem_nhds hθ] with θ' hθ' using (hfeq θ' hθ').symm
  exact fun θ hθ => (hcont θ hθ).continuousWithinAt

/-- **The expected charge of the maximum-entropy law is strictly decreasing above
`θ_γ`** unless the accumulated charge is constant on the derivations from `s`, at an admissible
grammar. -/
theorem strictAntiOn_maxEntropy_expectedCharge {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    (h : ∃ τ τ' : G.Derivation s, τ.pathStat γ ≠ τ'.pathStat γ) :
    StrictAntiOn (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
      {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)} := by
  set Γ : G.Derivation s → ℝ := fun τ => τ.pathStat γ with hΓdef
  have hΓ : ∀ τ, 0 ≤ Γ τ := fun τ => pathStat_nonneg_of_pos hadm.charge_pos τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  -- above `θ_γ` the expected charge is the exponential-family mean
  have hfeq : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → f θ = InformationTheory.expMean Γ θ :=
    fun θ hθ => tsum_prob_maxEntropyRows_mul hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s) s
  have hmargin : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      ∃ θ₀ : ℝ, θ₀ < θ ∧ Summable fun τ => Real.exp (-(θ₀ * Γ τ)) := fun θ hθ => by
    obtain ⟨θ₀, hlt, h⟩ := exists_lt_summable_of_wall_lt hadm hθ
    exact ⟨θ₀, hlt, h s⟩
  have hU := isOpen_setOf_chargeCensusWall_lt γ s
  have hcont : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → ContinuousAt f θ := fun θ hθ => by
    obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
    refine (InformationTheory.continuousAt_expMean hΓ h₀ hlt).congr ?_
    filter_upwards [hU.mem_nhds hθ] with θ' hθ' using (hfeq θ' hθ').symm
  revert h
  rintro ⟨τ, τ', hne⟩ θa hθa θb hθb hab
  obtain ⟨θ₀, hlt, h₀⟩ := hmargin θa hθa
  rw [hfeq θa hθa, hfeq θb hθb]
  exact (InformationTheory.expMean_anti hΓ h₀ hlt hab).2 ⟨τ, τ', hne⟩

/-- **The expected charge of the maximum-entropy law tends to `Γ_min(s)` as `θ → ∞`**,
at an admissible grammar. -/
theorem tendsto_maxEntropy_expectedCharge_atTop {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) :
    Tendsto (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
      atTop (𝓝 (G.minDerivationCharge γ s)) := by
  set Γ : G.Derivation s → ℝ := fun τ => τ.pathStat γ with hΓdef
  have hΓ : ∀ τ, 0 ≤ Γ τ := fun τ => pathStat_nonneg_of_pos hadm.charge_pos τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  -- above `θ_γ` the expected charge is the exponential-family mean
  have hfeq : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → f θ = InformationTheory.expMean Γ θ :=
    fun θ hθ => tsum_prob_maxEntropyRows_mul hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s) s
  have hmargin : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      ∃ θ₀ : ℝ, θ₀ < θ ∧ Summable fun τ => Real.exp (-(θ₀ * Γ τ)) := fun θ hθ => by
    obtain ⟨θ₀, hlt, h⟩ := exists_lt_summable_of_wall_lt hadm hθ
    exact ⟨θ₀, hlt, h s⟩
  have hU := isOpen_setOf_chargeCensusWall_lt γ s
  have hcont : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → ContinuousAt f θ := fun θ hθ => by
    obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
    refine (InformationTheory.continuousAt_expMean hΓ h₀ hlt).congr ?_
    filter_upwards [hU.mem_nhds hθ] with θ' hθ' using (hfeq θ' hθ').symm
  obtain ⟨θ₁, -, hθ₁⟩ := exists_chargeCensus_ne_top hadm.charge_pos s
  have hwall₁ : ∀ θ, θ₁ < θ → G.chargeCensusWall γ s < (θ : EReal) := fun θ hθ =>
    chargeCensusWall_lt_iff.2 ⟨θ₁, hθ, hθ₁⟩
  obtain ⟨τm, hτm⟩ := exists_pathStat_eq_minDerivationCharge hadm.productive hadm.charge_pos s
  have hlim := InformationTheory.tendsto_expMean_atTop hΓ (summable_of_chargeCensus_ne_top hθ₁)
    (m := G.minDerivationCharge γ s)
    (fun τ => minDerivationCharge_le G (fun T q => (hadm.charge_pos T q).le) τ) ⟨τm, hτm⟩
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop θ₁] with θ hθ using (hfeq θ (hwall₁ θ hθ)).symm

/-- **On an infinite derivation set the expected charge diverges at `θ_γ`**: at an
admissible grammar with infinitely many derivations from `s`, `θ_γ` is a real `t` and the
expected charge of the maximum-entropy law tends to `∞` as `θ ↓ t`. -/
theorem exists_tendsto_maxEntropy_expectedCharge_nhdsGT {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    (hinf : Infinite (G.Derivation s)) :
    ∃ t : ℝ, G.chargeCensusWall γ s = (t : EReal) ∧
      Tendsto (fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
        (𝓝[>] t) atTop := by
  set Γ : G.Derivation s → ℝ := fun τ => τ.pathStat γ with hΓdef
  have hΓ : ∀ τ, 0 ≤ Γ τ := fun τ => pathStat_nonneg_of_pos hadm.charge_pos τ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  -- above `θ_γ` the expected charge is the exponential-family mean
  have hfeq : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → f θ = InformationTheory.expMean Γ θ :=
    fun θ hθ => tsum_prob_maxEntropyRows_mul hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s) s
  have hmargin : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      ∃ θ₀ : ℝ, θ₀ < θ ∧ Summable fun τ => Real.exp (-(θ₀ * Γ τ)) := fun θ hθ => by
    obtain ⟨θ₀, hlt, h⟩ := exists_lt_summable_of_wall_lt hadm hθ
    exact ⟨θ₀, hlt, h s⟩
  have hU := isOpen_setOf_chargeCensusWall_lt γ s
  have hcont : ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) → ContinuousAt f θ := fun θ hθ => by
    obtain ⟨θ₀, hlt, h₀⟩ := hmargin θ hθ
    refine (InformationTheory.continuousAt_expMean hΓ h₀ hlt).congr ?_
    filter_upwards [hU.mem_nhds hθ] with θ' hθ' using (hfeq θ' hθ').symm
  obtain ⟨t, -, hWt⟩ := exists_chargeCensusWall_eq_of_infinite hadm.charge_pos hinf
  refine ⟨t, hWt, ?_⟩
  have hgt : ∀ θ, t < θ → G.chargeCensusWall γ s < (θ : EReal) := fun θ hθ => by
    rw [hWt]; exact EReal.coe_lt_coe_iff.2 hθ
  have hgood : ∀ θ, t < θ → Summable fun τ => Real.exp (-(θ * Γ τ)) := fun θ hθ =>
    summable_of_chargeCensus_ne_top (chargeCensus_ne_top_of_wall_lt hadm (hgt θ hθ) s)
  have hbad : ¬ Summable (fun τ => Real.exp (-(t * Γ τ))) ∨
      ¬ Summable (fun τ => Γ τ * Real.exp (-(t * Γ τ))) := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨hZt, hNt⟩ := h
    classical
    have hZ := chargeCensus_ne_top_of_summable hZt
    have htop := tsum_prob_mul_pathStat_maxEntropyRows_eq_top hadm hWt hZ
    have hq : ∀ τ : G.Derivation s, τ.prob (G.maxEntropyRows γ t) =
        Real.exp (-(t * Γ τ)) / InformationTheory.expSum Γ t :=
      fun τ => prob_maxEntropyRows_eq_expSum hadm hZ τ
    have hterm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.maxEntropyRows γ t)) *
        ENNReal.ofReal (τ.pathStat γ) =
        ENNReal.ofReal (Γ τ * Real.exp (-(t * Γ τ)) / InformationTheory.expSum Γ t) := fun τ => by
      rw [hq, ← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le
        (InformationTheory.expSum_pos hZt).le)]
      congr 1
      simp only [hΓdef]; ring
    rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg
      (mul_nonneg (hΓ τ) (Real.exp_pos _).le) (InformationTheory.expSum_pos hZt).le)
      (hNt.div_const _)] at htop
    exact ENNReal.ofReal_ne_top htop
  refine (InformationTheory.tendsto_expMean_nhdsGT hΓ hgood hbad).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ using (hfeq θ (hgt θ hθ)).symm

/-- **Existence and uniqueness of the maximum-entropy law at an expected charge.** At an admissible
grammar, for `Γ_min(s) < c < sup Γ_γ`, there is exactly one `θ` above `θ_γ` at which the
maximum-entropy law has expected charge `c`, and at every such `θ` the Gibbs clauses of
`maxEntropy_gibbs` hold. -/
theorem maxEntropy_existsUnique {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) (c : ℝ)
    (hlo : G.minDerivationCharge γ s < c) (hhi : ∃ τ : G.Derivation s, c < τ.pathStat γ) :
    (∃! θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c) ∧
    ∀ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) →
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c →
      (∀ τ : G.Derivation s, 0 ≤ τ.prob (G.maxEntropyRows γ θ)) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ)) 1 ∧
      HasSum (fun τ : G.Derivation s => Real.negMulLog (τ.prob (G.maxEntropyRows γ θ)))
        (θ * c + Real.log (G.chargeCensus γ θ s).toReal) ∧
      ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
        HasSum (fun τ => q τ * τ.pathStat γ) c →
        Summable (fun τ => Real.negMulLog (q τ)) ∧
        ∑' τ, Real.negMulLog (q τ) ≤ θ * c + Real.log (G.chargeCensus γ θ s).toReal ∧
        (∑' τ, Real.negMulLog (q τ) = θ * c + Real.log (G.chargeCensus γ θ s).toReal ↔
          ∀ τ, q τ = τ.prob (G.maxEntropyRows γ θ)) := by
  refine ⟨?_, fun θ hθ hc => maxEntropy_gibbs hadm hθ hc⟩
  have hsum := summable_prob_maxEntropyRows_mul_pathStat hadm
  have hcont := continuousOn_maxEntropy_expectedCharge hadm
  have hanti := strictAntiOn_maxEntropy_expectedCharge (hadm := hadm)
  have hlim := tendsto_maxEntropy_expectedCharge_atTop hadm
  have hinf := exists_tendsto_maxEntropy_expectedCharge_nhdsGT hadm
  set f := fun θ : ℝ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
    with hf
  set U := {θ : ℝ | G.chargeCensusWall γ s < (θ : EReal)} with hU
  obtain ⟨τ₁, hτ₁⟩ := hhi
  obtain ⟨τm, hτm⟩ := exists_pathStat_eq_minDerivationCharge hadm.productive hadm.charge_pos s
  have hstrict := hanti ⟨τm, τ₁, by rw [hτm]; linarith⟩
  obtain ⟨θ₁, -, hθ₁⟩ := exists_chargeCensus_ne_top hadm.charge_pos s
  have hwall₁ : ∀ θ, θ₁ < θ → θ ∈ U := fun θ hθ => chargeCensusWall_lt_iff.2 ⟨θ₁, hθ, hθ₁⟩
  -- a point above `θ_γ` with expected charge below `c`
  obtain ⟨θhi, hθhi, hfhi⟩ : ∃ θ ∈ U, f θ < c := by
    obtain ⟨θ, hθ, hlt⟩ := ((eventually_gt_atTop θ₁).and (hlim.eventually (gt_mem_nhds hlo))).exists
    exact ⟨θ, hwall₁ θ hθ, hlt⟩
  -- a point above `θ_γ` with expected charge above `c`
  obtain ⟨θlo, hθlo, hflo⟩ : ∃ θ ∈ U, c < f θ := by
    rcases finite_or_infinite (G.Derivation s) with hfin | hinfin
    · have hbot := chargeCensusWall_eq_bot_of_finite γ hfin
      have hallU : ∀ θ : ℝ, θ ∈ U := fun θ => by
        simp only [hU, Set.mem_ofPred_eq, hbot]; exact EReal.bot_lt_coe θ
      have := Fintype.ofFinite (G.Derivation s)
      have : Nonempty (G.Derivation s) := ⟨τ₁⟩
      have hbdd : BddAbove (Set.range fun σ : G.Derivation s => σ.pathStat γ) :=
        (Set.finite_range _).bddAbove
      obtain ⟨τM, hτM⟩ := exists_eq_ciSup_of_finite
        (f := fun σ : G.Derivation s => σ.pathStat γ)
      have hbot' := InformationTheory.tendsto_expMean_atBot (Γ := fun σ : G.Derivation s =>
        σ.pathStat γ) (M := ⨆ σ : G.Derivation s, σ.pathStat γ)
        (fun τ => le_ciSup hbdd τ) ⟨τM, hτM⟩
      have hcM : c < ⨆ σ : G.Derivation s, σ.pathStat γ := hτ₁.trans_le (le_ciSup hbdd τ₁)
      obtain ⟨θ, hθ⟩ := (hbot'.eventually (lt_mem_nhds hcM)).exists
      refine ⟨θ, hallU θ, ?_⟩
      change c < ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ
      rwa [tsum_prob_maxEntropyRows_mul hadm
        (chargeCensus_ne_top_of_wall_lt hadm (hallU θ) s) s]
    · obtain ⟨t, hWt, hlimt⟩ := hinf hinfin
      obtain ⟨θ, hθ, hlt⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi t) (a := t)).and
        (hlimt.eventually (eventually_gt_atTop c))).exists
      exact ⟨θ, by simp only [hU, Set.mem_ofPred_eq, hWt]; exact EReal.coe_lt_coe_iff.2 hθ, hlt⟩
  have horder : θlo < θhi := by
    by_contra h
    rw [not_lt] at h
    rcases h.lt_or_eq with h | h
    · exact absurd (hstrict hθhi hθlo h) (not_lt.2 (hfhi.trans hflo).le)
    · subst h; linarith
  -- the intermediate value theorem on `[θlo, θhi] ⊆ U`
  have hsubU : Set.Icc θlo θhi ⊆ U := fun θ hθ => by
    simp only [hU, Set.mem_ofPred_eq] at hθlo ⊢
    exact hθlo.trans_le (EReal.coe_le_coe_iff.2 hθ.1)
  obtain ⟨θ, hθIcc, hθc⟩ := intermediate_value_Icc' horder.le (hcont.mono hsubU)
    ⟨hfhi.le, hflo.le⟩
  have hθU := hsubU hθIcc
  refine ⟨θ, ⟨hθU, ?_⟩, fun θ' ⟨hθ'U, hθ'c⟩ => ?_⟩
  · have := (hsum θ hθU).hasSum
    rwa [show (∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) = c
      from hθc] at this
  · have e1 : f θ' = c := hθ'c.tsum_eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hstrict hθ'U hθU h; linarith
    · have := hstrict hθU hθ'U h; linarith

/-- **The maximum-entropy rows above `θ_γ` are proper**, at an admissible grammar. -/
theorem isProperLaw_maxEntropyRows {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal)) :
    G.IsProperLaw (G.maxEntropyRows γ θ) := by
  classical
  have hG := hadm.productive
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  set Q : G.ProdFun := fun T q => Real.exp (-(θ * γ T q)) with hQdef
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_wall_lt hadm hθ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ θ S
  have hrows : G.maxEntropyRows γ θ = G.sizeTiltRows Q 1 := rfl
  rw [hrows]
  exact isProperLaw_sizeTiltRows (fun _ _ => (Real.exp_pos _).le) zero_le_one hfin hne

/-- **The maximum-entropy rows above `θ_γ` are strictly positive**, at an admissible grammar. -/
theorem isPositiveLaw_maxEntropyRows {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal)) :
    G.IsPositiveLaw (G.maxEntropyRows γ θ) := by
  classical
  have hG := hadm.productive
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  set Q : G.ProdFun := fun T q => Real.exp (-(θ * γ T q)) with hQdef
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_wall_lt hadm hθ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ θ S
  have hrows : G.maxEntropyRows γ θ = G.sizeTiltRows Q 1 := rfl
  rw [hrows]
  exact isPositiveLaw_sizeTiltRows (fun _ _ => Real.exp_pos _) one_pos hfin hne

/-- **The maximum-entropy rows above `θ_γ` are subcritical**, at an admissible grammar. -/
theorem isSubcriticalLaw_maxEntropyRows [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal)) :
    G.IsSubcriticalLaw (G.maxEntropyRows γ θ) := by
  have hG := hadm.productive
  have hZ := chargeCensus_ne_top_of_wall_lt hadm hθ s
  set Q : G.ProdFun := fun T q => Real.exp (-(θ * γ T q)) with hQdef
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_wall_lt hadm hθ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ θ S
  have hrows : G.maxEntropyRows γ θ = G.sizeTiltRows Q 1 := rfl
  have hP := isProperLaw_maxEntropyRows hadm hθ
  have hpos := isPositiveLaw_maxEntropyRows hadm hθ
  have hmass : ∀ T, ∑' τ : G.Derivation T,
      ENNReal.ofReal (τ.prob (G.maxEntropyRows γ θ)) = 1 := by
    rw [hrows]; exact tsum_ofReal_prob_sizeTiltRows zero_le_one hfin hne
  refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hadm.preconditioned hP hpos hmass ?_
  obtain ⟨a, ha, hle⟩ := IsPositiveCharge.exists_floor (fun R p => hadm.charge_pos R p)
  have hsum := summable_prob_maxEntropyRows_mul_pathStat hadm θ hθ
  have hq0 : ∀ τ : G.Derivation s, 0 ≤ τ.prob (G.maxEntropyRows γ θ) :=
    (maxEntropy_gibbs hadm hθ hsum.hasSum).1
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' τ : G.Derivation s,
    τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ / a)) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun τ => div_nonneg (mul_nonneg (hq0 τ)
    (pathStat_nonneg_of_pos hadm.charge_pos τ)) ha.le) (hsum.div_const a)]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Derivation.mul_nodeCount_le_pathStat τ fun u _ => hle u.1 u.2
  rw [mul_div_assoc, mul_comm (nodeCount τ : ℝ)]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).2 (by linarith)) (hq0 τ)


/-- **The maximum-entropy rows above `θ_γ` are priced on the cut.** At an admissible grammar,
at every positive charge on the cut skeleton exactly one share vector of the cut skeleton prices to
the maximum-entropy rows. -/
theorem existsUnique_cutGraph_chart_eq_maxEntropyRows [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal))
    (γcut : (Condensation.cutGraph G).ProdFun)
    (hγcut : (Condensation.cutGraph G).IsPositiveCharge γcut) :
    ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
      (Condensation.cutGraph G).chart γcut m = G.maxEntropyRows γ θ := by
  have hP := isProperLaw_maxEntropyRows hadm hθ
  have hpos := isPositiveLaw_maxEntropyRows hadm hθ
  have hsub := isSubcriticalLaw_maxEntropyRows hadm hθ
  have hbij := bijOn_chart_cutGraph G hadm.productive hγcut
  obtain ⟨m, hm, heq⟩ := hbij.surjOn ⟨hP, hpos, hsub⟩
  exact ⟨m, ⟨hm, heq⟩, fun m' ⟨hm', heq'⟩ => hbij.injOn hm' hm (heq'.trans heq.symm)⟩

/-- **The expected charges of the maximum-entropy rows are the negated log-census derivatives.** At
an admissible grammar, above `θ_γ`, at `γ` the expected charge of `Q_θ` at every rule `R` is
`−∂_θ ln Z^γ_θ(R)`. -/
theorem hasDerivAt_log_chargeCensus [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal)) (R : V) :
    HasDerivAt (fun θ' : ℝ => Real.log (G.chargeCensus γ θ' R).toReal)
      (-G.expectedCharge γ (G.maxEntropyRows γ θ) R) θ := by
  have hG := hadm.productive
  have hP := isProperLaw_maxEntropyRows hadm hθ
  have hsub := isSubcriticalLaw_maxEntropyRows hadm hθ
  obtain ⟨θ₀, hlt, hsumR⟩ := exists_lt_summable_of_wall_lt hadm hθ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG R)
  have : Nonempty (G.Derivation R) := ⟨τ₀⟩
  have h := InformationTheory.hasDerivAt_log_expSum
    (fun τ : G.Derivation R => pathStat_nonneg_of_pos hadm.charge_pos τ) (hsumR R) hlt
  rw [expectedCharge_maxEntropyRows hadm hθ hP hsub R]
  have hfun : (fun θ' : ℝ => Real.log (G.chargeCensus γ θ' R).toReal) =
      fun θ' => Real.log (InformationTheory.expSum (fun τ : G.Derivation R => τ.pathStat γ) θ') :=
    funext fun θ' => by rw [toReal_chargeCensus]
  rw [hfun]
  exact h

/-- **The shares of the maximum-entropy rows at `γ`**, read off by the chart:
`n_R·Q_θ(p|R)·(γ(p) + Σ_S c_p(S)·Γ̄(S))/Γ̄(R)`, with `Γ̄` the expected charges of `Q_θ` at `γ`. -/
theorem chartInv_maxEntropyRows [DecidableEq V] (γ : G.ProdFun) (θ : ℝ) (R : V)
    (p : G.Production R) :
    G.chartInv γ (G.maxEntropyRows γ θ) R p =
      (G.n R : ℝ) * G.maxEntropyRows γ θ R p *
        (γ R p + ∑ S, (G.mult R p S : ℝ) * G.expectedCharge γ (G.maxEntropyRows γ θ) S) /
        G.expectedCharge γ (G.maxEntropyRows γ θ) R := by
  rw [chartInv_apply, prodChargeAtExpected_apply]

/-- **On an infinite derivation set the accumulated charge is unbounded**: at an admissible grammar
with infinitely many derivations from `s`, every real is exceeded by the accumulated charge of
some derivation from `s`. -/
theorem exists_lt_pathStat_of_infinite {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    (hinf : Infinite (G.Derivation s)) (c : ℝ) : ∃ τ : G.Derivation s, c < τ.pathStat γ := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have hfin := finite_setOf_pathStat_le hadm.charge_pos s c
  have : {τ : G.Derivation s | τ.pathStat γ ≤ c} = Set.univ := Set.eq_univ_of_forall h
  rw [this] at hfin
  exact Set.infinite_univ hfin

/-- **On an infinite derivation set every charge above `Γ_min(s)` is attained.** At an admissible
grammar with infinitely many derivations from `s`, every `c > Γ_min(s)` is the expected
charge of the maximum-entropy law at some `θ` above `θ_γ`. -/
theorem exists_hasSum_maxEntropy_expectedCharge_eq {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    (hinf : Infinite (G.Derivation s)) (c : ℝ) (hc : G.minDerivationCharge γ s < c) :
    ∃ θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧
      HasSum (fun τ : G.Derivation s => τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) c := by
  obtain ⟨θ, ⟨hθ, hθc⟩, -⟩ :=
    (maxEntropy_existsUnique hadm c hc (exists_lt_pathStat_of_infinite hadm hinf c)).1
  exact ⟨θ, hθ, hθc⟩

/-- **On a finite derivation set the maximum-entropy law at `θ = 0` is uniform**: at an admissible
grammar with finitely many derivations from `s`, every derivation from `s` has probability
`1/|Der(s)|` under `Q_0` (`θ_γ` is `⊥`, `chargeCensusWall_eq_bot_of_finite`). -/
theorem prob_maxEntropyRows_zero_eq_inv_card {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ)
    (hfin : Finite (G.Derivation s)) (τ : G.Derivation s) :
    τ.prob (G.maxEntropyRows γ 0) = 1 / (Nat.card (G.Derivation s) : ℝ) := by
  have hbot := chargeCensusWall_eq_bot_of_finite γ hfin
  have hθ : G.chargeCensusWall γ s < ((0 : ℝ) : EReal) := by rw [hbot]; exact EReal.bot_lt_coe 0
  rw [prob_maxEntropyRows_eq_expSum hadm (chargeCensus_ne_top_of_wall_lt hadm hθ s),
    InformationTheory.expSum]
  simp only [zero_mul, neg_zero, Real.exp_zero, tsum_const, nsmul_eq_mul, mul_one]

section

open MeasureTheory Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

omit [DecidableEq V] in
/-- On an admissible grammar, above the abscissa of convergence `θ_γ` of the charge
census, the maximum-entropy rows have exactly
one share vector at every positive charge. -/
theorem existsUnique_chart_eq_maxEntropyRows {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ} (hθ : G.chargeCensusWall γ s < (θ : EReal))
    {γ' : G.ProdFun} (hγ' : G.IsPositiveCharge γ') :
    ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ' m = G.maxEntropyRows γ θ := by
  classical
  exact existsUnique_chart_eq_of_isSubcriticalLaw hadm.productive
    (isProperLaw_maxEntropyRows hadm hθ) (isPositiveLaw_maxEntropyRows hadm hθ)
    (isSubcriticalLaw_maxEntropyRows hadm hθ) hγ'

end

end Skeleton

end PricedGrammars
