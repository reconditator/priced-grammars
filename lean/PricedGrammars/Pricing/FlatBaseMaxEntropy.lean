/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import PricedGrammars.Classical.InformationTheory.CountableGibbs
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannTuning
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Estimation.PooledEstimateConsistency
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# The flat base is the maximum-entropy law at the unit base's expected size

At the unit charge `γ ≡ 1` (`Skeleton.unitCharge`) the accumulated charge of a derivation is
its size, the charge census `Z^1_θ(R)` is the counting series `C_R(x) = Σ_τ x^{|τ|}` at
`x = e^{−θ}`, the abscissa of convergence of the census (`chargeCensusWall`) is the radius of
convergence `ρ_G` of the counting series read on the `θ` scale, and the maximum-entropy rows at `θ`
are the flat (Boltzmann) rows at `x = e^{−θ}`. The flat base — the flat law at the tuned parameter
`x_U = boltzmannParameter s` — has the expected size `ℓ_U` of the unit base (the equal-share pricing
at the unit charge), and it is the law of greatest entropy among all laws on the derivations from
`s` with expected size `ℓ_U`, uniquely.

## Main results

* `Skeleton.chargeCensus_unitCharge` — the unit-charge census is the counting series at
  `e^{−θ}`.
* `Skeleton.chargeCensusWall_unitCharge_lt_iff`,
  `Skeleton.maxEntropyRows_unitCharge_eq_sizeTiltRows` — `θ` lies above the census's abscissa of
  convergence at the unit charge exactly when `e^{−θ} < ρ_G`, and at every `θ` the maximum-entropy
  rows are the flat rows at `e^{−θ}`.
* `Skeleton.hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount` — on a productive
  grammar, preconditioned at `s`: the flat base has expected size `ℓ_U`.
* `Skeleton.flatBase_maxEntropy` — on the same grammars every law with expected size `ℓ_U`
  has finite entropy at most the flat base's, with equality exactly at the flat base.

## Modeling decisions

* **The flat law at `x`** is `sizeTiltRows unitCharge x`, the flat base the one at
  `boltzmannParameter s`, and `ℓ_U` is `chargedLfp unitCharge equalShares s`, the expected
  size of the equal-share pricing at the unit charge.
* **Laws** are real functions `q ≥ 0` with `HasSum q 1`; the size of a derivation is
  `DerivationLaw.nodeCount`; the flat base's entropy is `derivationEntropy` of its rows.

## Scope

Only the unit charge is treated here; the general charge is in
`PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy`. When every derivation from `s` has one size
the tuned parameter is the junk value `1` (`Skeleton.boltzmannParameter_of_subsingleton`), and the
statements hold there because every flat law is then the uniform law
(`Skeleton.prob_sizeTiltRows_unitCharge`: a derivation's mass is read off its size).

## Tags

flat base, Boltzmann law, maximum entropy, expected size
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter

namespace PricedGrammars

open DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The unit-charge census is the counting series** at `e^{−θ}`. -/
theorem chargeCensus_unitCharge (θ : ℝ) (R : V) :
    G.chargeCensus G.unitCharge θ R =
      BranchingGap.sizeTransform G G.unitCharge (Real.exp (-θ)) R := by
  rw [chargeCensus_eq, BranchingGap.sizeTransform_unitCharge]
  refine tsum_congr fun τ => ?_
  rw [Derivation.pathStat_unitCharge, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  ring_nf

/-- A nonnegative family whose `ENNReal.ofReal` images sum to `ofReal a`, `a ≥ 0`, sums to `a`. -/
lemma hasSum_of_tsum_ofReal_eq {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {a : ℝ} (ha : 0 ≤ a)
    (h : ∑' i, ENNReal.ofReal (f i) = ENNReal.ofReal a) : HasSum f a := by
  have hs : Summable f := by
    have := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
    exact this.congr fun i => ENNReal.toReal_ofReal (hf i)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf hs, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hf) ha] at h
  exact h ▸ hs.hasSum

/-- **The census's abscissa of convergence at the unit charge, read on the `x` scale.** At the unit
charge, `θ` lies above the abscissa of convergence of the charge census from `s` exactly when
`e^{−θ}` lies below the radius of convergence of the counting series from `s` (`sizeWall`). -/
theorem chargeCensusWall_unitCharge_lt_iff (s : V) (θ : ℝ) :
    G.chargeCensusWall G.unitCharge s < (θ : EReal) ↔
      ENNReal.ofReal (Real.exp (-θ)) < G.sizeWall G.unitCharge s := by
  rw [chargeCensusWall_lt_iff]
  constructor
  · rintro ⟨θ₀, hlt, h₀⟩
    rw [chargeCensus_unitCharge] at h₀
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2
      (Real.exp_lt_exp.2 (by linarith)) |>.trans_le (ofReal_le_sizeWall (Real.exp_pos _) h₀)
  · intro h
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    have hr : Real.exp (-θ) < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (Real.exp_pos _).le).1 hr1
    have hr0 : 0 < r := (Real.exp_pos _).trans hr
    refine ⟨-Real.log r, ?_, ?_⟩
    · have := Real.log_lt_log (Real.exp_pos _) hr
      rw [Real.log_exp] at this
      linarith
    · rw [chargeCensus_unitCharge, neg_neg, Real.exp_log hr0]
      exact sizeTransform_ne_top_of_lt_sizeWall hr2

/-- **At the unit charge the maximum-entropy rows are the flat rows**: at every `θ`, the
maximum-entropy rows at `θ` are the size-tilted rows at `e^{−θ}`. -/
theorem maxEntropyRows_unitCharge_eq_sizeTiltRows (θ : ℝ) :
    G.maxEntropyRows G.unitCharge θ = G.sizeTiltRows G.unitCharge (Real.exp (-θ)) := by
  rw [maxEntropyRows_eq, sizeTiltRows_unitCharge_eq_namedRows (Real.exp_pos _).le]
  congr 1
  funext T q
  simp [unitCharge]

/-- **The flat base has the unit base's expected size.** On a productive grammar,
preconditioned at `s`, the size-tilted law at the tuned parameter `x_U` has expected size from `s`
equal to `ℓ_U`, the expected size of the equal-share pricing at the unit charge. -/
theorem hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount
    (hG : G.Productive) (s : V) (hpre : G.IsPreconditioned s) :
    HasSum (fun τ : G.Derivation s =>
        τ.prob (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) *
          (DerivationLaw.nodeCount τ : ℝ))
      (G.chargedLfp G.unitCharge G.equalShares s) := by
  classical
  have hU : G.IsPositiveLaw G.unitCharge := fun _ _ => one_pos
  set x := G.boltzmannParameter s with hxdef
  set ℓ := G.chargedLfp G.unitCharge G.equalShares s with hℓdef
  have hx0 : 0 < x := boltzmannParameter_pos s
  -- the flat base lies strictly below the radius of convergence, and its expected size is `ℓ_U`
  obtain ⟨hPc, hposc, hsubc⟩ := ChargedChartBijection.chart_mem hG (γ := G.unitCharge)
    (fun _ _ => one_pos) isShareVector_equalShares
  have hℓ : G.expectedCharge G.unitCharge (G.chart G.unitCharge G.equalShares) s = ℓ :=
    congrFun (G.expectedCharge_chart hG (γ := G.unitCharge) (fun _ _ => one_pos)
      isShareVector_equalShares) s
  have hℓ0 : 0 ≤ ℓ := by
    rw [← hℓ]
    exact ChargedChartBijection.expectedCharge_nonneg (fun _ _ => one_pos) hPc.1 s
  have hbelow : ENNReal.ofReal x < G.sizeWall G.unitCharge s :=
    ofReal_boltzmannParameter_lt_sizeWall hG s
  have hfinx : ∀ R, BranchingGap.sizeTransform G G.unitCharge x R ≠ ⊤ :=
    sizeTransform_ne_top_of_start hG hpre hU hx0 (sizeTransform_ne_top_of_lt_sizeWall hbelow)
  have hnex : ∀ R, BranchingGap.sizeTransform G G.unitCharge x R ≠ 0 :=
    sizeTransform_unitCharge_ne_zero hG hx0
  have hq0 : ∀ τ : G.Derivation s, 0 ≤ τ.prob (G.sizeTiltRows G.unitCharge x) := fun τ => by
    rw [prob_sizeTiltRows_unitCharge hfinx hnex]
    exact div_nonneg (pow_nonneg hx0.le _) ENNReal.toReal_nonneg
  have hmean : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.sizeTiltRows G.unitCharge x) * (nodeCount τ : ℝ)) ℓ := by
    by_cases hL : (G.attainableSizes s).Subsingleton
    · -- one size `L`: both sides are `L`
      obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hG s)
      have hsize : ∀ τ : G.Derivation s, nodeCount τ = nodeCount τ₀ :=
        fun τ => hL ⟨τ, rfl⟩ ⟨τ₀, rfl⟩
      have hmass := tsum_ofReal_prob_sizeTiltRows_unitCharge hG hx0 hfinx s
      have hP1 : HasSum (fun τ : G.Derivation s => τ.prob (G.sizeTiltRows G.unitCharge x)) 1 :=
        hasSum_of_tsum_ofReal_eq hq0 zero_le_one (by rw [hmass, ENNReal.ofReal_one])
      have hl := G.lintegral_nodeCount_eq_expectedCharge_unitCharge hPc hsubc s
      rw [MeasureTheory.lintegral_countable'] at hl
      simp_rw [RootConditioning.derivationMeasure_singleton G hPc hsubc, hsize,
        ENNReal.tsum_mul_left, tsum_ofReal_prob_eq_one hPc hsubc s, mul_one, hℓ] at hl
      have hℓL : ℓ = nodeCount τ₀ := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) hℓ0] at hl
        exact hl.symm
      rw [hℓL]
      have := hP1.mul_right (nodeCount τ₀ : ℝ)
      rw [one_mul] at this
      exact this.congr_fun fun τ => by rw [hsize]
    · -- the tuning equation: the flat base's expected size is the target, which is `ℓ_U`
      have hspec := boltzmannParameter_spec hL (existsUnique_boltzmannTarget hG hL).exists
      have hE := hspec.2.2
      rw [boltzmannTargetSize_eq hG, sizeTiltExpectedSize_eq_tsum hx0.le hfinx hnex s] at hE
      refine hasSum_of_tsum_ofReal_eq (fun τ => mul_nonneg (hq0 τ) (Nat.cast_nonneg _)) hℓ0 ?_
      rw [← hE]
      refine tsum_congr fun τ => ?_
      rw [ENNReal.ofReal_mul (hq0 τ), ENNReal.ofReal_natCast, mul_comm]
  exact hmean

/-- **The flat base is the maximum-entropy law at the unit base's expected size.** On a productive
grammar, preconditioned at `s`: every law `q` on the derivations from `s` with
expected size `ℓ_U` (the expected size of the equal-share pricing at the unit charge) has a
summable entropy series, of sum at most the entropy of the flat base (the size-tilted law at the
tuned parameter `x_U`), with equality exactly at the flat base. -/
theorem flatBase_maxEntropy (hG : G.Productive) (s : V)
    (hpre : G.IsPreconditioned s) :
    ∀ q : G.Derivation s → ℝ, (∀ τ, 0 ≤ q τ) → HasSum q 1 →
      HasSum (fun τ => q τ * (DerivationLaw.nodeCount τ : ℝ))
        (G.chargedLfp G.unitCharge G.equalShares s) →
      Summable (fun τ => Real.negMulLog (q τ)) ∧
      ∑' τ, Real.negMulLog (q τ) ≤
        G.derivationEntropy (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) s ∧
      (∑' τ, Real.negMulLog (q τ) =
          G.derivationEntropy (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s)) s ↔
        ∀ τ, q τ = τ.prob (G.sizeTiltRows G.unitCharge (G.boltzmannParameter s))) := by
  classical
  have hadm : G.IsAdmissibleGrammar s G.unitCharge := ⟨hpre, hG, fun _ _ _ => one_pos⟩
  set x := G.boltzmannParameter s with hxdef
  set ℓ := G.chargedLfp G.unitCharge G.equalShares s with hℓdef
  have hx0 : 0 < x := boltzmannParameter_pos s
  have hbelow : ENNReal.ofReal x < G.sizeWall G.unitCharge s :=
    ofReal_boltzmannParameter_lt_sizeWall hG s
  have hmean := hasSum_prob_sizeTiltRows_boltzmannParameter_mul_nodeCount hG s hpre
  have hrows := maxEntropyRows_unitCharge_eq_sizeTiltRows (G := G)
  -- the Gibbs clauses at `θ_U = −ln x_U`
  set θU := -Real.log x with hθU
  have hexp : Real.exp (-θU) = x := by rw [hθU, neg_neg, Real.exp_log hx0]
  have hθ : G.chargeCensusWall G.unitCharge s < (θU : EReal) := by
    rw [chargeCensusWall_unitCharge_lt_iff, hexp]; exact hbelow
  have hc : HasSum (fun τ : G.Derivation s =>
      τ.prob (G.maxEntropyRows G.unitCharge θU) * τ.pathStat G.unitCharge) ℓ := by
    rw [hrows, hexp]
    simpa only [Derivation.pathStat_unitCharge] using hmean
  obtain ⟨-, -, hH, hgibbs⟩ := maxEntropy_gibbs hadm hθ hc
  rw [hrows, hexp] at hH hgibbs
  have hent : G.derivationEntropy (G.sizeTiltRows G.unitCharge x) s =
      θU * ℓ + Real.log (G.chargeCensus G.unitCharge θU s).toReal := by
    rw [derivationEntropy_eq]; exact hH.tsum_eq
  intro q hq0' hq hqc
  rw [hent]
  exact hgibbs q hq0' hq (by simpa only [Derivation.pathStat_unitCharge] using hqc)

end Skeleton

open MeasureTheory PricedGrammars.CountableResidual in
/-- **The relative entropy against a charging probability law is cross-reading minus entropy.**
For probability laws `ν`, `P` on a countable set with `P` charging every point and finite
cross-reading `C = Σ_a ν{a}·(−ln P{a})`: the entropy `H(ν)` is finite, `KL(ν ‖ P)` is finite, and
`KL(ν ‖ P) = C − H(ν)` in `ℝ`. -/
theorem DataProcessing.discDiv_eq_cross_sub_entropy {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν P : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.IsProbabilityMeasure P]
    (hP : ∀ (a : α), (P : Set α → ENNReal) {a} ≠ (0 : ENNReal))
    (hC : ∑' (a : α), (ν : Set α → ENNReal) {a} *
      ENNReal.ofReal (-Real.log ((P : Set α → ENNReal) {a}).toReal) ≠ ⊤) :
    ∑' (a : α), ENNReal.ofReal ((ν : Set α → ENNReal) {a}).toReal.negMulLog ≠ ⊤ ∧
    (InformationTheory.discDiv (fun a ↦ (ν : Set α → ENNReal) {a}) fun a ↦ (P :
    Set α → ENNReal) {a}) ≠ ⊤ ∧ (InformationTheory.discDiv (fun a ↦ (ν : Set α
    → ENNReal) {a}) fun a ↦ (P : Set α → ENNReal) {a}).toReal = (∑' (a : α), (ν : Set α → ENNReal)
    {a} * ENNReal.ofReal (-Real.log ((P : Set α → ENNReal) {a}).toReal)).toReal - (∑' (a : α),
    ENNReal.ofReal ((ν : Set α → ENNReal) {a}).toReal.negMulLog).toReal := by
  set q : α → ℝ := fun a => (ν {a}).toReal with hq
  set p : α → ℝ := fun a => (P {a}).toReal with hp
  set C := ∑' a, ν {a} * ENNReal.ofReal (-Real.log (P {a}).toReal) with hCdef
  have hq0 : ∀ a, 0 ≤ q a := fun a => ENNReal.toReal_nonneg
  have hp0 : ∀ a, 0 < p a := fun a => ENNReal.toReal_pos (hP a) (measure_ne_top P _)
  have hp1 : ∀ a, p a ≤ 1 := fun a => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := {a}))
  have hsumq : HasSum q 1 := by
    refine Skeleton.hasSum_of_tsum_ofReal_eq hq0 zero_le_one ?_
    simp only [hq, ENNReal.ofReal_toReal (measure_ne_top ν _), ENNReal.ofReal_one]
    rw [InformationTheory.tsum_measure_singleton, measure_univ]
  have hsump : HasSum p 1 := by
    refine Skeleton.hasSum_of_tsum_ofReal_eq (fun a => (hp0 a).le) zero_le_one ?_
    simp only [hp, ENNReal.ofReal_toReal (measure_ne_top P _), ENNReal.ofReal_one]
    rw [InformationTheory.tsum_measure_singleton, measure_univ]
  have hΓ0 : ∀ a, 0 ≤ -Real.log (p a) := fun a => neg_nonneg.2 (Real.log_nonpos (hp0 a).le (hp1 a))
  have hcross : HasSum (fun a => q a * -Real.log (p a)) C.toReal := by
    refine Skeleton.hasSum_of_tsum_ofReal_eq (fun a => mul_nonneg (hq0 a) (hΓ0 a))
      ENNReal.toReal_nonneg ?_
    rw [ENNReal.ofReal_toReal hC, hCdef]
    refine tsum_congr fun a => ?_
    rw [ENNReal.ofReal_mul (hq0 a), hq, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hexp : ∀ a, Real.exp (-(1 * -Real.log (p a))) = p a := fun a => by
    rw [one_mul, neg_neg, Real.exp_log (hp0 a)]
  have hsumexp : Summable fun a => Real.exp (-(1 * -Real.log (p a))) := by
    simp only [hexp]
    exact hsump.summable
  have hKL := InformationTheory.discDiv_exp_eq (Γ := fun a => -Real.log (p a)) (θ := 1)
    hsumexp hq0 hsumq hcross
  simp only [hexp] at hKL
  simp only [hsump.tsum_eq, div_one, Real.log_one, add_zero, one_mul] at hKL
  have hν : (fun a => ν {a}) = fun a => ENNReal.ofReal (q a) :=
    funext fun a => (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hPf : (fun a => P {a}) = fun a => ENNReal.ofReal (p a) :=
    funext fun a => (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
  have hlog : Summable fun a => q a * Real.log (p a) := by
    have := hcross.summable.neg
    simpa [mul_neg] using this
  obtain ⟨hsumH, hgibbs, -⟩ := InformationTheory.gibbs_comparison hq0 hsumq hp0 hsump hlog
  have hqlog : ∑' a, q a * Real.log (q a) = -∑' a, Real.negMulLog (q a) := by
    rw [← tsum_neg]
    exact tsum_congr fun a => by rw [Real.negMulLog]; ring
  have hplog : ∑' a, q a * Real.log (p a) = -C.toReal := by
    rw [← hcross.tsum_eq, ← tsum_neg]
    exact tsum_congr fun a => by ring
  have hq1 : ∀ a, q a ≤ 1 := fun a => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ν) (s := {a}))
  have hH : ∑' a, ENNReal.ofReal (Real.negMulLog (ν {a}).toReal) =
      ENNReal.ofReal (∑' a, Real.negMulLog (q a)) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun a => Real.negMulLog_nonneg (hq0 a) (hq1 a))
      hsumH).symm
  have hHnn : 0 ≤ ∑' a, Real.negMulLog (q a) :=
    tsum_nonneg fun a => Real.negMulLog_nonneg (hq0 a) (hq1 a)
  rw [hplog, neg_neg] at hgibbs
  rw [hν, hPf, hKL, hqlog, hH, ENNReal.toReal_ofReal hHnn,
    ENNReal.toReal_ofReal (by linarith)]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, by ring⟩

end PricedGrammars
