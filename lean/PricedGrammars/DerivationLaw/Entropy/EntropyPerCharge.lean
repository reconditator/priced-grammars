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
import PricedGrammars.DerivationLaw.Entropy.ChargeMaxEntropy

/-!
# The best entropy per unit of charge

How much entropy can a law on the derivations from a start `s` have per unit of expected charge?
The charge census `Z(θ) = Σ_τ e^{−θΓ(τ)}` decides. If `Z(θ) = 1` at some `θ` above the abscissa of
convergence, then `θ` is the best rate, exactly one law attains it, and under that law every
derivation carries surprisal exactly `θ` times its charge; that law is proper, strictly positive and
subcritical (`Skeleton.isSubcriticalLaw_maxEntropyRows`). If instead `Z ≤ 1` at the abscissa `t`
itself, the best rate is `t` and no law of finite expected charge attains it: the maximum-entropy
laws approach it as their expected charge leaves every bound. One of the two holds, and only one.

## Main definitions

* `Skeleton.entropyPerChargeRates` — the values of entropy divided by expected charge over the laws
  on the derivations from a start with finite expected charge.

## Main results

On a grammar admissible from `s`:

* `Skeleton.exists_isLeast_and_isLUB_entropyPerChargeRates` — the best rate is the least `θ` with
  `Z^γ_θ(s) ≤ 1`, and it is attained exactly when it lies above the abscissa.
* `Skeleton.existsUnique_chargeCensus_eq_one_or_wall_le_one` — either `Z^γ_θ(s) = 1` at exactly one
  `θ` above the abscissa, or the abscissa is a real `t` with `Z^γ_t(s) ≤ 1`.
* `Skeleton.not_wall_le_one_of_chargeCensus_eq_one` — not both.
* `Skeleton.tsum_negMulLog_le_mul_of_chargeCensus_eq_one` — in the first case every law of expected
  charge `c` has entropy at most `θ·c`, with equality exactly at the maximum-entropy law at `θ`.
* `Skeleton.neg_log_prob_maxEntropyRows_of_chargeCensus_eq_one` — there every derivation has
  surprisal `θ` times its charge.
* `Skeleton.tsum_negMulLog_lt_mul_of_wall_le_one` — in the second case every law of finite expected
  charge `c` has entropy below `t·c`.
* `Skeleton.tendsto_maxEntropy_rate_nhdsGT` — in the second case the entropy per unit of expected
  charge of the maximum-entropy law at `θ` tends to `t` as `θ` decreases to `t`.

## Modeling decisions

* A law on the derivations from `s` is a nonnegative function of total one; its expected charge `c`
  enters as a convergent sum, and its entropy is `Σ_τ −q(τ)·ln q(τ)`.
* The bounds are written `entropy ≤ θ·c` and `entropy < t·c`; the expected charge is positive.
* Laws of infinite expected charge are not compared: their rate has no meaning here.
* A start with finitely many derivations has abscissa `−∞`
  (`Skeleton.chargeCensusWall_eq_bot_of_finite`) and falls under the first case; with one derivation
  the best rate is `0` (`Skeleton.isLUB_entropyPerChargeRates_of_subsingleton`).
* An entropy is read as a series, which converges at every law of finite expected charge
  (`Skeleton.summable_negMulLog_of_hasSum_pathStat`).

## Scope

* The rate is read at one start. The charge is positive on every production and the grammar is
  admissible from `s`, the hypotheses of the maximum-entropy laws.
* Which of the two cases a grammar falls under is decided by the value of the census at the
  abscissa; no test on the grammar is given for it. Both occur (`EntropyPerChargeWitness`).

## Tags

entropy, expected charge, charge census, maximum entropy, abscissa of convergence, surprisal
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal Topology

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {s : V} {γ : G.ProdFun}

/-- The charges of the derivations from the start have a positive lower bound. Here `G` is
admissible from `s` at the charge `γ`. -/
theorem exists_pos_le_pathStat (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ m : ℝ, 0 < m ∧ ∀ τ : G.Derivation s, m ≤ τ.pathStat γ := by
  obtain ⟨τ₀, h₀⟩ := exists_pathStat_eq_minDerivationCharge hadm.productive hadm.charge_pos s
  refine ⟨τ₀.pathStat γ, pathStat_pos hadm.charge_pos τ₀, fun τ => ?_⟩
  rw [h₀]
  exact minDerivationCharge_le G (fun T q => (hadm.charge_pos T q).le) τ

/-- The census is one exactly where the exponential sum of the charges of the derivations is. -/
theorem chargeCensus_eq_one_iff {θ : ℝ} :
    G.chargeCensus γ θ s = 1 ↔
      InformationTheory.expSum (fun τ : G.Derivation s => τ.pathStat γ) θ = 1 := by
  rw [← toReal_chargeCensus, ENNReal.toReal_eq_one_iff]

/-- From a parameter `θ` where the census is finite, it is strictly smaller at every larger one.
Here `G` is admissible from `s` at the charge `γ`. -/
theorem chargeCensus_lt_of_lt (hadm : G.IsAdmissibleGrammar s γ) {θ θ' : ℝ}
    (h : G.chargeCensus γ θ s ≠ ⊤) (hθ : θ < θ') :
    G.chargeCensus γ θ' s < G.chargeCensus γ θ s := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  have hsum := summable_of_chargeCensus_ne_top h
  have h' : G.chargeCensus γ θ' s ≠ ⊤ := chargeCensus_ne_top_of_summable
    (InformationTheory.summable_exp_of_le (fun τ => (pathStat_pos hadm.charge_pos τ).le) hsum hθ.le)
  rw [← ENNReal.toReal_lt_toReal h' h, toReal_chargeCensus, toReal_chargeCensus]
  exact InformationTheory.expSum_lt_of_lt (pathStat_pos hadm.charge_pos) hsum hθ

/-- **The dichotomy.** At an admissible grammar either the charge census from `s` is one at exactly
one point above its abscissa of convergence, or the abscissa is a real number at which the census is
at most one. -/
theorem existsUnique_chargeCensus_eq_one_or_wall_le_one (hadm : G.IsAdmissibleGrammar s γ) :
    (∃! θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧ G.chargeCensus γ θ s = 1) ∨
      ∃ t : ℝ, G.chargeCensusWall γ s = (t : EReal) ∧ G.chargeCensus γ t s ≤ 1 := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_pathStat hadm
  have hΓ0 : ∀ τ : G.Derivation s, 0 ≤ τ.pathStat γ := fun τ => hm.le.trans (hmle τ)
  have key : (∃ θ₁ : ℝ, G.chargeCensusWall γ s < (θ₁ : EReal) ∧
      1 ≤ InformationTheory.expSum (fun τ : G.Derivation s => τ.pathStat γ) θ₁) →
      ∃! θ : ℝ, G.chargeCensusWall γ s < (θ : EReal) ∧ G.chargeCensus γ θ s = 1 := by
    rintro ⟨θ₁, hθ₁, h1⟩
    obtain ⟨θ₀, h01, h₀⟩ := exists_lt_summable_of_wall_lt hadm hθ₁
    obtain ⟨θ, hθ, h⟩ := InformationTheory.exists_expSum_eq_one hm hmle (h₀ s) h01 h1
    refine ⟨θ, ⟨hθ₁.trans_le (EReal.coe_le_coe_iff.2 hθ), chargeCensus_eq_one_iff.2 h⟩, ?_⟩
    rintro θ' ⟨-, h'⟩
    have hne : ∀ {x : ℝ}, G.chargeCensus γ x s = 1 → G.chargeCensus γ x s ≠ ⊤ := fun hx => by
      rw [hx]; exact ENNReal.one_ne_top
    have hone := chargeCensus_eq_one_iff.2 h
    rcases lt_trichotomy θ' θ with hlt | heq | hlt
    · exact absurd (chargeCensus_lt_of_lt hadm (hne h') hlt) (by rw [h', hone]; exact lt_irrefl _)
    · exact heq
    · exact absurd (chargeCensus_lt_of_lt hadm (hne hone) hlt) (by rw [h', hone]; exact lt_irrefl _)
  rcases finite_or_infinite (G.Derivation s) with hfin | hinf
  · refine Or.inl (key ⟨0, ?_, ?_⟩)
    · rw [chargeCensusWall_eq_bot_of_finite γ hfin]
      exact EReal.bot_lt_coe 0
    · refine le_trans ?_ ((Summable.of_finite (f := fun τ : G.Derivation s =>
        Real.exp (-(0 * τ.pathStat γ)))).le_tsum τ₀ fun _ _ => (Real.exp_pos _).le)
      simp
  · obtain ⟨t, -, ht⟩ := exists_chargeCensusWall_eq_of_infinite hadm.charge_pos hinf
    by_cases hle : G.chargeCensus γ t s ≤ 1
    · exact Or.inr ⟨t, ht, hle⟩
    refine Or.inl (key ?_)
    rw [not_le, chargeCensus_eq, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hle
    obtain ⟨F, hF⟩ := hle
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hF
    have hev := InformationTheory.eventually_lt_finsetSum
      (Γ := fun τ : G.Derivation s => τ.pathStat γ) (f := fun _ => 1) F (t := t) (K := 1)
      (by simpa using hF)
    obtain ⟨θ₁, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi t))).exists
    have hw : G.chargeCensusWall γ s < (θ₁ : EReal) := by
      rw [ht]; exact EReal.coe_lt_coe_iff.2 h2
    refine ⟨θ₁, hw, ?_⟩
    have hs := summable_of_chargeCensus_ne_top (chargeCensus_ne_top_of_wall_lt hadm hw s)
    refine h1.le.trans ?_
    simp only [one_mul]
    exact hs.sum_le_tsum F fun _ _ => (Real.exp_pos _).le

/-- **Not both**: where the census is one at some point above the abscissa, it is above one at the
abscissa. Here `G` is admissible from `s` at the charge `γ`. -/
theorem not_wall_le_one_of_chargeCensus_eq_one (hadm : G.IsAdmissibleGrammar s γ) {θ t : ℝ}
    (hθ : G.chargeCensusWall γ s < (θ : EReal)) (h : G.chargeCensus γ θ s = 1)
    (ht : G.chargeCensusWall γ s = (t : EReal)) : ¬ G.chargeCensus γ t s ≤ 1 := fun hle => by
  rw [ht, EReal.coe_lt_coe_iff] at hθ
  have h1 := chargeCensus_lt_of_lt hadm (ne_top_of_le_ne_top ENNReal.one_ne_top hle) hθ
  rw [h] at h1
  exact absurd (h1.trans_le hle) (lt_irrefl _)

/-- **The best rate is attained exactly once.** Where the census is one at `θ`, a law on the
derivations from `s` of expected charge `c` has entropy at most `θ·c`, with equality exactly at the
maximum-entropy law at `θ`. Here `G` is admissible from `s` at the charge `γ`, and the law is a
nonnegative `q` of sum one whose expected charge, the sum of `q τ` times the charge of `τ`, is a
finite number `c`. -/
theorem tsum_negMulLog_le_mul_of_chargeCensus_eq_one (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ}
    (h : G.chargeCensus γ θ s = 1) {q : G.Derivation s → ℝ} (hq0 : ∀ τ, 0 ≤ q τ)
    (hq : HasSum q 1) {c : ℝ} (hc : HasSum (fun τ => q τ * τ.pathStat γ) c) :
    ∑' τ, Real.negMulLog (q τ) ≤ θ * c ∧
      (∑' τ, Real.negMulLog (q τ) = θ * c ↔ ∀ τ, q τ = τ.prob (G.maxEntropyRows γ θ)) := by
  have hZ : G.chargeCensus γ θ s ≠ ⊤ := by rw [h]; exact ENNReal.one_ne_top
  have hsum := summable_of_chargeCensus_ne_top hZ
  have h1 : ∑' τ : G.Derivation s, Real.exp (-(θ * τ.pathStat γ)) = 1 := by
    have h2 := toReal_chargeCensus γ θ s
    rw [h, ENNReal.toReal_one] at h2
    exact h2.symm
  have hle := Real.tsum_negMulLog_le_mul_add_log_tsum_exp hsum hq0 hq hc
  have hiff := Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff hsum hq0 hq hc
  rw [h1, Real.log_one, add_zero] at hle hiff
  refine ⟨hle, hiff.trans (funext_iff.trans (forall_congr' fun τ => ?_))⟩
  rw [prob_maxEntropyRows_eq_expSum hadm hZ, InformationTheory.expSum, h1]

/-- **Every derivation has the same surprisal per unit of charge** under the maximum-entropy law at
a point `θ` where the census is one: `−ln P(τ) = θ·Γ_γ(τ)`. Here `G` is admissible from `s` at the
charge `γ`. -/
theorem neg_log_prob_maxEntropyRows_of_chargeCensus_eq_one (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensus γ θ s = 1) (τ : G.Derivation s) :
    -Real.log (τ.prob (G.maxEntropyRows γ θ)) = θ * τ.pathStat γ := by
  have hZ : G.chargeCensus γ θ s ≠ ⊤ := by rw [h]; exact ENNReal.one_ne_top
  rw [prob_maxEntropyRows_eq_expSum hadm hZ, ← toReal_chargeCensus, h, ENNReal.toReal_one,
    div_one, Real.log_exp, neg_neg]

/-- **At the wall the best rate is not attained.** Where the census is at most one at the abscissa
`t`, every law on the derivations from `s` of finite expected charge `c` has entropy below `t·c`.
Here `G` is admissible from `s` at the charge `γ`, and the law is a nonnegative `q` of sum one whose
expected charge, the sum of `q τ` times the charge of `τ`, is a finite number `c`. -/
theorem tsum_negMulLog_lt_mul_of_wall_le_one (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ}
    (ht : G.chargeCensusWall γ s = (t : EReal)) (h : G.chargeCensus γ t s ≤ 1)
    {q : G.Derivation s → ℝ} (hq0 : ∀ τ, 0 ≤ q τ) (hq : HasSum q 1) {c : ℝ}
    (hc : HasSum (fun τ => q τ * τ.pathStat γ) c) : ∑' τ, Real.negMulLog (q τ) < t * c := by
  have hZ : G.chargeCensus γ t s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hsum := summable_of_chargeCensus_ne_top hZ
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  have h1 : ∑' τ : G.Derivation s, Real.exp (-(t * τ.pathStat γ)) ≤ 1 := by
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [toReal_chargeCensus, ENNReal.toReal_one] at h2
  have h0 := Real.tsum_exp_neg_mul_pos hsum
  have hle := Real.tsum_negMulLog_le_mul_add_log_tsum_exp hsum hq0 hq hc
  have hlog := Real.log_nonpos h0.le h1
  refine lt_of_le_of_ne (by linarith) fun heq => ?_
  have hq' := (Real.tsum_negMulLog_eq_mul_add_log_tsum_exp_iff hsum hq0 hq hc).1
    (le_antisymm hle (by linarith))
  have htop := tsum_prob_mul_pathStat_maxEntropyRows_eq_top hadm ht hZ
  have hterm : ∀ τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.maxEntropyRows γ t)) *
      ENNReal.ofReal (τ.pathStat γ) = ENNReal.ofReal (q τ * τ.pathStat γ) := fun τ => by
    rw [ENNReal.ofReal_mul (hq0 τ), hq', prob_maxEntropyRows_eq_expSum hadm hZ]
    rfl
  rw [tsum_congr hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun τ => mul_nonneg (hq0 τ) (pathStat_nonneg_of_pos hadm.charge_pos τ)) hc.summable] at htop
  exact ENNReal.ofReal_ne_top htop

/-- **At the wall the best rate is approached.** Where the census is at most one at the abscissa
`t`, the entropy of the maximum-entropy law at `θ` divided by its expected charge tends to `t` as
`θ` decreases to `t`; the expected charge leaves every bound on the way. Here `G` is admissible from
`s` at the charge `γ`. -/
theorem tendsto_maxEntropy_rate_nhdsGT (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ}
    (ht : G.chargeCensusWall γ s = (t : EReal)) (h : G.chargeCensus γ t s ≤ 1) :
    Tendsto (fun θ => ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ)
        (𝓝[>] t) atTop ∧
      Tendsto (fun θ => (∑' τ : G.Derivation s, Real.negMulLog (τ.prob (G.maxEntropyRows γ θ))) /
        ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) (𝓝[>] t) (𝓝 t) := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have : Nonempty (G.Derivation s) := ⟨τ₀⟩
  have hZ : G.chargeCensus γ t s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  have hinf : Infinite (G.Derivation s) := by
    by_contra hcon
    rw [not_infinite_iff_finite] at hcon
    rw [chargeCensusWall_eq_bot_of_finite γ hcon] at ht
    exact EReal.bot_ne_coe t ht
  have hw : ∀ {θ : ℝ}, t < θ → G.chargeCensusWall γ s < (θ : EReal) := fun hθ => by
    rw [ht]; exact EReal.coe_lt_coe_iff.2 hθ
  obtain ⟨t', ht', htop⟩ := exists_tendsto_maxEntropy_expectedCharge_nhdsGT hadm hinf
  obtain rfl : t = t' := EReal.coe_injective (ht.symm.trans ht')
  refine ⟨htop, ?_⟩
  have hlog : ∀ {θ : ℝ}, G.chargeCensus γ θ s ≠ ⊤ → 0 < (G.chargeCensus γ θ s).toReal :=
    fun hθ => by
      rw [toReal_chargeCensus]
      exact InformationTheory.expSum_pos (summable_of_chargeCensus_ne_top hθ)
  have hmono : ∀ {θ θ' : ℝ}, G.chargeCensus γ θ s ≠ ⊤ → θ < θ' →
      (G.chargeCensus γ θ' s).toReal ≤ (G.chargeCensus γ θ s).toReal := fun hθ hlt =>
    ENNReal.toReal_mono hθ (chargeCensus_lt_of_lt hadm hθ hlt).le
  have hsmall : Tendsto (fun θ => Real.log (G.chargeCensus γ θ s).toReal /
      ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ) (𝓝[>] t) (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero
      (b := Real.log (G.chargeCensus γ (t + 1) s).toReal) (B := 0) ?_ ?_ htop
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with θ hθ
      exact Real.log_le_log (hlog (chargeCensus_ne_top_of_wall_lt hadm (hw (lt_add_one t)) s))
        (hmono (chargeCensus_ne_top_of_wall_lt hadm (hw hθ.1) s) hθ.2)
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      refine Real.log_nonpos ENNReal.toReal_nonneg ((hmono hZ hθ).trans ?_)
      exact ENNReal.toReal_mono ENNReal.one_ne_top h
  have hid : Tendsto (fun θ : ℝ => θ) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsum := hid.add hsmall
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, htop.eventually_gt_atTop 0] with θ hθ hpos
  have hg := (maxEntropy_gibbs hadm (hw hθ)
    (summable_prob_maxEntropyRows_mul_pathStat hadm θ (hw hθ)).hasSum).2.2.1
  rw [hg.tsum_eq]
  field_simp

/-- The values of entropy divided by expected charge, over the laws on the derivations from `s` with
finite expected charge at `γ`. JUNK VALUE: a law of expected charge `0`, or whose entropy series
diverges, contributes `0`. -/
def entropyPerChargeRates (G : Skeleton V) (γ : G.ProdFun) (s : V) : Set ℝ :=
  {x | ∃ (q : G.Derivation s → ℝ) (c : ℝ), (∀ τ, 0 ≤ q τ) ∧ HasSum q 1 ∧
    HasSum (fun τ => q τ * τ.pathStat γ) c ∧ x = (∑' τ, Real.negMulLog (q τ)) / c}

/-- The expected charge of a law on the derivations is positive. Here `G` is admissible from `s` at
the charge `γ`, and the law is a nonnegative `q` of sum one whose expected charge, the sum of `q τ`
times the charge of `τ`, is a finite number `c`. -/
theorem expectedCharge_pos_of_hasSum (hadm : G.IsAdmissibleGrammar s γ) {q : G.Derivation s → ℝ}
    (hq0 : ∀ τ, 0 ≤ q τ) (hq : HasSum q 1) {c : ℝ}
    (hc : HasSum (fun τ => q τ * τ.pathStat γ) c) : 0 < c := by
  obtain ⟨m, hm, hle⟩ := exists_pos_le_pathStat hadm
  have h := hasSum_le (fun τ => mul_le_mul_of_nonneg_left (hle τ) (hq0 τ)) (hq.mul_right m) hc
  linarith

/-- Above the abscissa, the entropy of the maximum-entropy law divided by its expected charge is one
of the rates of `Skeleton.entropyPerChargeRates`. Here `G` is admissible from `s` at the charge `γ`.
-/
theorem maxEntropy_rate_mem (hadm : G.IsAdmissibleGrammar s γ) {θ : ℝ}
    (hθ : G.chargeCensusWall γ s < (θ : EReal)) :
    (∑' τ : G.Derivation s, Real.negMulLog (τ.prob (G.maxEntropyRows γ θ))) /
        ∑' τ : G.Derivation s, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ ∈
      G.entropyPerChargeRates γ s := by
  have hc := (summable_prob_maxEntropyRows_mul_pathStat hadm θ hθ).hasSum
  have hg := maxEntropy_gibbs hadm hθ hc
  exact ⟨_, _, hg.1, hg.2.1, hc, rfl⟩

/-- **The best rate of entropy per unit of charge.** At an admissible grammar there is a least `θ`
at which the charge census from `s` is at most one. It is the least upper bound of the entropy per
unit of expected charge over all laws on the derivations from `s` with finite expected charge, and
some law attains it exactly when `θ` lies above the abscissa of convergence. -/
theorem exists_isLeast_and_isLUB_entropyPerChargeRates (hadm : G.IsAdmissibleGrammar s γ) :
    ∃ θ : ℝ, IsLeast {θ : ℝ | G.chargeCensus γ θ s ≤ 1} θ ∧
      IsLUB (G.entropyPerChargeRates γ s) θ ∧
      (θ ∈ G.entropyPerChargeRates γ s ↔ G.chargeCensusWall γ s < (θ : EReal)) := by
  have hfin : ∀ {x : ℝ}, G.chargeCensus γ x s ≤ 1 → G.chargeCensus γ x s ≠ ⊤ := fun hx =>
    ne_top_of_le_ne_top ENNReal.one_ne_top hx
  rcases existsUnique_chargeCensus_eq_one_or_wall_le_one hadm with ⟨θ, ⟨hθ, h⟩, -⟩ | ⟨t, ht, h⟩
  · have hmem : θ ∈ G.entropyPerChargeRates γ s := by
      have hc := (summable_prob_maxEntropyRows_mul_pathStat hadm θ hθ).hasSum
      have hg := maxEntropy_gibbs hadm hθ hc
      have hpos := expectedCharge_pos_of_hasSum hadm hg.1 hg.2.1 hc
      refine ⟨_, _, hg.1, hg.2.1, hc, ?_⟩
      rw [((tsum_negMulLog_le_mul_of_chargeCensus_eq_one hadm h hg.1 hg.2.1 hc).2).2 fun _ => rfl,
        mul_div_cancel_right₀ _ hpos.ne']
    refine ⟨θ, ⟨h.le, fun x hx => ?_⟩, ⟨?_, fun b hb => hb hmem⟩, iff_of_true hmem hθ⟩
    · by_contra hlt
      have h1 := chargeCensus_lt_of_lt hadm (hfin hx) (not_le.1 hlt)
      rw [h] at h1
      exact absurd (h1.trans_le hx) (lt_irrefl _)
    · rintro x ⟨q, c, hq0, hq, hc, rfl⟩
      rw [div_le_iff₀ (expectedCharge_pos_of_hasSum hadm hq0 hq hc)]
      exact (tsum_negMulLog_le_mul_of_chargeCensus_eq_one hadm h hq0 hq hc).1
  · have hlt : ∀ x ∈ G.entropyPerChargeRates γ s, x < t := by
      rintro x ⟨q, c, hq0, hq, hc, rfl⟩
      rw [div_lt_iff₀ (expectedCharge_pos_of_hasSum hadm hq0 hq hc)]
      exact tsum_negMulLog_lt_mul_of_wall_le_one hadm ht h hq0 hq hc
    refine ⟨t, ⟨h, fun x hx => ?_⟩, ⟨fun x hx => (hlt x hx).le, fun b hb => ?_⟩,
      iff_of_false (fun hx => lt_irrefl _ (hlt t hx)) (by rw [ht]; exact lt_irrefl _)⟩
    · have h1 := chargeCensusWall_le_of_ne_top (hfin hx)
      rw [ht] at h1
      exact EReal.coe_le_coe_iff.1 h1
    · refine le_of_tendsto (tendsto_maxEntropy_rate_nhdsGT hadm ht h).2 ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact hb (maxEntropy_rate_mem hadm (by rw [ht]; exact EReal.coe_lt_coe_iff.2 hθ))

/-- **One derivation: the best rate is zero.** On a grammar admissible from `s`, if `s` has only one
derivation, the entropy per unit of expected charge has least upper bound `0`. -/
theorem isLUB_entropyPerChargeRates_of_subsingleton (hadm : G.IsAdmissibleGrammar s γ)
    (h : Subsingleton (G.Derivation s)) :
    IsLUB (G.entropyPerChargeRates γ s) 0 := by
  obtain ⟨τ₀⟩ := G.nonempty_derivation_of_isProductive (hadm.productive s)
  have hz : G.chargeCensus γ 0 s = 1 := by
    rw [chargeCensus_eq, tsum_eq_single τ₀ fun τ hτ => absurd (Subsingleton.elim τ τ₀) hτ]
    simp
  obtain ⟨θ, hθl, hθb, -⟩ := exists_isLeast_and_isLUB_entropyPerChargeRates hadm
  have h0 : θ = 0 := by
    refine le_antisymm (hθl.2 hz.le) (not_lt.1 fun hlt => ?_)
    have h3 := chargeCensus_lt_of_lt hadm (ne_top_of_le_ne_top ENNReal.one_ne_top hθl.1) hlt
    rw [hz] at h3
    exact absurd (h3.trans_le hθl.1) (lt_irrefl _)
  exact h0 ▸ hθb

/-- **The entropy series converges at every law of finite expected charge**, on a grammar admissible
from `s`. -/
theorem summable_negMulLog_of_hasSum_pathStat (hadm : G.IsAdmissibleGrammar s γ)
    {q : G.Derivation s → ℝ} (hq0 : ∀ τ, 0 ≤ q τ)
    (hq : HasSum q 1) {c : ℝ} (hc : HasSum (fun τ => q τ * τ.pathStat γ) c) :
    Summable fun τ => Real.negMulLog (q τ) := by
  obtain ⟨θ, hθl, -, -⟩ := exists_isLeast_and_isLUB_entropyPerChargeRates hadm
  exact Real.summable_negMulLog_of_summable_exp_neg_mul
    (summable_of_chargeCensus_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hθl.1)) hq0 hq hc

end Skeleton

end PricedGrammars

end
