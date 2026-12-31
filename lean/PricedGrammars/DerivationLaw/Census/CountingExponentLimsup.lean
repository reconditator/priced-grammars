/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.AlmostSureExponent
public import PricedGrammars.DerivationLaw.Census.CensusPressure
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.DerivationLaw.Census.PressureWeightForm
import PricedGrammars.DerivationLaw.Census.PricedDiscoveryLaw
import PricedGrammars.DerivationLaw.Census.WideningCertificate

/-!
# The upper counting exponent is the discovery exponent

A skeleton with priced rows has, from each start rule, a law on its derivations.
Its **counting function** `ν(x)` counts the derivations of probability at least `1/x`, and its
**discovery exponent** `β*` is the abscissa past which the powered derivation sum
`Y(β) = Σ_τ P(τ)^β` is finite. This file proves, with no regularity hypothesis on the counting
function, that `β*` is exactly the upper exponent of `ν`:

    `limsup_{x → ∞} log ν(x) / log x = β*`,

and that it is almost surely the upper exponent of the number `U(N)` of distinct derivations among
the first `N` independent draws:

    `limsup_{N → ∞} log U(N) / log N = β*` almost surely.

The ceilings are the counting ceiling `ν(x) ≤ x^β Y(β)` and the almost-sure ceiling. The floors
are proved here. The deterministic floor is a converse of the counting ceiling: a
polynomial bound `ν(2^k) ≤ (2^k)^b` along the doubling grid makes `Y(β)` finite for every `β > b`
(each derivation is charged to the first dyadic level that contains it). So below `β*` the
counting function exceeds `N^β` infinitely often. The almost-sure floor runs Chebyshev and
Borel–Cantelli along a sparse subsequence of those horizons, fed by the occupancy floor
`𝔼 U(N) ≥ (1 − e⁻¹) ν(N)` and the variance budget `Var U(N) ≤ 𝔼 U(N)`; the abstract
almost-sure frequent floor it applies (a variance budget and a mean floor holding infinitely often
give the upper exponent almost surely) is another module's lemma,
`ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log` of `AlmostSureExponent`.

## Main results

* `CountingExponentLimsup.tsum_rpow_ne_top_of_eventually_nu_le` — **the converse counting bound**:
  an eventual polynomial bound of order `b ≥ 0` on the threshold counting function of a summable
  weight with values in `[0, 1]`, along the doubling grid, makes the powered sum finite at every
  order `β > b`.
* `CountingExponentLimsup.ae_le_limsup_log_distinctCountUpto` — **the almost-sure floor**: at
  every order `0 < β < β*`, almost every run of draws has upper log-ratio exponent of the distinct
  count at least `β` (priced rows).
* `CountingExponentLimsup.frequently_rpow_lt_countingFunction` — at a nonnegative order `β` below
  the discovery exponent the counting function exceeds `N^β` for infinitely many `N`.
* `CountingExponentLimsup.limsup_log_countingFunction_div_log` — **the upper counting exponent**
  equals the discovery exponent.
* `CountingExponentLimsup.ae_limsup_log_distinctCountUpto_eq` — **the almost-sure upper exponent**
  of the distinct count equals the discovery exponent.
* `CountingExponentLimsup.mul_countingFunction_le_integral` — the expected distinct count of the
  first `N ≥ 1` draws is at least `(1 − e⁻¹)` times the counting function at `N`.
* `DiscoveryRatioJump.not_tendsto_div_of_jumps` — a ratio `u/v` whose numerator is nonnegative,
  grows by at most one per step to infinity and eventually dominates a positive multiple of a
  positive `v`, has no finite limit when `v` infinitely often grows by a factor `≥ 1/θ > 1`.

## Modeling decisions

* **The assignment is drawn.** Every statement on a skeleton carries the hypothesis that the rows
  are a pricing's output or a cut pricing's drawn rows, which makes them a proper law; a statement
  on draws takes the properness as an argument, since the derivation law is formed from it. Nothing
  is assumed of the charge, the shares or the solved charges beyond that, and no
  probability is formed or edited here: the derivation law is that of these rows.
* **Upper exponents, not limits.** Both identities are about `limsup`. The ratio is eventually in
  `[0, 1]` (a count of horizon-`x` derivations is at most `x`, and the logarithm of a natural
  number is nonnegative), so the real `limsup` is not a junk value.
* **The finite case is included.** Nothing here assumes infinitely many derivations: with finitely
  many, both sides are `0`, and the proofs cover that case without a split.

## Scope

1. **No limit.** Whether `log ν(x) / log x` converges without a regularity hypothesis is not
   decided here; only the upper exponent is identified.
2. **No lower exponent.** Nothing is said about the `liminf` of either ratio.
3. **No rate.** Nothing is said about the speed at which the ratios approach their upper limits.

## Tags

counting function, discovery exponent, powered sum, distinct count, Borel–Cantelli, Chebyshev
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountingExponentLimsup

/-! ### The converse counting bound -/

section Converse

variable {T : Type*} {p : T → ℝ}

/-- **The converse counting bound.** If a summable weight with values in `[0, 1]` has an eventual
polynomial bound `ν(2^k) ≤ (2^b)^k` of order `b ≥ 0` along the doubling grid, then its powered sum
`Σ_τ p(τ)^β` is finite at every order `β > b`. Each atom is charged to the first dyadic threshold it
clears. -/
theorem tsum_rpow_ne_top_of_eventually_nu_le (hp0 : ∀ τ, 0 ≤ p τ) (hp1 : ∀ τ, p τ ≤ 1)
    (hsum : Summable p) {b β : ℝ} (hb : 0 ≤ b) (hbβ : b < β)
    (h : ∀ᶠ k : ℕ in atTop, (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ) ≤ ((2 : ℝ) ^ b) ^
        k) :
    ∑' τ, ENNReal.ofReal (p τ) ^ β ≠ ⊤ := by
  have hβ : 0 < β := lt_of_le_of_lt hb hbβ
  set q : ℝ := (1 / 2 : ℝ) ^ β with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hsq0 : 0 < (2 : ℝ) ^ b * q := by positivity
  have hsq : (2 : ℝ) ^ b * q < 1 := by
    rw [hq, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow, mul_one_div,
      div_lt_one (by positivity)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hbβ
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  set M : ℝ := (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ K) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hbound : ∀ k : ℕ, (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ) ≤ M + ((2 : ℝ) ^ b) ^
      k := by
    intro k
    rcases le_total K k with hk | hk
    · linarith [hK k hk]
    · have hmono := ProbabilityTheory.Occupancy.nu_mono hsum (by positivity : (0 : ℝ) < 2 ^ k)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
      have h2 : (0 : ℝ) ≤ ((2 : ℝ) ^ b) ^ k := by positivity
      have hle : (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ) ≤ M := Nat.cast_le.2 hmono
      linarith
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (2 ^ β * q ^ k) with hc
  have hpt : ∀ τ, ENNReal.ofReal (p τ) ^ β ≤
      ∑' k : ℕ, (ProbabilityTheory.Occupancy.heavySet p ((2 : ℝ) ^ k)).indicator (fun _ => c k) τ
          := by
    intro τ
    rcases (hp0 τ).eq_or_lt with h0 | hpos
    · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hβ]
      exact zero_le
    obtain ⟨k, hk1, hk2⟩ := ProbabilityTheory.Occupancy.exists_dyadic_level hpos (hp1 τ)
    have hmem : τ ∈ ProbabilityTheory.Occupancy.heavySet p ((2 : ℝ) ^ k) := by
      rw [ProbabilityTheory.Occupancy.mem_heavySet_iff, ← one_div_pow]
      exact hk1
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [Set.indicator_of_mem hmem, ENNReal.ofReal_rpow_of_nonneg (hp0 τ) hβ.le]
    apply ENNReal.ofReal_le_ofReal
    calc p τ ^ β ≤ (2 * (1 / 2 : ℝ) ^ k) ^ β := Real.rpow_le_rpow (hp0 τ) hk2 hβ.le
      _ = 2 ^ β * q ^ k := by
        rw [Real.mul_rpow (by norm_num) (by positivity), hq, Real.rpow_pow_comm (by norm_num)]
  have hcol : ∀ k : ℕ, ∑' τ, (ProbabilityTheory.Occupancy.heavySet p ((2 : ℝ) ^ k)).indicator
      (fun _ => c k) τ = (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ≥0∞) * c k := by
    intro k
    have hfin := ProbabilityTheory.Occupancy.finite_heavySet hsum (by positivity : (0 : ℝ) < 2 ^ k)
    rw [← tsum_subtype, ENNReal.tsum_const, ProbabilityTheory.Occupancy.nu]
    change ((Set.encard _ : ℕ∞) : ℝ≥0∞) * c k = _
    rw [← hfin.cast_ncard_eq]
    rfl
  have hterm : ∀ k : ℕ, (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ≥0∞) * c k ≤
      ENNReal.ofReal (2 ^ β * M * q ^ k + 2 ^ β * ((2 : ℝ) ^ b * q) ^ k) := by
    intro k
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc (ProbabilityTheory.Occupancy.nu p ((2 : ℝ) ^ k) : ℝ) * (2 ^ β * q ^ k)
        ≤ (M + ((2 : ℝ) ^ b) ^ k) * (2 ^ β * q ^ k) :=
          mul_le_mul_of_nonneg_right (hbound k) (by positivity)
      _ = 2 ^ β * M * q ^ k + 2 ^ β * ((2 : ℝ) ^ b * q) ^ k := by rw [mul_pow]; ring
  have hsummable : Summable fun k : ℕ => 2 ^ β * M * q ^ k + 2 ^ β * ((2 : ℝ) ^ b * q) ^ k :=
    ((summable_geometric_of_lt_one hq0.le hq1).mul_left _).add
      ((summable_geometric_of_lt_one hsq0.le hsq).mul_left _)
  have hle : ∑' τ, ENNReal.ofReal (p τ) ^ β ≤
      ENNReal.ofReal (∑' k : ℕ, (2 ^ β * M * q ^ k + 2 ^ β * ((2 : ℝ) ^ b * q) ^ k)) := by
    refine (ENNReal.tsum_le_tsum hpt).trans ?_
    rw [ENNReal.tsum_comm, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsummable]
    exact ENNReal.tsum_le_tsum fun k => (hcol k).le.trans (hterm k)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

end Converse

/-! ### The almost-sure frequent floor -/

/-! ### The discovery exponent as an upper exponent -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **Below the discovery exponent the counting function is frequently large**: for every order
`0 ≤ β < β*`, `ν(N) > N^β` for infinitely many `N`. Here `Q` is priced rows. -/
theorem frequently_rpow_lt_countingFunction
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β < G.discoveryExponent Q s) :
    ∃ᶠ N : ℕ in atTop, (N : ℝ) ^ β < G.countingFunction Q s N := by
  have hQp := Skeleton.isProperLaw_of_isDrawnRows hQ
  by_contra hcon
  rw [not_frequently] at hcon
  have hgrid : ∀ᶠ k : ℕ in atTop, (ProbabilityTheory.Occupancy.nu (fun τ : G.Derivation s => τ.prob
      Q)
      ((2 : ℝ) ^ k) : ℝ) ≤ ((2 : ℝ) ^ β) ^ k := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : 1 < 2)).eventually hcon]
      with k hk
    have hk' := not_lt.1 hk
    rw [← ProbabilityTheory.Occupancy.rpow_two_pow]
    push_cast at hk'
    exact hk'
  have hfin := tsum_rpow_ne_top_of_eventually_nu_le
    (fun τ => EntropyLedger.prob_nonneg hQp τ) (fun τ => EntropyLedger.prob_le_one hQp τ)
    (PricedDiscoveryLaw.summable_prob hQ s) hβ0
    (by linarith : β < (β + G.discoveryExponent Q s) / 2) hgrid
  have hmem : (β + G.discoveryExponent Q s) / 2 ∈
      {β : ℝ | 0 ≤ β ∧ G.poweredSum Q β s ≠ ⊤} := ⟨by linarith, hfin⟩
  have hle : G.discoveryExponent Q s ≤ (β + G.discoveryExponent Q s) / 2 :=
    (Skeleton.discoveryExponent_eq G Q s).trans_le (csInf_le ⟨0, fun _ h => h.1⟩ hmem)
  linarith

/-- The counting log-ratio lies in `[0, 1]` at every horizon `x > 1`. Here `Q` is drawn rows. -/
theorem log_countingFunction_div_log_mem
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) {x : ℝ} (hx : 1 < x) :
    0 ≤ Real.log (G.countingFunction Q s x) / Real.log x ∧
      Real.log (G.countingFunction Q s x) / Real.log x ≤ 1 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hle := WideningCertificate.countingFunction_le_self hQ s (by linarith : 0 < x)
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) hL.le, (div_le_one hL).2 ?_⟩
  rcases Nat.eq_zero_or_pos (G.countingFunction Q s x) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hL.le
  · exact Real.log_le_log (by exact_mod_cast hpos) hle

/-- **The upper counting exponent is the discovery exponent**:
`limsup_{x → ∞} log ν(x) / log x = β*`, with no regularity hypothesis on the counting function. Here
`Q` is priced rows. -/
theorem limsup_log_countingFunction_div_log
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    limsup (fun x : ℝ => Real.log (G.countingFunction Q s x) / Real.log x) atTop =
      G.discoveryExponent Q s := by
  set f : ℝ → ℝ := fun x => Real.log (G.countingFunction Q s x) / Real.log x with hf
  have hev0 : ∀ᶠ x in atTop, 0 ≤ f x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact (log_countingFunction_div_log_mem hQ s hx).1
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (a := 1)
      (by filter_upwards [eventually_gt_atTop 1] with x hx using
        (log_countingFunction_div_log_mem hQ s hx).2)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop f := isCoboundedUnder_le_of_eventually_le atTop hev0
  have hγ0 := PricedDiscoveryLaw.discoveryExponent_nonneg hQ s
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    set β : ℝ := G.discoveryExponent Q s + ε / 2 with hβdef
    have hβ0 : 0 ≤ β := by positivity
    have hY := PricedDiscoveryLaw.poweredSum_ne_top_of_lt hQ
      (show G.discoveryExponent Q s < β by linarith)
    set Y : ℝ := max (G.poweredSum Q β s).toReal 1 with hYdef
    have hY1 : 1 ≤ Y := le_max_right _ _
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY1
    refine limsup_le_of_le hcob ?_
    filter_upwards [eventually_gt_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log Y / ε)] with x hx hlogx
    have hL : 0 < Real.log x := Real.log_pos hx
    have hceil := PricedDiscoveryLaw.countingFunction_le_rpow_mul_poweredSum hQ s hβ0
      (by linarith : (0 : ℝ) < x)
    have hreal : (G.countingFunction Q s x : ℝ) ≤ x ^ β * Y := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by
        exact ENNReal.rpow_ne_top_of_nonneg hβ0 ENNReal.ofReal_ne_top) hY) hceil
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (by linarith)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have hsplit : Real.log Y ≤ ε / 2 * Real.log x := by
      rw [div_le_iff₀ hε] at hlogx
      linarith
    change Real.log (G.countingFunction Q s x) / Real.log x ≤ G.discoveryExponent Q s + ε
    rw [div_le_iff₀ hL]
    rcases Nat.eq_zero_or_pos (G.countingFunction Q s x) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      positivity
    · have hxβ : 0 < x ^ β := Real.rpow_pos_of_pos (by linarith) β
      have hlog : Real.log (G.countingFunction Q s x) ≤ β * Real.log x + Real.log Y := by
        have := Real.log_le_log (by exact_mod_cast hpos) hreal
        rwa [Real.log_mul hxβ.ne' (by linarith), Real.log_rpow (by linarith)] at this
      nlinarith
  · have hL0 : 0 ≤ limsup f atTop := le_limsup_of_frequently_le hev0.frequently hbdd
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    rcases lt_or_ge c 0 with hc0 | hc0
    · linarith
    have hfreq := frequently_rpow_lt_countingFunction hQ s hc0 hc
    have hfreq' : ∃ᶠ N : ℕ in atTop, c ≤ f N := by
      refine (hfreq.and_eventually (eventually_ge_atTop 2)).mono fun N ⟨hN, hN2⟩ => ?_
      have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hN2
      have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
      have hNc : 0 < (N : ℝ) ^ c := Real.rpow_pos_of_pos (by linarith) c
      have hlog := Real.log_lt_log hNc hN
      rw [Real.log_rpow (by linarith)] at hlog
      change c ≤ Real.log (G.countingFunction Q s N) / Real.log N
      rw [le_div_iff₀ hL]
      linarith
    exact le_limsup_of_frequently_le (tendsto_natCast_atTop_atTop.frequently hfreq') hbdd

/-- The expected distinct count of the first `N` draws, in real form, is at least `(1 − e⁻¹)` times
the counting function at `N`. Here `Q` is proper drawn rows and `1 ≤ N`. -/
theorem mul_countingFunction_le_integral
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {N : ℕ}
    (hN : 1 ≤ N) :
    (1 - Real.exp (-1)) * (G.countingFunction Q s N : ℝ) ≤
      ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω
        ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) := by
  have hprob := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have hc : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)
    linarith
  have hfloor := PricedDiscoveryLaw.mul_countingFunction_le_lintegral hQ hQp s hN
  set μ := Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s) with hμ
  have hint : ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto N ω ∂μ =
      (∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample N
          ω) : ℝ≥0∞) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω => ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω)
      (ProbabilityTheory.Occupancy.measurable_distinctCountUpto N).aestronglyMeasurable]
    congr 2
    funext ω
    exact ENNReal.ofReal_natCast _
  have hne : ∫⁻ ω, (ProbabilityTheory.Occupancy.distinctCount
      (ProbabilityTheory.Occupancy.prefixSample N ω) : ℝ≥0∞) ∂μ
      ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, (N : ℝ≥0∞) ∂μ) ?_ ?_
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.natCast_ne_top N
    · refine lintegral_mono fun ω => ?_
      have h : (ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample
          N ω) : ℝ) ≤ N :=
        ProbabilityTheory.Occupancy.distinctCountUpto_le N ω
      exact Nat.cast_le.2 (Nat.cast_le.1 h)
  rw [hint]
  have := ENNReal.toReal_mono hne hfloor
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_natCast] at this

/-- **Below the discovery exponent, almost surely**: for every order `0 < β < β*`, almost every run
of draws has upper log-ratio exponent of the distinct count at least `β`. Here `Q` is proper drawn
rows. -/
theorem ae_le_limsup_log_distinctCountUpto
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) {β : ℝ}
    (hβ0 : 0 < β) (hβ : β < G.discoveryExponent Q s) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      β ≤ limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) /
        Real.log N) atTop := by
  have hprob := BatchCollision.isProbabilityMeasure_derivationMeasure hQ hQp s
  have hc : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0)
    linarith
  refine ProbabilityTheory.Occupancy.ae_le_limsup_log_div_log (X := fun N
      => ProbabilityTheory.Occupancy.distinctCountUpto N)
    (fun N => ProbabilityTheory.Occupancy.memLp_distinctCountUpto _ N)
    (fun N => ProbabilityTheory.Occupancy.variance_distinctCountUpto_le _ N)
    ProbabilityTheory.Occupancy.distinctCountUpto_nonneg
        ProbabilityTheory.Occupancy.distinctCountUpto_le hc hβ0 ?_
  refine ((frequently_rpow_lt_countingFunction hQ s hβ0.le hβ).and_eventually
    (eventually_ge_atTop 1)).mono fun N ⟨hN, hN1⟩ => ?_
  exact le_trans (mul_le_mul_of_nonneg_left hN.le hc.le)
    (mul_countingFunction_le_integral hQ hQp s hN1)

/-- **The almost-sure upper exponent of the distinct count is the discovery exponent**: almost every
run of draws has `limsup_N log U(N) / log N = β*`. Here `Q` is proper drawn rows. -/
theorem ae_limsup_log_distinctCountUpto_eq
    (hQ : Skeleton.IsDrawnRows G Q) (hQp : G.IsProperLaw Q) (s : V) :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      limsup (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log
          N)
        atTop = G.discoveryExponent Q s := by
  have hnn : ∀ ω : ℕ → G.Derivation s, 0 ≤ limsup (fun N : ℕ =>
      Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log N) atTop := by
    intro ω
    have hbdd : IsBoundedUnder (· ≤ ·) atTop
        (fun N : ℕ => Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log N) :=
      isBoundedUnder_of_eventually_le (a := 1) (by
        filter_upwards [eventually_ge_atTop 2] with N hN
        exact ProbabilityTheory.Occupancy.log_div_log_le_one hN
          (ProbabilityTheory.Occupancy.distinctCountUpto_nonneg N ω)
          (ProbabilityTheory.Occupancy.distinctCountUpto_le N ω))
    refine le_limsup_of_frequently_le (Eventually.frequently ?_) hbdd
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact ProbabilityTheory.Occupancy.zero_le_log_distinctCountUpto_div ω hN
  have hall : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => G.derivationMeasure Q hQp s),
      ∀ n : ℕ, G.discoveryExponent Q s - 1 / ((n : ℝ) + 1) ≤ limsup (fun N : ℕ =>
        Real.log (ProbabilityTheory.Occupancy.distinctCountUpto N ω) / Real.log N) atTop := by
    rw [ae_all_iff]
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    by_cases h : 0 < G.discoveryExponent Q s - 1 / ((n : ℝ) + 1)
    · exact ae_le_limsup_log_distinctCountUpto hQ hQp s h (by linarith)
    · exact Eventually.of_forall fun ω => le_trans (not_lt.1 h) (hnn ω)
  filter_upwards [hall, PricedDiscoveryLaw.ae_limsup_log_distinctCountUpto_le hQ hQp s]
    with ω h1 h2
  have hlim : Tendsto (fun n : ℕ => G.discoveryExponent Q s - 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (G.discoveryExponent Q s)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_sub (G.discoveryExponent Q s)
    simpa using this
  exact le_antisymm h2 (le_of_tendsto' hlim h1)

end Graph

end CountingExponentLimsup

open PricedGrammars.Skeleton in
/-- **A ratio cannot settle across fixed-fraction jumps of its denominator.** If the numerator is
nonnegative, grows by at most one per step and tends to infinity, eventually dominates a positive
multiple of a positive denominator, and the denominator infinitely often grows by a factor at
least `1/θ > 1` in one step, then the ratio has no finite limit. -/
theorem DiscoveryRatioJump.not_tendsto_div_of_jumps {u v : ℕ → ℝ} {a θ : ℝ} (ha : (0 : ℝ) < a)
    (hθ : θ < (1 : ℝ)) (hu0 : ∀ (N : ℕ), (0 : ℝ) ≤ u N)
    (hstep : ∀ (N : ℕ), u (N + (1 : ℕ)) ≤ u N + (1 : ℝ))
    (hutop : Filter.Tendsto u Filter.atTop Filter.atTop)
    (hfloor : ∀ᶠ (N : ℕ) in Filter.atTop, a * v N ≤ u N ∧ (0 : ℝ) < v N)
    (hjump : ∃ᶠ (N : ℕ) in Filter.atTop, v N ≤ θ * v (N + (1 : ℕ))) :
    ¬∃ L, Filter.Tendsto (fun N ↦ u N / v N) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hLa : a ≤ L := by
    refine ge_of_tendsto hL ?_
    filter_upwards [hfloor] with N hN
    rw [le_div_iff₀ hN.2]; linarith [hN.1]
  have hL0 : 0 < L := lt_of_lt_of_le ha hLa
  have hvtop : Tendsto v atTop atTop := by
    have h2 : ∀ᶠ N in atTop, u N / v N < 2 * L :=
      hL.eventually (gt_mem_nhds (by linarith))
    refine tendsto_atTop_mono' atTop ?_ (hutop.atTop_div_const (by linarith : 0 < 2 * L))
    filter_upwards [h2, hfloor] with N h hN
    rw [div_lt_iff₀ hN.2] at h
    rw [div_le_iff₀ (by linarith)]; linarith
  set ε := (1 - θ) * L / 8 with hε
  have hθ' : 0 < 1 - θ := by linarith
  have hεpos : 0 < ε := by positivity
  have h1 : ∀ᶠ N in atTop, |u N / v N - L| < ε := by
    have := Metric.tendsto_nhds.mp hL ε hεpos
    simpa [Real.dist_eq] using this
  have h1' : ∀ᶠ N in atTop, |u (N+1) / v (N+1) - L| < ε :=
    (tendsto_add_atTop_nat 1).eventually h1
  have h3 : ∀ᶠ N in atTop, 1 / ε < v (N + 1) :=
    (tendsto_add_atTop_nat 1).eventually (hvtop.eventually_gt_atTop _)
  obtain ⟨N, hj, hN1, hN2, hN3, hN4⟩ :=
    (hjump.and_eventually (h1.and (h1'.and (h3.and hfloor)))).exists
  obtain ⟨-, hvN⟩ := hN4
  have hv1 : 0 < v (N+1) := lt_trans (by positivity) hN3
  have hθ0 : 0 < θ := by
    by_contra h; push Not at h
    have : θ * v (N+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hv1.le
    linarith
  have hr1 := (abs_lt.mp hN2).1
  have hr0 := (abs_lt.mp hN1).2
  have hA : u (N+1) / v (N+1) ≤ u N / v (N+1) + 1 / v (N+1) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (hstep N) hv1.le
  have hB : 1 / v (N+1) < ε := by
    rw [div_lt_iff₀ hv1]; rw [div_lt_iff₀ hεpos] at hN3; linarith
  have hC : u N / v (N+1) ≤ θ * (u N / v N) := by
    rw [div_le_iff₀ hv1, mul_comm θ, mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
    rw [mul_comm]
    have hq : (θ * v (N + 1)) / v N ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hvN]; linarith
    calc u N = u N * 1 := by ring
      _ ≤ u N * ((θ * v (N + 1)) / v N) := mul_le_mul_of_nonneg_left hq (hu0 N)
      _ = _ := by ring
  have : L - ε < θ * (L + ε) + ε := by nlinarith
  nlinarith

end PricedGrammars
