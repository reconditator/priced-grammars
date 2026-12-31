/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CorpusCounts
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CorpusStrongLaw
import PricedGrammars.Estimation.CountDivergenceProjection

/-!
# The strong law of the count ratios at a used rule, for records that finish

Draw derivations `τ_0, τ_1, …` from `s` independently from a law `μ` that gives every derivation its
likelihood under proper rows `Q`. At a rule `R` that some derivation of positive likelihood uses,
this module proves that, almost surely, the number of applications of `R`'s productions in the first
`n` records tends to infinity and the share of a production `p` among them tends to `Q(p|R)`.
Nothing asks the expected number of applications to be finite: the rows may be critical, where every
record can finish while the expected size is infinite, and the strong law for sample means does not
apply to the counts.

## Main results

* `Skeleton.ae_tendsto_ofSeq_count_div_ruleCount` — along a data sample (`IsDataSample`) of a law
  with `μ {τ} = Q(τ)` at proper rows `Q`, almost surely, at every rule used by some derivation of
  positive likelihood, the rule count of the unweighted corpus of the first `n` records tends to
  infinity and every count ratio `count R p / ruleCount R` tends to `Q(p|R)`.
* `Skeleton.ae_tendsto_sum_useCount_div_of_measurable` — the same for measurable, independent,
  identically distributed records, written in use counts.
* `Skeleton.ae_eventually_sum_useCount_mul_lt` — the one-sided exponential bound behind it: along
  measurable, independent records of such a law, for a weight `a` on the productions of `R` with
  `|a| ≤ 1` and `ε, β > 0`, almost surely, eventually, whenever the applications of `R` number at
  least `β·n`, their `a`-weighted total stays below `(Σ_p Q(p|R) a(p) + ε)` times their number.
* `Skeleton.tsum_ofReal_prob_mul_exp_sum_useCount_le_one` — at proper rows `Q`, the exponential
  moment of a linear statistic of the use counts is at most one when the exponentiated weights
  average to one under every row of `Q`.

## Modeling decisions

* The records' law `μ` is any measure on the derivations from `s` with singleton masses
  `ENNReal.ofReal (Q(τ))`; the data model is `Skeleton.IsDataSample` (each record has law `μ`,
  the records are mutually independent), with records only almost-everywhere measurable; they are
  replaced by measurable versions, which changes no statement almost surely.
* Counts are the use counts `Derivation.useCount`; the corpus is `Corpus.ofSeq` at unit weights,
  whose counts are sums of use counts (`Corpus.ofSeq_count`).
* The proof is a Chernoff bound: the product over the records of `exp(λ·A − log b·N)`, `A` the
  weighted uses and `N` the uses of `R`, has expectation at most one because, record by record, it
  is the total likelihood of proper rows (`tsum_ofReal_prob_le_one`); Markov's inequality and
  Borel–Cantelli give the bound, and the strong law for the bounded indicator "the record uses
  `R`" makes the number of applications grow linearly. These rows are a device of the proof,
  never a law the module forms for the grammar.

## Scope

* Only the count ratios at one rule and the growth of the rule counts are claimed; no rate, no
  central limit theorem, and no statement about rules that no derivation of positive likelihood
  uses.
* The rows `Q` are proper; no subcriticality, positivity or finite expected size is assumed. When
  `μ` is not a probability measure no data sample of it exists, and the statements are vacuous.
* The corpus is unweighted (unit provenance weights).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **An exponential moment of the use counts.** At proper rows `Q`, for real weights `g` on the
productions with `Σ_p Q(p|T)·exp(g(T,p)) = 1` at every rule, the likelihoods of the derivations from
`s`, each times `exp(Σ_{T,p} useCount(T,p)·g(T,p))`, sum to at most one, with `useCount(T,p)` the
number of times the derivation applies the production `p` of `T`. -/
theorem tsum_ofReal_prob_mul_exp_sum_useCount_le_one {Q g : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hg : ∀ T, ∑ p, Q T p * Real.exp (g T p) = 1) (s : V) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob Q) *
      ENNReal.ofReal (Real.exp (∑ T, ∑ p, (τ.useCount ⟨T, p⟩ : ℝ) * g T p)) ≤ 1 := by
  have hQ' : G.IsProperLaw (fun T p => Q T p * Real.exp (g T p)) :=
    ⟨fun T p => mul_nonneg (hQ.1 T p) (Real.exp_pos _).le, fun T => hg T⟩
  refine le_trans (le_of_eq ?_) (tsum_ofReal_prob_le_one hQ' s)
  refine tsum_congr fun τ => ?_
  rw [← ENNReal.ofReal_mul (Derivation.prob_nonneg hQ.1 τ), Derivation.prob_mul,
    Derivation.prob_eq_prod_pow_useCount (fun T p => Real.exp (g T p)), Real.exp_sum]
  congr 2
  refine Finset.prod_congr rfl fun T _ => ?_
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.exp_nat_mul]

/-- **The one-sided bound at one rule.** Let the records be measurable, independent, each of law `μ`
with `μ {τ} = Q(τ)`, the likelihood of the derivation `τ` under proper rows `Q`, let `R` be a rule,
and let `a` be a weight on the productions vanishing off `R` with `|a(R,p)| ≤ 1`. For `ε, β > 0`,
almost surely, eventually in `n`: if the applications of `R` in the first `n` records number at
least `β·n`, their `a`-weighted total is below `(Σ_p Q(p|R)·a(R,p) + ε)` times their number. -/
theorem ae_eventually_sum_useCount_mul_lt {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s : V}
    {μ : Measure (G.Derivation s)} (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {τs : ℕ → Ω → G.Derivation s}
    (hmeas : ∀ i, Measurable (τs i)) (hind : iIndepFun τs P) (hlaw : ∀ i, P.map (τs i) = μ)
    {R : V} {a : G.ProdFun} (ha0 : ∀ T p, T ≠ R → a T p = 0)
    (ha1 : ∀ p, |a R p| ≤ 1) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      β * n ≤ ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ) →
      ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ) * a R p <
        (∑ p, Q R p * a R p + ε) *
          ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ) := by
  classical
  set qa := ∑ p, Q R p * a R p with hqa
  set lam := min ε 1 / 2 with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    have := min_le_right ε 1
    rw [hlam]; linarith
  have hlamε : lam < ε := by
    have := min_le_left ε 1
    rw [hlam]; linarith
  have hrow : ∑ p, Q R p = 1 := hQ.2 R
  set b := ∑ p, Q R p * Real.exp (lam * a R p) with hb
  have hbpos : 0 < b := by
    obtain ⟨p, hp⟩ : ∃ p, 0 < Q R p := by
      by_contra h
      have : ∑ p, Q R p ≤ 0 := Finset.sum_nonpos fun p _ => not_lt.1 fun hp => h ⟨p, hp⟩
      linarith
    exact Finset.sum_pos' (fun p _ => mul_nonneg (hQ.1 R p) (Real.exp_pos _).le)
      ⟨p, Finset.mem_univ _, mul_pos hp (Real.exp_pos _)⟩
  set κ := Real.log b with hκdef
  have hκ : κ ≤ lam * qa + lam ^ 2 := by
    have h1 : κ ≤ b - 1 := Real.log_le_sub_one_of_pos hbpos
    have hb1 : b - 1 = ∑ p, Q R p * (Real.exp (lam * a R p) - 1) := by
      rw [hb]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hrow]
    have h2 : ∑ p, Q R p * (Real.exp (lam * a R p) - 1) ≤
        ∑ p, Q R p * (lam * a R p + lam ^ 2) := by
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hQ.1 R p)
      have hx : |lam * a R p| ≤ 1 := by
        rw [abs_mul, abs_of_pos hlam0]
        nlinarith [ha1 p, abs_nonneg (a R p)]
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
      have h4 : (lam * a R p) ^ 2 ≤ lam ^ 2 := by
        rw [mul_pow, ← sq_abs (a R p)]
        have : |a R p| ^ 2 ≤ 1 := by nlinarith [ha1 p, abs_nonneg (a R p)]
        nlinarith [sq_nonneg lam]
      linarith
    have h5 : ∑ p, Q R p * (lam * a R p + lam ^ 2) = lam * qa + lam ^ 2 := by
      calc ∑ p, Q R p * (lam * a R p + lam ^ 2)
          = lam * ∑ p, Q R p * a R p + lam ^ 2 * ∑ p, Q R p := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ = lam * qa + lam ^ 2 := by rw [hrow, ← hqa, mul_one]
    linarith
  set δ := lam * (qa + ε) - κ with hδdef
  have hδ : 0 < δ := by
    rw [hδdef]
    nlinarith
  set g : G.ProdFun := fun T p => lam * a T p - if T = R then κ else 0 with hgdef
  have hg : ∀ T, ∑ p, Q T p * Real.exp (g T p) = 1 := by
    intro T
    by_cases hTR : T = R
    · subst hTR
      have hgT : ∀ p, g T p = lam * a T p - κ := fun p => by simp [hgdef]
      simp only [hgT, Real.exp_sub, mul_div_assoc', ← Finset.sum_div]
      rw [hκdef, Real.exp_log hbpos]
      exact div_self hbpos.ne'
    · simp only [hgdef, if_neg hTR, ha0 T _ hTR, mul_zero, sub_zero, Real.exp_zero, mul_one]
      exact hQ.2 T
  set W : G.Derivation s → ℝ≥0∞ := fun τ =>
    ENNReal.ofReal (Real.exp (∑ T, ∑ p, (τ.useCount ⟨T, p⟩ : ℝ) * g T p)) with hWdef
  have hW : ∫⁻ τ, W τ ∂μ ≤ 1 := by
    rw [lintegral_countable']
    calc ∑' τ, W τ * μ {τ} = ∑' τ, ENNReal.ofReal (τ.prob Q) * W τ :=
          tsum_congr fun τ => by rw [hμ, mul_comm]
      _ ≤ 1 := tsum_ofReal_prob_mul_exp_sum_useCount_le_one hQ hg s
  have hexp : ∀ τ : G.Derivation s, ∑ T, ∑ p, (τ.useCount ⟨T, p⟩ : ℝ) * g T p =
      lam * ∑ p, (τ.useCount ⟨R, p⟩ : ℝ) * a R p - κ * ∑ p, (τ.useCount ⟨R, p⟩ : ℝ) := by
    intro τ
    rw [Finset.sum_eq_single R]
    · simp only [hgdef, ↓reduceIte, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    · intro T _ hTR
      simp [hgdef, hTR, ha0 T _ hTR]
    · simp
  have hWm : Measurable W := Measurable.of_discrete
  have hprod : ∀ n, ∫⁻ ω, ∏ i ∈ Finset.range n, W (τs i ω) ∂P ≤ 1 := by
    intro n
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) (fun i ω => W (τs i ω))
      (hind.comp (fun _ => W) fun _ => hWm) fun i => hWm.comp (hmeas i)]
    refine Finset.prod_le_one' fun i _ => ?_
    rw [← lintegral_map hWm (hmeas i), hlaw i]
    exact hW
  set E : ℕ → Set Ω := fun n =>
    {ω | ENNReal.ofReal (Real.exp (δ * β * n)) ≤ ∏ i ∈ Finset.range n, W (τs i ω)} with hEdef
  have hE : ∀ n, P (E n) ≤ ENNReal.ofReal (Real.exp (-(δ * β))) ^ n := by
    intro n
    have hm : AEMeasurable (fun ω => ∏ i ∈ Finset.range n, W (τs i ω)) P :=
      (Finset.measurable_prod _ fun i _ => hWm.comp (hmeas i)).aemeasurable
    have hmk := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (Real.exp (δ * β * n)))
    have h1 : ENNReal.ofReal (Real.exp (δ * β * n)) * P (E n) ≤ 1 := hmk.trans (hprod n)
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hpos : 0 < Real.exp (δ * β * n) := Real.exp_pos _
    calc P (E n) ≤ (ENNReal.ofReal (Real.exp (δ * β * n)))⁻¹ := by
          rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact h1
      _ = ENNReal.ofReal (Real.exp (n * -(δ * β))) := by
          rw [← ENNReal.ofReal_inv_of_pos hpos, ← Real.exp_neg]
          congr 2; ring
  have hsum : ∑' n, P (E n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    exact ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 (by nlinarith))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  intro hN
  by_contra hge'
  have hge := not_lt.1 hge'
  apply hn
  change ENNReal.ofReal (Real.exp (δ * β * n)) ≤ ∏ i ∈ Finset.range n, W (τs i ω)
  rw [hWdef]
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  set N := ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ)
  set A := ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ) * a R p
  have h1 : δ * β * n ≤ δ * N := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hN hδ.le
  have h2 : lam * ((qa + ε) * N) ≤ lam * A := mul_le_mul_of_nonneg_left hge hlam0.le
  rw [hδdef] at h1
  nlinarith

/-- **The count ratios at one rule, for measurable records.** For measurable, independent records of
law `μ` with `μ {τ} = Q(τ)`, the likelihood of the derivation `τ` under proper rows `Q`, at a rule
`R` used by some derivation of positive likelihood: almost surely the applications of `R` in the
first `n` records tend to infinity, and the share of every production `p` among them tends to
`Q(p|R)`. -/
theorem ae_tendsto_sum_useCount_div_of_measurable {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {s : V} {μ : Measure (G.Derivation s)} (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τs : ℕ → Ω → G.Derivation s} (hmeas : ∀ i, Measurable (τs i)) (hind : iIndepFun τs P)
    (hlaw : ∀ i, P.map (τs i) = μ) {R : V}
    (hvis : ∃ σ : G.Derivation s, 0 < σ.prob Q ∧ ∃ p, 0 < σ.useCount ⟨R, p⟩) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ)) atTop
        atTop ∧
      ∀ p, Tendsto (fun n => (∑ i ∈ Finset.range n, ((τs i ω).useCount ⟨R, p⟩ : ℝ)) /
        ∑ i ∈ Finset.range n, ∑ q, ((τs i ω).useCount ⟨R, q⟩ : ℝ)) atTop (𝓝 (Q R p)) := by
  classical
  obtain ⟨σ₀, hσ₀, p₀, hp₀⟩ := hvis
  set N : Ω → ℕ → ℝ := fun ω n => ∑ i ∈ Finset.range n, ∑ p, ((τs i ω).useCount ⟨R, p⟩ : ℝ)
    with hNdef
  -- the indicator that a record uses the rule, and its strong law
  set A : Set (G.Derivation s) := {σ | 0 < ∑ p, (σ.useCount ⟨R, p⟩ : ℝ)} with hAdef
  set f : G.Derivation s → ℝ := A.indicator 1 with hfdef
  have hfm : Measurable f := Measurable.of_discrete
  have hμprob : IsProbabilityMeasure μ := by
    rw [← hlaw 0]; exact Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  have hint : Integrable (f ∘ τs 0) P :=
    Integrable.of_bound (hfm.comp (hmeas 0)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        simp only [Function.comp_apply, hfdef, Set.indicator_apply, Pi.one_apply]
        split_ifs <;> simp)
  have hid : ∀ i, IdentDistrib (τs i) (τs 0) P P := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [hlaw i, hlaw 0]⟩
  have hSL := strong_law_ae_real (fun i => f ∘ τs i) hint
    (fun i j hij => (hind.indepFun hij).comp hfm hfm) (fun i => (hid i).comp hfm)
  set π := ∫ ω, (f ∘ τs 0) ω ∂P with hπdef
  have hπ : 0 < π := by
    have h1 : π = μ.real A := by
      rw [hπdef]
      change ∫ ω, f (τs 0 ω) ∂P = _
      rw [← integral_map (hmeas 0).aemeasurable hfm.aestronglyMeasurable, hlaw 0,
        hfdef, integral_indicator_one MeasurableSet.of_discrete]
    rw [h1]
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ A)
    have hσA : σ₀ ∈ A := Finset.sum_pos' (f := fun p => (σ₀.useCount ⟨R, p⟩ : ℝ))
      (fun p _ => Nat.cast_nonneg _) ⟨p₀, Finset.mem_univ _, Nat.cast_pos.2 hp₀⟩
    refine (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.2 hσA))).ne'
    rw [hμ]; exact ENNReal.ofReal_pos.2 hσ₀
  have hNlow : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, π / 2 * n ≤ N ω n := by
    filter_upwards [hSL] with ω hω
    have hev := hω.eventually (lt_mem_nhds (half_lt_self hπ))
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have h1 : π / 2 * n ≤ ∑ i ∈ Finset.range n, (f ∘ τs i) ω := by
      rw [lt_div_iff₀ hn0'] at hn; exact hn.le
    refine h1.trans (Finset.sum_le_sum fun i _ => ?_)
    simp only [Function.comp_apply, hfdef, Set.indicator_apply, Pi.one_apply, hAdef,
      Set.mem_ofPred_eq]
    split_ifs with h
    · have : ∃ p, 0 < (τs i ω).useCount ⟨R, p⟩ := by
        by_contra hno
        push Not at hno
        exact (lt_irrefl _) (h.trans_le (le_of_eq (Finset.sum_eq_zero fun p _ => by
          simp [Nat.le_zero.1 (hno p)])))
      obtain ⟨p, hp⟩ := this
      calc (1 : ℝ) ≤ ((τs i ω).useCount ⟨R, p⟩ : ℝ) := by exact_mod_cast hp
        _ ≤ ∑ q, ((τs i ω).useCount ⟨R, q⟩ : ℝ) :=
          Finset.single_le_sum (f := fun q => ((τs i ω).useCount ⟨R, q⟩ : ℝ))
            (fun q _ => Nat.cast_nonneg _) (Finset.mem_univ p)
    · exact Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  have hπ2 : 0 < π / 2 := half_pos hπ
  -- the two one-sided bounds at every production and every rational margin
  have hside : ∀ (p : G.Production R) (k : ℕ) (sg : Bool), ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      π / 2 * n ≤ N ω n →
      ∑ i ∈ Finset.range n, ∑ q, ((τs i ω).useCount ⟨R, q⟩ : ℝ) *
          (if sg then 1 else -1) * (if q = p then 1 else 0) <
        (∑ q, Q R q * ((if sg then 1 else -1) * (if q = p then 1 else 0)) +
          1 / ((k : ℝ) + 1)) * N ω n := by
    intro p k sg
    set a : G.ProdFun := fun T q => if h : T = R then
      (if sg then 1 else -1) * (if (h ▸ q) = p then 1 else 0) else 0 with hadef
    have ha0 : ∀ T q, T ≠ R → a T q = 0 := fun T q hT => by simp [hadef, hT]
    have haR : ∀ q, a R q = (if sg then 1 else -1) * (if q = p then 1 else 0) := fun q => by
      simp [hadef]
    have ha1 : ∀ q, |a R q| ≤ 1 := fun q => by
      rw [haR]; cases sg <;> split_ifs <;> simp
    have := ae_eventually_sum_useCount_mul_lt hQ hμ hmeas hind hlaw ha0 ha1
      (Nat.one_div_pos_of_nat (n := k)) hπ2
    simpa only [haR, mul_assoc] using this
  have hall : ∀ᵐ ω ∂P, ∀ (p : G.Production R) (k : ℕ) (sg : Bool), ∀ᶠ n in atTop,
      π / 2 * n ≤ N ω n →
      ∑ i ∈ Finset.range n, ∑ q, ((τs i ω).useCount ⟨R, q⟩ : ℝ) *
          (if sg then 1 else -1) * (if q = p then 1 else 0) <
        (∑ q, Q R q * ((if sg then 1 else -1) * (if q = p then 1 else 0)) +
          1 / ((k : ℝ) + 1)) * N ω n := by
    simp only [ae_all_iff]; exact hside
  filter_upwards [hNlow, hall] with ω hlow hω
  have hNtop : Tendsto (N ω) atTop atTop := by
    refine tendsto_atTop_mono' atTop hlow ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hπ2)
  refine ⟨hNtop, fun p => ?_⟩
  have hpos : ∀ᶠ n in atTop, 0 < N ω n := hNtop.eventually_gt_atTop 0
  have hup : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range n, ((τs i ω).useCount ⟨R, p⟩ : ℝ)) / N ω n <
        Q R p + 1 / ((k : ℝ) + 1) := fun k => by
    filter_upwards [hω p k true, hlow, hpos] with n hn hl hp
    have h := hn hl
    simp only [if_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ] at h
    rw [div_lt_iff₀ hp]; exact h
  have hlo : ∀ k : ℕ, ∀ᶠ n in atTop, Q R p - 1 / ((k : ℝ) + 1) <
      (∑ i ∈ Finset.range n, ((τs i ω).useCount ⟨R, p⟩ : ℝ)) / N ω n := fun k => by
    filter_upwards [hω p k false, hlow, hpos] with n hn hl hp
    have h := hn hl
    simp only [Bool.false_eq_true, if_false, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h
    rw [← Finset.sum_mul] at h
    rw [lt_div_iff₀ hp]; linarith
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
    filter_upwards [hlo k] with n hn
    linarith
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hb)
    filter_upwards [hup k] with n hn
    linarith

/-- **The strong law of the count ratios, at any proper law.** Along a data sample (independent
records) of a law `μ` with `μ {τ} = Q(τ)`, the likelihood of the derivation `τ` under proper rows
`Q` (critical rows included), almost surely, at every rule `R` used by some derivation of positive
likelihood, the rule count of the unweighted corpus of the first `n` records tends to infinity and
every count ratio `count R p / ruleCount R` tends to `Q(p|R)`. -/
theorem ae_tendsto_ofSeq_count_div_ruleCount [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} {μ : Measure (G.Derivation s)}
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τs : ℕ → Ω → G.Derivation s}
    (h : G.IsDataSample P τs μ) :
    ∀ᵐ ω ∂P, ∀ R, (∃ σ : G.Derivation s, 0 < σ.prob Q ∧ ∃ p, 0 < σ.useCount ⟨R, p⟩) →
      Tendsto (fun n =>
        (Corpus.ofSeq (fun i => τs i ω) (fun _ => 1) (fun _ => one_pos) n).ruleCount R) atTop
          atTop ∧
      ∀ p, Tendsto (fun n =>
        (Corpus.ofSeq (fun i => τs i ω) (fun _ => 1) (fun _ => one_pos) n).count R p /
          (Corpus.ofSeq (fun i => τs i ω) (fun _ => 1) (fun _ => one_pos) n).ruleCount R)
        atTop (𝓝 (Q R p)) := by
  set τ' : ℕ → Ω → G.Derivation s := fun i => (h.hasLaw i).aemeasurable.mk (τs i) with hτ'
  have hm' : ∀ i, Measurable (τ' i) := fun i => (h.hasLaw i).aemeasurable.measurable_mk
  have heq : ∀ i, τs i =ᵐ[P] τ' i := fun i => (h.hasLaw i).aemeasurable.ae_eq_mk
  have hind' : iIndepFun τ' P := h.indep.congr heq
  have hlaw' : ∀ i, P.map (τ' i) = μ := fun i => by
    rw [← Measure.map_congr (heq i)]; exact (h.hasLaw i).map_eq
  have hall : ∀ᵐ ω ∂P, ∀ i, τs i ω = τ' i ω := ae_all_iff.2 heq
  have hcore : ∀ᵐ ω ∂P, ∀ R,
      (∃ σ : G.Derivation s, 0 < σ.prob Q ∧ ∃ p, 0 < σ.useCount ⟨R, p⟩) →
      Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ p, ((τ' i ω).useCount ⟨R, p⟩ : ℝ)) atTop
        atTop ∧
      ∀ p, Tendsto (fun n => (∑ i ∈ Finset.range n, ((τ' i ω).useCount ⟨R, p⟩ : ℝ)) /
        ∑ i ∈ Finset.range n, ∑ q, ((τ' i ω).useCount ⟨R, q⟩ : ℝ)) atTop (𝓝 (Q R p)) := by
    rw [ae_all_iff]
    intro R
    by_cases hR : ∃ σ : G.Derivation s, 0 < σ.prob Q ∧ ∃ p, 0 < σ.useCount ⟨R, p⟩
    · filter_upwards [ae_tendsto_sum_useCount_div_of_measurable hQ hμ hm' hind' hlaw' hR]
        with ω hω _ using hω
    · exact Eventually.of_forall fun ω h => absurd h hR
  filter_upwards [hall, hcore] with ω hω hc R hR
  have hcount : ∀ n (p : G.Production R),
      (Corpus.ofSeq (fun i => τs i ω) (fun _ => 1) (fun _ => one_pos) n).count R p =
        ∑ i ∈ Finset.range n, ((τ' i ω).useCount ⟨R, p⟩ : ℝ) := by
    intro n p
    rw [Corpus.ofSeq_count]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_mul, hω i, ← VisitationNeumann.useCount_cast, ENNReal.toReal_natCast]
  have hrule : ∀ n,
      (Corpus.ofSeq (fun i => τs i ω) (fun _ => 1) (fun _ => one_pos) n).ruleCount R =
        ∑ i ∈ Finset.range n, ∑ p, ((τ' i ω).useCount ⟨R, p⟩ : ℝ) := by
    intro n
    rw [Corpus.ruleCount_apply]
    simp only [hcount]
    exact Finset.sum_comm
  simp only [hrule, hcount]
  exact hc R hR

end Skeleton

end PricedGrammars
