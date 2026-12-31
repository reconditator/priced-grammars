/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Random sums of independent counts

Two classical identities for a sum `∑_{i < N} X i` of `ℕ`-valued random variables whose number of
terms `N` is itself random and independent of the summands: for independent summands the generating
function of the sum is the generating function of `N` composed with the common value of `𝔼[s ^ X i]`
(the random-sum lemma), and its mean is the mean of `N` times the common mean of the summands
(Wald's identity), the latter also in a conditional, weighted form.

## Main results

* `ProbabilityTheory.integral_pow_sum_range_eq_of_indepFun`,
  `ProbabilityTheory.lintegral_pow_sum_range_eq_of_indepFun` — **the random-sum lemma**: for
  independent `X i` with `𝔼[s ^ X i] = c` for every `i` (`s ∈ [0, 1]` for the real form; any
  `t : ℝ≥0∞` for the other) and a count `N` independent of the sequence `(X i)`,
  `𝔼[s ^ (∑_{i < N} X i)] = 𝔼[c ^ N]`.
* `ProbabilityTheory.integral_sum_range_eq_of_indepFun`,
  `ProbabilityTheory.lintegral_sum_range_eq_of_indepFun` — **Wald's identity**: for a count `N`
  independent of the sequence `(X i)` with `𝔼[X i] = m` for every `i`,
  `𝔼[∑_{i < N} X i] = m · 𝔼[N]` (integrable `N` and `X i` for the real form; no hypothesis
  beyond measurability in `ℝ≥0∞`).
* `ProbabilityTheory.lintegral_mul_sum_range_eq_of_indep` — the weighted form: for `N` and a weight
  `g` measurable for a σ-algebra `𝓖` independent of `(X i)`, with `𝔼[X i] = m` for every `i`,
  `𝔼[g · ∑_{i < N} X i] = m · 𝔼[g · N]` in `ℝ≥0∞`.
* `Measurable.sum_range_nat`, `Finset.sum_range_eq_tsum_ite` — measurability of a sum over a
  random range, and a finite sum as a sum over all indices.

## Modeling decisions

* The summands are `ℕ`-valued (`X : ℕ → Ω → ℕ`), the case of offspring counts; the sums are
  taken in `ℕ` and cast where needed.
* Independence of the count from the summands is independence from the whole sequence
  (`IndepFun N (fun ω i ↦ X i ω) P`, or `Indep 𝓖 …` for the weighted form); the random-sum
  lemma also assumes the summands mutually independent (`iIndepFun X P`), Wald's identity does
  not. The summands need not be identically distributed: only the value `c` of `𝔼[s ^ X i]`,
  or the mean `m`, is common.
* The identities are proved in `ℝ≥0∞` by splitting over the values of the count; the real
  forms follow, the summand `s ^ k` being bounded by `1` for `s ∈ [0, 1]`.

## Scope

* `ℕ`-valued summands only; real-valued summands and the second-moment (variance) form of
  Wald's identity are not stated.
* The count is independent of all summands; Wald's identity for a stopping time is not stated.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal

/-- A finite sum over `range n` as a sum over all indices. -/
theorem Finset.sum_range_eq_tsum_ite {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (n : ℕ) (f : ℕ → M) : ∑ i ∈ range n, f i = ∑' i, if i < n then f i else 0 := by
  rw [tsum_eq_sum (s := range n)]
  · exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]
  · intro i hi
    simp [mem_range.not.1 hi]

variable {Ω : Type*} {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A sum of measurable `ℕ`-valued functions over a random range `range (N ω)` is measurable. -/
theorem Measurable.sum_range_nat {N : Ω → ℕ} (hN : Measurable N) {X : ℕ → Ω → ℕ}
    (hX : ∀ i, Measurable (X i)) : Measurable fun ω => ∑ i ∈ range (N ω), X i ω :=
  measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ) × ℕ => ∑ i ∈ range q.2, q.1 i)
    (fun k => show Measurable fun x : ℕ → ℕ => ∑ i ∈ range k, x i from
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i) |>.comp
    ((measurable_pi_lambda _ hX).prodMk hN)

namespace ProbabilityTheory

/-- **Wald's identity, weighted form.** Let `N` (a count) and `g` (a weight) be measurable for
a σ-algebra `𝓖` independent of the sequence `(X i)` of `ℕ`-valued variables, each of mean `m`.
Then `𝔼[g · ∑_{i < N} X i] = m · 𝔼[g · N]`, in `ℝ≥0∞`. No independence among the `X i` is
needed. -/
theorem lintegral_mul_sum_range_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ)
    {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi) P)
    {N : Ω → ℕ} (hN : Measurable[𝓖] N) {g : Ω → ℝ≥0∞} (hg : Measurable[𝓖] g) {m : ℝ≥0∞}
    (hm : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ∂P = m) :
    ∫⁻ ω, g ω * ∑ i ∈ range (N ω), (X i ω : ℝ≥0∞) ∂P = m * ∫⁻ ω, g ω * N ω ∂P := by
  have hYle : MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi ≤ mΩ :=
    (measurable_pi_lambda _ hX).comap_le
  have hset : ∀ i, MeasurableSet[𝓖] {ω | i < N ω} := fun i => hN measurableSet_Ioi
  have hgi : ∀ i, Measurable[𝓖] fun ω => if i < N ω then g ω else 0 := fun i =>
    Measurable.ite (hset i) hg measurable_const
  have hXi : ∀ i, Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi]
      fun ω => (X i ω : ℝ≥0∞) := fun i =>
    measurable_from_nat.comp fun s hs =>
      ⟨(fun f : ℕ → ℕ => f i) ⁻¹' s, measurable_pi_apply i hs, rfl⟩
  calc ∫⁻ ω, g ω * ∑ i ∈ range (N ω), (X i ω : ℝ≥0∞) ∂P
      = ∫⁻ ω, ∑' i, (if i < N ω then g ω else 0) * X i ω ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Finset.sum_range_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by split_ifs <;> simp
    _ = ∑' i, ∫⁻ ω, (if i < N ω then g ω else 0) * X i ω ∂P :=
        lintegral_tsum fun i =>
          (((hgi i).mono h𝓖 le_rfl).mul ((hXi i).mono hYle le_rfl)).aemeasurable
    _ = ∑' i, (∫⁻ ω, (if i < N ω then g ω else 0) ∂P) * m := by
        refine tsum_congr fun i => ?_
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝓖 hYle hind
          (hgi i) (hXi i), hm]
    _ = m * ∫⁻ ω, g ω * N ω ∂P := by
        rw [ENNReal.tsum_mul_right, mul_comm, ← lintegral_tsum fun i =>
          ((hgi i).mono h𝓖 le_rfl).aemeasurable]
        congr 1
        refine lintegral_congr fun ω => ?_
        rw [← Finset.sum_range_eq_tsum_ite, sum_const, card_range, nsmul_eq_mul, mul_comm]

/-- **Wald's identity** in `ℝ≥0∞`: for a count `N` independent of the sequence `(X i)` of
`ℕ`-valued variables of common mean `m`, `𝔼[∑_{i < N} X i] = m · 𝔼[N]`. -/
theorem lintegral_sum_range_eq_of_indepFun {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    {N : Ω → ℕ} (hN : Measurable N) (hind : IndepFun N (fun ω i => X i ω) P) {m : ℝ≥0∞}
    (hm : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ∂P = m) :
    ∫⁻ ω, ∑ i ∈ range (N ω), (X i ω : ℝ≥0∞) ∂P = m * ∫⁻ ω, (N ω : ℝ≥0∞) ∂P := by
  have h := lintegral_mul_sum_range_eq_of_indep (𝓖 := MeasurableSpace.comap N inferInstance)
    hN.comap_le hX hind (comap_measurable N) (measurable_const (a := (1 : ℝ≥0∞))) hm
  simpa only [one_mul] using h

/-- **Wald's identity**: for an integrable count `N` independent of the sequence `(X i)` of
integrable `ℕ`-valued variables of common mean `m`, `𝔼[∑_{i < N} X i] = m · 𝔼[N]`. -/
theorem integral_sum_range_eq_of_indepFun {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    {N : Ω → ℕ} (hN : Measurable N) (hind : IndepFun N (fun ω i => X i ω) P) {m : ℝ}
    (hXint : ∀ i, Integrable (fun ω => (X i ω : ℝ)) P) (hm : ∀ i, ∫ ω, (X i ω : ℝ) ∂P = m)
    (hNint : Integrable (fun ω => (N ω : ℝ)) P) :
    ∫ ω, ((∑ i ∈ range (N ω), X i ω : ℕ) : ℝ) ∂P = m * ∫ ω, (N ω : ℝ) ∂P := by
  have hm0 : 0 ≤ m := (hm 0) ▸ integral_nonneg fun ω => Nat.cast_nonneg _
  have hlm : ∀ i, ∫⁻ ω, (X i ω : ℝ≥0∞) ∂P = ENNReal.ofReal m := fun i => by
    rw [← hm i, ofReal_integral_eq_lintegral_ofReal (hXint i)
      (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hlN : ∫⁻ ω, (N ω : ℝ≥0∞) ∂P = ENNReal.ofReal (∫ ω, (N ω : ℝ) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hNint
      (Eventually.of_forall fun ω => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
  have hmeas : Measurable fun ω => ((∑ i ∈ range (N ω), X i ω : ℕ) : ℝ) :=
    measurable_from_nat.comp (hN.sum_range_nat hX)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => Nat.cast_nonneg _)
    hmeas.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  simp only [Nat.cast_sum]
  rw [lintegral_sum_range_eq_of_indepFun hX hN hind hlm, hlN, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hm0, ENNReal.toReal_ofReal (integral_nonneg fun ω => Nat.cast_nonneg _)]

/-- **The random-sum lemma** in `ℝ≥0∞`: if `(X i)` are independent `ℕ`-valued variables with
`𝔼[t ^ X i] = c` for every `i`, and the count `N` is independent of the sequence, then
`𝔼[t ^ (∑_{i < N} X i)] = 𝔼[c ^ N]`. -/
theorem lintegral_pow_sum_range_eq_of_indepFun {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hXi : iIndepFun X P) {N : Ω → ℕ} (hN : Measurable N)
    (hind : IndepFun N (fun ω i => X i ω) P) {t c : ℝ≥0∞}
    (hc : ∀ i, ∫⁻ ω, t ^ X i ω ∂P = c) :
    ∫⁻ ω, t ^ (∑ i ∈ range (N ω), X i ω) ∂P = ∫⁻ ω, c ^ N ω ∂P := by
  have hYle : MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi ≤ mΩ :=
    (measurable_pi_lambda _ hX).comap_le
  have hNk : ∀ k, Measurable[MeasurableSpace.comap N inferInstance]
      fun ω => if N ω = k then (1 : ℝ≥0∞) else 0 := fun k =>
    (measurable_from_nat (f := fun n => if n = k then (1 : ℝ≥0∞) else 0)).comp
      (comap_measurable N)
  have hG : ∀ k, Measurable[MeasurableSpace.comap (fun ω i => X i ω) MeasurableSpace.pi]
      fun ω => t ^ (∑ i ∈ range k, X i ω) := fun k =>
    measurable_from_nat.comp ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).comp
      (comap_measurable _))
  have hsplit : ∀ (h : ℕ → Ω → ℝ≥0∞) ω,
      h (N ω) ω = ∑' k, (if N ω = k then (1 : ℝ≥0∞) else 0) * h k ω := fun h ω => by
    rw [tsum_eq_single (N ω) fun k hk => by simp [Ne.symm hk]]
    simp
  have hprod : ∀ k, ∫⁻ ω, t ^ (∑ i ∈ range k, X i ω) ∂P = c ^ k := fun k => by
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range k) (fun i ω => t ^ X i ω)
      (hXi.comp (fun _ n => t ^ n) fun _ => measurable_from_nat)
      fun i => measurable_from_nat.comp (hX i)]
    simp [hc]
  calc ∫⁻ ω, t ^ (∑ i ∈ range (N ω), X i ω) ∂P
      = ∫⁻ ω, ∑' k, (if N ω = k then (1 : ℝ≥0∞) else 0) * t ^ (∑ i ∈ range k, X i ω) ∂P :=
        lintegral_congr fun ω => hsplit (fun k ω => t ^ (∑ i ∈ range k, X i ω)) ω
    _ = ∑' k, (∫⁻ ω, (if N ω = k then (1 : ℝ≥0∞) else 0) ∂P) * c ^ k := by
        rw [lintegral_tsum (f := fun k ω =>
            (if N ω = k then (1 : ℝ≥0∞) else 0) * t ^ (∑ i ∈ range k, X i ω)) fun k =>
          (((hNk k).mono hN.comap_le le_rfl).mul ((hG k).mono hYle le_rfl)).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          hN.comap_le hYle hind (hNk k) (hG k), hprod]
    _ = ∫⁻ ω, c ^ N ω ∂P := by
        rw [lintegral_congr fun ω => hsplit (fun k _ => c ^ k) ω,
          lintegral_tsum (f := fun k ω => (if N ω = k then (1 : ℝ≥0∞) else 0) * c ^ k)
            fun k => (((hNk k).mono hN.comap_le le_rfl).mul
            measurable_const).aemeasurable]
        exact tsum_congr fun k => (lintegral_mul_const _ ((hNk k).mono hN.comap_le le_rfl)).symm

/-- **The random-sum lemma**: if `(X i)` are independent `ℕ`-valued variables with
`𝔼[s ^ X i] = c` for every `i` (`s ∈ [0, 1]`), and the count `N` is independent of the
sequence, then `𝔼[s ^ (∑_{i < N} X i)] = 𝔼[c ^ N]`; with `c = f(s)` for the common generating
function `f`, the generating function of the random sum is `f` composed into that of `N`. -/
theorem integral_pow_sum_range_eq_of_indepFun {X : ℕ → Ω → ℕ} (hX : ∀ i, Measurable (X i))
    (hXi : iIndepFun X P) {N : Ω → ℕ} (hN : Measurable N)
    (hind : IndepFun N (fun ω i => X i ω) P) {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : ∀ i, ∫ ω, s ^ X i ω ∂P = c) :
    ∫ ω, s ^ (∑ i ∈ range (N ω), X i ω) ∂P = ∫ ω, c ^ N ω ∂P := by
  have := hXi.isProbabilityMeasure
  have hint : ∀ {Y : Ω → ℕ}, Measurable Y → Integrable (fun ω => s ^ Y ω) P := fun hY =>
    Integrable.of_bound (measurable_from_nat.comp hY).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (pow_nonneg hs0 _)]
        exact pow_le_one₀ hs0 hs1)
  have hc0 : 0 ≤ c := (hc 0) ▸ integral_nonneg fun ω => pow_nonneg hs0 _
  have hlc : ∀ i, ∫⁻ ω, ENNReal.ofReal s ^ X i ω ∂P = ENNReal.ofReal c := fun i => by
    rw [← hc i, ofReal_integral_eq_lintegral_ofReal (hint (hX i))
      (Eventually.of_forall fun ω => pow_nonneg hs0 _)]
    simp only [ENNReal.ofReal_pow hs0]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => pow_nonneg hs0 _)
      (measurable_from_nat.comp (hN.sum_range_nat hX)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => pow_nonneg hc0 _)
      (measurable_from_nat.comp hN).aestronglyMeasurable]
  simp only [ENNReal.ofReal_pow hs0, ENNReal.ofReal_pow hc0]
  rw [lintegral_pow_sum_range_eq_of_indepFun hX hXi hN hind hlc]

end ProbabilityTheory
