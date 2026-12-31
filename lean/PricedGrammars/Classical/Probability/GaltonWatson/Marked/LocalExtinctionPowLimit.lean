/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Multiplicative
import PricedGrammars.Classical.Probability.GaltonWatson.Marked.GenerationSizeLimit

/-!
# Local extinction with at most one child outside a set: the limit count and its powers

For a marked branching process and a set `A` of types such that every mark of a type outside `A`
has at most one child, on the event `LE_A` that `A` is met at finitely many generations the
generation sizes are eventually nonincreasing, hence eventually constant: the limit count `N_∞`
exists pathwise. For `s ∈ [0, 1]` the functional `F_s = 𝟙_{LE_A} · s^{N_∞}` is multiplicative
(pathwise), equals the indicator of extinction at `s = 0` and that of `LE_A` at `s = 1`, and its
mean is continuous in `s` and strictly increasing wherever `LE_A` minus extinction has positive
probability.

## Main definitions

* `MarkedGaltonWatson.localExtinctionPowLimit` — `F_s = 𝟙_{LE_A} · limsup_n s^{|Z_n|}`.

## Main results

* `MarkedGaltonWatson.card_generation_succ_eq_sum_degree` — `|Z_{n+1}|` is the sum over generation
  `n` of the numbers of children.
* `MarkedGaltonWatson.exists_forall_ge_card_generation_eq_of_mem_locallyExtinct` — at most one
  child outside `A`: on `LE_A` the generation sizes are eventually constant.
* `MarkedGaltonWatson.isMultiplicative_localExtinctionPowLimit` — `F_s` is multiplicative, for
  `s ≤ 1` and at most one child outside `A`.
* `MarkedGaltonWatson.localExtinctionPowLimit_zero`,
  `MarkedGaltonWatson.localExtinctionPowLimit_one` — `F_0 = 𝟙_{extinct}` for at most one child
  outside `A`, `F_1 = 𝟙_{LE_A}` with no such hypothesis.
* `MarkedGaltonWatson.continuousOn_lintegral_localExtinctionPowLimit`,
  `MarkedGaltonWatson.lintegral_localExtinctionPowLimit_mono`,
  `MarkedGaltonWatson.lintegral_localExtinctionPowLimit_lt` — with probability mark laws and at most
  one child outside `A`, the mean `𝔼 F_s` is continuous on `[0, 1]`, monotone, and strictly
  increasing when `ℙ(LE_A \ extinct) > 0`.

## Modeling decisions

* `N_∞` is not named: `s^{N_∞}` is the upper limit of `s^{|Z_n|}`, which on `LE_A` is eventually
  constant. Off `LE_A` the functional is `0`.
* The hypothesis on the marks is pointwise: `(c R x).degree ≤ 1` for every type `R ∉ A` and
  every mark `x`.

## Scope

* Off the hypothesis "at most one child outside `A`" the generation sizes are not shown to converge
  on `LE_A`.
* The means `𝔼 F_s` are not computed.

## Tags

branching process, local extinction, multiplicative functional, fixed point, limit count
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace MarkedGaltonWatson

variable {V : Type*} {P : V → Type*} {c : ∀ R, P R → V →₀ ℕ}

/-- **The generation sizes through the numbers of children**: `|Z_{n+1}|` is the sum over the
nodes of generation `n` of the numbers of their children. -/
theorem card_generation_succ_eq_sum_degree (n : ℕ) (R₀ : V) (ω : Sample P) :
    (generation c (n + 1) R₀ ω).card =
      ∑ u ∈ generation c n R₀ ω, (c (typeAt R₀ u) (shift u ω [] (typeAt R₀ u))).degree := by
  rw [Finset.card_eq_sum_ones, sum_generation_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_generation_one, sum_slots (g := fun _ => (1 : ℕ)), Finsupp.degree_apply]
  simp [Finsupp.sum]

/-- A sequence of naturals that is nonincreasing from some index on is eventually constant. -/
theorem _root_.Nat.exists_forall_ge_eq_of_antitone_from {a : ℕ → ℕ} {n₀ : ℕ}
    (h : ∀ m ≥ n₀, a (m + 1) ≤ a m) : ∃ N, ∀ n ≥ N, a n = a N := by
  classical
  have hex : ∃ k, ∃ m ≥ n₀, a m = k := ⟨a n₀, n₀, le_rfl, rfl⟩
  obtain ⟨m₀, hm₀, hk⟩ := Nat.find_spec hex
  have hdec : ∀ j, a (m₀ + j) ≤ a m₀ := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (h (m₀ + j) (by omega)).trans ih
  refine ⟨m₀, fun n hn => le_antisymm ?_ ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact hdec j
  · rw [hk]
    exact Nat.find_min' hex ⟨n, by omega, rfl⟩

/-- **The limit count exists on local extinction**: if every mark of a type outside `A` has at
most one child, then on the event that `A` is met at finitely many generations the generation
sizes are eventually constant. -/
theorem exists_forall_ge_card_generation_eq_of_mem_locallyExtinct {A : Set V}
    (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) {R₀ : V} {ω : Sample P}
    (hω : ω ∈ LocallyExtinct c A R₀) :
    ∃ N, ∀ n ≥ N, (generation c n R₀ ω).card = (generation c N R₀ ω).card := by
  obtain ⟨n₀, hn₀⟩ := hω
  refine Nat.exists_forall_ge_eq_of_antitone_from (n₀ := n₀) fun m hm => ?_
  rw [card_generation_succ_eq_sum_degree, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u hu => hA _ (hn₀ m hm u hu) _

variable (c) in
/-- **The local limit-count functional** `F_s = 𝟙_{LE_A} · s^{N_∞}`: on the event that `A` is met at
finitely many generations of the tree from `R`, the upper limit of `s^{|Z_n|}`, `|Z_n|` the size of
generation `n`; `0` off it. -/
def localExtinctionPowLimit (A : Set V) (s : ℝ≥0∞) (R : V) (ω : Sample P) : ℝ≥0∞ :=
  (LocallyExtinct c A R).indicator (prodGenerationLimit c (fun _ => s) R) ω

variable {A : Set V} {s : ℝ≥0∞}

theorem localExtinctionPowLimit_le_one (hs : s ≤ 1) (R : V) (ω : Sample P) :
    localExtinctionPowLimit c A s R ω ≤ 1 := by
  unfold localExtinctionPowLimit
  by_cases h : ω ∈ LocallyExtinct c A R
  · rw [Set.indicator_of_mem h]; exact prodGenerationLimit_le_one (fun _ => hs) R ω
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

theorem measurable_localExtinctionPowLimit [∀ R, MeasurableSpace (P R)] [Countable V]
    (hc : MeasurableChildren c) (R : V) : Measurable (localExtinctionPowLimit c A s R) :=
  (measurable_prodGenerationLimit hc R).indicator (measurableSet_locallyExtinct hc A R)

/-- On local extinction, `F_s` is `s` to the eventual generation size. Here every mark of a type
outside `A` has at most one child. -/
theorem localExtinctionPowLimit_of_mem (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) {R : V}
    {ω : Sample P} (hω : ω ∈ LocallyExtinct c A R) :
    ∃ N, ∀ n ≥ N, (generation c n R ω).card = (generation c N R ω).card ∧
      ∀ t : ℝ≥0∞, localExtinctionPowLimit c A t R ω = t ^ (generation c N R ω).card := by
  obtain ⟨N, hN⟩ := exists_forall_ge_card_generation_eq_of_mem_locallyExtinct hA hω
  refine ⟨N, fun n hn => ⟨hN n hn, fun t => ?_⟩⟩
  rw [localExtinctionPowLimit, Set.indicator_of_mem hω]
  exact (tendsto_prod_generation_const_of_forall_ge (s := t) hN).2

/-- On local extinction, the products `s^{|Z_n|}` converge to `F_s`, when every mark of a type
outside `A` has at most one child. -/
theorem tendsto_prod_generation_localExtinctionPowLimit
    (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) {R : V} {ω : Sample P}
    (hω : ω ∈ LocallyExtinct c A R) :
    Tendsto (fun n => ∏ u ∈ generation c n R ω, (fun _ : V => s) (typeAt R u)) atTop
      (𝓝 (localExtinctionPowLimit c A s R ω)) := by
  obtain ⟨N, hN⟩ := exists_forall_ge_card_generation_eq_of_mem_locallyExtinct hA hω
  rw [localExtinctionPowLimit, Set.indicator_of_mem hω,
    (tendsto_prod_generation_const_of_forall_ge (s := s) hN).2]
  exact (tendsto_prod_generation_const_of_forall_ge (s := s) hN).1

/-- **`F_s` is multiplicative, pathwise**: if every mark of a type outside `A` has at most one
child and `s ≤ 1`, `F_s` at the tree from `R` is the product of `F_s` at the subtrees of the
root's children, at every sample. -/
theorem localExtinctionPowLimit_eq_prod (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1)
    (hs : s ≤ 1) (R : V) (ω : Sample P) :
    localExtinctionPowLimit c A s R ω =
      ∏ x ∈ slots (c R (ω [] R)), localExtinctionPowLimit c A s x.1 (shift [x] ω) := by
  by_cases hω : ω ∈ LocallyExtinct c A R
  · have hx := mem_locallyExtinct_iff_slots.1 hω
    have hR := tendsto_prod_generation_localExtinctionPowLimit (s := s) hA hω
    have h' := ENNReal.tendsto_finsetProd_of_ne_top (slots (c R (ω [] R)))
      (fun x hxs => tendsto_prod_generation_localExtinctionPowLimit (s := s) hA (hx x hxs))
      fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top (localExtinctionPowLimit_le_one hs _ _)
    refine tendsto_nhds_unique (hR.comp (tendsto_add_atTop_nat 1)) (h'.congr fun n => ?_)
    rw [Function.comp_apply, prod_generation_succ]
  · rw [localExtinctionPowLimit, Set.indicator_of_notMem hω]
    have : ¬ ∀ x ∈ slots (c R (ω [] R)), shift [x] ω ∈ LocallyExtinct c A x.1 :=
      fun h => hω (mem_locallyExtinct_iff_slots.2 h)
    push Not at this
    obtain ⟨x, hxs, hxn⟩ := this
    refine (Finset.prod_eq_zero hxs ?_).symm
    rw [localExtinctionPowLimit, Set.indicator_of_notMem hxn]

/-- **`F_s` is a multiplicative functional** of the process, for `s ≤ 1`, when every mark of a
type outside `A` has at most one child. -/
theorem isMultiplicative_localExtinctionPowLimit [∀ R, MeasurableSpace (P R)]
    (μ : ∀ R, Measure (P R)) (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) (hs : s ≤ 1) :
    IsMultiplicative c μ (localExtinctionPowLimit c A s) := fun R =>
  ae_of_all _ fun ω => localExtinctionPowLimit_eq_prod hA hs R ω

/-- **`F_0` is the indicator of extinction**, when every mark of a type outside `A` has at most
one child. -/
theorem localExtinctionPowLimit_zero (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) (R : V) :
    localExtinctionPowLimit c A 0 R = (Extinct c R).indicator 1 := by
  funext ω
  by_cases hω : ω ∈ LocallyExtinct c A R
  · obtain ⟨N, hN⟩ := localExtinctionPowLimit_of_mem hA hω
    rw [(hN N le_rfl).2]
    by_cases he : ω ∈ Extinct c R
    · rw [Set.indicator_of_mem he, Pi.one_apply]
      obtain ⟨m, hm⟩ := he
      have hc := (hN (max N m) (le_max_left _ _)).1
      rw [generation_eq_empty_of_le (le_max_right N m) hm, Finset.card_empty] at hc
      rw [← hc, pow_zero]
    · rw [Set.indicator_of_notMem he]
      refine zero_pow fun h => he ⟨N, ?_⟩
      exact Finset.card_eq_zero.1 h
  · rw [localExtinctionPowLimit, Set.indicator_of_notMem hω,
      Set.indicator_of_notMem fun he => hω (extinct_subset_locallyExtinct A R he)]

/-- **`F_1` is the indicator of local extinction at `A`.** -/
theorem localExtinctionPowLimit_one (R : V) :
    localExtinctionPowLimit c A 1 R = (LocallyExtinct c A R).indicator 1 := by
  funext ω
  unfold localExtinctionPowLimit prodGenerationLimit
  simp only [Finset.prod_const_one, limsup_const]
  rfl

variable [∀ R, MeasurableSpace (P R)] (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The mean of `F_s` is continuous in `s` on `[0, 1]`**, when every mark of a type outside `A`
has at most one child. -/
theorem continuousOn_lintegral_localExtinctionPowLimit [Countable V] (hc : MeasurableChildren c)
    (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) (R : V) :
    ContinuousOn (fun t => ∫⁻ ω, localExtinctionPowLimit c A t R ω ∂markArrayLaw μ)
      (Set.Iic 1) := by
  intro t₀ ht₀
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t => measurable_localExtinctionPowLimit hc R)
    ?_ (by simp) (ae_of_all _ fun ω => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun ω => localExtinctionPowLimit_le_one ht R ω
  · by_cases hω : ω ∈ LocallyExtinct c A R
    · obtain ⟨N, hN⟩ := localExtinctionPowLimit_of_mem hA hω
      simp_rw [(hN N le_rfl).2]
      exact ((ENNReal.continuous_pow _).tendsto t₀).mono_left nhdsWithin_le_nhds
    · simp_rw [localExtinctionPowLimit, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

omit [∀ R, IsProbabilityMeasure (μ R)] in
/-- **The mean of `F_s` is monotone in `s`**, when every mark of a type outside `A` has at most
one child. -/
theorem lintegral_localExtinctionPowLimit_mono (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1)
    (R : V) {t t' : ℝ≥0∞} (htt : t ≤ t') :
    ∫⁻ ω, localExtinctionPowLimit c A t R ω ∂markArrayLaw μ ≤
      ∫⁻ ω, localExtinctionPowLimit c A t' R ω ∂markArrayLaw μ := by
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ LocallyExtinct c A R
  · obtain ⟨N, hN⟩ := localExtinctionPowLimit_of_mem hA hω
    rw [(hN N le_rfl).2, (hN N le_rfl).2]
    exact pow_le_pow_left₀ zero_le htt _
  · simp [localExtinctionPowLimit, Set.indicator_of_notMem hω]

/-- **The mean of `F_s` is strictly increasing in `s` on `[0, 1]`** where local extinction without
extinction has positive probability, when every mark of a type outside `A` has at most one child. -/
theorem lintegral_localExtinctionPowLimit_lt [Countable V] (hc : MeasurableChildren c)
    (hA : ∀ R ∉ A, ∀ x : P R, (c R x).degree ≤ 1) {R : V}
    (hpos : markArrayLaw μ (LocallyExtinct c A R \ Extinct c R) ≠ 0) {t t' : ℝ≥0∞}
    (htt : t < t') (ht' : t' ≤ 1) :
    ∫⁻ ω, localExtinctionPowLimit c A t R ω ∂markArrayLaw μ <
      ∫⁻ ω, localExtinctionPowLimit c A t' R ω ∂markArrayLaw μ := by
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on
    (measurable_localExtinctionPowLimit hc R).aemeasurable
    (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_le_one_of_le_one μ fun ω =>
      localExtinctionPowLimit_le_one (htt.le.trans ht') R ω))
    (ae_of_all _ fun ω => ?_) hpos (ae_of_all _ fun ω hω => ?_)
  · by_cases hω : ω ∈ LocallyExtinct c A R
    · obtain ⟨N, hN⟩ := localExtinctionPowLimit_of_mem hA hω
      rw [(hN N le_rfl).2, (hN N le_rfl).2]
      exact pow_le_pow_left₀ zero_le htt.le _
    · simp [localExtinctionPowLimit, Set.indicator_of_notMem hω]
  · obtain ⟨N, hN⟩ := localExtinctionPowLimit_of_mem hA hω.1
    rw [(hN N le_rfl).2, (hN N le_rfl).2]
    have hne : (generation c N R ω).card ≠ 0 := by
      rw [Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
      exact fun h => hω.2 ⟨N, h⟩
    exact ENNReal.pow_lt_pow_left hne htt

end MarkedGaltonWatson
