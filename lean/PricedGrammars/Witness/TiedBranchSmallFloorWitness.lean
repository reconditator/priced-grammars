/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.DerivationSizeCount
public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Sweep.Ramp.SizeCapStages
import Mathlib.Topology.Separation.CompletelyRegular
import PricedGrammars.DerivationLaw.Census.SizeStrataLaw
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Witness.SizeCapWitnesses
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# A small floor on the expected size beside linear growth

The three-rule grammar `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`, `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃`, at a base
whose rows are `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B` with `b < a`, has
exponentially many derivations of each size, nearly all of them through `B`, while nearly all the
mass of each size is on `A`'s one derivation (`PricedGrammars.Witness.TiedBranchSizeWitness`).

The count of short derivations gives a floor on the expected size of a stage law: a stage of the
sweep by the count `N` that has at most `c · N` derivations of size below `L` to find must put mass
at or beyond `L`, where the base has mean size `m(L)`. Here the count of derivations grows by a
factor two with the size, so such an `L` is at most logarithmic in `N`, and `m(L)` is `L` up to a
constant: the floor is `K (1 + ln N)`. The sweep on the same base nevertheless needs stage laws of
expected size linear in `N`. So the floor can be small while the sizes the sweep reaches are large:
a small floor does not bound the expected sizes from above.

## Main results

* `TiedBranchSize.small_floor_linear_size_witness` — the two halves at every such base: for every
  real `c` one `K` bounds the base's mean size at or beyond `L` by `K (1 + ln N)` whenever at most
  `c · N` derivations have size below `L`; and along the sweep, at every ratio cap and repeat
  measure and every `δ ∈ (0, 4/5)`, tolerance `η > 0` and clock with slack, some stage law used by
  each checkpoint has expected size at least `(1 − 5δ/4)² N/4 − K`.
* `TiedBranchSize.exists_lintegral_cond_le_add` — the base's mean size at or beyond `L` is at most
  `L + D`, one `D` for every `L`; `TiedBranchSize.exists_lintegral_cond_le_log` — the first half
  above.
* `TiedBranchSize.exactCount_add_two` — `1 + 3 · 2^k` derivations of size `k + 2`.
* `TiedBranchSize.measure_succ_le` — from size two on, each size has at most `a` times the mass of
  the one before.
* `TiedBranchSize.lintegral_cond_le_add_tsum` — for any size on any finite measure space, a
  geometric tail of ratio `a` from `n₀` on keeps the mean at or beyond `L ≥ n₀` within
  `Σ_j j a^j` of `L`; `TiedBranchSize.lintegral_comp_eq_tsum`,
  `TiedBranchSize.setLIntegral_comp_eq_tsum` — integrals of a function of the size as sums over the
  sizes.

## Modeling decisions

* The mean size at or beyond `L` is the integral of `DerivationLaw.nodeCount` under Mathlib's
  conditional measure `ProbabilityTheory.cond`; "at most `c · N` derivations have size below `L`"
  compares `Nat.card` of a finite set with `c · N` in the reals.
* The bound is about the base's mean size at such an `L`, not about the frontier of the sweep.
* At `N = 0` the logarithm is `0` by convention and the bound reads `K`.

## Scope

One grammar, at the bases with the rows above and `b < a`, the start row free. The constants `K` and
`D` depend on the base; `K` in the second half depends on `δ`, `η` and the clock and serves every
ratio cap and repeat measure.

## Tags

witness, expected size, floor, short derivations, budget, repeat measure
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal

namespace PricedGrammars

namespace TiedBranchSize

open Skeleton TiedBranchWitness DerivationLaw CappedRamp StageClock

/-! ### The expected size beyond a length, from a geometric tail -/

/-- The integral of a function of a size is the sum over the sizes. -/
theorem lintegral_comp_eq_tsum {T : Type*} [MeasurableSpace T] {μ : Measure T} {f : T → ℕ}
    (hf : Measurable f) (g : ℕ → ℝ≥0∞) :
    ∫⁻ t, g (f t) ∂μ = ∑' n : ℕ, g n * μ {t | f t = n} := by
  have hg : Measurable g := measurable_of_countable g
  have h := lintegral_map (μ := μ) hg hf
  rw [← h, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply hf (measurableSet_singleton n)]
  rfl

/-- The integral of a function of a size over the sizes at or beyond `L`. -/
theorem setLIntegral_comp_eq_tsum {T : Type*} [MeasurableSpace T] {μ : Measure T} {f : T → ℕ}
    (hf : Measurable f) (L : ℕ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ t in {t | L ≤ f t}, g (f t) ∂μ = ∑' j : ℕ, g (j + L) * μ {t | f t = j + L} := by
  have hmeas : MeasurableSet {t | L ≤ f t} := measurableSet_le measurable_const hf
  have h1 : ∫⁻ t in {t | L ≤ f t}, g (f t) ∂μ =
      ∑' n : ℕ, (if L ≤ n then g n else 0) * μ {t | f t = n} := by
    rw [← lintegral_comp_eq_tsum hf, ← lintegral_indicator hmeas]
    refine lintegral_congr fun t => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have h2 := Summable.sum_add_tsum_nat_add' (k := L) (f := fun n : ℕ =>
    (if L ≤ n then g n else 0) * μ {t | f t = n}) ENNReal.summable
  rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (not_le.2 (Finset.mem_range.1 hi)), zero_mul],
    zero_add] at h2
  refine h1.trans (h2.symm.trans (tsum_congr fun j => ?_))
  rw [if_pos (Nat.le_add_left L j)]

/-- **A geometric tail keeps the expected size beyond `L` near `L`.** Let `μ` be a finite measure
and `f` a size with values in `ℕ` such that, from `n₀` on, each size has at most `a` times the mass
of the size before it. Then for every `L ≥ n₀` the mean of `f` under `μ` conditioned on `f ≥ L` is
at most `L + Σ_j j a^j`. -/
theorem lintegral_cond_le_add_tsum {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsFiniteMeasure μ] {f : T → ℕ} (hf : Measurable f) {a : ℝ≥0∞} {n₀ : ℕ}
    (h : ∀ n, n₀ ≤ n → μ {t | f t = n + 1} ≤ a * μ {t | f t = n}) {L : ℕ} (hL : n₀ ≤ L) :
    ∫⁻ t, (f t : ℝ≥0∞) ∂(ProbabilityTheory.cond μ {t | L ≤ f t}) ≤
      L + ∑' j : ℕ, (j : ℝ≥0∞) * a ^ j := by
  have hsum := fun g => setLIntegral_comp_eq_tsum (μ := μ) hf L g
  have hgeo : ∀ j : ℕ, μ {t | f t = j + L} ≤ a ^ j * μ {t | f t = L} := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc μ {t | f t = j + 1 + L} = μ {t | f t = (j + L) + 1} := by
            congr 2; funext t; rw [Nat.add_right_comm]
        _ ≤ a * μ {t | f t = j + L} := h _ (by omega)
        _ ≤ a * (a ^ j * μ {t | f t = L}) := by gcongr
        _ = a ^ (j + 1) * μ {t | f t = L} := by rw [pow_succ']; ring
  have hmass : μ {t | f t = L} ≤ μ {t | L ≤ f t} := measure_mono fun t ht => (Eq.ge ht)
  have hint : ∫⁻ t in {t | L ≤ f t}, (f t : ℝ≥0∞) ∂μ ≤
      (L + ∑' j : ℕ, (j : ℝ≥0∞) * a ^ j) * μ {t | L ≤ f t} := by
    rw [hsum fun n => (n : ℝ≥0∞)]
    have hone : μ {t | L ≤ f t} = ∑' j : ℕ, μ {t | f t = j + L} := by
      have := hsum fun _ => 1
      simpa using this
    calc ∑' j : ℕ, ((j + L : ℕ) : ℝ≥0∞) * μ {t | f t = j + L}
        = ∑' j : ℕ, (j : ℝ≥0∞) * μ {t | f t = j + L} + L * μ {t | L ≤ f t} := by
          rw [hone, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          exact tsum_congr fun j => by push_cast; ring
      _ ≤ ∑' j : ℕ, (j : ℝ≥0∞) * a ^ j * μ {t | L ≤ f t} + L * μ {t | L ≤ f t} := by
          refine add_le_add (ENNReal.tsum_le_tsum fun j => ?_) le_rfl
          rw [mul_assoc]
          exact mul_le_mul_right ((hgeo j).trans (mul_le_mul_right hmass _)) _
      _ = _ := by rw [ENNReal.tsum_mul_right]; ring
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  by_cases h0 : μ {t | L ≤ f t} = 0
  · rw [h0, mul_zero] at hint
    rw [le_antisymm hint bot_le, mul_zero]
    exact bot_le
  · calc _ ≤ (μ {t | L ≤ f t})⁻¹ * ((L + ∑' j : ℕ, (j : ℝ≥0∞) * a ^ j) * μ {t | L ≤ f t}) := by
          gcongr
      _ = _ := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), mul_one]

/-! ### The witness base -/

section Base

variable {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hba : b < a)
  {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
  (hPsub : skeleton.IsSubcriticalLaw P)
  (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
  (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)

/-- **There are exponentially many derivations of each size**: `1 + 3 · 2^k` of size `k + 2`, in the
three-rule grammar. -/
theorem exactCount_add_two (k : ℕ) :
    DerivationSizeCount.exactCount skeleton 0 (k + 2) = 1 + 3 * 2 ^ k := by
  obtain ⟨⟨hPp, hPpos, hPsub, hA, b, -, -, hB⟩, -⟩ := tied_branch_size_witness
  obtain ⟨Pg, -, hout⟩ := exists_pricedGrammar_charge_output skeleton_productive
    (γ := skeleton.unitCharge) (fun _ _ => one_pos) hPp hPpos hPsub
  have h := exactCount_eq_strataSum_zero Pg.output 0 (k + 2)
  rw [strataSum_zero_eq Pg (θA := 1 - 1 / Real.sqrt 2)
    (fun p => by rw [hout, sub_sub_cancel]; exact hA p)
    (fun p => by rw [hout]; exact hB p) 0 k] at h
  simp only [ENNReal.rpow_zero, one_pow, one_mul, mul_one] at h
  have h' : ((DerivationSizeCount.exactCount skeleton 0 (k + 2) : ℕ) : ℝ≥0∞) =
      ((1 + 3 * 2 ^ k : ℕ) : ℝ≥0∞) := by rw [h]; push_cast; ring
  exact_mod_cast h'

/-- At least `2^k` derivations have size below `L` once `k + 3 ≤ L`, in the three-rule grammar. -/
theorem two_pow_le_card {k L : ℕ} (hL : k + 3 ≤ L) :
    2 ^ k ≤ Nat.card {τ : skeleton.Derivation 0 // nodeCount τ < L} := by
  have hfin : Finite {τ : skeleton.Derivation 0 // nodeCount τ < L} := by
    have h : (⋃ n ∈ Set.Iio L, {τ : skeleton.Derivation 0 | nodeCount τ = n}).Finite :=
      (Set.finite_Iio L).biUnion fun n _ => @Set.toFinite _
        {τ : skeleton.Derivation 0 | nodeCount τ = n}
        (inferInstanceAs (Finite {τ : skeleton.Derivation 0 // nodeCount τ = n}))
    exact (h.subset (t := {τ : skeleton.Derivation 0 | nodeCount τ < L})
      fun τ hτ => Set.mem_biUnion (Set.mem_Iio.2 hτ) rfl).to_subtype
  calc 2 ^ k ≤ 1 + 3 * 2 ^ k := by omega
    _ = Nat.card {τ : skeleton.Derivation 0 // nodeCount τ = k + 2} :=
        (exactCount_add_two k).symm
    _ ≤ _ := Nat.card_le_card_of_injective
        (fun x => (⟨x.1, by have := x.2; omega⟩ : {τ : skeleton.Derivation 0 // nodeCount τ < L}))
        fun x y h => Subtype.ext (congrArg (fun z => z.1) h)

variable (Pm : ProbabilityMeasure (skeleton.Derivation 0))
  (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)

include ha0 ha1 hb0 hba hPpos hPsub hA hB hPm in
/-- **Each size has at most `a` times the mass of the size before it**, from size two on. Here the
base is proper, strictly positive and subcritical, with rows `(a, 1 − a)` at `A` and
`(b/2, b/2, (1 − b)/3 ×3)` at `B`, `0 < b < a < 1`, and `Pm` is its law on the derivations of the
three-rule grammar from its start `S`. -/
theorem measure_succ_le {n : ℕ} (hn : 2 ≤ n) :
    (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n + 1} ≤
      ENNReal.ofReal a * (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n} := by
  have hmass : ∀ k : ℕ, (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = k + 2} =
      ENNReal.ofReal (P 0 toTwo * (b ^ k * (1 - b)) + P 0 toOne * (a ^ k * (1 - a))) := by
    intro k
    obtain ⟨h1, h2⟩ := measure_visits_eq ha0 hb0 hPp hPpos hPsub hA hB Pm hPm k
    have hq1 := (hPpos 0 toOne).le
    have hq2 := (hPpos 0 toTwo).le
    have h1a : 0 ≤ 1 - a := by linarith
    have h1b : 0 ≤ 1 - b := by linarith
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← h1, ← h2, ← measure_union _
      (measurableSet_singleton _)]
    · congr 1
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · intro h
        by_cases hv : 0 < τ.visitCount 2
        · exact Or.inl ⟨h, hv⟩
        · refine Or.inr ?_
          rw [(two_le_nodeCount_and_eq_aDeriv τ).2 (Nat.eq_zero_of_not_pos hv), h]
          rfl
      · rintro (h | rfl)
        · exact h.1
        · exact nodeCount_aDeriv k
    · refine Set.disjoint_singleton_right.2 fun h => ?_
      rw [Set.mem_ofPred_eq, visitCount_aDeriv] at h
      exact lt_irrefl 0 h.2
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = (k + 1) + 2 by ring, hmass, hmass, ← ENNReal.ofReal_mul ha0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 ≤ P 0 toTwo * (b ^ k * (1 - b)) :=
    mul_nonneg (hPpos 0 toTwo).le (mul_nonneg (by positivity) (by linarith))
  calc _ = b * (P 0 toTwo * (b ^ k * (1 - b))) + a * (P 0 toOne * (a ^ k * (1 - a))) := by
        rw [pow_succ, pow_succ]; ring
    _ ≤ a * (P 0 toTwo * (b ^ k * (1 - b))) + a * (P 0 toOne * (a ^ k * (1 - a))) := by gcongr
    _ = _ := by ring

include ha0 ha1 hb0 hba hPpos hPsub hA hB hPm in
/-- **The base's expected size at or beyond `L` is at most `L` plus a constant**, the same for every
`L`. Here the base is proper, strictly positive and subcritical, with rows `(a, 1 − a)` at `A` and
`(b/2, b/2, (1 − b)/3 ×3)` at `B`, `0 < b < a < 1`, on the three-rule grammar, and `Pm` is its law
on the derivations from the start `S`.
-/
theorem exists_lintegral_cond_le_add : ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℕ,
    ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(ProbabilityTheory.cond
      (Pm : Measure (skeleton.Derivation 0)) {τ | L ≤ nodeCount τ}) ≤ ENNReal.ofReal (L + D) := by
  have hs : Summable fun j : ℕ => (j : ℝ) * a ^ j := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖a‖ < 1 by rwa [Real.norm_of_nonneg ha0.le])
    simpa using this
  have hD0 : 0 ≤ ∑' j : ℕ, (j : ℝ) * a ^ j := tsum_nonneg fun j => by positivity
  refine ⟨2 + ∑' j : ℕ, (j : ℝ) * a ^ j, by positivity, fun L => ?_⟩
  have hD : ∑' j : ℕ, (j : ℝ≥0∞) * ENNReal.ofReal a ^ j =
      ENNReal.ofReal (∑' j : ℕ, (j : ℝ) * a ^ j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    refine tsum_congr fun j => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow ha0.le]
  have hset : {τ : skeleton.Derivation 0 | L ≤ nodeCount τ} = {τ | max 2 L ≤ nodeCount τ} := by
    ext τ
    have := (two_le_nodeCount_and_eq_aDeriv τ).1
    simp only [Set.mem_ofPred_eq, max_le_iff]
    omega
  rw [hset]
  refine (lintegral_cond_le_add_tsum (a := ENNReal.ofReal a) (n₀ := 2)
    (Measurable.of_discrete) (fun n hn => measure_succ_le ha0 ha1 hb0 hba hPp hPpos hPsub hA hB
      Pm hPm hn) (le_max_left 2 L)).trans ?_
  rw [hD, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (Nat.cast_nonneg _) hD0]
  refine ENNReal.ofReal_le_ofReal ?_
  have : ((max 2 L : ℕ) : ℝ) ≤ L + 2 := by exact_mod_cast (by omega : max 2 L ≤ L + 2)
  linarith

include ha0 ha1 hb0 hba hPpos hPsub hA hB hPm in
/-- **The base's expected size at or beyond a length with at most `c · N` derivations below it is at
most a constant times `1 + ln N`**; the constant depends on the base and the real number `c`, not on
`N` or the length. Here the base is proper, strictly positive and subcritical, with rows
`(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, `0 < b < a < 1`, on the three-rule
grammar, and `Pm` is its law on the derivations from the start `S`. -/
theorem exists_lintegral_cond_le_log (c₀ : ℝ) : ∃ K : ℝ, ∀ N L : ℕ,
    (Nat.card {τ : skeleton.Derivation 0 // nodeCount τ < L} : ℝ) ≤ c₀ * N →
    ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(ProbabilityTheory.cond
      (Pm : Measure (skeleton.Derivation 0)) {τ | L ≤ nodeCount τ}) ≤
        ENNReal.ofReal (K * (1 + Real.log N)) := by
  set c := max c₀ 1 with hcdef
  have hc : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨D, hD0, hD⟩ := exists_lintegral_cond_le_add ha0 ha1 hb0 hba hPp hPpos hPsub hA hB Pm hPm
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 ≤ 3 + D + |Real.log c| / Real.log 2 := by positivity
  refine ⟨3 + D + |Real.log c| / Real.log 2 + 1 / Real.log 2, fun N L hN₀ => (hD L).trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hN := hN₀.trans (mul_le_mul_of_nonneg_right (le_max_left c₀ 1) (Nat.cast_nonneg N))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hmain : (L : ℝ) ≤ 3 + |Real.log c| / Real.log 2 + Real.log N / Real.log 2 := by
    rcases Nat.lt_or_ge L 3 with hL | hL
    · have : (L : ℝ) ≤ 3 := by exact_mod_cast hL.le
      have h3 : 0 ≤ |Real.log c| / Real.log 2 := by positivity
      have h4 : 0 ≤ Real.log N / Real.log 2 := by positivity
      linarith
    · obtain ⟨k, rfl⟩ : ∃ k, L = k + 3 := ⟨L - 3, by omega⟩
      have h1 : (2 : ℝ) ^ k ≤ c * N := le_trans (by
        exact_mod_cast two_pow_le_card (le_refl (k + 3))) hN
      have hN0 : (0 : ℝ) < N := by
        by_contra h
        have : (N : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
        rw [this, mul_zero] at h1
        exact absurd h1 (not_le.2 (by positivity))
      have h3 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_mul hc.ne' hN0.ne'] at h3
      have h4 : (k : ℝ) ≤ (|Real.log c| + Real.log N) / Real.log 2 := by
        rw [le_div_iff₀ h2]
        linarith [le_abs_self (Real.log c)]
      rw [add_div] at h4
      push_cast
      linarith
  calc (L : ℝ) + D ≤ (3 + D + |Real.log c| / Real.log 2) * 1 + 1 / Real.log 2 * Real.log N := by
        rw [one_div, ← div_eq_inv_mul]; linarith
    _ ≤ (3 + D + |Real.log c| / Real.log 2 + 1 / Real.log 2) * (1 + Real.log N) := by
        have : 0 ≤ 1 / Real.log 2 := by positivity
        nlinarith [mul_nonneg hK hlogN]

end Base

/-- **A small floor does not rule out linear growth** (a witness). On the three-rule grammar, at
every proper, strictly positive, subcritical base with rows `(a, 1 − a)` at `A` and
`(b/2, b/2, (1 − b)/3 ×3)` at `B`, `0 < b < a < 1`: for every real `c` there is `K` such that
whenever at most `c · N` derivations have size below `L`, the base's mean size given size at least
`L` is at most `K (1 + ln N)`; while for `δ ∈ (0, 4/5)`, `η > 0` and a clock with slack there is `K`
such that at every ratio cap, every repeat measure and every checkpoint `N_{j+1}` some stage law
used by then has expected size at least `(1 − 5δ/4)² N_{j+1}/4 − K`. -/
theorem small_floor_linear_size_witness {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hba : b < a) {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0) :
    (∀ c : ℝ, ∃ K : ℝ, ∀ N L : ℕ,
      (Nat.card {τ : skeleton.Derivation 0 // nodeCount τ < L} : ℝ) ≤ c * N →
      ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(ProbabilityTheory.cond
        (Pm : Measure (skeleton.Derivation 0)) {τ | L ≤ nodeCount τ}) ≤
          ENNReal.ofReal (K * (1 + Real.log N))) ∧
    ∀ δ : ℝ, 0 < δ → δ < 4 / 5 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        ∃ K : ℝ, ∀ C : RatioCap.{0} (skeleton.Derivation 0),
          ∀ R : RepeatMeasure (skeleton.Derivation 0),
          ∀ j : ℕ, ∃ i < N (j + 1),
            ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - K) ≤
              ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(stageLaws C Pm nodeCount R δ η N (stageOf N i) :
                Measure (skeleton.Derivation 0)) :=
  ⟨fun c => exists_lintegral_cond_le_log ha0 ha1 hb0 hba hPp hPpos hPsub hA hB Pm hPm c,
    (tied_branch_size_sweep_witness.2.2 a b ha0 ha1 hb0 (hba.trans ha1) hba P hPp hPpos hPsub hA hB
      Pm hPm).2⟩

end TiedBranchSize

end PricedGrammars
