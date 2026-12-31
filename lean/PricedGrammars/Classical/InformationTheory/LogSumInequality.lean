/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.DataProcessing
import PricedGrammars.Classical.Calculus.ERealExpLog

/-!
# The log-sum inequality, and the relative entropy as the sum `Σ P ln(P/P′)`

The log-sum inequality in its usual form: for nonnegative numbers `x_i`, `y_i` with finite sums,
`Σ_i x_i ln(x_i/y_i) ≥ (Σ_i x_i) ln(Σ_i x_i / Σ_i y_i)`, with `0·ln(0/y) = 0` and
`x·ln(x/0) = ∞` for `x > 0`. The divergence `InformationTheory.discDiv` sums the
nonnegative integrand `x ln(x/y) − x + y` instead, and `InformationTheory.klTerm_tsum_le` is the
inequality in that form; this file reads it back in the usual form. The same reading identifies the
relative entropy `InformationTheory.discreteRelEntropy P P′` of two laws on a countable set with
the sum `Σ_τ P{τ} ln(P{τ}/P′{τ})`.

## Main definitions

* `InformationTheory.logSumTerm` — the term `x·ln(x/y)` in the extended reals, with the two
  conventions at a zero entry.

## Main results

* `InformationTheory.log_sum_inequality` — for `x_i, y_i ≥ 0` with summable (finite) totals, every
  term is at least `x_i − y_i`; the terms have a sum `S` in the extended reals with
  `S ≥ Σ x − Σ y`; and `S ≥ (Σ x)·ln(Σ x / Σ y)`, read with the same conventions.
* `InformationTheory.hasSum_logSumTerm` — under the same hypotheses, that sum is the divergence
  `discDiv` of the two tables plus the real number `Σ x − Σ y`.
* `InformationTheory.hasSum_logSumTerm_discreteRelEntropy` — for two probability measures `P`, `P′`
  on a countable set with measurable points, the terms `P{τ}·ln(P{τ}/P′{τ})` sum, in the extended
  reals, to `discreteRelEntropy P P′`.
* `InformationTheory.toReal_discreteRelEntropy_eq_tsum` — when that relative entropy is finite, the
  real terms are summable and their real sum is its real value.
* `InformationTheory.logSumTerm_eq_klTerm_add`, `InformationTheory.coe_sub_le_logSumTerm`,
  `InformationTheory.logSumTerm_eq_coe` — the term against the integrand `klTerm`, its lower bound
  `x − y`, and its real value off the point `y = 0 < x`.

## Modeling decisions

* The sum `Σ x ln(x/y)` can be `+∞` (a term `x ln(x/0)` with `x > 0`, or divergent positive terms)
  but never `−∞`, since each term is at least `x − y` and `Σ (x − y)` converges absolutely. It is
  therefore read in `EReal` as an unconditional sum (`HasSum` over finite subsets), which is
  unique since `EReal` is Hausdorff; a real `tsum` would read a divergent series as `0`. The real
  form `toReal_discreteRelEntropy_eq_tsum` is stated only where the value is finite, and proves
  the summability it needs.
* The tables are real-valued with explicit nonnegativity; "finite sums" is `Summable`, which for
  nonnegative terms means a finite total. `logSumTerm x y` is `0` at `x ≤ 0`, `⊤` at
  `x > 0 ≥ y`, and the real number `x·ln(x/y)` at `x > 0`, `y > 0`; the theorems only apply it
  to nonnegative arguments.
* The right side `(Σ x)·ln(Σ x / Σ y)` is `logSumTerm` at the totals: `0` when `Σ x = 0`, `⊤` when
  `Σ x > 0 = Σ y`.
* The index of the log-sum inequality is any type (a finite type included); the support of a
  summable nonnegative table is countable, so this is the countable statement, not a wider one in
  substance. The laws are measures on a countable type with measurable points, read through
  their point masses, as `discreteRelEntropy` reads them.

## Scope

* The equality case of the log-sum inequality (`x_i/y_i` constant on the support) is not stated.
* The identity with `Σ P ln(P/P′)` is stated for probability measures only; for finite measures
  of different totals the sum is `discreteRelEntropy P P′ + P(T) − P′(T)` by
  `hasSum_logSumTerm`, which is not restated at measures here.
* No form at infinite totals is claimed: at `Σ x = ∞` or `Σ y = ∞` the right side is not
  determined by these conventions.

## Tags

log-sum inequality, relative entropy, Kullback–Leibler divergence, extended reals
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter MeasureTheory

namespace InformationTheory

variable {ι : Type*}

/-- **The term `x·ln(x/y)` of the log-sum inequality**, valued in the extended reals, with the two
conventions at a zero entry: `0·ln(0/y)` reads `0`, and `x·ln(x/0)` reads `⊤` for `x > 0`. By
sign: the value is `0` at `x ≤ 0` (whatever `y`), `⊤` at `x > 0 ≥ y`, and the real number
`x·ln(x/y)` at `x > 0`, `y > 0`. -/
def logSumTerm (x y : ℝ) : EReal :=
  if x ≤ 0 then 0 else if y ≤ 0 then ⊤ else ((x * Real.log (x / y) : ℝ) : EReal)

/-- The term is the nonnegative integrand `klTerm x y = x·ln(x/y) − x + y`, shifted back by the real
number `x − y`. Here `x` and `y` are nonnegative. -/
theorem logSumTerm_eq_klTerm_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    logSumTerm x y = (klTerm x y : EReal) + ((x - y : ℝ) : EReal) := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [logSumTerm, if_pos le_rfl, klTerm_of_nonpos le_rfl, EReal.coe_ennreal_ofReal,
      max_eq_left hy, ← EReal.coe_add]
    norm_num
  · rcases hy.eq_or_lt with rfl | hy'
    · rw [logSumTerm, if_neg (not_le.mpr hx'), if_pos le_rfl,
        klTerm_of_pos_of_nonpos hx' le_rfl, EReal.coe_ennreal_top, EReal.top_add_coe]
    · rw [logSumTerm, if_neg (not_le.mpr hx'), if_neg (not_le.mpr hy'), klTerm_of_pos hx' hy',
        EReal.coe_ennreal_ofReal, max_eq_left (sub_add_nonneg_of_pos hx' hy'),
        ← EReal.coe_add]
      congr 1
      ring

/-- **Each term is at least `x − y`**, for `x, y ≥ 0`. -/
theorem coe_sub_le_logSumTerm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x - y : ℝ) : EReal) ≤ logSumTerm x y := by
  rw [logSumTerm_eq_klTerm_add hx hy]
  exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)

/-- At `x ≥ 0`, where `x > 0` forces `y > 0`, the term is the real number `x·ln(x/y)` (which is
`0` at `x = 0`). -/
theorem logSumTerm_eq_coe {x y : ℝ} (hx : 0 ≤ x) (hxy : 0 < x → 0 < y) :
    logSumTerm x y = ((x * Real.log (x / y) : ℝ) : EReal) := by
  rcases hx.eq_or_lt with rfl | hx'
  · rw [logSumTerm, if_pos le_rfl, zero_mul, EReal.coe_zero]
  · rw [logSumTerm, if_neg (not_le.mpr hx'), if_neg (not_le.mpr (hxy hx'))]

/-- **The sum of the terms, split.** For two nonnegative summable real tables, the terms
`x_i·ln(x_i/y_i)` sum, in the extended reals, to the divergence of the two tables plus the real
number `Σ x − Σ y`. -/
theorem hasSum_logSumTerm {x y : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hx : Summable x) (hy : Summable y) :
    HasSum (fun i => logSumTerm (x i) (y i))
      ((discDiv (fun i => ENNReal.ofReal (x i)) (fun i => ENNReal.ofReal (y i)) : EReal)
        + ((∑' i, x i - ∑' i, y i : ℝ) : EReal)) := by
  set k : ι → ℝ≥0∞ := fun i => klTerm (x i) (y i) with hk
  have hD : discDiv (fun i => ENNReal.ofReal (x i)) (fun i => ENNReal.ofReal (y i))
      = ∑' i, k i := by
    rw [discDiv]
    refine tsum_congr fun i => ?_
    rw [ENNReal.toReal_ofReal (hx0 i), ENNReal.toReal_ofReal (hy0 i)]
  rw [hD]
  have hkE : HasSum (fun i => (k i : EReal)) ((∑' i, k i : ℝ≥0∞) : EReal) := by
    let g : ℝ≥0∞ →+ EReal :=
      { toFun := fun a => (a : EReal), map_zero' := EReal.coe_ennreal_zero,
        map_add' := EReal.coe_ennreal_add }
    exact ENNReal.summable.hasSum.map g continuous_coe_ennreal_ereal
  have hdE : HasSum (fun i => ((x i - y i : ℝ) : EReal)) ((∑' i, x i - ∑' i, y i : ℝ) : EReal) := by
    let g : ℝ →+ EReal :=
      { toFun := fun a => (a : EReal), map_zero' := EReal.coe_zero,
        map_add' := EReal.coe_add }
    exact (hx.hasSum.sub hy.hasSum).map g continuous_coe_real_ereal
  have hsplit : (fun i => logSumTerm (x i) (y i))
      = fun i => (k i : EReal) + ((x i - y i : ℝ) : EReal) :=
    funext fun i => logSumTerm_eq_klTerm_add (hx0 i) (hy0 i)
  rw [hsplit]
  unfold HasSum at hkE hdE ⊢
  simp only [Finset.sum_add_distrib]
  have hcont := EReal.continuousAt_add
    (p := (((∑' i, k i : ℝ≥0∞) : EReal), ((∑' i, x i - ∑' i, y i : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  exact hcont.tendsto.comp (hkE.prodMk_nhds hdE)

/-- **The log-sum inequality**, over any index type. Let `x_i, y_i ≥ 0` have finite sums. Every
term `x_i·ln(x_i/y_i)` (with `0·ln(0/y) = 0` and `x·ln(x/0) = ⊤` for `x > 0`) is at least
`x_i − y_i`; the terms have a sum `S` in the extended reals, `S ≥ Σ x − Σ y` (so `S ≠ ⊥`); and
`S ≥ (Σ x)·ln(Σ x / Σ y)`, the right side read with the same conventions. -/
theorem log_sum_inequality {x y : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hx : Summable x) (hy : Summable y) :
    (∀ i, ((x i - y i : ℝ) : EReal) ≤ logSumTerm (x i) (y i)) ∧
      ∃ S : EReal, HasSum (fun i => logSumTerm (x i) (y i)) S ∧
        ((∑' i, x i - ∑' i, y i : ℝ) : EReal) ≤ S ∧
        logSumTerm (∑' i, x i) (∑' i, y i) ≤ S := by
  refine ⟨fun i => coe_sub_le_logSumTerm (hx0 i) (hy0 i), _, hasSum_logSumTerm hx0 hy0 hx hy,
    le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _), ?_⟩
  have hX : ENNReal.ofReal (∑' i, x i) = ∑' i, ENNReal.ofReal (x i) :=
    ENNReal.ofReal_tsum_of_nonneg hx0 hx
  have hY : ENNReal.ofReal (∑' i, y i) = ∑' i, ENNReal.ofReal (y i) :=
    ENNReal.ofReal_tsum_of_nonneg hy0 hy
  have hle := klTerm_tsum_le (fun i => ENNReal.ofReal (x i)) (fun i => ENNReal.ofReal (y i))
    (hX ▸ ENNReal.ofReal_ne_top) (hY ▸ ENNReal.ofReal_ne_top)
  rw [← hX, ← hY, ENNReal.toReal_ofReal (tsum_nonneg hx0),
    ENNReal.toReal_ofReal (tsum_nonneg hy0)] at hle
  rw [logSumTerm_eq_klTerm_add (tsum_nonneg hx0) (tsum_nonneg hy0)]
  gcongr
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle

section Measure

variable {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T]

/-- **The relative entropy is the sum `Σ P ln(P/P′)`.** For two laws `P`, `P′` on a countable set
the terms `P{τ}·ln(P{τ}/P′{τ})` (with `0·ln(0/y) = 0` and `x·ln(x/0) = ⊤` for `x > 0`) sum, in the
extended reals, to `discreteRelEntropy P P′`: to `⊤` when some point has `P′{τ} = 0 < P{τ}` or
when the positive terms diverge, and to the finite relative entropy otherwise. -/
theorem hasSum_logSumTerm_discreteRelEntropy (P P' : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] :
    HasSum (fun τ => logSumTerm (P {τ}).toReal (P' {τ}).toReal)
      (discreteRelEntropy P P' : EReal) := by
  have hmass : ∀ (μ : Measure T) [IsProbabilityMeasure μ],
      HasSum (fun τ => (μ {τ}).toReal) (μ Set.univ).toReal := fun μ _ => by
    have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    have hne : ∑' τ, μ {τ} ≠ ⊤ := h ▸ measure_ne_top μ _
    rw [← h, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hne)]
    exact (ENNReal.summable_toReal hne).hasSum
  have h1 := hmass P
  have h2 := hmass P'
  have h := hasSum_logSumTerm (fun τ => ENNReal.toReal_nonneg) (fun τ => ENNReal.toReal_nonneg)
    h1.summable h2.summable
  rw [h1.tsum_eq, h2.tsum_eq, measure_univ, measure_univ, sub_self, EReal.coe_zero,
    add_zero] at h
  convert h using 2
  rw [discreteRelEntropy]
  congr 1 <;> funext τ <;> rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The relative entropy as a real series.** For two laws `P`, `P′` on a countable set with
finite relative entropy, the real terms `P{τ}·ln(P{τ}/P′{τ})` are summable and their sum is the
relative entropy. (Finiteness forces `P′{τ} > 0` wherever `P{τ} > 0`, so no term meets the
convention at `P′{τ} = 0`.) -/
theorem toReal_discreteRelEntropy_eq_tsum (P P' : Measure T) [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hfin : discreteRelEntropy P P' ≠ ⊤) :
    Summable (fun τ => (P {τ}).toReal * Real.log ((P {τ}).toReal / (P' {τ}).toReal)) ∧
      (discreteRelEntropy P P').toReal =
        ∑' τ, (P {τ}).toReal * Real.log ((P {τ}).toReal / (P' {τ}).toReal) := by
  have hac : ∀ τ, 0 < (P {τ}).toReal → 0 < (P' {τ}).toReal := by
    intro τ hpos
    by_contra hneg
    have hle := klTerm_le_discDiv (fun τ => P {τ}) (fun τ => P' {τ}) τ
    rw [klTerm_of_pos_of_nonpos hpos (not_lt.mp hneg), top_le_iff] at hle
    exact hfin hle
  have h := hasSum_logSumTerm_discreteRelEntropy P P'
  rw [← EReal.coe_ennreal_toReal hfin] at h
  have hcoe : (fun τ => logSumTerm (P {τ}).toReal (P' {τ}).toReal) =
      fun τ => (((P {τ}).toReal * Real.log ((P {τ}).toReal / (P' {τ}).toReal) : ℝ) : EReal) :=
    funext fun τ => logSumTerm_eq_coe ENNReal.toReal_nonneg (hac τ)
  rw [hcoe] at h
  have hR : HasSum (fun τ => (P {τ}).toReal * Real.log ((P {τ}).toReal / (P' {τ}).toReal))
      (discreteRelEntropy P P').toReal := by
    unfold HasSum at h ⊢
    simp only [← EReal.coe_finsetSum] at h
    exact EReal.tendsto_coe.mp h
  exact ⟨hR.summable, hR.tsum_eq.symm⟩

end Measure

end InformationTheory
