/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CertificateFloor
import PricedGrammars.DerivationLaw.Census.WideningCertificate

/-!
# The certificate read from lower and upper strata

The certificate of a widening grid (`WideningGrid.flooredCertExponent`) reads a family of strata
`S n β` exactly. When the strata are known only between a lower family `L ≤ S` and an upper family
`U ≥ S` (computed from rows known only between two bounds, or evaluated with outward rounding),
the same grid can still be read, pessimistically: each tuple takes the stratum `S_n(β)` in the
denominators of its two error terms and in its value from `L`, and the two strata
`S_n(β − u)`, `S_n(β + u')` in the numerators of its error terms from `U`. Both error terms then
only grow and the value only shrinks, so the reading is safe; and as `L` and `U` close on `S` the
reading converges to the certificate, because the grid at a horizon is finite and qualification is
a strict inequality.

## Main definitions

* `WideningGrid.intervalStrata L U β₀` — the strata one tuple reads: `L` at the tuple's own order
  `β₀`, `U` at every other order.
* `WideningGrid.intervalCertExponent g L U x` — the interval certificate: the largest value, over
  the tuples of the grid at `x` that qualify for their own interval strata, of the tuple's value
  there, and `0` when no tuple qualifies or none has a positive value.

## Main results

* `WideningGrid.qualifies_and_value_le_of_intervalStrata` — a tuple that qualifies for its
  interval strata qualifies for the exact strata, with a value at least as large.
* `WideningGrid.intervalCertExponent_nonneg`,
  `WideningGrid.intervalCertExponent_le_flooredCertExponent` — the interval certificate lies
  between `0` and the certificate of the exact strata.
* `WideningGrid.exists_qualifies_of_exists_qualifies_intervalStrata` — a tuple that qualifies in
  interval form qualifies exactly, so the counting bound of the certificate is available wherever
  the interval certificate is read off a qualifying tuple.
* `WideningGrid.eventually_qualifies_and_tendsto_value` — a tuple that qualifies exactly qualifies
  in interval form once the bounds are close, and its interval value converges to its value.
* `WideningGrid.tendsto_intervalCertExponent` — as the lower and upper strata converge to the exact
  strata at every positive order, the interval certificate converges to the certificate.

## Modeling decisions

1. **Generic strata.** As in `WideningGrid`, the strata are arbitrary functions
   `ℕ → ℝ → ℝ≥0∞`; no law, skeleton or recursion is read here.
2. **Positive orders only.** A tuple of the grid has `0 < u < β` and `u' > 0`, so every order it
   reads (`β`, `β − u`, `β + u'`) is positive and `β − u`, `β + u'` differ from `β`. Every
   hypothesis on the strata is asked at positive orders only.
3. **The floor is built in.** The interval certificate is the supremum of the values of the
   qualifying tuples together with `0`: a finite set, so the supremum is a maximum, and the `0`
   is the floor of the certificate.
4. **Any sequence of bounds, any filter.** The convergence is stated along an arbitrary filter, so
   it covers sequences of brackets, nets and limits along a parameter alike.

## Scope

1. **The sandwich is a hypothesis.** Without `L ≤ S ≤ U` at the orders a tuple reads nothing is
   claimed about the interval certificate.
2. **Finiteness of the exact strata is assumed** at positive orders; strata computed from rows are
   finite at nonnegative orders (`Skeleton.strataSum_ne_top_of_nonneg`).
3. **No rate.** The convergence is qualitative: nothing here bounds how close the bounds must be.
4. **No computation model.** Outward rounding is represented by the choice of `L` and `U`; nothing
   here counts operations or models the arithmetic.
-/

@[expose] public section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace WideningGrid

/-- **The strata read by one tuple of the interval certificate**: at the tuple's own order `β₀` the
lower strata `L`, at every other order the upper strata `U`. -/
noncomputable def intervalStrata (L U : ℕ → ℝ → ℝ≥0∞) (β₀ : ℝ) : ℕ → ℝ → ℝ≥0∞ :=
  fun n b => if b = β₀ then L n b else U n b

/-- **The interval certificate** at a grid `g` and a horizon `x`, from lower strata `L` and upper
strata `U`: the largest value `ln[(1 − ε̄₊ − ε̄₋)·L_n(β)·e^{β(a−δ)n}]/ln x` over the grid's tuples
`(n, β, u, u′, a, δ)` that qualify with `ε̄₊ = e^{−u(a+δ)n}·U_n(β−u)/L_n(β)` and
`ε̄₋ = e^{u′(a−δ)n}·U_n(β+u′)/L_n(β)`, and `0` when none qualifies or none is positive. Each tuple
is read by `Qualifies` and `value` at its own `intervalStrata L U β`. -/
noncomputable def intervalCertExponent (g : WideningGrid) (L U : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  sSup (insert 0 ((fun t : Tuple => value (intervalStrata L U t.β) x t) ''
    {t | t ∈ g.gridTuples x ∧ Qualifies (intervalStrata L U t.β) x t}))

/-- At its own order a tuple reads the lower strata. -/
theorem intervalStrata_self (L U : ℕ → ℝ → ℝ≥0∞) (n : ℕ) (β₀ : ℝ) :
    intervalStrata L U β₀ n β₀ = L n β₀ := if_pos rfl

/-- At every other order a tuple reads the upper strata. -/
theorem intervalStrata_of_ne (L U : ℕ → ℝ → ℝ≥0∞) {β₀ b : ℝ} (h : b ≠ β₀) (n : ℕ) :
    intervalStrata L U β₀ n b = U n b := if_neg h

/-- The upper error term of a tuple of nonzero downward shift at its interval strata: the numerator
from `U`, the denominator from `L`. -/
theorem epsPlus_intervalStrata (L U : ℕ → ℝ → ℝ≥0∞) {t : Tuple} (hu : t.u ≠ 0) :
    epsPlus (intervalStrata L U t.β) t =
      Real.exp (-(t.u * (t.a + t.δ) * t.n)) * (U t.n (t.β - t.u)).toReal /
        (L t.n t.β).toReal := by
  have hne : t.β - t.u ≠ t.β := fun h => hu (by linarith)
  simp only [epsPlus, intervalStrata_self, intervalStrata_of_ne L U hne]

/-- The lower error term of a tuple of nonzero upward shift at its interval strata: the numerator
from `U`, the denominator from `L`. -/
theorem epsMinus_intervalStrata (L U : ℕ → ℝ → ℝ≥0∞) {t : Tuple} (hu' : t.u' ≠ 0) :
    epsMinus (intervalStrata L U t.β) t =
      Real.exp (t.u' * (t.a - t.δ) * t.n) * (U t.n (t.β + t.u')).toReal /
        (L t.n t.β).toReal := by
  have hne : t.β + t.u' ≠ t.β := fun h => hu' (by linarith)
  simp only [epsMinus, intervalStrata_self, intervalStrata_of_ne L U hne]

/-- **Interval qualification is exact qualification, with a smaller value.** Let the lower strata
lie below and the upper strata above finite exact strata at every positive order. A tuple of the
grid that qualifies for its interval strata qualifies for the exact strata, and its interval value
is at most its exact value: both error terms only grow and the stratum at the tuple's order only
shrinks when the exact strata are replaced by the bounds. -/
theorem qualifies_and_value_le_of_intervalStrata {g : WideningGrid} {S L U : ℕ → ℝ → ℝ≥0∞}
    {x : ℝ} {t : Tuple} (ht : t ∈ g.gridTuples x) (hLS : ∀ n b, 0 < b → L n b ≤ S n b)
    (hSU : ∀ n b, 0 < b → S n b ≤ U n b) (hS : ∀ n b, 0 < b → S n b ≠ ⊤)
    (hq : Qualifies (intervalStrata L U t.β) x t) :
    Qualifies S x t ∧ value (intervalStrata L U t.β) x t ≤ value S x t := by
  obtain ⟨hx, -, -, ⟨hβ, -⟩, ⟨hu, huβ⟩, ⟨hu', -⟩, -⟩ := mem_gridTuples_iff.1 ht
  have h1 : 0 < t.β - t.u := sub_pos.2 huβ
  have h2 : 0 < t.β + t.u' := by linarith
  obtain ⟨hU1, hU2, hL0, hexp, heps⟩ := hq
  rw [intervalStrata_of_ne L U (by linarith : t.β - t.u < t.β).ne] at hU1
  rw [intervalStrata_of_ne L U (by linarith : t.β < t.β + t.u').ne'] at hU2
  rw [intervalStrata_self] at hL0
  rw [epsPlus_intervalStrata L U hu.ne', epsMinus_intervalStrata L U hu'.ne'] at heps
  have hSβ : S t.n t.β ≠ ⊤ := hS _ _ hβ
  have hLβ : (L t.n t.β).toReal ≤ (S t.n t.β).toReal := ENNReal.toReal_mono hSβ (hLS _ _ hβ)
  have hS1 : (S t.n (t.β - t.u)).toReal ≤ (U t.n (t.β - t.u)).toReal :=
    ENNReal.toReal_mono hU1 (hSU _ _ h1)
  have hS2 : (S t.n (t.β + t.u')).toReal ≤ (U t.n (t.β + t.u')).toReal :=
    ENNReal.toReal_mono hU2 (hSU _ _ h2)
  have hpos : 0 < (S t.n t.β).toReal := hL0.trans_le hLβ
  have hP : epsPlus S t ≤ Real.exp (-(t.u * (t.a + t.δ) * t.n)) *
      (U t.n (t.β - t.u)).toReal / (L t.n t.β).toReal :=
    div_le_div₀ (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left hS1 (Real.exp_pos _).le) hL0 hLβ
  have hM : epsMinus S t ≤ Real.exp (t.u' * (t.a - t.δ) * t.n) *
      (U t.n (t.β + t.u')).toReal / (L t.n t.β).toReal :=
    div_le_div₀ (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left hS2 (Real.exp_pos _).le) hL0 hLβ
  refine ⟨⟨ne_top_of_le_ne_top hU1 (hSU _ _ h1), ne_top_of_le_ne_top hU2 (hSU _ _ h2), hpos,
    hexp, by linarith⟩, ?_⟩
  have hlogx : 0 < Real.log x := Real.log_pos hx
  simp only [value]
  rw [intervalStrata_self, epsPlus_intervalStrata L U hu.ne', epsMinus_intervalStrata L U hu'.ne']
  refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) hlogx.le
  · exact mul_pos (mul_pos (by linarith) hL0) (Real.exp_pos _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hLβ hL0.le (by linarith))
      (Real.exp_pos _).le

/-- The values the interval certificate is the supremum of, together with `0`, form a finite
set. -/
theorem finite_intervalValues (g : WideningGrid) (L U : ℕ → ℝ → ℝ≥0∞) (x : ℝ) :
    (insert 0 ((fun t : Tuple => value (intervalStrata L U t.β) x t) ''
      {t | t ∈ g.gridTuples x ∧ Qualifies (intervalStrata L U t.β) x t})).Finite :=
  (((g.gridTuples x).finite_toSet.subset fun _ ht => ht.1).image _).insert 0

/-- **The interval certificate is nonnegative.** -/
theorem intervalCertExponent_nonneg (g : WideningGrid) (L U : ℕ → ℝ → ℝ≥0∞) (x : ℝ) :
    0 ≤ g.intervalCertExponent L U x :=
  le_csSup (finite_intervalValues g L U x).bddAbove (Set.mem_insert 0 _)

/-- A nonnegative bound on the value of every tuple that qualifies in interval form bounds the
interval certificate. -/
theorem intervalCertExponent_le {g : WideningGrid} {L U : ℕ → ℝ → ℝ≥0∞} {x c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ g.gridTuples x, Qualifies (intervalStrata L U t.β) x t →
      value (intervalStrata L U t.β) x t ≤ c) :
    g.intervalCertExponent L U x ≤ c := by
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro _ (rfl | ⟨t, ⟨ht, hq⟩, rfl⟩)
  · exact hc
  · exact h t ht hq

/-- **The interval certificate never exceeds the certificate** of strata it brackets: with the
lower strata below and the upper strata above finite exact strata at every positive order. -/
theorem intervalCertExponent_le_flooredCertExponent (g : WideningGrid) (x : ℝ)
    {S L U : ℕ → ℝ → ℝ≥0∞} (hLS : ∀ n b, 0 < b → L n b ≤ S n b)
    (hSU : ∀ n b, 0 < b → S n b ≤ U n b) (hS : ∀ n b, 0 < b → S n b ≠ ⊤) :
    g.intervalCertExponent L U x ≤ g.flooredCertExponent S x :=
  intervalCertExponent_le (flooredCertExponent_nonneg g S x) fun _ ht hq =>
    have h := qualifies_and_value_le_of_intervalStrata ht hLS hSU hS hq
    h.2.trans ((value_le_certExponent ht h.1).trans (certExponent_le_flooredCertExponent g S x))

/-- **A tuple that qualifies in interval form qualifies exactly**, when the bounds bracket finite
exact strata at every positive order. -/
theorem exists_qualifies_of_exists_qualifies_intervalStrata {g : WideningGrid} {x : ℝ}
    {S L U : ℕ → ℝ → ℝ≥0∞} (hLS : ∀ n b, 0 < b → L n b ≤ S n b)
    (hSU : ∀ n b, 0 < b → S n b ≤ U n b) (hS : ∀ n b, 0 < b → S n b ≠ ⊤)
    (h : ∃ t ∈ g.gridTuples x, Qualifies (intervalStrata L U t.β) x t) :
    ∃ t ∈ g.gridTuples x, Qualifies S x t := by
  obtain ⟨t, ht, hq⟩ := h
  exact ⟨t, ht, (qualifies_and_value_le_of_intervalStrata ht hLS hSU hS hq).1⟩

/-- **An exactly qualifying tuple of the grid qualifies in interval form once the bounds are
close**, and its interval value converges to its value. Along any filter, let the lower strata
converge to the exact stratum at the tuple's order and the upper strata to the exact strata at its
two shifted orders. Qualification is a strict inequality between quantities that converge, and the
argument of the logarithm in the value converges to a positive limit. -/
theorem eventually_qualifies_and_tendsto_value {ι : Type*} {l : Filter ι} {g : WideningGrid}
    {x : ℝ} {t : Tuple} {S : ℕ → ℝ → ℝ≥0∞} {L U : ι → ℕ → ℝ → ℝ≥0∞}
    (ht : t ∈ g.gridTuples x) (hq : Qualifies S x t)
    (hL : Tendsto (fun i => L i t.n t.β) l (𝓝 (S t.n t.β)))
    (hU₁ : Tendsto (fun i => U i t.n (t.β - t.u)) l (𝓝 (S t.n (t.β - t.u))))
    (hU₂ : Tendsto (fun i => U i t.n (t.β + t.u')) l (𝓝 (S t.n (t.β + t.u')))) :
    (∀ᶠ i in l, Qualifies (intervalStrata (L i) (U i) t.β) x t) ∧
      Tendsto (fun i => value (intervalStrata (L i) (U i) t.β) x t) l (𝓝 (value S x t)) := by
  obtain ⟨-, -, -, -, ⟨hu, huβ⟩, ⟨hu', -⟩, -⟩ := mem_gridTuples_iff.1 ht
  have hpos := (WideningCertificate.value_eq_log_div hq).1
  obtain ⟨hS1, hS2, hS0, hexp, heps⟩ := hq
  have hS0' : S t.n t.β ≠ ⊤ := fun h => by
    rw [h, ENNReal.toReal_top] at hS0
    exact lt_irrefl 0 hS0
  have tL : Tendsto (fun i => (L i t.n t.β).toReal) l (𝓝 (S t.n t.β).toReal) :=
    (ENNReal.tendsto_toReal hS0').comp hL
  have tU1 : Tendsto (fun i => (U i t.n (t.β - t.u)).toReal) l
      (𝓝 (S t.n (t.β - t.u)).toReal) := (ENNReal.tendsto_toReal hS1).comp hU₁
  have tU2 : Tendsto (fun i => (U i t.n (t.β + t.u')).toReal) l
      (𝓝 (S t.n (t.β + t.u')).toReal) := (ENNReal.tendsto_toReal hS2).comp hU₂
  have tP : Tendsto (fun i => epsPlus (intervalStrata (L i) (U i) t.β) t) l
      (𝓝 (epsPlus S t)) := by
    simp only [epsPlus_intervalStrata _ _ hu.ne']
    exact (tU1.const_mul _).div tL hS0.ne'
  have tM : Tendsto (fun i => epsMinus (intervalStrata (L i) (U i) t.β) t) l
      (𝓝 (epsMinus S t)) := by
    simp only [epsMinus_intervalStrata _ _ hu'.ne']
    exact (tU2.const_mul _).div tL hS0.ne'
  refine ⟨?_, ?_⟩
  · filter_upwards [hU₁.eventually_ne hS1, hU₂.eventually_ne hS2, tL.eventually_const_lt hS0,
      (tP.add tM).eventually_lt_const heps] with i h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, hexp, h4⟩
    · rwa [intervalStrata_of_ne _ _ (by linarith : t.β - t.u < t.β).ne]
    · rwa [intervalStrata_of_ne _ _ (by linarith : t.β < t.β + t.u').ne']
    · rwa [intervalStrata_self]
  · simp only [value, intervalStrata_self]
    exact (((((tendsto_const_nhds.sub tP).sub tM).mul tL).mul_const _).log hpos.ne').div_const _

/-- **The interval certificate converges to the certificate.** Along any filter, let lower strata
`L i` and upper strata `U i` bracket finite exact strata `S` at every positive order and converge
to them at every positive order. Then the interval certificates converge to the certificate of
`S`. The grid at the horizon is finite: a tuple that does not qualify exactly never qualifies in
interval form, and one that does qualifies in interval form once the bounds are close, with a
converging value; the maximum of finitely many converging values converges. -/
theorem tendsto_intervalCertExponent {ι : Type*} {l : Filter ι} (g : WideningGrid) (x : ℝ)
    {S : ℕ → ℝ → ℝ≥0∞} {L U : ι → ℕ → ℝ → ℝ≥0∞} (hS : ∀ n b, 0 < b → S n b ≠ ⊤)
    (hLS : ∀ i n b, 0 < b → L i n b ≤ S n b) (hSU : ∀ i n b, 0 < b → S n b ≤ U i n b)
    (hL : ∀ n b, 0 < b → Tendsto (fun i => L i n b) l (𝓝 (S n b)))
    (hU : ∀ n b, 0 < b → Tendsto (fun i => U i n b) l (𝓝 (S n b))) :
    Tendsto (fun i => g.intervalCertExponent (L i) (U i) x) l
      (𝓝 (g.flooredCertExponent S x)) := by
  have hper : ∀ t ∈ qualifying g S x,
      (∀ᶠ i in l, Qualifies (intervalStrata (L i) (U i) t.β) x t) ∧
      Tendsto (fun i => value (intervalStrata (L i) (U i) t.β) x t) l (𝓝 (value S x t)) := by
    intro t htQ
    obtain ⟨ht, hq⟩ := mem_qualifying_iff.1 htQ
    obtain ⟨-, -, -, ⟨hβ, -⟩, ⟨hu, huβ⟩, ⟨hu', -⟩, -⟩ := mem_gridTuples_iff.1 ht
    exact eventually_qualifies_and_tendsto_value ht hq (hL _ _ hβ) (hU _ _ (sub_pos.2 huβ))
      (hU _ _ (by linarith))
  have hev : ∀ᶠ i in l, {t | t ∈ g.gridTuples x ∧
      Qualifies (intervalStrata (L i) (U i) t.β) x t} = ↑(qualifying g S x) := by
    filter_upwards [(eventually_all_finset (qualifying g S x)).2 fun t ht => (hper t ht).1]
      with i hi
    ext t
    constructor
    · rintro ⟨ht, hq⟩
      exact mem_qualifying_iff.2 ⟨ht, (qualifies_and_value_le_of_intervalStrata ht (hLS i)
        (hSU i) hS hq).1⟩
    · intro htQ
      exact ⟨(mem_qualifying_iff.1 htQ).1, hi t htQ⟩
  by_cases hne : (qualifying g S x).Nonempty
  · have hfl : g.flooredCertExponent S x = max 0 ((qualifying g S x).sup' hne (value S x)) := by
      rw [flooredCertExponent_eq, certExponent, dif_pos hne]
    rw [hfl]
    refine Tendsto.congr' ?_ (tendsto_const_nhds.max
      (Tendsto.finset_sup'_nhds_apply hne fun t ht => (hper t ht).2))
    filter_upwards [hev] with i hi
    rw [intervalCertExponent, hi, Finset.sup'_eq_csSup_image,
      csSup_insert ((qualifying g S x).finite_toSet.image _).bddAbove
        ((Finset.coe_nonempty.2 hne).image _)]
  · have h0 : g.flooredCertExponent S x = 0 := by
      rw [flooredCertExponent_eq, certExponent, dif_neg hne, max_self]
    rw [h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with i hi
    rw [intervalCertExponent, hi, Finset.not_nonempty_iff_eq_empty.1 hne, Finset.coe_empty,
      Set.image_empty, LawfulSingleton.insert_empty_eq, csSup_singleton]

end WideningGrid

end PricedGrammars
