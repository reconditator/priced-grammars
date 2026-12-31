/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-!
# The confidence box, its spending schemes, and the union kernel

This module studies the **confidence box** around an empirical probability vector `P̂` on a
finite set,

```text
B := { q a probability vector : |q p − P̂ p| ≤ h for every p },
```

together with the *radius* `h` that a union bound over prefix lengths buys: the box, its
topology, the calibration of the radius against a Hoeffding bound, and the union bound.

## Main definitions

* `IsRow` — the simplex condition on a finite index type.
* `box` — **the confidence box** `B` above.
* `boxLo`, `boxHi` — its coordinatewise bounds, clipped to `[0, 1]`.
* `telescopedSpend` — the cap-free spending scheme, `1/((j+1)(j+2))` at index `j`, i.e.
  `a_v = 1/(v(v+1))` at prefix length `v = j + 1`.
* `radiusOf`, `radiusTel` — the radius a scheme buys, in general and for the telescoped
  scheme.

## Main results

* `ProbabilityTheory.ConfidenceBox.radiusTel_nonneg` — the telescoped radius is nonnegative.
* `ProbabilityTheory.ConfidenceBox.mem_box_one` — a box of radius `1` around a probability row holds
  every
  probability row.

* `self_mem_box`, `isCompact_box`, `boxLo_le_of_mem`, `le_boxHi_of_mem` —
  containment, compactness, and the coordinate bounds.
* `box_mono` — **directed rounding**: an outward-rounded radius
  keeps the containment, so a certificate computed at the rounded radius is
  sound at the exact one.
* `two_mul_exp_neg_radiusOf_eq_div` — the **calibration**: for `0 < v`, `0 < δ`, `0 < a_j`,
  `0 < n_tot` and `δ·a_j ≤ 2·n_tot`, the radius a scheme produces is exactly the one at which
  the Hoeffding bound `2e^{−2 v t²}` equals the allotted spend `δ·a_j/n_tot`.
* `telescopedSpend_pos`, `sum_range_telescopedSpend` — the cap-free scheme is positive and its
  partial sums telescope to `1 − 1/(n+1)`.
* `radiusOf_telescoped` — the telescoped radius is the cap-free scheme's radius.
* `measure_iUnion₂_le_of_spend`, `tsum_spend_le` — **the union kernel**: a countable double
  union of events, each of measure at most its allotted spend, has measure at most the total
  spend; and allotting `δ·a_j/n_tot` to each of `n_tot` parameters at every prefix length
  costs at most `δ` whenever `Σ_j a_j ≤ 1` (spends in `ℝ≥0∞`).
* `isRow_measureReal_preimage` — the law of a measurable random variable with finitely many
  values, read as the row of its point probabilities, is a probability row.

## Modeling decisions

* **Rows are measured, not built.** `Phat` is an empirical row and the box is a set of candidate
  rows for an unknown law; nothing here constructs or changes a law.
* **One finite index type.** Everything lives on a finite index type `ι`.
* **The box is coordinatewise.** Membership is the entrywise bound `|q p − P̂ p| ≤ h` together
  with the simplex condition `IsRow`.
* **Measures in `ℝ≥0∞`.** The union kernel and the spend totals are extended nonnegative reals;
  radii and spends in the calibration are real.

## Scope

No concentration inequality is proved here: the per-length Hoeffding bound and the coupling of a
batch to an i.i.d. stream are separate, and the union kernel takes the per-event bounds as
hypotheses. For the cap-free scheme only the real partial sums `sum_range_telescopedSpend` are
computed; its infinite total, and the transfer to the `ℝ≥0∞` hypothesis of `tsum_spend_le`, are
not stated here. No monotonicity of the telescoped radius in the prefix length is proved here,
and no finite-horizon scheme is defined. Joint coverage over all `n_tot` parameters comes only
from the union bound; no sharper joint region is built.

## Implementation notes

### The coupling step is not here

The *coupling* step — realising a sample as a prefix of an i.i.d. stream for each
parameter — is not done in this module, and the per-length Hoeffding bound it feeds is
`ProbabilityTheory.measure_abs_prefixAvg_sub_ge_le`. What is supplied here is
everything that follows from "for a fixed prefix length `j`, the deviation event
has probability at most `2e^{−2jt²}`": the calibration, the spend, the union, and
the box.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. 58 (1963), 13–30.

## Tags

confidence box, Hoeffding bound, union bound, spending scheme, directed rounding
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory

namespace ProbabilityTheory.ConfidenceBox

/-! ### Probability rows and the box -/

variable {ι : Type*} [Fintype ι]

/-- A probability vector on a finite index type: nonnegative, summing to one. -/
def IsRow (q : ι → ℝ) : Prop := (∀ p, 0 ≤ q p) ∧ ∑ p, q p = 1

/-- A probability row is nonnegative. -/
theorem IsRow.nonneg {q : ι → ℝ} (h : IsRow q) (p : ι) : 0 ≤ q p := h.1 p

/-- A probability row sums to one. -/
theorem IsRow.sum_eq {q : ι → ℝ} (h : IsRow q) : ∑ p, q p = 1 := h.2

/-- A probability row has every coordinate at most one. -/
theorem IsRow.le_one {q : ι → ℝ} (h : IsRow q) (p : ι) : q p ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (fun i _ => h.1 i) (Finset.mem_univ p)

/-- **The confidence box**: the probability rows within
`h` of the empirical row `P̂`, coordinatewise. -/
def box (Phat : ι → ℝ) (h : ℝ) : Set (ι → ℝ) :=
  {q | IsRow q ∧ ∀ p, |q p - Phat p| ≤ h}

/-- An empirical probability row lies in its own box at a radius `h ≥ 0`. -/
theorem self_mem_box {Phat : ι → ℝ} {h : ℝ} (hrow : IsRow Phat) (hh : 0 ≤ h) :
    Phat ∈ box Phat h := ⟨hrow, fun p => by simpa using hh⟩

/-- The box around a probability row is nonempty at a nonnegative radius. -/
theorem box_nonempty {Phat : ι → ℝ} {h : ℝ} (hrow : IsRow Phat) (hh : 0 ≤ h) :
    (box Phat h).Nonempty := ⟨Phat, self_mem_box hrow hh⟩

/-- **Directed rounding.** Widening the radius keeps every containment: a box
computed at an outward-rounded radius contains the box at the exact one. -/
theorem box_mono {Phat : ι → ℝ} {h h' : ℝ} (hle : h ≤ h') :
    box Phat h ⊆ box Phat h' := fun _q hq => ⟨hq.1, fun p => (hq.2 p).trans hle⟩

/-! ### Coordinate bounds -/

/-- The box's coordinatewise lower bound, `max(P̂ − h, 0)`. -/
def boxLo (Phat : ι → ℝ) (h : ℝ) (p : ι) : ℝ := max (Phat p - h) 0

/-- The box's coordinatewise upper bound, `min(P̂ + h, 1)`. -/
def boxHi (Phat : ι → ℝ) (h : ℝ) (p : ι) : ℝ := min (Phat p + h) 1

/-- Every member of the box is at least the lower bound. -/
theorem boxLo_le_of_mem {Phat q : ι → ℝ} {h : ℝ} (hq : q ∈ box Phat h) (p : ι) :
    boxLo Phat h p ≤ q p := by
  have := abs_le.1 (hq.2 p)
  exact max_le (by linarith [this.1]) (hq.1.nonneg p)

/-- Every member of the box is at most the upper bound. -/
theorem le_boxHi_of_mem {Phat q : ι → ℝ} {h : ℝ} (hq : q ∈ box Phat h) (p : ι) :
    q p ≤ boxHi Phat h p := by
  have := abs_le.1 (hq.2 p)
  exact le_min (by linarith [this.2]) (hq.1.le_one p)

/-! ### Topology of the box -/

/-- The box is closed. -/
theorem isClosed_box (Phat : ι → ℝ) (h : ℝ) : IsClosed (box Phat h) := by
  have hset : box Phat h =
      ({q : ι → ℝ | ∑ p, q p = 1} ∩
        ⋂ p : ι, ({q : ι → ℝ | 0 ≤ q p} ∩ {q : ι → ℝ | |q p - Phat p| ≤ h})) := by
    ext q
    simp only [box, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsRow]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, fun p => ⟨h1 p, h3 p⟩⟩
    · rintro ⟨h2, h1⟩
      exact ⟨⟨fun p => (h1 p).1, h2⟩, fun p => (h1 p).2⟩
  rw [hset]
  refine IsClosed.inter ?_ (isClosed_iInter fun p => IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
  · exact isClosed_le continuous_const (continuous_apply p)
  · exact isClosed_le ((continuous_apply p).sub continuous_const).abs continuous_const

/-- The box is compact. -/
theorem isCompact_box (Phat : ι → ℝ) (h : ℝ) : IsCompact (box Phat h) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun p : ι => isCompact_Icc (a := Phat p - h) (b := Phat p + h))
    (isClosed_box Phat h) ?_
  intro q hq p _
  have := abs_le.1 (hq.2 p)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-! ### Spending schemes

The union over prefix lengths admits any positive sequence `(a_j)` with
`Σ_j a_j ≤ 1`. The cap-free one is defined below. -/

/-- **The cap-free spending scheme.** The index `j` here stands for prefix
length `j + 1`, so `telescopedSpend j = 1/((j+1)(j+2))` is `a_v = 1/(v(v+1))`
at `v = j + 1`. -/
noncomputable def telescopedSpend (j : ℕ) : ℝ := 1 / (((j : ℝ) + 1) * ((j : ℝ) + 2))

/-- The cap-free spending scheme is positive at every index. -/
theorem telescopedSpend_pos (j : ℕ) : 0 < telescopedSpend j := by
  unfold telescopedSpend; positivity

/-- The scheme telescopes. -/
theorem sum_range_telescopedSpend (n : ℕ) :
    ∑ j ∈ Finset.range n, telescopedSpend j = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold telescopedSpend
      push_cast
      field_simp
      ring_nf

/-! ### The radius a scheme buys, and its calibration -/

/-- The radius produced by allotting spend `aj` at prefix length `v`:
`h = sqrt( ln(2 n_tot /(δ a_j)) / (2 v) )`. JUNK VALUES: `0` at `v = 0`, at `δ * aj = 0` and where
the logarithm is negative. -/
noncomputable def radiusOf (ntot δ aj : ℝ) (v : ℕ) : ℝ :=
  Real.sqrt (Real.log (2 * ntot / (δ * aj)) / (2 * v))

/-- The radius is nonnegative. -/
theorem radiusOf_nonneg (ntot δ aj : ℝ) (v : ℕ) : 0 ≤ radiusOf ntot δ aj v :=
  Real.sqrt_nonneg _

/-- **Calibration.** `radiusOf` is exactly the deviation at which the Hoeffding bound `2e^{−2 v t²}`
equals the allotted spend `δ·a_j/n_tot`. This is the sole property of the radius that the union
bound consumes. Here `0 < v`, `0 < δ`, `0 < a_j`, `0 < n_tot` and `δ·a_j ≤ 2·n_tot`. -/
theorem two_mul_exp_neg_radiusOf_eq_div {ntot δ aj : ℝ} {v : ℕ} (hv : 0 < v) (hδ : 0 < δ)
    (haj : 0 < aj) (hn : 0 < ntot) (hle : δ * aj ≤ 2 * ntot) :
    2 * Real.exp (-(2 * (v : ℝ) * (radiusOf ntot δ aj v) ^ 2)) = δ * aj / ntot := by
  have hv' : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hx : (1 : ℝ) ≤ 2 * ntot / (δ * aj) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog : 0 ≤ Real.log (2 * ntot / (δ * aj)) := Real.log_nonneg hx
  have hsq : (radiusOf ntot δ aj v) ^ 2 = Real.log (2 * ntot / (δ * aj)) / (2 * v) := by
    unfold radiusOf
    exact Real.sq_sqrt (div_nonneg hlog (by positivity))
  rw [hsq]
  have hcancel : 2 * (v : ℝ) * (Real.log (2 * ntot / (δ * aj)) / (2 * v))
      = Real.log (2 * ntot / (δ * aj)) := by
    field_simp
  rw [hcancel, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp

/-- The telescoped radius
`h_v = sqrt( ln(2 n_tot v (v+1) / δ) / (2 v) )`. JUNK VALUES: `0` at `v = 0`, at `δ = 0` and where
the logarithm is negative. -/
noncomputable def radiusTel (ntot δ : ℝ) (v : ℕ) : ℝ :=
  Real.sqrt (Real.log (2 * ntot * (v : ℝ) * ((v : ℝ) + 1) / δ) / (2 * v))

/-- The telescoped radius **is** the radius the cap-free scheme buys; at `v = 0` both are `0`. -/
theorem radiusOf_telescoped {ntot δ : ℝ} (v : ℕ) :
    radiusOf ntot δ (1 / ((v : ℝ) * ((v : ℝ) + 1))) v = radiusTel ntot δ v := by
  unfold radiusOf radiusTel
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  congr 2
  field_simp

/-! ### The union kernel -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The union kernel.** A doubly-indexed family of deviation events, each
charged to its allotted spend, costs at most the total spend. Given the
per-length Hoeffding bound, this is the whole probabilistic content of the box:
union over the `n_tot` parameters and over all prefix lengths. -/
theorem measure_iUnion₂_le_of_spend {μ : Measure Ω} {κ : Type*} [Countable κ]
    {D : ℝ≥0∞} (E : κ → ℕ → Set Ω) (c : κ → ℕ → ℝ≥0∞)
    (hE : ∀ i j, μ (E i j) ≤ c i j) (hc : ∑' i, ∑' j, c i j ≤ D) :
    μ (⋃ i, ⋃ j, E i j) ≤ D := by
  refine le_trans (measure_iUnion_le _) (le_trans (ENNReal.tsum_le_tsum fun i => ?_) hc)
  exact le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum (hE i))

/-- **The spend adds up.** Charging `δ·a_j/n_tot` at prefix length `j` for each
of the `n_tot` parameters costs at most `δ`, whenever `Σ_j a_j ≤ 1`. -/
theorem tsum_spend_le {κ : Type*} [Fintype κ] [Nonempty κ] {δ : ℝ≥0∞} (a : ℕ → ℝ≥0∞)
    (ha : ∑' j, a j ≤ 1) :
    ∑' _i : κ, ∑' j : ℕ, δ * a j / (Fintype.card κ : ℝ≥0∞) ≤ δ := by
  have hcard : (0 : ℕ) < Fintype.card κ := Fintype.card_pos
  have hc0 : ((Fintype.card κ : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hctop : ((Fintype.card κ : ℝ≥0∞)) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hinner : ∀ _i : κ, (∑' j : ℕ, δ * a j / (Fintype.card κ : ℝ≥0∞))
      ≤ δ / (Fintype.card κ : ℝ≥0∞) := by
    intro _i
    calc (∑' j : ℕ, δ * a j / (Fintype.card κ : ℝ≥0∞))
        = ∑' j : ℕ, (δ / (Fintype.card κ : ℝ≥0∞)) * a j := by
          refine tsum_congr fun j => ?_
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
      _ = (δ / (Fintype.card κ : ℝ≥0∞)) * (∑' j : ℕ, a j) := ENNReal.tsum_mul_left
      _ ≤ (δ / (Fintype.card κ : ℝ≥0∞)) * 1 := by
          exact mul_le_mul' le_rfl ha
      _ = δ / (Fintype.card κ : ℝ≥0∞) := by rw [mul_one]
  calc (∑' _i : κ, ∑' j : ℕ, δ * a j / (Fintype.card κ : ℝ≥0∞))
      ≤ ∑' _i : κ, δ / (Fintype.card κ : ℝ≥0∞) := ENNReal.tsum_le_tsum hinner
    _ = (Fintype.card κ : ℝ≥0∞) * (δ / (Fintype.card κ : ℝ≥0∞)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = δ := by
        rw [ENNReal.mul_div_cancel hc0 hctop]

/-- The telescoped radius is nonnegative. -/
theorem radiusTel_nonneg (ntot δ : ℝ) (v : ℕ) : (0 : ℝ) ≤
    ProbabilityTheory.ConfidenceBox.radiusTel ntot δ v :=
  Real.sqrt_nonneg _

/-- A box of radius `1` around a probability row holds every probability row. -/
theorem mem_box_one {ι : Type*} [Fintype ι] {q Phat : ι → ℝ}
    (hq : ProbabilityTheory.ConfidenceBox.IsRow q)
    (hP : ProbabilityTheory.ConfidenceBox.IsRow Phat) : q ∈
    ProbabilityTheory.ConfidenceBox.box Phat (1 : ℝ) := by
  refine ⟨hq, fun p => abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [hq.le_one p, hP.nonneg p]
  · linarith [hP.le_one p, hq.nonneg p]

/-- The point probabilities of a measurable random variable with finitely many values form a
probability row. -/
theorem isRow_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → α} (hX : Measurable X) : IsRow (fun a => P.real (X ⁻¹' {a})) := by
  refine ⟨fun a => measureReal_nonneg, ?_⟩
  rw [sum_measureReal_preimage_singleton Finset.univ
    (fun a _ => hX (measurableSet_singleton a)), Finset.coe_univ, Set.preimage_univ,
    probReal_univ]

end ProbabilityTheory.ConfidenceBox
