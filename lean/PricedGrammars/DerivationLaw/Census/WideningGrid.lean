/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A widening parameter grid and the raw exponent reading it produces

A lower bound on a counting function at a horizon `x` can be certified from a family of
size-graded strata `S n β ∈ [0, ∞]` (a powered sum over the objects of size `n`) by searching a
finite grid of parameters `(n, β, u, u', a, δ)`. This file builds that vocabulary for a grid whose
bounds widen with the horizon: the growth-rate interval `[aMin x, aMax x]` satisfies
`aMin x ↓ 0` and `aMax x ↑ ∞`, and the lattice refinement `K x` tends to infinity. Everything is
generic in the strata `S : ℕ → ℝ → ℝ≥0∞`; no law, skeleton or recursion is read.

The number this file defines, `WideningGrid.certExponent`, is the RAW grid reading: the largest
value over the tuples that qualify, and `0` when none does. Nothing forces a qualifying tuple's
value to be positive, so the raw reading CAN BE NEGATIVE — a reading claiming *less than nothing*.
The certificate is `max 0` of it, `WideningGrid.flooredCertExponent` in the module
`CertificateFloor`, and it is that floored number, never the raw reading, that the word
"certificate" denotes when it denotes a number.

## Main definitions

* `WideningGrid` — the declared bounds `aMin, aMax : ℝ → ℝ` and refinement `K : ℝ → ℕ`, with
  `0 < aMin x < aMax x` and `1 ≤ K x` at every horizon `x > 1`, `aMin` nonincreasing, `aMax` and
  `K` nondecreasing on `(1, ∞)`, `aMin x → 0`, `aMax x → ∞`, `K x → ∞`.
* `WideningGrid.OnLattice N r`, `WideningGrid.lattice N lo hi` — the lattice `(1/N)ℤ` and its
  points in a closed interval.
* `WideningGrid.Tuple` — a six-tuple `(n, β, u, u', a, δ)`.
* `WideningGrid.gridTuples g x` — the finite set of tuples at the horizon `x`.
* `WideningGrid.epsPlus`, `WideningGrid.epsMinus` — the two error terms of a tuple.
* `WideningGrid.Qualifies`, `WideningGrid.value` — the qualification test and the value of a
  tuple.
* `WideningGrid.qualifying`, `WideningGrid.certExponent` — the qualifying tuples, and the raw
  grid reading: the largest value over them (`0` if none), which may be negative.

## Main results (definitional)

* `WideningGrid.mem_lattice_iff`, `WideningGrid.mem_gridTuples_iff` — exact membership.
* `WideningGrid.mem_qualifying_iff` — membership in the qualifying set.
* `WideningGrid.certExponent_eq_zero_of_forall_not_qualifies`,
  `WideningGrid.value_le_certExponent`, `WideningGrid.exists_qualifies_value_eq_certExponent` —
  the raw reading is the maximum of the values over the qualifying tuples, `0` if none.

## Modeling decisions

1. **Generic strata.** The strata are an arbitrary `S : ℕ → ℝ → ℝ≥0∞`, `S n β` read as the powered
   sum at size `n` and exponent `β`. A start rule, a law or a pricing is folded into `S` by the
   caller; nothing here depends on how the strata are computed.
2. **Horizon domain.** The grid is declared for horizons `x > 1` only: every positivity,
   ordering and monotonicity field is asked on `(1, ∞)` (so e.g. `aMin x = 1 / (x - 1)` for large
   `x` is admissible). The limits are along `atTop`. Values of `aMin, aMax, K` at `x ≤ 1` are
   unconstrained junk and never read: `gridTuples g x = ∅` for `x ≤ 1`, hence
   `certExponent g S x = 0` there.
3. **Index convention.** The bound `1 ≤ n ≤ log x / aMin x` is encoded by
   `Finset.Icc 1 ⌊log x / aMin x⌋₊`, exact for `n ≥ 1`.
4. **Real error terms and guards.** `epsPlus` and `epsMinus` are real numbers computed from
   `(S n ·).toReal` with real division; `toReal ⊤ = 0` and division by `0` returns `0` (junk).
   `Qualifies` asks that `S n (β - u)` and `S n (β + u')` are finite and that `(S n β).toReal` is
   positive, which also makes `S n β` finite; under these guards every real number in
   `epsPlus`, `epsMinus` and `value` is the honest one. The finiteness of `S n β` is the one
   guard beyond the plain reading "`S n β > 0`": at an infinite `S n β` the value
   `log(… · S n β · …)` has no real meaning.
5. **Grid construction.** Each of `β, u, u', a, δ` ranges over a closed lattice interval (an image
   of an integer interval); open endpoints and `u < β` are imposed by a filter, and the product is
   carried to `Tuple` by an embedding. Decidability of `Qualifies` is classical.
6. **No junk supremum.** `certExponent` is a `Finset.sup'` over the nonempty qualifying set, `0`
   otherwise.
7. **The raw reading is not the certificate.** `certExponent` is that unfloored `sup'`, and a
   qualifying tuple's value may be negative, so this number may be negative. The certificate is `max
   0` of it (`WideningGrid.flooredCertExponent`, module `CertificateFloor`);
   "certificate" and "certified exponent", where they name a number, mean the floored one.

## Scope

1. **Definitions only.** No counting bound (`ν(x) ≥ x ^ certExponent`), no bound
   `certExponent ≤ 1`, no recursion for the strata, no tightness and no limit as `x → ∞` is proved
   here. The monotonicity and limit fields of `WideningGrid` are recorded for those later
   statements and are not used in this file.
2. `value` is `log(…) / log x` with Lean's real `log`; it is read only at qualifying tuples, which
   exist only for `x > 1`.
3. **No nonnegativity.** Nothing here gives `0 ≤ certExponent`: a qualifying tuple's value is a
   logarithm over `log x` and nothing constrains its sign. The nonnegativity is a property of the
   floored reading (`WideningGrid.flooredCertExponent_nonneg`, module `CertificateFloor`).
-/

@[expose] public section

open scoped ENNReal
open Filter

namespace PricedGrammars

/-- A widening parameter grid: at each horizon `x > 1`, a growth-rate interval
`[aMin x, aMax x]` with `0 < aMin x < aMax x` and a lattice refinement `K x ≥ 1`; the interval
widens (`aMin` nonincreasing to `0`, `aMax` nondecreasing to `∞`) and the refinement grows
(`K` nondecreasing to `∞`) as the horizon grows. Values at `x ≤ 1` are unconstrained and unread. -/
structure WideningGrid where
  /-- The smallest growth rate searched at a horizon. -/
  aMin : ℝ → ℝ
  /-- The largest growth rate searched at a horizon. -/
  aMax : ℝ → ℝ
  /-- The lattice refinement at a horizon: parameters live in `(1 / K x)ℤ`. -/
  K : ℝ → ℕ
  /-- The smallest growth rate is positive at every horizon `x > 1`. -/
  aMin_pos : ∀ x, 1 < x → 0 < aMin x
  /-- The growth-rate interval is nondegenerate at every horizon `x > 1`. -/
  aMin_lt_aMax : ∀ x, 1 < x → aMin x < aMax x
  /-- The refinement is at least one at every horizon `x > 1`. -/
  one_le_K : ∀ x, 1 < x → 1 ≤ K x
  /-- The smallest growth rate does not increase with the horizon. -/
  aMin_antitoneOn : AntitoneOn aMin (Set.Ioi 1)
  /-- The largest growth rate does not decrease with the horizon. -/
  aMax_monotoneOn : MonotoneOn aMax (Set.Ioi 1)
  /-- The refinement does not decrease with the horizon. -/
  K_monotoneOn : MonotoneOn K (Set.Ioi 1)
  /-- The smallest growth rate tends to `0`. -/
  aMin_tendsto : Tendsto aMin atTop (nhds 0)
  /-- The largest growth rate tends to infinity. -/
  aMax_tendsto : Tendsto aMax atTop atTop
  /-- The refinement tends to infinity. -/
  K_tendsto : Tendsto K atTop atTop

namespace WideningGrid

/-! ### Lattices and tuples -/

/-- A real number `r` lies in the lattice `(1/N)ℤ`; at `N = 0` only `r = 0` does. -/
def OnLattice (N : ℕ) (r : ℝ) : Prop := ∃ k : ℤ, r = k / N

/-- The lattice points `k / N` of the closed interval `[lo, hi]`, as a finite set (for `N = 0`
this is junk: every `k / 0` is `0`). -/
noncomputable def lattice (N : ℕ) (lo hi : ℝ) : Finset ℝ :=
  (Finset.Icc ⌈lo * N⌉ ⌊hi * N⌋).image fun k : ℤ ↦ (k : ℝ) / N

/-- Membership in `lattice N lo hi`, for a positive resolution `N`. -/
theorem mem_lattice_iff {N : ℕ} (hN : 1 ≤ N) {lo hi r : ℝ} :
    r ∈ lattice N lo hi ↔ lo ≤ r ∧ r ≤ hi ∧ OnLattice N r := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [lattice, Finset.mem_image, Finset.mem_Icc, OnLattice]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    refine ⟨?_, ?_, k, rfl⟩
    · rw [le_div_iff₀ hN']; exact Int.ceil_le.mp hk1
    · rw [div_le_iff₀ hN']; exact Int.le_floor.mp hk2
  · rintro ⟨h1, h2, k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rw [le_div_iff₀ hN'] at h1; exact Int.ceil_le.mpr h1
    · rw [div_le_iff₀ hN'] at h2; exact Int.le_floor.mpr h2

/-- A tuple of the grid: a size `n`, an exponent `β`, a downward shift `u`, an upward shift `u'`,
a growth rate `a` and a window half-width `δ`. -/
structure Tuple where
  /-- The size at which the strata are read. -/
  n : ℕ
  /-- The exponent of the stratum. -/
  β : ℝ
  /-- The downward exponent shift. -/
  u : ℝ
  /-- The upward exponent shift. -/
  u' : ℝ
  /-- The growth rate. -/
  a : ℝ
  /-- The half-width of the window around the growth rate. -/
  δ : ℝ

/-- The embedding of nested six-tuples into `Tuple`. -/
def Tuple.ofProd : ℕ × ℝ × ℝ × ℝ × ℝ × ℝ ↪ Tuple where
  toFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
  inj' := by
    rintro ⟨n, β, u, u', a, δ⟩ ⟨n₂, β₂, u₂, u'₂, a₂, δ₂⟩ h
    simp only [Tuple.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl

/-! ### The grid at a horizon -/

/-- The grid at the horizon `x`: for `x > 1`, the tuples with `1 ≤ n ≤ log x / aMin x`,
`a ∈ [aMin x, aMax x]`, `β ∈ (0, 1]`, `u ∈ (0, β)`, `u' ∈ (0, K x]`, `δ ∈ (0, K x]`, and
`a, β, u, u', δ` in the lattice `(1 / K x)ℤ`; the empty set for `x ≤ 1`. -/
noncomputable def gridTuples (g : WideningGrid) (x : ℝ) : Finset Tuple :=
  if 1 < x then
    (((Finset.Icc 1 ⌊Real.log x / g.aMin x⌋₊) ×ˢ lattice (g.K x) 0 1 ×ˢ lattice (g.K x) 0 1 ×ˢ
        lattice (g.K x) 0 (g.K x) ×ˢ lattice (g.K x) (g.aMin x) (g.aMax x) ×ˢ
        lattice (g.K x) 0 (g.K x)).filter
      fun p ↦ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧ p.2.2.1 < p.2.1 ∧ 0 < p.2.2.2.1 ∧
        0 < p.2.2.2.2.2).map Tuple.ofProd
  else ∅

/-- **Membership in the grid**, exactly as declared. -/
theorem mem_gridTuples_iff {g : WideningGrid} {x : ℝ} {p : Tuple} :
    p ∈ gridTuples g x ↔
      1 < x ∧ (1 ≤ p.n ∧ (p.n : ℝ) ≤ Real.log x / g.aMin x) ∧
      (g.aMin x ≤ p.a ∧ p.a ≤ g.aMax x) ∧
      (0 < p.β ∧ p.β ≤ 1) ∧ (0 < p.u ∧ p.u < p.β) ∧ (0 < p.u' ∧ p.u' ≤ g.K x) ∧
      (0 < p.δ ∧ p.δ ≤ g.K x) ∧
      OnLattice (g.K x) p.a ∧ OnLattice (g.K x) p.β ∧ OnLattice (g.K x) p.u ∧
      OnLattice (g.K x) p.u' ∧ OnLattice (g.K x) p.δ := by
  by_cases hx : 1 < x
  swap
  · simp only [gridTuples, hx, if_false, Finset.notMem_empty, false_and]
  have hK := g.one_le_K x hx
  have hn : ∀ n : ℕ, n ∈ Finset.Icc 1 ⌊Real.log x / g.aMin x⌋₊ ↔
      1 ≤ n ∧ (n : ℝ) ≤ Real.log x / g.aMin x := by
    intro n
    rw [Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (Nat.le_floor_iff' (by omega)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (Nat.le_floor_iff' (by omega)).mpr h2⟩
  simp only [gridTuples, hx, if_true, true_and]
  constructor
  · intro hp
    obtain ⟨⟨n, β, u, u', a, δ⟩, hq, rfl⟩ := Finset.mem_map.mp hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_lattice_iff hK, hn] at hq
    obtain ⟨⟨hn', ⟨-, hβ1, hβL⟩, ⟨-, -, huL⟩, ⟨-, hu'K, hu'L⟩, ⟨ha1, ha2, haL⟩,
      ⟨-, hδK, hδL⟩⟩, hβ, hu, huβ, hu', hδ⟩ := hq
    exact ⟨hn', ⟨ha1, ha2⟩, ⟨hβ, hβ1⟩, ⟨hu, huβ⟩, ⟨hu', hu'K⟩, ⟨hδ, hδK⟩,
      haL, hβL, huL, hu'L, hδL⟩
  · rintro ⟨hn', ⟨ha1, ha2⟩, ⟨hβ, hβ1⟩, ⟨hu, huβ⟩, ⟨hu', hu'K⟩, ⟨hδ, hδK⟩,
      haL, hβL, huL, hu'L, hδL⟩
    refine Finset.mem_map.mpr ⟨(p.n, p.β, p.u, p.u', p.a, p.δ), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_lattice_iff hK, hn]
    exact ⟨⟨hn', ⟨hβ.le, hβ1, hβL⟩, ⟨hu.le, (huβ.trans_le hβ1).le, huL⟩,
      ⟨hu'.le, hu'K, hu'L⟩, ⟨ha1, ha2, haL⟩, ⟨hδ.le, hδK, hδL⟩⟩, hβ, hu, huβ, hu', hδ⟩

/-! ### Error terms, qualification and value -/

/-- The upper error term of a tuple at the strata `S`:
`exp(−u(a+δ)n) · S_n(β−u) / S_n(β)`, read in `ℝ` (junk `0` when a stratum is `⊤` or the
denominator vanishes; `Qualifies` excludes those readings). -/
noncomputable def epsPlus (S : ℕ → ℝ → ℝ≥0∞) (p : Tuple) : ℝ :=
  Real.exp (-(p.u * (p.a + p.δ) * p.n)) * (S p.n (p.β - p.u)).toReal / (S p.n p.β).toReal

/-- The lower error term of a tuple at the strata `S`:
`exp(u'(a−δ)n) · S_n(β+u') / S_n(β)`, read in `ℝ` (junk `0` when a stratum is `⊤` or the
denominator vanishes; `Qualifies` excludes those readings). -/
noncomputable def epsMinus (S : ℕ → ℝ → ℝ≥0∞) (p : Tuple) : ℝ :=
  Real.exp (p.u' * (p.a - p.δ) * p.n) * (S p.n (p.β + p.u')).toReal / (S p.n p.β).toReal

/-- A tuple qualifies at the horizon `x` for the strata `S`: the strata at `β − u` and `β + u'`
are finite, the stratum at `β` is finite and positive, `exp((a+δ)n) ≤ x`, and the two error terms
sum to less than one. -/
def Qualifies (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) (p : Tuple) : Prop :=
  S p.n (p.β - p.u) ≠ ⊤ ∧ S p.n (p.β + p.u') ≠ ⊤ ∧ 0 < (S p.n p.β).toReal ∧
    Real.exp ((p.a + p.δ) * p.n) ≤ x ∧ epsPlus S p + epsMinus S p < 1

/-- The value of a tuple at the horizon `x` for the strata `S`:
`log((1 − ε₊ − ε₋) · S_n(β) · exp(β(a−δ)n)) / log x` (meaningful only at qualifying tuples). -/
noncomputable def value (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) (p : Tuple) : ℝ :=
  Real.log ((1 - epsPlus S p - epsMinus S p) * (S p.n p.β).toReal *
    Real.exp (p.β * (p.a - p.δ) * p.n)) / Real.log x

/-! ### The raw grid reading -/

/-- The tuples of the grid at the horizon `x` that qualify for the strata `S`. -/
noncomputable def qualifying (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : Finset Tuple :=
  @Finset.filter _ (Qualifies S x) (Classical.decPred _) (gridTuples g x)

/-- Membership in the qualifying set. -/
theorem mem_qualifying_iff {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} {p : Tuple} :
    p ∈ qualifying g S x ↔ p ∈ gridTuples g x ∧ Qualifies S x p :=
  @Finset.mem_filter _ (Qualifies S x) (Classical.decPred _) (gridTuples g x) p

/-- **The raw grid reading** of the strata `S` at the horizon `x` on the grid `g`: the largest
value over the qualifying tuples, and `0` when no tuple qualifies (in particular for `x ≤ 1`).
This is the UNFLOORED number and MAY BE NEGATIVE — nothing forces a qualifying tuple's value to be
positive. The certificate is `max 0` of this, `WideningGrid.flooredCertExponent` in the
module `CertificateFloor`; that floored number, not this one, is what "certificate" means when it
names a number. -/
noncomputable def certExponent (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  if h : (qualifying g S x).Nonempty then (qualifying g S x).sup' h (value S x) else 0

/-- With no qualifying tuple the raw reading is `0`. -/
theorem certExponent_eq_zero_of_forall_not_qualifies {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞}
    {x : ℝ} (h : ∀ p ∈ gridTuples g x, ¬ Qualifies S x p) : certExponent g S x = 0 := by
  have hne : ¬ (qualifying g S x).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨hg, hq⟩ := mem_qualifying_iff.mp hp
    exact h p hg hq
  simp only [certExponent, hne, dite_false]

/-- The value of every qualifying tuple is at most the raw reading. -/
theorem value_le_certExponent {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} {p : Tuple}
    (hg : p ∈ gridTuples g x) (hq : Qualifies S x p) : value S x p ≤ certExponent g S x := by
  have hp : p ∈ qualifying g S x := mem_qualifying_iff.mpr ⟨hg, hq⟩
  have hne : (qualifying g S x).Nonempty := ⟨p, hp⟩
  simp only [certExponent, hne, dite_true]
  exact Finset.le_sup' _ hp

/-- When some tuple qualifies, the raw reading is the value of a qualifying tuple. -/
theorem exists_qualifies_value_eq_certExponent {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ}
    (h : ∃ p ∈ gridTuples g x, Qualifies S x p) :
    ∃ p ∈ gridTuples g x, Qualifies S x p ∧ value S x p = certExponent g S x := by
  obtain ⟨p₀, hg₀, hq₀⟩ := h
  have hne : (qualifying g S x).Nonempty := ⟨p₀, mem_qualifying_iff.mpr ⟨hg₀, hq₀⟩⟩
  obtain ⟨p, hp, hval⟩ := Finset.exists_mem_eq_sup' hne (value S x)
  obtain ⟨hg, hq⟩ := mem_qualifying_iff.mp hp
  exact ⟨p, hg, hq, by simp only [certExponent, hne, dite_true, hval]⟩

/-- A positive point of the lattice `(1/N)ℤ` at most `N + 1` is `j / N` with
`1 ≤ j ≤ N (N + 1)`. -/
theorem exists_nat_eq_div_of_onLattice {N : ℕ} {r : ℝ} (hN : (1 : ℕ) ≤ N)
    (hr : PricedGrammars.WideningGrid.OnLattice N r) (h0 : (0 : ℝ) < r)
    (h1 : r ≤ (↑N : ℝ) + (1 : ℝ)) : ∃ j, (1 : ℕ) ≤ j ∧ j ≤ N * (N + (1 : ℕ)) ∧ r = (↑j : ℝ) / (↑N :
    ℝ) := by
  obtain ⟨k, rfl⟩ := hr
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (0 : ℝ) < k := by
    by_contra h
    exact (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hN'.le)) h0
  have hk' : (k : ℝ) ≤ ((N * (N + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ hN'] at h1
    push_cast
    linarith
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have hk1 : k ≤ ((N * (N + 1) : ℕ) : ℤ) := by exact_mod_cast hk'
  refine ⟨k.toNat, by omega, by omega, ?_⟩
  rw [show ((k.toNat : ℕ) : ℝ) = k by exact_mod_cast Int.toNat_of_nonneg hk0.le]

/-- The positive points of the lattice `(1/N)ℤ` in `[0, m]` are at most `m N` in number. -/
theorem card_filter_pos_lattice_le (N m : ℕ) :
    ((lattice N 0 m).filter (0 < ·)).card ≤ m * N := by
  have hfl : ⌊(m : ℝ) * N⌋ = ((m * N : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, Int.floor_natCast]
  calc _ ≤ ((Finset.Icc (1 : ℤ) ((m * N : ℕ) : ℤ)).image fun k : ℤ ↦ (k : ℝ) / N).card := by
        refine Finset.card_le_card fun r hr => ?_
        rw [Finset.mem_filter, lattice, Finset.mem_image] at hr
        obtain ⟨⟨k, hk, rfl⟩, h0⟩ := hr
        rw [Finset.mem_Icc, hfl] at hk
        refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, hk.2⟩, rfl⟩
        by_contra hk1
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        exact (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hk0 (Nat.cast_nonneg _))) h0
    _ ≤ (Finset.Icc (1 : ℤ) ((m * N : ℕ) : ℤ)).card := Finset.card_image_le
    _ = m * N := by rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]

/-- The points of the lattice `(1/N)ℤ` in `[lo, hi]` are at most `⌊(hi − lo) N⌋ + 1` in
number. -/
theorem card_lattice_le (N : ℕ) (lo hi : ℝ) : (PricedGrammars.WideningGrid.lattice N lo
    hi).card ≤ ⌊(hi - lo) * (↑N : ℝ)⌋₊ + (1 : ℕ) := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc, ← Int.floor_toNat]
  have h1 : ⌊hi * N⌋ - ⌈lo * N⌉ ≤ ⌊(hi - lo) * N⌋ := by
    rw [Int.le_floor]
    push_cast
    have := Int.floor_le (hi * N)
    have := Int.le_ceil (lo * N)
    linarith [sub_mul hi lo (N : ℝ)]
  omega

end WideningGrid

end PricedGrammars
