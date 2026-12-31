/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.DerivationLaw.Census.WideningGrid
import PricedGrammars.DerivationLaw.Census.WideningCertificate

/-!
# The certificate: the grid reading floored at zero

This module is the HOME of the certificate. A widening parameter grid reads, at a horizon
`x`, finitely many tuples `(n, β, u, u', a, δ)` off the stratum sums of the derivations from a start
and produces the RAW reading `WideningGrid.certExponent`: the largest value over the tuples that
qualify, and `0` when none does. Nothing forces a qualifying tuple's value to be positive, so that
raw reading can be negative — a number claiming *less than nothing*, which no certificate may do.
The certificate is therefore the raw reading floored at zero,
`WideningGrid.flooredCertExponent = max 0 certExponent`, defined here; wherever a NUMBER is called
the certificate or the certified exponent, it is this one, and `WideningGrid.certExponent` is the
raw reading it floors. This file also carries across to it the bounds: the certificate lies in
`[0, 1]` and bounds the count of distinct derivations below the horizon from below *where some
tuple qualifies*, and every eventual lower bound on the raw reading is one on the certificate.

The floor is a wrapper: the raw reading is untouched, and every statement here is derived from a
statement about it. Flooring can only raise the reading, so the lower bounds on the exponent (the
tightness) transfer for free; the lower bound on the *count* does not, and needs one extra step
(below).

## Main results

* `WideningGrid.flooredCertExponent` — the certificate, with
  `WideningGrid.flooredCertExponent_eq` its unfolding equation.
* `WideningGrid.flooredCertExponent_nonneg`, `WideningGrid.certExponent_le_flooredCertExponent` —
  the floor is a floor: nonnegative, and never below the raw reading.
* `WideningGrid.flooredCertExponent_eq_of_nonneg`,
  `WideningGrid.flooredCertExponent_eq_zero_of_nonpos` — the two cases of the floor.
* `WideningGrid.flooredCertExponent_eq_zero_of_forall_not_qualifies` — the certificate is `0`
  where no tuple of the grid qualifies.
* `WideningGrid.flooredCertExponent_eq_zero_or_eq_value` — for every strata family, the
  certificate is `0` or the value of a qualifying grid tuple.
* `CertificateFloor.flooredCertExponent_le_one` — at drawn rows the certificate is at most one at
  every horizon `x > 1`.
* `CertificateFloor.one_le_countingFunction` — at drawn rows, where a tuple qualifies at a horizon
  `x > 1` the count is at least one: the extra step the floored counting bound needs.
* `CertificateFloor.rpow_flooredCertExponent_le_countingFunction` — at drawn rows the counting bound
  `x ^ flooredCertExponent ≤ ν(x)` at every horizon `x > 1` **at which some tuple of the grid
  qualifies**.
* `CertificateFloor.flooredCertificate_bounds` — nonnegativity, the ceiling one and the counting
  bound, packaged.
* `WideningGrid.eventually_le_flooredCertExponent_of_eventually_le` — the tightness transfers
  upward: every eventual lower bound on the raw reading is one on the certificate.

## Modeling decisions

* **A wrapper, not a redefinition.** `WideningGrid.certExponent` keeps its meaning — the raw grid
  reading — and the floor is a separate definition, so no existing statement changes reading.
  The certificate is named `WideningGrid.flooredCertExponent`.
* **The words are reserved.** "Certificate" and "certified exponent", where they name a number,
  mean the floored reading defined here. The grid's own module says so of its raw reading.
* **The extra step is bought from the raw bound itself.** Where a tuple qualifies the bound at the
  raw reading is `x ^ certExponent ≤ ν(x)`, and its left side is a real power of a positive
  base, hence positive; the count is a natural number, so it is at least one, which is exactly
  `x ^ 0`. No new counting mathematics is involved.
* **Nothing is re-pointed.** The certificate is offered alongside; statements elsewhere that read
  the raw reading are left reading it.

## Scope

1. **The counting bound keeps the qualifying hypothesis, and must.** `0 ≤ flooredCertExponent` does
   NOT make the counting bound unconditional. At a horizon where no tuple qualifies both numbers
   are `0`, so the bound would assert `1 ≤ ν(x)`, which nothing here implies: it fails at any
   such horizon below which no derivation lies. The floor changes nothing there.
2. **No tightness is proved here.** The eventual lower bound is a transfer of a bound on the raw
   reading, taken as a hypothesis.
3. **No rate, no computation model.** As for the raw reading: the eventual statements carry
   no estimate of when they start, and nothing here counts operations or models rounding.
-/

@[expose] public section

open Filter

open scoped ENNReal

namespace PricedGrammars

namespace WideningGrid

/-- **The certificate**: the largest value over the qualifying tuples of the grid `g` at
the horizon `x` when that is positive, and `0` otherwise (in particular when no tuple qualifies).
This is the number the word "certificate" names; `WideningGrid.certExponent` is the raw grid
reading it floors, and unlike this one it may be negative. The certificate never claims less than
nothing. -/
noncomputable def flooredCertExponent (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  max 0 (certExponent g S x)

/-- The unfolding equation of the certificate. -/
theorem flooredCertExponent_eq (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) :
    flooredCertExponent g S x = max 0 (certExponent g S x) := rfl

/-- The certificate is nonnegative. -/
theorem flooredCertExponent_nonneg (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) :
    0 ≤ flooredCertExponent g S x := le_max_left _ _

/-- The certificate is never below the raw grid reading. -/
theorem certExponent_le_flooredCertExponent (g : WideningGrid) (S : ℕ → ℝ → ℝ≥0∞) (x : ℝ) :
    certExponent g S x ≤ flooredCertExponent g S x := le_max_right _ _

/-- Where the raw reading is nonnegative the floor does nothing. -/
theorem flooredCertExponent_eq_of_nonneg {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ}
    (h : 0 ≤ certExponent g S x) : flooredCertExponent g S x = certExponent g S x :=
  max_eq_right h

/-- Where the raw reading is nonpositive the certificate is `0`. -/
theorem flooredCertExponent_eq_zero_of_nonpos {g : WideningGrid} {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ}
    (h : certExponent g S x ≤ 0) : flooredCertExponent g S x = 0 := max_eq_left h

/-- With no qualifying tuple the certificate is `0`. -/
theorem flooredCertExponent_eq_zero_of_forall_not_qualifies {g : WideningGrid}
    {S : ℕ → ℝ → ℝ≥0∞} {x : ℝ} (h : ∀ p ∈ gridTuples g x, ¬ Qualifies S x p) :
    flooredCertExponent g S x = 0 :=
  flooredCertExponent_eq_zero_of_nonpos (certExponent_eq_zero_of_forall_not_qualifies h).le

/-- **The tightness transfers upward.** Any order eventually at most the raw grid reading is
eventually at most the certificate. -/
theorem eventually_le_flooredCertExponent_of_eventually_le (g : WideningGrid)
    (S : ℕ → ℝ → ℝ≥0∞) {β : ℝ} (h : ∀ᶠ x in atTop, β ≤ certExponent g S x) :
    ∀ᶠ x in atTop, β ≤ flooredCertExponent g S x :=
  h.mono fun x hx => hx.trans (certExponent_le_flooredCertExponent g S x)

end WideningGrid

namespace CertificateFloor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The certificate is at most one** at every horizon `x > 1`. Here `Q` is drawn rows. -/
theorem flooredCertExponent_le_one (hQ : Skeleton.IsDrawnRows G Q)
    (s : V) (g : WideningGrid) {x : ℝ} (hx : 1 < x) :
    WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤ 1 :=
  max_le zero_le_one (WideningCertificate.certExponent_le_one hQ s g hx)

/-- **At least one derivation below a qualifying horizon.** At priced rows, if some
tuple of the grid qualifies at a horizon `x > 1` then the count of distinct derivations below `x`
is at least one. (The counting bound at the raw reading puts a real power of `x` — positive —
under the count, and the count is a natural number.) -/
theorem one_le_countingFunction (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (g : WideningGrid) {x : ℝ} (hx : 1 < x)
    (h : ∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) :
    1 ≤ (G.countingFunction Q s x : ℝ) := by
  have hraw := WideningCertificate.rpow_certExponent_le_countingFunction hQ s g hx h
  have hpos : (0 : ℝ) < x ^ WideningGrid.certExponent g (G.strataSum Q s) x :=
    Real.rpow_pos_of_pos (by linarith) _
  have hn : 0 < G.countingFunction Q s x := by exact_mod_cast hpos.trans_le hraw
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'

/-- **The floored certified count.** At priced rows, at every horizon `x > 1` **at
which some tuple of the grid qualifies**, `x ^ flooredCertExponent ≤ ν(x)`.

The qualifying hypothesis is kept: at a horizon where no tuple qualifies the floored reading is
`0` and the claim would be `1 ≤ ν(x)`, which fails whenever no derivation lies below the
horizon. -/
theorem rpow_flooredCertExponent_le_countingFunction
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) (g : WideningGrid) {x : ℝ} (hx : 1 < x)
    (h : ∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) :
    x ^ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤
      (G.countingFunction Q s x : ℝ) := by
  rcases le_or_gt (WideningGrid.certExponent g (G.strataSum Q s) x) 0 with hc | hc
  · rw [WideningGrid.flooredCertExponent_eq_zero_of_nonpos hc, Real.rpow_zero]
    exact one_le_countingFunction hQ s g hx h
  · rw [WideningGrid.flooredCertExponent_eq_of_nonneg hc.le]
    exact WideningCertificate.rpow_certExponent_le_countingFunction hQ s g hx h

/-- **The certificate's bounds, packaged.** At priced rows: the certificate is
nonnegative everywhere and at most one above the horizon `1`, and at every horizon `x > 1` at
which some tuple of the grid qualifies it is certified by the count. -/
theorem flooredCertificate_bounds (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (g : WideningGrid) :
    (∀ x : ℝ, 0 ≤ WideningGrid.flooredCertExponent g (G.strataSum Q s) x) ∧
      (∀ x : ℝ, 1 < x → WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤ 1) ∧
      ∀ x : ℝ, 1 < x →
        (∃ p ∈ WideningGrid.gridTuples g x, WideningGrid.Qualifies (G.strataSum Q s) x p) →
        x ^ WideningGrid.flooredCertExponent g (G.strataSum Q s) x ≤
          (G.countingFunction Q s x : ℝ) :=
  ⟨fun x => WideningGrid.flooredCertExponent_nonneg g _ x,
    fun _ hx => flooredCertExponent_le_one hQ s g hx,
    fun _ hx h => rpow_flooredCertExponent_le_countingFunction hQ s g hx h⟩

end CertificateFloor

/-- **The certificate is `0` or a tuple's value.** For every strata family, the certificate is
`0` or the value of a qualifying grid tuple. -/
theorem WideningGrid.flooredCertExponent_eq_zero_or_eq_value
    (g : PricedGrammars.WideningGrid) (S : ℕ → ℝ → ENNReal) (x : ℝ) : g.flooredCertExponent
    S x = (0 : ℝ) ∨ ∃ t ∈ g.gridTuples x, PricedGrammars.WideningGrid.Qualifies S x t ∧
    g.flooredCertExponent S x = PricedGrammars.WideningGrid.value S x t := by
  by_cases h : ∃ p ∈ gridTuples g x, Qualifies S x p
  · obtain ⟨p, hp, hq, hv⟩ := exists_qualifies_value_eq_certExponent h
    rcases le_or_gt (certExponent g S x) 0 with hc | hc
    · exact Or.inl (flooredCertExponent_eq_zero_of_nonpos hc)
    · exact Or.inr ⟨p, hp, hq, by rw [flooredCertExponent_eq_of_nonneg hc.le, hv]⟩
  · simp only [not_exists, not_and] at h
    exact Or.inl (flooredCertExponent_eq_zero_of_forall_not_qualifies h)

end PricedGrammars
