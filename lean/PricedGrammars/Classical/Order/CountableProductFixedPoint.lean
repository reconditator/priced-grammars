/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Order.FixedPoints
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# Kleene iteration on products of complete lattices

For a monotone map on a complete lattice that commutes with suprema of increasing sequences, the
least fixed point is the supremum of the iterates from `⊥`; dually, a map commuting with infima
of decreasing sequences has its greatest fixed point equal to the infimum of the iterates from
`⊤`. On a product `∀ i, β i` of complete lattices, of any index type, the hypothesis is
checked coordinate by coordinate. The affine map `y ↦ d + K y` on `ι → [0, ∞]`, with
`(K y) i = ∑' j, K i j * y j`, satisfies it with no hypothesis on `d`, `K` or `ι`.

## Main results

* `CompleteLattice.ωScottContinuous_iff_monotone_map_iSup` — between complete lattices,
  `ωScottContinuous f` is monotonicity plus `f (⨆ n, x n) = ⨆ n, f (x n)` for every increasing
  sequence `x`.
* `OrderHom.lfp_eq_iSup_iterate` — Kleene's theorem in sequence form: `F.lfp = ⨆ n, F^[n] ⊥`
  for a monotone `F` commuting with suprema of increasing sequences.
* `OrderHom.gfp_eq_iInf_iterate` — the dual: `F.gfp = ⨅ n, F^[n] ⊤` for a monotone `F`
  commuting with infima of decreasing sequences.
* `OrderHom.lfp_apply_eq_iSup_iterate`, `OrderHom.gfp_apply_eq_iInf_iterate` — the same on a
  product, coordinate by coordinate: `F.lfp i = ⨆ n, F^[n] ⊥ i` when every coordinate `F · i`
  commutes with suprema of increasing sequences (respectively infima of decreasing ones).
* `ENNReal.monotone_add_tsum_mul`, `ENNReal.ωScottContinuous_add_tsum_mul` — the affine map
  `y ↦ fun i ↦ d i + ∑' j, K i j * y j` is monotone and ω-Scott continuous, for every
  `d : ι → [0, ∞]` and `K : ι → ι → [0, ∞]`.
* `ENNReal.lfp_add_tsum_mul_eq_iSup_iterate` — its least fixed point is `⨆ n, F^[n] 0`.

## Modeling decisions

* The continuity hypotheses are stated along sequences (`ℕ`-indexed chains), the form Kleene's
  theorem uses; `CompleteLattice.ωScottContinuous_iff_monotone_map_iSup` translates them to
  Mathlib's `ωScottContinuous`, and the coordinatewise criterion for that predicate is Mathlib's
  `OmegaCompletePartialOrder.ωScottContinuous.of_apply₂`.
* The affine map is passed as an order homomorphism `F` together with the equation
  `F y i = d i + ∑' j, K i j * y j`, so that any packaging of the kernel action can be used.
* Park induction, `F y ≤ y → F.lfp ≤ y`, is Mathlib's `OrderHom.lfp_le` and is not restated.

## Scope

* Continuity along sequences is assumed in the iteration statements for a general map, and holds for
  the affine map; no ordinal form is given.
* The affine statements give the least fixed point as a limit of iterates only; its
  identification with a Neumann series of the kernel, and solutions above it, are not covered
  here.

## References

* S. C. Kleene, *Introduction to Metamathematics*, North-Holland, 1952, §66.
* D. Park, *Fixpoint induction and proofs of program properties*, Machine Intelligence 5, 1969.

## Tags

least fixed point, greatest fixed point, Kleene iteration, ω-continuity, product order
-/

@[expose] public section

noncomputable section

open OmegaCompletePartialOrder
open scoped ENNReal

namespace CompleteLattice

variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- **ω-Scott continuity between complete lattices, in sequence form.** A map is ω-Scott
continuous exactly when it is monotone and sends the supremum of every increasing sequence to
the supremum of the images. -/
theorem ωScottContinuous_iff_monotone_map_iSup {f : α → β} :
    ωScottContinuous f ↔
      Monotone f ∧ ∀ x : ℕ → α, Monotone x → f (⨆ n, x n) = ⨆ n, f (x n) := by
  rw [ωScottContinuous_iff_monotone_map_ωSup]
  refine ⟨fun ⟨hm, h⟩ ↦ ⟨hm, fun x hx ↦ h ⟨x, hx⟩⟩, fun ⟨hm, h⟩ ↦ ⟨hm, fun c ↦ h c c.monotone⟩⟩

end CompleteLattice

namespace OrderHom

variable {α : Type*} [CompleteLattice α]

/-- **Kleene's fixed-point theorem, sequence form.** A monotone map on a complete lattice that
commutes with suprema of increasing sequences has least fixed point `⨆ n, F^[n] ⊥`. -/
theorem lfp_eq_iSup_iterate (F : α →o α)
    (hF : ∀ x : ℕ → α, Monotone x → F (⨆ n, x n) = ⨆ n, F (x n)) :
    F.lfp = ⨆ n, F^[n] ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate F
    (CompleteLattice.ωScottContinuous_iff_monotone_map_iSup.2 ⟨F.monotone, hF⟩)

/-- **Kleene's fixed-point theorem from above, sequence form.** A monotone map on a complete
lattice that commutes with infima of decreasing sequences has greatest fixed point
`⨅ n, F^[n] ⊤`. -/
theorem gfp_eq_iInf_iterate (F : α →o α)
    (hF : ∀ x : ℕ → α, Antitone x → F (⨅ n, x n) = ⨅ n, F (x n)) :
    F.gfp = ⨅ n, F^[n] ⊤ :=
  fixedPoints.gfp_eq_sInf_iterate F
    (CompleteLattice.ωScottContinuous_iff_monotone_map_iSup.2
      ⟨F.dual.monotone, fun x hx ↦ hF (fun n ↦ OrderDual.ofDual (x n)) hx⟩)

variable {ι : Type*} {β : ι → Type*} [∀ i, CompleteLattice (β i)]

/-- **Kleene iteration on a product, coordinatewise.** If every coordinate of a monotone map on
a product of complete lattices commutes with suprema of increasing sequences, then at every
coordinate the least fixed point is the supremum of the iterates from `⊥`. -/
theorem lfp_apply_eq_iSup_iterate (F : (∀ i, β i) →o (∀ i, β i))
    (hF : ∀ i, ∀ x : ℕ → ∀ i, β i, Monotone x → F (⨆ n, x n) i = ⨆ n, F (x n) i) (i : ι) :
    F.lfp i = ⨆ n, F^[n] ⊥ i := by
  rw [lfp_eq_iSup_iterate F fun x hx ↦ funext fun i ↦ by rw [hF i x hx, _root_.iSup_apply],
    _root_.iSup_apply]

/-- **Kleene iteration from above on a product, coordinatewise.** If every coordinate of a
monotone map on a product of complete lattices commutes with infima of decreasing sequences,
then at every coordinate the greatest fixed point is the infimum of the iterates from `⊤`. -/
theorem gfp_apply_eq_iInf_iterate (F : (∀ i, β i) →o (∀ i, β i))
    (hF : ∀ i, ∀ x : ℕ → ∀ i, β i, Antitone x → F (⨅ n, x n) i = ⨅ n, F (x n) i) (i : ι) :
    F.gfp i = ⨅ n, F^[n] ⊤ i := by
  rw [gfp_eq_iInf_iterate F fun x hx ↦ funext fun i ↦ by rw [hF i x hx, _root_.iInf_apply],
    _root_.iInf_apply]

end OrderHom

namespace ENNReal

variable {ι : Type*}

/-- The affine map `y ↦ d + K y` on `ι → [0, ∞]`, with `(K y) i = ∑' j, K i j * y j`, is
monotone. -/
theorem monotone_add_tsum_mul (d : ι → ℝ≥0∞) (K : ι → ι → ℝ≥0∞) :
    Monotone fun (y : ι → ℝ≥0∞) i ↦ d i + ∑' j, K i j * y j := fun _ _ hyz i ↦ by
  dsimp only
  gcongr with j
  exact hyz j

/-- The affine map `y ↦ d + K y` on `ι → [0, ∞]` commutes with suprema of increasing
sequences, coordinate by coordinate. -/
theorem add_tsum_mul_iSup (d : ι → ℝ≥0∞) (K : ι → ι → ℝ≥0∞) {x : ℕ → ι → ℝ≥0∞}
    (hx : Monotone x) (i : ι) :
    d i + ∑' j, K i j * (⨆ n, x n) j = ⨆ n, (d i + ∑' j, K i j * x n j) := by
  simp_rw [iSup_apply, ENNReal.mul_iSup]
  rw [tsum_iSup_of_monotone fun j _ _ hnm ↦ by gcongr; exact hx hnm j, ENNReal.add_iSup]

/-- **The affine map is ω-Scott continuous**: `y ↦ fun i ↦ d i + ∑' j, K i j * y j` on
`ι → [0, ∞]`, for every `d` and every `K`, on any index type. -/
theorem ωScottContinuous_add_tsum_mul (d : ι → ℝ≥0∞) (K : ι → ι → ℝ≥0∞) :
    ωScottContinuous fun (y : ι → ℝ≥0∞) i ↦ d i + ∑' j, K i j * y j :=
  CompleteLattice.ωScottContinuous_iff_monotone_map_iSup.2
    ⟨monotone_add_tsum_mul d K, fun x hx ↦ funext fun i ↦ by
      rw [add_tsum_mul_iSup d K hx i, iSup_apply]⟩

/-- **The least fixed point of the affine map is the limit of its iterates from `0`.** For an
order homomorphism `F` of `ι → [0, ∞]` acting as `F y i = d i + ∑' j, K i j * y j`,
`F.lfp = ⨆ n, F^[n] 0`, with no hypothesis on `d`, `K` or `ι`. -/
theorem lfp_add_tsum_mul_eq_iSup_iterate {d : ι → ℝ≥0∞} {K : ι → ι → ℝ≥0∞}
    (F : (ι → ℝ≥0∞) →o (ι → ℝ≥0∞)) (hF : ∀ y i, F y i = d i + ∑' j, K i j * y j) :
    F.lfp = ⨆ n, F^[n] 0 :=
  F.lfp_eq_iSup_iterate fun x hx ↦ funext fun i ↦ by
    rw [hF, add_tsum_mul_iSup d K hx i, iSup_apply]
    simp_rw [hF]

end ENNReal
