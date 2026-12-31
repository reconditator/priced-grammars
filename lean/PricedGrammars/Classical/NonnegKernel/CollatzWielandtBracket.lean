/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Irreducible

/-!
# The bounded Collatz–Wielandt number as a supremum of lower brackets

For a nonnegative kernel `K` on an arbitrary index type and a vector `y` positive at every index and
bounded, the *lower bracket* `inf_j (K y)(j)/y(j)` is the largest `ρ` with `ρ y ≤ K y`. The bounded
Collatz–Wielandt number at `i` (Maillard–Tough's generalised principal eigenvalue) is a supremum
over bounded `u ≥ 0` with `u(i) > 0`, a vector that may vanish elsewhere. This module shows that
every lower bracket is at most it at every index, and that at an irreducible kernel it is the
supremum of the lower brackets over the bounded vectors positive at EVERY index: a vector `u ≥ 0`
with `ρ u ≤ K u` is spread to a bounded vector positive everywhere with the same inequality, by a
least fixed point that follows a path of positive entries from each index to the support of `u`. In
particular the number is the same at every index of an irreducible kernel.

## Main results

* `NonnegKernel.iInf_smul_div_le_boundedCollatzWielandt` — any kernel, `y` positive and bounded:
  the lower bracket of `y` is at most `boundedCollatzWielandt K i` at every `i`.
* `NonnegKernel.IsIrreducible.exists_pos_bounded_smul_le` — irreducible `K`, `ρ ∈ (0, ∞)`, a
  bounded `u ≥ 0` with `u(i) > 0` and `ρ u ≤ K u`: a bounded `y`, positive at every index, with
  `ρ y ≤ K y`.
* `NonnegKernel.IsIrreducible.iSup_iInf_smul_div_eq_boundedCollatzWielandt` — irreducible `K`: the
  supremum of the lower brackets over the bounded vectors positive at every index is
  `boundedCollatzWielandt K i`, at every `i`.
* `NonnegKernel.IsIrreducible.boundedCollatzWielandt_eq` — irreducible `K`: the bounded
  Collatz–Wielandt number does not depend on the index.

## Modeling decisions

* Values in `[0, ∞]`. "Bounded" is `⨆ j, y j ≠ ∞`, as in `NonnegKernel.boundedCollatzWielandt`;
  "positive" is `0 < y j` at every index. The lower bracket is `⨅ j, (K • y) j / y j`, which at a
  positive bounded `y` is the largest `ρ` with `ρ • y ≤ K • y`.
* The supremum is over all such `y`, at every value of the number, `∞` included.

## Scope

* Whether the supremum is attained is not treated. Without irreducibility only the inequality is
  proved; the proof of the equality uses that every index reaches the support of `u`.

## References

P. Maillard, O. Tough (generalised principal eigenvalues of nonnegative kernels); L. Collatz,
*Einschließungssatz für die charakteristischen Zahlen von Matrizen*, Math. Z. 48 (1942);
H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. 52 (1950).

## Tags

nonnegative kernel, Collatz–Wielandt, generalised principal eigenvalue, lower bracket, irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **Every lower bracket is at most the bounded Collatz–Wielandt number**: for any kernel and a
bounded `y` positive at every index, `inf_j (K y)(j)/y(j) ≤ boundedCollatzWielandt K i` at every
`i`. -/
theorem iInf_smul_div_le_boundedCollatzWielandt (K : NonnegKernel ι) {y : ι → ℝ≥0∞}
    (hpos : ∀ j, 0 < y j) (hb : (⨆ j, y j) ≠ ⊤) (i : ι) :
    ⨅ j, (K • y) j / y j ≤ K.boundedCollatzWielandt i := by
  refine le_boundedCollatzWielandt hb (hpos i).ne' fun j => ?_
  have hyj : y j ≠ ⊤ := ne_top_of_le_ne_top hb (le_iSup y j)
  simp only [Pi.smul_apply, smul_eq_mul]
  calc (⨅ k, (K • y) k / y k) * y j ≤ (K • y) j / y j * y j := by
        gcongr
        exact iInf_le _ j
    _ = (K • y) j := ENNReal.div_mul_cancel (hpos j).ne' hyj

/-- **A vector that may vanish is spread to a positive one**: at an irreducible kernel, from a
bounded `u ≥ 0` with `u(i) > 0` and `ρ u ≤ K u`, `ρ ∈ (0, ∞)`, a bounded `y` positive at every
index with `ρ y ≤ K y` (a least fixed point carrying `u` along paths of positive entries). -/
theorem IsIrreducible.exists_pos_bounded_smul_le {K : NonnegKernel ι} (hK : K.IsIrreducible)
    {ρ : ℝ≥0∞} (hρ0 : ρ ≠ 0) (hρ : ρ ≠ ⊤) {u : ι → ℝ≥0∞} (hu : (⨆ j, u j) ≠ ⊤) {i : ι}
    (hui : u i ≠ 0) (h : ρ • u ≤ K • u) :
    ∃ y : ι → ℝ≥0∞, (∀ j, 0 < y j) ∧ (⨆ j, y j) ≠ ⊤ ∧ ρ • y ≤ K • y := by
  set B := ⨆ j, u j with hB
  have hB0 : B ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hui).trans_le (le_iSup u i))
  let F : (ι → ℝ≥0∞) →o (ι → ℝ≥0∞) :=
    { toFun := fun y j => max (u j) (min B ((⨆ k, K j k * y k) / ρ))
      monotone' := fun y z hyz j => by
        dsimp only
        gcongr with k
        exact hyz k }
  set y := OrderHom.lfp F with hy
  have hfix : ∀ j, y j = max (u j) (min B ((⨆ k, K j k * y k) / ρ)) := fun j =>
    (congrFun (OrderHom.map_lfp F) j).symm
  have huy : ∀ j, u j ≤ y j := fun j => (hfix j).symm ▸ le_max_left _ _
  have hyB : y ≤ fun _ => B := OrderHom.lfp_le F fun j =>
    max_le (le_iSup u j) (min_le_left _ _)
  have hstep : ∀ j k, K j k ≠ 0 → y k ≠ 0 → y j ≠ 0 := fun j k hjk hk => by
    refine ne_of_gt (lt_of_lt_of_le ?_ ((le_max_right _ _).trans (hfix j).symm.le))
    refine lt_min (pos_iff_ne_zero.mpr hB0) (ENNReal.div_pos ?_ hρ)
    exact ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero hjk hk)).trans_le
      (le_iSup (fun k => K j k * y k) k))
  have hyi : y i ≠ 0 := ne_of_gt ((pos_iff_ne_zero.mpr hui).trans_le (huy i))
  refine ⟨y, fun j => pos_iff_ne_zero.mpr ?_, ?_, fun j => ?_⟩
  · induction hK j i using Relation.TransGen.head_induction_on with
    | single hjk => exact hstep _ _ hjk hyi
    | head hjk _ ih => exact hstep _ _ hjk ih
  · exact ne_top_of_le_ne_top hu (iSup_le hyB)
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hKuy : (K • u) j ≤ (K • y) j := by
      simp only [smul_apply]
      exact ENNReal.tsum_le_tsum fun k => by gcongr; exact huy k
    rw [hfix j]
    rcases le_total (u j) (min B ((⨆ k, K j k * y k) / ρ)) with hle | hle
    · rw [max_eq_right hle]
      calc ρ * min B ((⨆ k, K j k * y k) / ρ) ≤ ρ * ((⨆ k, K j k * y k) / ρ) := by
            gcongr
            exact min_le_right _ _
        _ = ⨆ k, K j k * y k := ENNReal.mul_div_cancel hρ0 hρ
        _ ≤ (K • y) j := iSup_le fun k => by
            rw [smul_apply]
            exact ENNReal.le_tsum (f := fun k => K j k * y k) k
    · rw [max_eq_left hle]
      have := h j
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact this.trans hKuy

/-- **The bounded Collatz–Wielandt number is the supremum of the lower brackets**: at an
irreducible kernel, for every index `i`, the supremum over the bounded vectors `y` positive at every
index of `inf_j (K y)(j)/y(j)` is `boundedCollatzWielandt K i`. -/
theorem IsIrreducible.iSup_iInf_smul_div_eq_boundedCollatzWielandt {K : NonnegKernel ι}
    (hK : K.IsIrreducible) (i : ι) :
    ⨆ (y : ι → ℝ≥0∞) (_ : ∀ j, 0 < y j) (_ : (⨆ j, y j) ≠ ⊤), ⨅ j, (K • y) j / y j =
      K.boundedCollatzWielandt i := by
  refine le_antisymm (iSup_le fun y => iSup_le fun hpos => iSup_le fun hb =>
    iInf_smul_div_le_boundedCollatzWielandt K hpos hb i) ?_
  refine boundedCollatzWielandt_le fun ρ u hu hui h => ?_
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rcases eq_or_ne c 0 with rfl | hc0
  · exact bot_le
  have hcu : c • u ≤ K • u := fun j => by
    have := h j
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    calc c * u j ≤ ρ * u j := by gcongr
      _ ≤ _ := this
  obtain ⟨y, hpos, hb, hy⟩ := hK.exists_pos_bounded_smul_le hc0 hc.ne_top hu hui hcu
  refine le_iSup_of_le y (le_iSup_of_le hpos (le_iSup_of_le hb (le_iInf fun j => ?_)))
  have hyj : y j ≠ ⊤ := ne_top_of_le_ne_top hb (le_iSup y j)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (hpos j).ne') (Or.inl hyj)]
  have := hy j
  simpa only [Pi.smul_apply, smul_eq_mul] using this

/-- **The bounded Collatz–Wielandt number of an irreducible kernel does not depend on the
index.** -/
theorem IsIrreducible.boundedCollatzWielandt_eq {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (i j : ι) : K.boundedCollatzWielandt i = K.boundedCollatzWielandt j := by
  rw [← hK.iSup_iInf_smul_div_eq_boundedCollatzWielandt i,
    hK.iSup_iInf_smul_div_eq_boundedCollatzWielandt j]

end NonnegKernel
