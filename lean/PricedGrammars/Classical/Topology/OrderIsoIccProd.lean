/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Compact -- shake: keep (instance)
public import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# An order isomorphism from a product of two closed intervals is a homeomorphism

An order isomorphism from a product of two closed intervals of `[0, ∞]` with finite upper ends onto
a closed set of functions into `[0, ∞]` is continuous, and so a homeomorphism. A point of the
product lies between the two points one step `(n + 1)⁻¹` below and above it in both coordinates,
whose images converge monotonically; the limits lie in the closed set and are the image of the
point.

## Main definitions

* `ENNReal.stepBelow`, `ENNReal.stepAbove` — the point `(n + 1)⁻¹` below, or above, a point of a
  closed interval, or the end of the interval where that leaves it.
* `ENNReal.homeomorphOfOrderIsoIccProd` — the homeomorphism of such an order isomorphism.

## Main results

* `ENNReal.continuous_of_orderIso_Icc_prod` — an order isomorphism from a product of two closed
  intervals with finite upper ends onto a closed set of functions is continuous.
* `ENNReal.Icc_stepBelow_stepAbove_mem_nhds` — in a closed interval with finite upper end, the
  interval between the two points one step below and above a point is a neighbourhood of it.
* `ENNReal.le_of_forall_stepBelow_le`, `ENNReal.le_of_forall_le_stepAbove` — a point is at most
  another as soon as all the points below it are, and dually.

## Modeling decisions

* The set of functions `ι → [0, ∞]` has the product topology and the pointwise order.

## Scope

Two factors, with values in `[0, ∞]` and finite upper ends.

## Tags

order isomorphism, homeomorphism, closed interval, extended nonnegative reals
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace ENNReal

section Square

variable {ι : Type*} {X : Set (ι → ℝ≥0∞)} {l₁ r₁ l₂ r₂ : ℝ≥0∞}

/-- The point one step `(n + 1)⁻¹` below a point of a closed interval, or its lower end. -/
def stepBelow {l r : ℝ≥0∞} (y : Icc l r) (n : ℕ) : Icc l r :=
  ⟨max l (y.1 - ((n : ℝ≥0∞) + 1)⁻¹), le_max_left _ _,
    max_le (y.2.1.trans y.2.2) (tsub_le_self.trans y.2.2)⟩

/-- The point one step `(n + 1)⁻¹` above a point of a closed interval, or its upper end. -/
def stepAbove {l r : ℝ≥0∞} (y : Icc l r) (n : ℕ) : Icc l r :=
  ⟨min r (y.1 + ((n : ℝ≥0∞) + 1)⁻¹), le_min (y.2.1.trans y.2.2) (y.2.1.trans le_self_add),
    min_le_left _ _⟩

theorem antitone_inv_natCast_add_one : Antitone fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ :=
  fun _ _ h => ENNReal.inv_le_inv.2 (add_le_add_left (Nat.cast_le.2 h) 1)

theorem tendsto_inv_natCast_add_one : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem monotone_stepBelow {l r : ℝ≥0∞} (y : Icc l r) : Monotone (stepBelow y) :=
  fun _ _ h => max_le_max le_rfl (tsub_le_tsub_left (antitone_inv_natCast_add_one h) _)

theorem antitone_stepAbove {l r : ℝ≥0∞} (y : Icc l r) : Antitone (stepAbove y) :=
  fun _ _ h => min_le_min le_rfl (add_le_add_right (antitone_inv_natCast_add_one h) _)

theorem stepBelow_le {l r : ℝ≥0∞} (y : Icc l r) (n : ℕ) : stepBelow y n ≤ y :=
  max_le y.2.1 tsub_le_self

theorem le_stepAbove {l r : ℝ≥0∞} (y : Icc l r) (n : ℕ) : y ≤ stepAbove y n :=
  le_min y.2.2 le_self_add

/-- **A point is at most another once its step points below are**: for points `y`, `z` of a closed
interval of `[0, ∞]`, if `stepBelow y n ≤ z` for every `n`, then `y ≤ z`. -/
theorem le_of_forall_stepBelow_le {l r : ℝ≥0∞} {y z : Icc l r}
    (h : ∀ n, stepBelow y n ≤ z) : y ≤ z := by
  have h1 : Tendsto (fun n : ℕ => z.1 + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (z.1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_natCast_add_one
  rw [add_zero] at h1
  refine Subtype.coe_le_coe.1 (ge_of_tendsto' h1 fun n => ?_)
  have h2 : max l (y.1 - ((n : ℝ≥0∞) + 1)⁻¹) ≤ z.1 := h n
  exact tsub_le_iff_right.1 ((le_max_right _ _).trans h2)

/-- **A point is at most another once it is at most every step point above the other**: for points
`y`, `z` of a closed interval of `[0, ∞]`, if `z ≤ stepAbove y n` for every `n`, then `z ≤ y`. -/
theorem le_of_forall_le_stepAbove {l r : ℝ≥0∞} {y z : Icc l r}
    (h : ∀ n, z ≤ stepAbove y n) : z ≤ y := by
  have h1 : Tendsto (fun n : ℕ => y.1 + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (y.1 + 0)) :=
    tendsto_const_nhds.add tendsto_inv_natCast_add_one
  rw [add_zero] at h1
  refine Subtype.coe_le_coe.1 (ge_of_tendsto' h1 fun n => ?_)
  have h2 : z.1 ≤ min r (y.1 + ((n : ℝ≥0∞) + 1)⁻¹) := h n
  exact h2.trans (min_le_right _ _)

/-- **The step points enclose a neighbourhood.** In a closed interval of `[0, ∞]` with finite upper
end, the interval from `stepBelow y n` to `stepAbove y n` is a neighbourhood of `y`. -/
theorem Icc_stepBelow_stepAbove_mem_nhds {l r : ℝ≥0∞} (hr : r ≠ ⊤) (y : Icc l r) (n : ℕ) :
    Icc (stepBelow y n) (stepAbove y n) ∈ 𝓝 y := by
  have h := ENNReal.Icc_mem_nhds (ne_top_of_le_ne_top hr y.2.2)
    (ε := ((n : ℝ≥0∞) + 1)⁻¹) (by simp)
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h] with z hz
  exact ⟨max_le z.2.1 hz.1, le_min z.2.2 hz.2⟩

/-- **An order isomorphism from a product of two closed intervals onto a closed set of functions is
continuous**, when the two intervals have finite upper ends. The functions take values in `[0, ∞]`
and converge pointwise. -/
theorem continuous_of_orderIso_Icc_prod (hX : IsClosed X) (hr₁ : r₁ ≠ ⊤) (hr₂ : r₂ ≠ ⊤)
    (e : Icc l₁ r₁ × Icc l₂ r₂ ≃o X) : Continuous e := by
  rw [continuous_iff_continuousAt]
  intro y
  set a : ℕ → Icc l₁ r₁ × Icc l₂ r₂ := fun n => (stepBelow y.1 n, stepBelow y.2 n) with ha
  set b : ℕ → Icc l₁ r₁ × Icc l₂ r₂ := fun n => (stepAbove y.1 n, stepAbove y.2 n) with hb
  have ham : Monotone fun n => (e (a n)).1 := fun m n h =>
    e.monotone ⟨monotone_stepBelow _ h, monotone_stepBelow _ h⟩
  have hbm : Antitone fun n => (e (b n)).1 := fun m n h =>
    e.monotone ⟨antitone_stepAbove _ h, antitone_stepAbove _ h⟩
  have hat : Tendsto (fun n => (e (a n)).1) atTop (𝓝 (e y).1) := by
    have h1 := tendsto_atTop_iSup ham
    set z : X := ⟨_, hX.mem_of_tendsto h1 (Eventually.of_forall fun n => (e (a n)).2)⟩ with hz
    have hle : ∀ n, a n ≤ e.symm z := fun n => (e.le_symm_apply).2 (ham.ge_of_tendsto h1 n)
    have h2 : y ≤ e.symm z :=
      ⟨le_of_forall_stepBelow_le fun n => (hle n).1,
        le_of_forall_stepBelow_le fun n => (hle n).2⟩
    have h3 : z.1 ≤ (e y).1 := le_of_tendsto' h1 fun n =>
      e.monotone (show a n ≤ y from ⟨stepBelow_le y.1 n, stepBelow_le y.2 n⟩)
    have h4 : z = e y := le_antisymm h3 ((e.le_symm_apply).1 h2)
    rw [← h4]
    exact h1
  have hbt : Tendsto (fun n => (e (b n)).1) atTop (𝓝 (e y).1) := by
    have h1 := tendsto_atTop_iInf hbm
    set z : X := ⟨_, hX.mem_of_tendsto h1 (Eventually.of_forall fun n => (e (b n)).2)⟩ with hz
    have hle : ∀ n, e.symm z ≤ b n := fun n => (e.symm_apply_le).2 (hbm.le_of_tendsto h1 n)
    have h2 : e.symm z ≤ y :=
      ⟨le_of_forall_le_stepAbove fun n => (hle n).1,
        le_of_forall_le_stepAbove fun n => (hle n).2⟩
    have h3 : (e y).1 ≤ z.1 := ge_of_tendsto' h1 fun n =>
      e.monotone (show y ≤ b n from ⟨le_stepAbove y.1 n, le_stepAbove y.2 n⟩)
    have h4 : z = e y := le_antisymm ((e.symm_apply_le).1 h2) h3
    rw [← h4]
    exact h1
  have hab : ∀ n, ∀ᶠ y' in 𝓝 y, a n ≤ y' ∧ y' ≤ b n := by
    intro n
    have h := prod_mem_nhds (Icc_stepBelow_stepAbove_mem_nhds hr₁ y.1 n)
      (Icc_stepBelow_stepAbove_mem_nhds hr₂ y.2 n)
    filter_upwards [h] with y' hy'
    exact ⟨⟨hy'.1.1, hy'.2.1⟩, ⟨hy'.1.2, hy'.2.2⟩⟩
  rw [ContinuousAt, tendsto_subtype_rng, tendsto_pi_nhds]
  intro i
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨n, hn⟩ := (((tendsto_pi_nhds.1 hat) i).eventually (lt_mem_nhds hu)).exists
    filter_upwards [hab n] with y' hy'
    exact hn.trans_le (e.monotone hy'.1 i)
  · obtain ⟨n, hn⟩ := (((tendsto_pi_nhds.1 hbt) i).eventually (gt_mem_nhds hu)).exists
    filter_upwards [hab n] with y' hy'
    exact (e.monotone hy'.2 i).trans_lt hn

/-- **An order isomorphism from a product of two closed intervals with finite ends onto a closed set
of functions into `[0, ∞]` is a homeomorphism.** -/
def homeomorphOfOrderIsoIccProd (hX : IsClosed X) (hr₁ : r₁ ≠ ⊤) (hr₂ : r₂ ≠ ⊤)
    (e : Icc l₁ r₁ × Icc l₂ r₂ ≃o X) : Icc l₁ r₁ × Icc l₂ r₂ ≃ₜ X :=
  (continuous_of_orderIso_Icc_prod hX hr₁ hr₂ e).homeoOfEquivCompactToT2 (f := e.toEquiv)

end Square

end ENNReal
