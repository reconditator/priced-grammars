/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.ContourIntegral.FTC
import PricedGrammars.Classical.ContourIntegral.Winding


/-!
# The `ℤ`-valued winding number

`Winding` proves that `Complex.windingNumber γ c : ℂ` is an *integer* whenever `γ` is a
closed piecewise `C¹` path avoiding `c`. This file packages that integer: `windingNumberInt
γ c : ℤ` is a total function whose cast is `windingNumber γ c` under those hypotheses, and the
values computed in `Winding` and `FTC` (constant loop, circle, point outside a disc,
reversal, concatenation, constancy on preconnected sets, vanishing on unbounded ones) are
restated in `ℤ`.

The file also states the topological lemma behind local-constancy arguments — **a function
locally constant near every point of a preconnected set is constant on it** — for an arbitrary
topological space and an arbitrary codomain. Mathlib's
`IsLocallyConstant.apply_eq_of_isPreconnected` asks for local constancy on the whole space;
this is the version for a function that is only locally constant *near the points of the set*.

## Main definitions

* `Complex.windingNumberInt γ c` — the winding number as an integer.

## Main results

* `IsPreconnected.eq_of_locallyConstantOn` — the general topological lemma.
* `Complex.windingNumber_eq_intCast` — `windingNumber γ c = ↑(windingNumberInt γ c)` for a
  closed piecewise `C¹` path `γ` avoiding `c`.
* `Complex.windingNumberInt_circle` (`w ∈ ball c R`), `windingNumberInt_eq_zero_of_notMem`
  (piecewise `C¹` loop inside a disc, point outside it), `windingNumberInt_symm`,
  `windingNumberInt_trans` (piecewise `C¹` loops avoiding `c`), `windingNumberInt_refl`
  (`a ≠ c`), `windingNumberInt_eq_of_isPreconnected`, `windingNumberInt_eq_zero_of_unbounded`
  (piecewise `C¹` loop, a preconnected set off its range) — the values, in `ℤ`. Each carries
  the hypotheses under which the complex winding number is an integer, even where the complex
  counterpart needs none (`windingNumber_symm`, `windingNumber_refl` hold for every path).

## Modeling decisions

* `Complex.windingNumberInt γ c` is defined by choice: it is an integer `n` with
  `windingNumber γ c = n` when one exists (unique, the cast `ℤ → ℂ` being injective), and `0`
  otherwise. It is total, and `Complex.windingNumber_eq_intCast` is its interface.
* Every value in `ℤ` is obtained by casting the corresponding complex identity through
  `Complex.windingNumber_eq_intCast`, so each carries that lemma's hypotheses (piecewise `C¹`,
  avoidance of the point) besides those of the identity.

## Scope

* Off the hypotheses, `windingNumberInt γ c` carries no meaning: it is `0` when the complex
  winding number is not an integer, and that integer when it happens to be one.
* Homotopy invariance (`Complex.windingNumber_eq_of_homotopy`) is not restated in `ℤ` here.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., Chapter 4 §2.1.

## Tags

winding number, integer, locally constant, preconnected

-/

@[expose] public section

open Set Metric Filter
open scoped Topology

noncomputable section

/-- **A locally constant function on a preconnected set is constant on it.**

`hf` asks only that each point of `s` have a neighbourhood *in the ambient space* on which
`f` agrees with its value at that point, which is what a local-constancy argument produces;
`f` need not be locally constant away from `s`. -/
theorem IsPreconnected.eq_of_locallyConstantOn {X Y : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → Y} (hs : IsPreconnected s) (hf : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = f x) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  set A : Set X := interior {z : X | f z = f x} with hA
  set B : Set X := interior {z : X | f z ≠ f x} with hB
  have hcover : s ⊆ A ∪ B := by
    intro z hz
    have hev := hf z hz
    rcases eq_or_ne (f z) (f x) with hzx | hzx
    · refine Or.inl (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [hev] with w hw
      show f w = f x
      rw [hw, hzx]
    · refine Or.inr (mem_interior_iff_mem_nhds.mpr ?_)
      filter_upwards [hev] with w hw
      show f w ≠ f x
      rw [hw]
      exact hzx
  have hdisj : ∀ z, z ∈ s ∩ (A ∩ B) → False := by
    intro z hz
    have e1 : z ∈ {w : X | f w = f x} := interior_subset hz.2.1
    have e2 : z ∈ {w : X | f w ≠ f x} := interior_subset hz.2.2
    exact e2 e1
  have hAne : (s ∩ A).Nonempty := by
    refine ⟨x, hx, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hf x hx] with w hw
    exact hw
  by_contra hne
  have hBne : (s ∩ B).Nonempty := by
    refine ⟨y, hy, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hf y hy] with w hw
    show f w ≠ f x
    rw [hw]
    exact fun h ↦ hne h.symm
  obtain ⟨z, hz⟩ := hs A B isOpen_interior isOpen_interior hcover hAne hBne
  exact hdisj z hz

namespace Complex

variable {a c : ℂ}

open scoped Classical in
/-- The winding number of a closed path about a point, **as an integer**.

The definition is total: it returns an integer `n` with `windingNumber γ c = n` when one
exists and `0` otherwise. Its intended hypotheses are a closed piecewise `C¹` path avoiding
`c`, under which `Complex.windingNumber_eq_intCast` identifies it. -/
def windingNumberInt (γ : Path a a) (c : ℂ) : ℤ :=
  if h : ∃ n : ℤ, windingNumber γ c = (n : ℂ) then h.choose else 0

/-- The defining property: on a closed piecewise `C¹` path avoiding `c`, the complex winding
number is the cast of the integer one. -/
theorem windingNumber_eq_intCast {γ : Path a a} (hγ : γ.IsPwC1) (hc : ∀ t, γ t ≠ c) :
    windingNumber γ c = ((windingNumberInt γ c : ℤ) : ℂ) := by
  classical
  have h := exists_windingNumber_eq_intCast hγ hc
  rw [windingNumberInt, dif_pos h]
  exact h.choose_spec

/-! ### Values -/

/-- The constant loop at `a` has integer winding number `0` about a point `c ≠ a`. -/
@[simp]
theorem windingNumberInt_refl {a c : ℂ} (h : a ≠ c) : windingNumberInt (Path.refl a) c = 0 := by
  have hcast : ((windingNumberInt (Path.refl a) c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast (Path.isC1_refl a).isPwC1 (fun _ ↦ h), windingNumber_refl]
    simp
  exact_mod_cast hcast

/-- A point of `ball c R` is wound around once by the circle `Path.circle c R`. -/
theorem windingNumberInt_circle {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    windingNumberInt (Path.circle c R) w = 1 := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg hw
  have hne : ∀ t, Path.circle c R t ≠ w := by
    intro t hh
    have h1 : ‖Path.circle c R t - c‖ = R := by
      rw [Path.circle_apply, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
    rw [hh, ← dist_eq_norm] at h1
    rw [mem_ball] at hw
    linarith
  have hcast : ((windingNumberInt (Path.circle c R) w : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast (Path.isPwC1_circle c R) hne, windingNumber_circle hw]
    simp
  exact_mod_cast hcast

/-- A point outside a disc containing a piecewise `C¹` loop has integer winding number `0` for that
loop. -/
theorem windingNumberInt_eq_zero_of_notMem {p w : ℂ} {r : ℝ} {γ : Path a a} (hγ : γ.IsPwC1)
    (hγs : ∀ t, γ t ∈ ball p r) (hw : w ∉ ball p r) : windingNumberInt γ w = 0 := by
  have hne : ∀ t, γ t ≠ w := fun t hh ↦ hw (hh ▸ hγs t)
  have hcast : ((windingNumberInt γ w : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast hγ hne, windingNumber_eq_zero_of_notMem hγ hγs hw]
    simp
  exact_mod_cast hcast

/-- Reversing a piecewise `C¹` loop that avoids `c` negates its integer winding number about `c`. -/
theorem windingNumberInt_symm {γ : Path a a} (hγ : γ.IsPwC1) (hc : ∀ t, γ t ≠ c) :
    windingNumberInt γ.symm c = -windingNumberInt γ c := by
  have hne : ∀ t, γ.symm t ≠ c := by
    intro t
    have hm : γ.symm t ∈ range γ.symm := mem_range_self t
    rw [Path.symm_range] at hm
    obtain ⟨s, hs⟩ := hm
    rw [← hs]
    exact hc s
  have hcast : ((windingNumberInt γ.symm c : ℤ) : ℂ) = ((-windingNumberInt γ c : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast hγ.symm hne, windingNumber_symm,
      windingNumber_eq_intCast hγ hc]
    push_cast
    ring
  exact_mod_cast hcast

/-- The integer winding number of a concatenation of two piecewise `C¹` loops avoiding `c` is the
sum. -/
theorem windingNumberInt_trans {γ₁ γ₂ : Path a a} (h₁ : γ₁.IsPwC1) (h₂ : γ₂.IsPwC1)
    (hc₁ : ∀ t, γ₁ t ≠ c) (hc₂ : ∀ t, γ₂ t ≠ c) :
    windingNumberInt (γ₁.trans γ₂) c = windingNumberInt γ₁ c + windingNumberInt γ₂ c := by
  have hne : ∀ t, (γ₁.trans γ₂) t ≠ c := by
    intro t
    have hmem : (γ₁.trans γ₂) t ∈ range γ₁ ∪ range γ₂ := by
      rw [← Path.trans_range]
      exact mem_range_self t
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hc₁ s
    · rw [← hs]; exact hc₂ s
  have hcast : ((windingNumberInt (γ₁.trans γ₂) c : ℤ) : ℂ)
      = ((windingNumberInt γ₁ c + windingNumberInt γ₂ c : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast (h₁.trans h₂) hne, windingNumber_trans h₁ h₂ hc₁ hc₂,
      windingNumber_eq_intCast h₁ hc₁, windingNumber_eq_intCast h₂ hc₂]
    push_cast
    ring
  exact_mod_cast hcast

/-! ### Local constancy of the integer winding number -/

/-- The integer winding number is constant on a preconnected set avoiding a piecewise `C¹` loop. -/
theorem windingNumberInt_eq_of_isPreconnected {γ : Path a a} (hγ : γ.IsPwC1) {U : Set ℂ}
    (hU : IsPreconnected U) (hUs : ∀ z ∈ U, z ∉ range γ) {c₁ c₂ : ℂ} (h₁ : c₁ ∈ U)
    (h₂ : c₂ ∈ U) : windingNumberInt γ c₁ = windingNumberInt γ c₂ := by
  have hn₁ : ∀ t, γ t ≠ c₁ := fun t hh ↦ hUs c₁ h₁ ⟨t, hh⟩
  have hn₂ : ∀ t, γ t ≠ c₂ := fun t hh ↦ hUs c₂ h₂ ⟨t, hh⟩
  have hcast : ((windingNumberInt γ c₁ : ℤ) : ℂ) = ((windingNumberInt γ c₂ : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast hγ hn₁, ← windingNumber_eq_intCast hγ hn₂]
    exact windingNumber_eq_of_isPreconnected hγ hU hUs h₁ h₂
  exact_mod_cast hcast

/-- The integer winding number vanishes on an unbounded preconnected set avoiding a piecewise `C¹`
loop. -/
theorem windingNumberInt_eq_zero_of_unbounded {γ : Path a a} (hγ : γ.IsPwC1) {U : Set ℂ}
    (hU : IsPreconnected U) (hUs : ∀ z ∈ U, z ∉ range γ) (hub : ¬Bornology.IsBounded U)
    {c : ℂ} (hc : c ∈ U) : windingNumberInt γ c = 0 := by
  have hne : ∀ t, γ t ≠ c := fun t hh ↦ hUs c hc ⟨t, hh⟩
  have hcast : ((windingNumberInt γ c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) := by
    rw [← windingNumber_eq_intCast hγ hne,
      windingNumber_eq_zero_of_unbounded hγ hU hUs hub hc]
    simp
  exact_mod_cast hcast

end Complex
