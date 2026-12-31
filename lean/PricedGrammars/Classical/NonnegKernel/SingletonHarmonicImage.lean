/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Riesz

/-!
# Harmonic functions off one state, seen at that state: a point or a ray

Let `K` be a nonnegative kernel on a type `ι`, `o` a state and `K_¬o` the kernel `K` restricted
to the states other than `o`. A function `h` harmonic for `K_¬o` (the harmonic cone of the region
killed at `o`) is seen at `o` through the excess
`e(h) = (Σ_n F^n)·(K • 1_{¬o} h)(o)`, `F = K^{{o}}(o, o)` the first-entrance mass at `o`, the
potential of the one-state first-entrance kernel. The excess is linear in `h` and the harmonic cone
is closed under scaling, so the set of excesses is a cone in the half-line `[0, ∞]`; its finite
part is `{0}` or the whole of `[0, ∞)`. Shifted by a finite base value `g`, the finite values of
`g + e(h)` form the point `{g}` or the ray `[g, ∞)`.

## Main results

* `NonnegKernel.potential_firstEntranceKernel_singleton_indicator_smul` — the excess is
  homogeneous: `e(c • h) = c · e(h)`.
* `NonnegKernel.IsHarmonic.const_smul` — the harmonic cone is closed under scaling.
* `NonnegKernel.setOf_add_potential_firstEntranceKernel_singleton_eq_or` — for every finite `g`,
  the finite values `g + e(h)`, `h` in the harmonic cone of `K_¬o`, are exactly `{g}` or exactly
  `[g, ∞)`.

## Modeling decisions

* The excess is written out as a term (no new definition): the potential under
  `NonnegKernel.firstEntranceKernel K {o}` of `fun S : {o} => (K • {o}ᶜ.indicator h) S`, read at
  `o`.
  The harmonic cone is the set of `h : ι → [0, ∞]` whose restriction to `{o}ᶜ` is harmonic for
  `K.restrict {o}ᶜ`; the values of `h` at `o` play no part in the excess.
* Values lie in `[0, ∞]`; the statements describe the finite values, the only ones a finite
  vector takes.

## Scope

* One state only: nothing is stated here about the excesses at a set of several states.
* Which of the two cases holds is not decided here.

## Tags

nonnegative kernel, harmonic function, first-entrance kernel, potential, cone, ray
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The harmonic cone is closed under scaling**: a constant multiple of a harmonic function is
harmonic. -/
theorem IsHarmonic.const_smul {K : NonnegKernel ι} {h : ι → ℝ≥0∞} (hh : K.IsHarmonic h)
    (c : ℝ≥0∞) : K.IsHarmonic (c • h) := by
  change K • (c • h) = c • h
  rw [smul_comm, hh]

/-- **The excess at a state is homogeneous**: scaling `h` scales `(Σ_n F^n)·(K • 1_{¬o} h)(o)` by
the same constant, `F` the first-entrance mass at `o`. -/
theorem potential_firstEntranceKernel_singleton_indicator_smul (K : NonnegKernel ι) (o : ι)
    (c : ℝ≥0∞) (h : ι → ℝ≥0∞) :
    (K.firstEntranceKernel {o}).potential
        (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator (c • h)) S)
        ⟨o, Set.mem_singleton o⟩ =
      c * (K.firstEntranceKernel {o}).potential
        (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator h) S)
        ⟨o, Set.mem_singleton o⟩ := by
  have hind : ({o}ᶜ : Set ι).indicator (c • h) = c • ({o}ᶜ : Set ι).indicator h :=
    Set.indicator_const_smul _ c h
  have hfun : (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator (c • h)) S) =
      c • fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator h) S := by
    funext S
    rw [hind, smul_comm]
    rfl
  rw [hfun, ← green_smul, ← green_smul, smul_comm]
  rfl

/-- **The finite values of a base value plus the excess form a point or a ray.** For a kernel `K`, a
state `o` and a finite `g`, the finite values `g + (Σ_n F^n)·(K • 1_{¬o} h)(o)`, `h` ranging over
the functions harmonic for `K` restricted to the states other than `o`, are exactly `{g}` or exactly
`[g, ∞)`. Here `F` is the first-entrance mass at `o`. -/
theorem setOf_add_potential_firstEntranceKernel_singleton_eq_or (K : NonnegKernel ι) (o : ι)
    {g : ℝ≥0∞} (hg : g ≠ ⊤) :
    {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h : ι → ℝ≥0∞,
        (K.restrict ({o}ᶜ : Set ι)).IsHarmonic (fun S : ({o}ᶜ : Set ι) => h S) ∧
        y = g + (K.firstEntranceKernel {o}).potential
          (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator h) S)
          ⟨o, Set.mem_singleton o⟩} = {g} ∨
    {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h : ι → ℝ≥0∞,
        (K.restrict ({o}ᶜ : Set ι)).IsHarmonic (fun S : ({o}ᶜ : Set ι) => h S) ∧
        y = g + (K.firstEntranceKernel {o}).potential
          (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator h) S)
          ⟨o, Set.mem_singleton o⟩} =
      {y | g ≤ y ∧ y ≠ ⊤} := by
  have key : ∀ (C : (ι → ℝ≥0∞) → Prop) (e : (ι → ℝ≥0∞) → ℝ≥0∞),
      (∀ (c : ℝ≥0∞) h, C h → C (c • h)) → (∀ (c : ℝ≥0∞) h, e (c • h) = c * e h) →
      C 0 →
      {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h, C h ∧ y = g + e h} = {g} ∨
        {y : ℝ≥0∞ | y ≠ ⊤ ∧ ∃ h, C h ∧ y = g + e h} = {y | g ≤ y ∧ y ≠ ⊤} := by
    intro C e hC he hC0
    have e0 : e 0 = 0 := by simpa using he 0 0
    by_cases hex : ∃ h, C h ∧ e h ≠ 0 ∧ e h ≠ ⊤
    · right
      obtain ⟨h, hh, hne0, hnet⟩ := hex
      ext y
      constructor
      · rintro ⟨hy, k, -, rfl⟩
        exact ⟨le_self_add, hy⟩
      · rintro ⟨hgy, hy⟩
        refine ⟨hy, ((y - g) / e h) • h, hC _ _ hh, ?_⟩
        rw [he, ENNReal.div_mul_cancel hne0 hnet, add_tsub_cancel_of_le hgy]
    · left
      simp only [not_exists, not_and, not_not] at hex
      ext y
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨hy, k, hk, rfl⟩
        have hkt : e k ≠ ⊤ := fun ht => hy (by rw [ht, add_top])
        by_cases hk0 : e k = 0
        · rw [hk0, add_zero]
        · exact absurd (hex k hk hk0) hkt
      · rintro rfl
        exact ⟨hg, 0, hC0, by rw [e0, add_zero]⟩
  refine key (fun h => (K.restrict ({o}ᶜ : Set ι)).IsHarmonic (fun S : ({o}ᶜ : Set ι) => h S))
    (fun h => (K.firstEntranceKernel {o}).potential
      (fun S : ({o} : Set ι) => (K • ({o}ᶜ : Set ι).indicator h) S) ⟨o, Set.mem_singleton o⟩)
    (fun c h hh => hh.const_smul c) (potential_firstEntranceKernel_singleton_indicator_smul K o) ?_
  change _ • _ = _
  funext i
  simp [smul_apply]

end NonnegKernel

end
