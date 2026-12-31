/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinKernel

/-!
# Witness: on an uncountable index a Martin reference need not lie above one of finite mass

On every uncountable index the zero kernel has the Green kernel `1`, so the Green measure of a
reference `π` is `π` itself: `π` is a Martin reference exactly when it is positive and finite at
every state. The constant `1` is one; and a function positive at uncountably many states has
infinite sum in `[0, ∞]`, so no Martin reference of the zero kernel has finite total mass. The
countability hypothesis of `NonnegKernel.exists_isMartinReference_le_tsum_ne_top` (below every
Martin reference there is one of finite total mass) therefore cannot be dropped.

## Main results

* `NonnegKernel.MartinReferenceWitness.zero_isMartinReference_and_not_exists_tsum_ne_top` — on an
  uncountable index, `fun _ => 1` is a Martin reference of the zero kernel, and no Martin
  reference of the zero kernel has finite total mass.

## Modeling decisions

* The kernel is the library's zero kernel `(0 : NonnegKernel ι)` at an arbitrary uncountable
  index `ι`; the reference measure is a function `ι → [0, ∞]`, its total mass `∑' i, π i`.

## Scope

* This module is a witness about one kernel on each uncountable index. Whether some other
  hypothesis than countability of the index would suffice for a reference of finite total mass
  below a given one is not addressed.

## Tags

witness, Martin reference, reference measure, countable index, zero kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel.MartinReferenceWitness

/-- **No Martin reference of finite total mass on an uncountable index**: for the zero kernel on
an uncountable index, the constant `1` is a Martin reference, and no Martin reference has finite
total mass; so `NonnegKernel.exists_isMartinReference_le_tsum_ne_top` fails without its countable
index. -/
theorem zero_isMartinReference_and_not_exists_tsum_ne_top {ι : Type*} [Uncountable ι] :
    IsMartinReference (0 : NonnegKernel ι) (fun _ => 1) ∧
      ¬ ∃ π : ι → ℝ≥0∞, IsMartinReference (0 : NonnegKernel ι) π ∧ ∑' i, π i ≠ ⊤ := by
  have hR : ∀ π : ι → ℝ≥0∞, refGreen (0 : NonnegKernel ι) π = π := fun π => by
    funext y
    rw [refGreen_apply, green_eq_one_add_of_mul_self_eq_zero (zero_mul 0), add_zero,
      tsum_mul_one]
  refine ⟨fun y => by rw [hR]; exact ⟨one_ne_zero, ENNReal.one_ne_top⟩, ?_⟩
  rintro ⟨π, hπ, hsum⟩
  have hc := Summable.countable_support_ennreal hsum
  have hsupp : Function.support π = Set.univ :=
    Set.eq_univ_of_forall fun y => by
      have := (hπ y).1
      rwa [hR] at this
  rw [hsupp] at hc
  exact not_countable (Set.countable_univ_iff.1 hc)

end NonnegKernel.MartinReferenceWitness
