/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.EReal.Basic
import Mathlib.Data.EReal.Operations

/-!
# An infimum trapped between two affine thresholds

Let `P ∈ [−∞, ∞]` and `c, C > 0`. If every real `z` with `P < min(c·z, C·z)` lies in a set `F`
and no real `z` with `max(c·z, C·z) < P` does, then the infimum of `F`, read in `EReal`, lies
between `min(P/C, P/c)` and `max(P/C, P/c)`.

## Main results

* `EReal.sInf_mem_between`.

## Modeling decisions

* The infimum is taken in `EReal` of the image of `F`, so the empty set and unbounded sets are
  covered without side conditions.

## Scope

* A single order statement.

## Tags

infimum, extended reals, threshold
-/

@[expose] public section

namespace EReal

section

open Set
open scoped ENNReal

/-- **An infimum trapped between two affine thresholds.** Let `P ∈ [−∞, ∞]` and `c, C > 0`. If every
real rate `z` with `P < min(c·z, C·z)` lies in `F`, and no rate with `max(c·z, C·z) < P` does,
then the infimum of `F` (read in `EReal`) lies between `P/C` and `P/c`: between the smaller and the
larger of the two. -/
theorem sInf_mem_between {P : EReal} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {F : Set ℝ}
    (hin : ∀ z : ℝ, P < ((min (c * z) (C * z) : ℝ) : EReal) → z ∈ F)
    (hout : ∀ z : ℝ, ((max (c * z) (C * z) : ℝ) : EReal) < P → z ∉ F) :
    min (((C⁻¹ : ℝ) : EReal) * P) (((c⁻¹ : ℝ) : EReal) * P)
        ≤ sInf ((fun z : ℝ => (z : EReal)) '' F) ∧
      sInf ((fun z : ℝ => (z : EReal)) '' F)
        ≤ max (((C⁻¹ : ℝ) : EReal) * P) (((c⁻¹ : ℝ) : EReal) * P) := by
  induction P using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos (inv_pos.2 hC), EReal.coe_mul_bot_of_pos (inv_pos.2 hc),
      min_self, max_self]
    refine ⟨bot_le, EReal.le_of_forall_lt_iff_le.1 fun z _ => ?_⟩
    exact sInf_le ⟨z, hin z (EReal.bot_lt_coe _), rfl⟩
  | top =>
    rw [EReal.coe_mul_top_of_pos (inv_pos.2 hC), EReal.coe_mul_top_of_pos (inv_pos.2 hc),
      min_self, max_self]
    have hF : (fun z : ℝ => (z : EReal)) '' F = ∅ :=
      Set.image_eq_empty.2 (Set.eq_empty_of_forall_notMem fun z => hout z (EReal.coe_lt_top _))
    rw [hF, sInf_empty]
    exact ⟨le_rfl, le_rfl⟩
  | coe p =>
    rw [← EReal.coe_mul, ← EReal.coe_mul]
    constructor
    · refine le_sInf ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra hlt
      rw [not_le, lt_min_iff, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hlt
      refine hout z ?_ hz
      rw [EReal.coe_lt_coe_iff, max_lt_iff]
      exact ⟨(lt_inv_mul_iff₀ hc).1 hlt.2, (lt_inv_mul_iff₀ hC).1 hlt.1⟩
    · refine EReal.le_of_forall_lt_iff_le.1 fun z hz => ?_
      rw [max_lt_iff, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hz
      refine sInf_le ⟨z, hin z ?_, rfl⟩
      rw [EReal.coe_lt_coe_iff, lt_min_iff]
      exact ⟨(inv_mul_lt_iff₀ hc).1 hz.2, (inv_mul_lt_iff₀ hC).1 hz.1⟩

end

end EReal
