/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import PricedGrammars.Classical.Analysis.ENNRealSeries

/-!
# The image of a law under an injection

The image of a law under an injective map gives the image of a point the mass of the point, and it
is the only law that does: a law with these masses has none left for the other points.

## Main results

* `PMF.map_apply_of_injective` — the mass of the image of a point.
* `PMF.map_eq_of_injective` — a law that gives the points `f a` the masses of the points `a` is the
  image.

## Modeling decisions

* The laws are probability mass functions, on any two types.

## Scope

* Injective maps only; for other maps the masses of a fibre add up (`PMF.map_apply`).

## Tags

probability mass function, image, injective map
-/

@[expose] public section

open scoped ENNReal

namespace PMF

variable {α β : Type*}

/-- The image of a law under an injection gives each image point the mass of the point. -/
theorem map_apply_of_injective {f : α → β} (hf : Function.Injective f) (p : PMF α) (a : α) :
    p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a fun b hb => if_neg fun h => hb (hf h).symm, if_pos rfl]

/-- A law that gives the points `f a` the masses of a law on the points `a`, `f` injective, is the
image of that law. -/
theorem map_eq_of_injective {f : α → β} (hf : Function.Injective f) (p : PMF α) (q : PMF β)
    (h : ∀ a, q (f a) = p a) : p.map f = q := by
  classical
  refine PMF.ext fun b => ?_
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [map_apply_of_injective hf, h]
  · have h1 : p.map f b = 0 := by
      rw [PMF.map_apply]
      exact ENNReal.tsum_eq_zero.2 fun a => if_neg fun he => hb ⟨a, he.symm⟩
    have hinj : Function.Injective fun o : Option α => o.elim b f := by
      rintro (_ | a) (_ | a') h
      · rfl
      · exact absurd ⟨a', h.symm⟩ hb
      · exact absurd ⟨a, h⟩ hb
      · exact congrArg some (hf h)
    have h2 := ENNReal.tsum_comp_le_tsum_of_injective hinj q
    rw [q.tsum_coe, ENNReal.tsum_option] at h2
    simp only [Option.elim_none, Option.elim_some, h, p.tsum_coe] at h2
    rw [h1]
    by_contra hq
    exact absurd h2 (not_le.2 (by
      conv_lhs => rw [← zero_add (1 : ℝ≥0∞)]
      exact ENNReal.add_lt_add_right ENNReal.one_ne_top (pos_iff_ne_zero.2 (Ne.symm hq))))

end PMF
