/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DiversityExport
public import PricedGrammars.Countable.FiniteSkeleton
public import PricedGrammars.Diversity.DiversityPricing
import PricedGrammars.Countable.FiniteSkeletonReach
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityComponentLedger

/-!
# A finite Diversity export vector solves the countable all-exit export equation

On a productive finite skeleton, at a share vector `m`, a Diversity export vector
`pool` (positive, reproduced by the export map at every rule) solves, read in `[0, ∞]`, the
countable export equation at every all-exit rule, at the countable shares `m_p / n_R`.

## Main results

* `Skeleton.exportBelow_toCountableSkeleton` — at an exit production the countable below of an
  export vector read in `[0, ∞]` is the finite below `Condensation.below`; nonnegative exports.
* `Skeleton.IsDiversityExportVector.solvesAllExitExport_toCountableSkeleton` — a Diversity export
  vector at a share vector of a productive skeleton solves the countable all-exit
  export equation at the countable shares.

## Modeling decisions

* **The countable shares are `m_p / n_R`** (`Skeleton.toCountableShares`): every share is at most
  one there, so the countable share term `ENNReal.ofReal (−ln (m_p / n_R))` is the real
  `−ln (m_p / n_R)`. The extra `ln n_R` in it is paid back by the walk count, which carries the
  factor `1 / n_R`.
* **Below at an all-exit rule.** The finite below multiplies over the rules off the component
  only; at an exit production every referenced rule is off the component, so it is the
  countable below, which multiplies over every referenced rule.

## Scope

* One direction only; the converse is not stated. The finite definition asks the export
  equation at EVERY rule (the exports of cyclic components through the derivation diversity);
  the countable equation constrains the all-exit rules only.
* The finite export vector is real and positive; nothing is said about countable export vectors
  with infinite entries.

## Tags

countable skeleton, finite skeleton, Diversity, export vector, all-exit rule, walk count
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The below of an exit production** of a finite skeleton, read on its countable skeleton at a
nonnegative export vector read in `[0, ∞]`, is the finite below. -/
theorem exportBelow_toCountableSkeleton {pool : V → ℝ} (hpool : ∀ S, 0 ≤ pool S)
    {R : V} {p : G.Production R} (hp : Condensation.IsExit G R p) :
    (G.toCountableSkeleton).exportBelow (fun S => ENNReal.ofReal (pool S)) p =
      ENNReal.ofReal (Condensation.below G pool R p) := by
  rw [CountableSkeleton.exportBelow, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rw [Condensation.below, Finset.prod_filter,
    ENNReal.ofReal_prod_of_nonneg fun S _ => by
      split_ifs <;> first | exact zero_le_one | exact pow_nonneg (hpool S) _]
  refine Finset.prod_congr rfl fun S _ => ?_
  change ENNReal.ofReal (pool S) ^ G.mult R p S = _
  by_cases hS : S ∈ Condensation.component G R
  · have h0 : G.mult R p S = 0 := by
      by_contra h
      exact hp ⟨S, hS, h⟩
    rw [if_neg (not_not.2 hS), h0, pow_zero, ENNReal.ofReal_one]
  · rw [if_pos hS, ENNReal.ofReal_pow (hpool S)]

/-- **A finite Diversity export vector solves the countable all-exit export equation**: on a
productive skeleton, at a share vector `m`, a Diversity export vector read in
`[0, ∞]` satisfies the countable export equation at every all-exit rule, at the countable shares
`m_p / n_R`. -/
theorem IsDiversityExportVector.solvesAllExitExport_toCountableSkeleton (hP : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) {pool : V → ℝ}
    (h : G.IsDiversityExportVector m pool) :
    (G.toCountableSkeleton).SolvesAllExitExport (G.toCountableShares m)
      (fun R => ENNReal.ofReal (pool R)) := by
  intro R hR
  rw [isAllExit_toCountableSkeleton_iff] at hR
  have hpos := h.1
  have hpool0 : ∀ S, 0 ≤ pool S := fun S => (hpos S).le
  set b : G.Production R → ℝ := fun p => Condensation.below G pool R p with hb
  set W : ℝ := ∑ p, m R p * b p with hW
  have hE : pool R = W * Real.exp (-∑ p, m R p * b p / W * Real.log (m R p)) := by
    conv_lhs => rw [← h.2]
    rw [exportMap_eq_walkCount_mul_exp_of_isAllExit G hP hm h hR,
      walkCount_diversityChargedLfp_eq_sum_mul_below G hP hpos hm hR]
    simp_rw [diversityRows_eq_div_of_isAllExit G hP hpos hm hR]
    rfl
  have hmpos : ∀ p, 0 < m R p := hm.1 R
  have hbpos : ∀ p, 0 < b p := fun p => Condensation.below_pos G pool hpos R p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.mpr (G.n_pos R)
  have hne : Nonempty (G.Production R) :=
    Fintype.card_pos_iff.mp (G.n_pos R)
  have hWpos : 0 < W := Finset.sum_pos (fun p _ => mul_pos (hmpos p) (hbpos p))
    Finset.univ_nonempty
  have hmle : ∀ p, m R p ≤ G.n R := fun p => by
    rw [← hm.2 R]
    exact Finset.single_le_sum (fun q _ => (hmpos q).le) (Finset.mem_univ p)
  have hsh : ∀ p, G.toCountableShares m R p = ENNReal.ofReal (m R p / G.n R) := fun p => by
    rw [toCountableShares_apply, ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast]
  have hBc : ∀ p, (G.toCountableSkeleton).exportBelow (fun S => ENNReal.ofReal (pool S)) p =
      ENNReal.ofReal (b p) := fun p => exportBelow_toCountableSkeleton hpool0 (hR p)
  have hWc : (G.toCountableSkeleton).walkCount (G.toCountableShares m)
      (fun S => ENNReal.ofReal (pool S)) R = ENNReal.ofReal (W / G.n R) := by
    rw [CountableSkeleton.walkCount, tsum_fintype, hW, Finset.sum_div,
      ENNReal.ofReal_sum_of_nonneg fun p _ => by have := hmpos p; have := hbpos p; positivity]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsh, hBc, ← ENNReal.ofReal_mul (by have := hmpos p; positivity)]
    congr 1
    ring
  have hrow : ∀ p, (G.toCountableSkeleton).exportRows (G.toCountableShares m)
      (fun S => ENNReal.ofReal (pool S)) R p = ENNReal.ofReal (m R p * b p / W) := fun p => by
    rw [CountableSkeleton.exportRows, hWc, hsh, hBc,
      ← ENNReal.ofReal_mul (by have := hmpos p; positivity), ← ENNReal.ofReal_div_of_pos
        (div_pos hWpos hn)]
    congr 1
    field_simp
  have hlog : ∀ p, 0 ≤ -Real.log (m R p / G.n R) := fun p =>
    neg_nonneg.2 (Real.log_nonpos (div_nonneg (hmpos p).le hn.le) ((div_le_one hn).2 (hmle p)))
  have hsum : ∑' p, (G.toCountableSkeleton).exportRows (G.toCountableShares m)
      (fun S => ENNReal.ofReal (pool S)) R p *
        ENNReal.ofReal (-Real.log (G.toCountableShares m R p).toReal) =
      ENNReal.ofReal (∑ p, m R p * b p / W * -Real.log (m R p / G.n R)) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg (by have := hmpos p; have := hbpos p; positivity) (hlog p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hrow, hsh, ENNReal.toReal_ofReal (div_nonneg (hmpos p).le hn.le),
      ← ENNReal.ofReal_mul (by have := hmpos p; have := hbpos p; positivity)]
  have hr1 : ∑ p, m R p * b p / W = 1 := by
    rw [← Finset.sum_div, div_self hWpos.ne']
  have hx : ∑ p, m R p * b p / W * -Real.log (m R p / G.n R) =
      -∑ p, m R p * b p / W * Real.log (m R p) + Real.log (G.n R) := by
    have : ∀ p, m R p * b p / W * -Real.log (m R p / G.n R) =
        -(m R p * b p / W * Real.log (m R p)) + m R p * b p / W * Real.log (G.n R) := fun p => by
      rw [Real.log_div (hmpos p).ne' hn.ne']
      ring
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, hr1, one_mul]
  change ENNReal.ofReal (pool R) = _
  rw [CountableSkeleton.allExitExport, hWc, hsum, EReal.coe_ennreal_ofReal,
    max_eq_left (Finset.sum_nonneg fun p _ =>
      mul_nonneg (by have := hmpos p; have := hbpos p; positivity) (hlog p)),
    EReal.exp_coe, ← ENNReal.ofReal_mul (div_nonneg hWpos.le hn.le), hx, Real.exp_add,
    Real.exp_log hn, hE]
  congr 1
  field_simp

end Skeleton

end PricedGrammars
