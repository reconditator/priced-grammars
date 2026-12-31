/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import PricedGrammars.ChargedOperator.ChargedSolve
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp

/-!
# Witness: tied rows without a common cheapest member, and local optima that are not global

When every rule chooses its row of shares from its own nonempty compact set of positive rows, one
choice is cheapest at every rule (`Skeleton.exists_cheapest_extreme_shares`), and over convex sets
of positive rows a local optimum is global (`Skeleton.chargedLfp_le_of_isLocalMinOn`). Both can fail
when the rows of two rules are tied to each other. The example is the grammar `A → ⟨B⟩ | a`,
`B → a | b` with one parameter `t` for both rows.

The charges are `1` for `A → ⟨B⟩`, `g` for `A → a`, `1` for `B → a` and `2` for `B → b`. The row of
`A` is `(t, 2 − t)`. The row of `B` is `(t, 2 − t)` in the first family and `(2 − t, t)` in the
second. Each family, for `1/2 ≤ t ≤ 3/2`, is a segment of share vectors.

## Main definitions

* `TiedRowsWitness.skeleton`, `TiedRowsWitness.charge` — the grammar and its charge.
* `TiedRowsWitness.tied`, `TiedRowsWitness.crossed` — the two families of share vectors.

## Main results

* `TiedRowsWitness.chargedLfp_tied`, `TiedRowsWitness.chargedLfp_crossed` — the solved charges in
  closed form.
* `TiedRowsWitness.isLocalMinOn_not_global` — in the first family at `g = 2` the solved charge of
  `A` has a local minimum at `t = 1/2` that is above its value at `t = 3/2`.
* `TiedRowsWitness.isLocalMaxOn_not_global` — in the second family at `g = 3` the solved charge of
  `A` has a local maximum at `t = 3/2` that is below its value at `t = 1/2`.
* `TiedRowsWitness.chargedLfp_crossed_incomparable` — of the two share vectors `t = 1/2` and
  `t = 3/2` of the second family, at `g = 3`, the first is cheaper at `B` and the second at `A`.
* `TiedRowsWitness.not_exists_cheapest` — in the family of the two share vectors `t = 1/2` and
  `t = 3/2` of the second family, at `g = 3`, no member is cheapest at both rules.

## Modeling decisions

* A local optimum is `IsLocalMinOn` or `IsLocalMaxOn` over the family as a set of share vectors.
* The shares are normalised: both rows have total `2`, the production count.

## Scope

* The example shows that the product form of the family is needed for a common cheapest member
  (`TiedRowsWitness.not_exists_cheapest`) and for local optima to be global
  (`TiedRowsWitness.isLocalMinOn_not_global`, `TiedRowsWitness.isLocalMaxOn_not_global`). Which
  families of tied rows keep either property is not treated.

## Tags

witness, solved charge, tied rows, local minimum, local maximum
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace PricedGrammars

namespace TiedRowsWitness

open Skeleton

/-- **The tied-rows grammar** `A → ⟨B⟩ | a`, `B → a | b`: the rule `A` is `0`, the rule `B` is `1`,
and the only reference is that of the production `0` of `A` to `B`. -/
@[reducible] def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if R = 0 ∧ (p : ℕ) = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The charge on the tied-rows grammar: `1` for `A → ⟨B⟩`, `g` for `A → a`, `1` for `B → a`, `2`
for `B → b`. -/
def charge (g : ℝ) : skeleton.ProdFun := fun R p =>
  if (p : ℕ) = 0 then 1 else if R = 0 then g else 2

/-- The first family of the tied-rows grammar: both rows are `(t, 2 − t)`. -/
def tied (t : ℝ) : skeleton.ProdFun := fun _ p => if (p : ℕ) = 0 then t else 2 - t

/-- The second family of the tied-rows grammar: the row of `A` is `(t, 2 − t)` and the row of `B` is
`(2 − t, t)`. -/
def crossed (t : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then (if (p : ℕ) = 0 then t else 2 - t) else (if (p : ℕ) = 0 then 2 - t else t)

/-- Every rule of the tied-rows grammar has two productions. -/
theorem skeleton_n (R : Fin 2) : (skeleton.n R : ℝ) = 2 := by
  have h : skeleton.n R = 2 := Fintype.card_fin 2
  rw [h]; norm_num

/-- The charge of the tied-rows grammar is positive for `g > 0`. -/
theorem isPositiveCharge_charge {g : ℝ} (hg : 0 < g) : skeleton.IsPositiveCharge (charge g) := by
  intro R p
  simp only [charge]
  split_ifs <;> first | exact one_pos | exact hg | exact two_pos

/-- The first family of the tied-rows grammar consists of share vectors for `0 < t < 2`. -/
theorem isShareVector_tied {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    skeleton.IsShareVector (tied t) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [tied]; split_ifs <;> linarith
  · rw [skeleton_n]
    change ∑ p : Fin 2, tied t R p = 2
    rw [Fin.sum_univ_two]
    norm_num [tied]

/-- The second family of the tied-rows grammar consists of share vectors for `0 < t < 2`. -/
theorem isShareVector_crossed {t : ℝ} (h0 : 0 < t) (h2 : t < 2) :
    skeleton.IsShareVector (crossed t) := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [crossed]; split_ifs <;> linarith
  · rw [skeleton_n]
    change ∑ p : Fin 2, crossed t R p = 2
    rw [Fin.sum_univ_two]
    fin_cases R <;> norm_num [crossed]

/-- The solved charge of the tied-rows grammar from the row `(a, 2 − a)` of `A` and `(b, 2 − b)` of
`B`: the charge `4/(2 + b)` at `B`, and `2/(a/(1 + 4/(2 + b)) + (2 − a)/g)` at `A`. Here the charge
is the witness's at `g > 0`, `0 < a < 2` and `0 < b < 2`. -/
theorem chargedLfp_eq {g a b : ℝ} (hg : 0 < g) (ha : 0 < a) (ha2 : a < 2) (hb : 0 < b)
    (hb2 : b < 2) {m : skeleton.ProdFun} (h00 : m 0 (0 : Fin 2) = a)
    (h01 : m 0 (1 : Fin 2) = 2 - a) (h10 : m 1 (0 : Fin 2) = b) (h11 : m 1 (1 : Fin 2) = 2 - b) :
    skeleton.chargedLfp (charge g) m =
      ![2 / (a * (2 + b) / (6 + b) + (2 - a) / g), 4 / (2 + b)] := by
  have hm : skeleton.IsUnnormalizedShares m := by
    intro R p
    fin_cases R <;> fin_cases p
    · exact h00.symm ▸ ha
    · exact h01.symm ▸ sub_pos.2 ha2
    · exact h10.symm ▸ hb
    · exact h11.symm ▸ sub_pos.2 hb2
  have hA : 0 < a * (2 + b) / (6 + b) + (2 - a) / g := by
    have := sub_pos.2 ha2
    positivity
  refine ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (isPositiveCharge_charge hg) hm
    ⟨fun R => ?_, fun R => ?_⟩
  · fin_cases R
    · exact (div_pos two_pos hA).le
    · exact (div_pos four_pos (by linarith)).le
  · rw [chargedPhiAtShares_apply, skeleton_n]
    have hsum : ∀ f : Fin 2 → ℝ, ∑ p : skeleton.Production R, f p = f 0 + f 1 := fun f =>
      Fin.sum_univ_two f
    rw [hsum fun p => m R p * _]
    simp only [prodCharge, Fin.sum_univ_two]
    fin_cases R
    · simp only [Fin.zero_eta, h00, h01]
      norm_num [charge]
      have h1 : (1 + 4 / (2 + b))⁻¹ = (2 + b) / (6 + b) := by field_simp; ring
      rw [h1, div_eq_mul_inv (2 - a) g, mul_div_assoc]
    · simp only [Fin.mk_one, h10, h11]
      norm_num [charge]
      have h1 : b + (2 - b) * (1 / 2) = (2 + b) / 2 := by ring
      rw [h1]
      field_simp
      norm_num

/-- **The solved charges of the first family** of the tied-rows grammar: `4/(2 + t)` at `B`, and
`2/(t(2 + t)/(6 + t) + (2 − t)/g)` at `A`. Here the charge is the witness's at `g > 0`, and
`0 < t < 2`. -/
theorem chargedLfp_tied {g t : ℝ} (hg : 0 < g) (h0 : 0 < t) (h2 : t < 2) :
    skeleton.chargedLfp (charge g) (tied t) =
      ![2 / (t * (2 + t) / (6 + t) + (2 - t) / g), 4 / (2 + t)] :=
  chargedLfp_eq hg h0 h2 h0 h2 (by simp [tied]) (by simp [tied]) (by simp [tied]) (by simp [tied])

/-- **The solved charges of the second family** of the tied-rows grammar: `4/(4 − t)` at `B`, and
`2/(t(4 − t)/(8 − t) + (2 − t)/g)` at `A`. Here the charge is the witness's at `g > 0`, and
`0 < t < 2`. -/
theorem chargedLfp_crossed {g t : ℝ} (hg : 0 < g) (h0 : 0 < t) (h2 : t < 2) :
    skeleton.chargedLfp (charge g) (crossed t) =
      ![2 / (t * (4 - t) / (8 - t) + (2 - t) / g), 4 / (4 - t)] := by
  rw [chargedLfp_eq hg h0 h2 (sub_pos.2 h2) (by linarith) (b := 2 - t) (by simp [crossed])
    (by simp [crossed]) (by simp [crossed]) (by simp [crossed]),
    show 2 + (2 - t) = 4 - t by ring, show 6 + (2 - t) = 8 - t by ring]

/-- **A local minimum that is not global.** On the tied-rows grammar, over the segment of share
vectors with both rows `(t, 2 − t)`, `1/2 ≤ t ≤ 3/2`, at the charge `g = 2`, the solved charge of
`A` has a local minimum at `t = 1/2`, and its value at `t = 3/2` is smaller. -/
theorem isLocalMinOn_not_global :
    IsLocalMinOn (fun m => skeleton.chargedLfp (charge 2) m 0) (tied '' Set.Icc (1 / 2) (3 / 2))
        (tied (1 / 2)) ∧
      skeleton.chargedLfp (charge 2) (tied (3 / 2)) 0 <
        skeleton.chargedLfp (charge 2) (tied (1 / 2)) 0 := by
  have hval : ∀ t : ℝ, 0 < t → t < 2 → skeleton.chargedLfp (charge 2) (tied t) 0 =
      2 / (t * (2 + t) / (6 + t) + (2 - t) / 2) := fun t h0 h2 => by
    rw [chargedLfp_tied two_pos h0 h2]; rfl
  constructor
  · have hnear : ∀ᶠ m : skeleton.ProdFun in 𝓝 (tied (1 / 2)), m 0 (0 : Fin 2) < 3 / 4 := by
      have hcont : Continuous fun m : skeleton.ProdFun => m 0 (0 : Fin 2) :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
      exact hcont.continuousAt.eventually_lt continuousAt_const (by norm_num [tied])
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with m hm hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have ht' : t < 3 / 4 := by simpa [tied] using hm
    have h0 : 0 < t := by linarith [ht.1]
    rw [hval _ (by norm_num) (by norm_num), hval t h0 (by linarith)]
    refine div_le_div_of_nonneg_left two_pos.le ?_ ?_
    · have : 0 < 2 - t := by linarith
      positivity
    · have h6 : 0 < 6 + t := by linarith
      have h1 : t * (2 + t) / (6 + t) + (2 - t) / 2 = (t ^ 2 + 12) / (2 * (6 + t)) := by
        field_simp; ring
      rw [h1, div_le_iff₀ (by positivity)]
      norm_num
      nlinarith [ht.1]
  · rw [hval _ (by norm_num) (by norm_num), hval _ (by norm_num) (by norm_num)]
    norm_num

/-- **A local maximum that is not global.** On the tied-rows grammar, over the segment of share
vectors with the row `(t, 2 − t)` at `A` and `(2 − t, t)` at `B`, `1/2 ≤ t ≤ 3/2`, at the charge
`g = 3`, the solved charge of `A` has a local maximum at `t = 3/2`, and its value at `t = 1/2` is
larger. -/
theorem isLocalMaxOn_not_global :
    IsLocalMaxOn (fun m => skeleton.chargedLfp (charge 3) m 0)
        (crossed '' Set.Icc (1 / 2) (3 / 2)) (crossed (3 / 2)) ∧
      skeleton.chargedLfp (charge 3) (crossed (3 / 2)) 0 <
        skeleton.chargedLfp (charge 3) (crossed (1 / 2)) 0 := by
  have hval : ∀ t : ℝ, 0 < t → t < 2 → skeleton.chargedLfp (charge 3) (crossed t) 0 =
      2 / (t * (4 - t) / (8 - t) + (2 - t) / 3) := fun t h0 h2 => by
    rw [chargedLfp_crossed three_pos h0 h2]; rfl
  constructor
  · have hnear : ∀ᶠ m : skeleton.ProdFun in 𝓝 (crossed (3 / 2)), 5 / 4 < m 0 (0 : Fin 2) := by
      have hcont : Continuous fun m : skeleton.ProdFun => m 0 (0 : Fin 2) :=
        (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
      exact continuousAt_const.eventually_lt hcont.continuousAt (by norm_num [crossed])
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with m hm hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have ht' : 5 / 4 < t := by simpa [crossed] using hm
    have h0 : 0 < t := by linarith
    have h8 : 0 < 8 - t := by linarith [ht.2]
    rw [hval t h0 (by linarith [ht.2]), hval _ (by norm_num) (by norm_num)]
    refine div_le_div_of_nonneg_left two_pos.le (by norm_num) ?_
    have h1 : t * (4 - t) / (8 - t) + (2 - t) / 3 = (16 + 2 * t - 2 * t ^ 2) / (3 * (8 - t)) := by
      field_simp; ring
    rw [h1, le_div_iff₀ (by positivity)]
    norm_num
    nlinarith [ht.2]
  · rw [hval _ (by norm_num) (by norm_num), hval _ (by norm_num) (by norm_num)]
    norm_num

/-- **Each of two share vectors is cheaper at one rule.** On the tied-rows grammar, of the share
vectors `t = 1/2` and `t = 3/2` of the second family, at the charge `g = 3`, the first has the
smaller solved charge at `B` and the second at `A`. -/
theorem chargedLfp_crossed_incomparable :
    skeleton.chargedLfp (charge 3) (crossed (1 / 2)) 1 <
        skeleton.chargedLfp (charge 3) (crossed (3 / 2)) 1 ∧
      skeleton.chargedLfp (charge 3) (crossed (3 / 2)) 0 <
        skeleton.chargedLfp (charge 3) (crossed (1 / 2)) 0 := by
  rw [chargedLfp_crossed (g := 3) (t := 1 / 2) three_pos (by norm_num) (by norm_num),
    chargedLfp_crossed (g := 3) (t := 3 / 2) three_pos (by norm_num) (by norm_num)]
  constructor <;> norm_num

/-- **No common cheapest member.** On the tied-rows grammar, in the family of the two share vectors
`t = 1/2` and `t = 3/2` of the second family, at the charge `g = 3`, no member is cheapest at every
rule. -/
theorem not_exists_cheapest :
    ¬ ∃ m ∈ ({crossed (1 / 2), crossed (3 / 2)} : Set skeleton.ProdFun),
      ∀ m' ∈ ({crossed (1 / 2), crossed (3 / 2)} : Set skeleton.ProdFun), ∀ R,
        skeleton.chargedLfp (charge 3) m R ≤ skeleton.chargedLfp (charge 3) m' R := by
  rintro ⟨m, rfl | rfl, hm⟩
  · exact (hm _ (Or.inr rfl) 0).not_gt chargedLfp_crossed_incomparable.2
  · exact (hm _ (Or.inl rfl) 1).not_gt chargedLfp_crossed_incomparable.1

end TiedRowsWitness

end PricedGrammars
