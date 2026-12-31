/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinaryForm
public import PricedGrammars.Countable.Law

/-!
# The law a choice chain carries

Along a production enumeration `p_0, p_1, …` at every rule, the choice chain
(`CountableSkeleton.choiceChain`) replaces the productions of `R` by the pass chain `(R, 0), (R, 1),
…`: at `(R, k)` the choice of `p_k` or the pass to `(R, k + 1)`. A strictly positive law `Q` of the
skeleton is carried to the pass chain by the tails `T_k = Σ_{j ≥ k} Q(p_j|R)`
(`CountableSkeleton.rowTail`): the choice has `Q(p_k|R)/T_k` and the pass `T_{k+1}/T_k`
(`CountableSkeleton.chainRows`). Here these rows are shown to be a law of the choice chain: the
tails telescope, `T_k = Q(p_k|R) + T_{k+1}`, so every pass chain row sums to one.

## Main definitions

* `CountableSkeleton.chainLaw` — the law of the choice chain whose rows are
  `CountableSkeleton.chainRows`, for a strictly positive law of the skeleton.

## Main results

* `CountableSkeleton.rowTail_eq_add` — `T_k = Q(p_k|R) + T_{k+1}` below the length of the row;
  any row function.
* `CountableSkeleton.rowTail_succ_eq_zero` — past the end of a finite row the tail is zero.
* `CountableSkeleton.rowTail_le_one`, `CountableSkeleton.rowTail_pos` — for a law the tails are at
  most one; for a strictly positive law they are positive below the length of the row.
* `CountableSkeleton.tsum_chainRows` — for a strictly positive law every pass chain row sums to one.
* `CountableSkeleton.isPositiveLaw_chainLaw` — the carried law is strictly positive.

## Modeling decisions

* The rows are the row data `CountableSkeleton.chainRows` of the binary form's module, read at a
  given law: nothing is formed from a law by editing it; the carried rows are the conditional
  laws of the row given that the first `k` productions were passed.
* Strict positivity of the law is assumed: it keeps every tail below the number of productions of
  the rule positive, so no pass chain row is the junk `0/0`.

## Scope

* That the carried law has the same derivation law as `Q` (the bijection of derivations between
  `G` and its choice chain) is not stated here.
* Laws with zero entries are not treated: a zero tail leaves the rows beyond it undefined.

## Tags

countable skeleton, choice chain, grouping, production enumeration, tail, law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} (e : G.ProductionEnumeration)

/-- The tail of a row as a series over the whole row with the earlier productions cut off. -/
theorem rowTail_eq_tsum_ite (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (k : ℕ) :
    rowTail e Q R k =
      ∑' j : {j : ℕ // (j : ℕ∞) < e.len R}, if k ≤ j.1 then Q R (e.enum R j) else 0 := by
  classical
  exact (tsum_subtype {j : {j : ℕ // (j : ℕ∞) < e.len R} | k ≤ j.1}
    (fun j => Q R (e.enum R j))).trans (tsum_congr fun j => by simp [Set.indicator_apply])

/-- **The tails telescope**: below the length of the row, `T_k = Q(p_k|R) + T_{k+1}`; any row
function. -/
theorem rowTail_eq_add (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) {k : ℕ}
    (hk : (k : ℕ∞) < e.len R) :
    rowTail e Q R k = Q R (e.enum R ⟨k, hk⟩) + rowTail e Q R (k + 1) := by
  classical
  rw [rowTail_eq_tsum_ite, rowTail_eq_tsum_ite, ← tsum_ite_eq (⟨k, hk⟩ :
    {j : ℕ // (j : ℕ∞) < e.len R}) (fun j => Q R (e.enum R j)), ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    simp
  · have hne : j.1 ≠ k := fun h => hj (Subtype.ext h)
    rw [if_neg hj, zero_add]
    by_cases hkj : k ≤ j.1
    · rw [if_pos hkj, if_pos (by omega)]
    · rw [if_neg hkj, if_neg (by omega)]

/-- **Past the end of a rule with finitely many productions the tail is zero.** -/
theorem rowTail_succ_eq_zero (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) {k : ℕ}
    (hk : ¬ ((k + 1 : ℕ) : ℕ∞) < e.len R) : rowTail e Q R (k + 1) = 0 := by
  classical
  rw [rowTail_eq_tsum_ite]
  refine ENNReal.tsum_eq_zero.2 fun j => if_neg fun hj => hk ?_
  exact lt_of_le_of_lt (by exact_mod_cast hj) j.2

/-- **The tails of a law are at most one.** -/
theorem rowTail_le_one (Q : G.ProperLaw) (R : V) (k : ℕ) : rowTail e Q.rows R k ≤ 1 := by
  classical
  rw [rowTail_eq_tsum_ite, ← Q.tsum_rows R, ← (e.enum R).tsum_eq (Q.rows R)]
  exact ENNReal.tsum_le_tsum fun j => by split_ifs <;> simp

/-- **The tails of a strictly positive law are positive** below the length of the row. -/
theorem rowTail_pos {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (R : V) {k : ℕ}
    (hk : (k : ℕ∞) < e.len R) : 0 < rowTail e Q.rows R k := by
  rw [rowTail_eq_add e _ R hk]
  exact lt_of_lt_of_le (hQ R _) le_self_add

/-- The pass mass at a pass chain rule: the pass sum is the next tail over the current one, whether
or not the pass exists. -/
theorem tsum_chainRows_some (Q : ∀ R, G.Production R → ℝ≥0∞) (r : e.ChainRule) :
    ∑' u : {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1}, chainRows e Q r (some u) =
      rowTail e Q r.1 (r.2.1 + 1) / rowTail e Q r.1 r.2.1 := by
  by_cases h : ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1
  · rw [tsum_eq_single ⟨(), h⟩ fun u hu => (hu (Subtype.ext rfl)).elim]
    rfl
  · have : IsEmpty {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1} := ⟨fun u => h u.2⟩
    rw [tsum_empty, rowTail_succ_eq_zero e Q r.1 h, ENNReal.zero_div]

/-- **Every pass chain row of a strictly positive law sums to one.** -/
theorem tsum_chainRows {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (r : e.ChainRule) :
    ∑' p, chainRows e Q.rows r p = 1 := by
  classical
  have hsplit : ∑' p, chainRows e Q.rows r p = chainRows e Q.rows r none +
      ∑' u : {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1}, chainRows e Q.rows r (some u) := by
    have key : ∀ f : Option {_u : Unit // ((r.2.1 + 1 : ℕ) : ℕ∞) < e.len r.1} → ℝ≥0∞,
        ∑' p, f p = f none + ∑' u, f (some u) := fun f => by
      rw [tsum_fintype, Fintype.sum_option, tsum_fintype]
    exact key (chainRows e Q.rows r)
  rw [hsplit, tsum_chainRows_some]
  have hT0 := rowTail_pos e hQ r.1 r.2.2
  have hTtop := ne_top_of_le_ne_top ENNReal.one_ne_top (rowTail_le_one e Q r.1 r.2.1)
  change Q.rows r.1 (e.enum r.1 r.2) / _ + _ = 1
  rw [ENNReal.div_add_div_same, ← rowTail_eq_add e _ r.1 r.2.2, ENNReal.div_self hT0.ne' hTtop]

/-- **The law a choice chain carries** from a strictly positive law `Q`: at `(R, k)` the choice of
`p_k` has `Q(p_k|R)/T_k` and the pass `T_{k+1}/T_k`, `T` the tails of `Q`'s row at `R`. -/
def chainLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) : (choiceChain e).ProperLaw where
  productionLaw r := ⟨chainRows e Q.rows r, ENNReal.summable.hasSum_iff.mpr (tsum_chainRows e hQ r)⟩

/-- The rows of the law carried from a strictly positive law are the carried rows. -/
@[simp]
theorem chainLaw_rows {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    (chainLaw e hQ).rows = chainRows e Q.rows := rfl

/-- **The law carried from a strictly positive law is strictly positive.** -/
theorem isPositiveLaw_chainLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    IsPositiveLaw (chainLaw e hQ) := by
  intro r p
  have hTtop := ne_top_of_le_ne_top ENNReal.one_ne_top (rowTail_le_one e Q r.1 r.2.1)
  change 0 < chainRows e Q.rows r p
  rcases p with _ | u
  · exact ENNReal.div_pos (hQ r.1 _).ne' hTtop
  · exact ENNReal.div_pos (rowTail_pos e hQ r.1 u.2).ne' hTtop

end CountableSkeleton

end PricedGrammars

end
