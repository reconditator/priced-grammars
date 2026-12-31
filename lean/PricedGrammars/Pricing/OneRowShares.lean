/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.Order.LocalExtr
public import PricedGrammars.Pricing.ShareTransferMonotonicity
import PricedGrammars.ChargedOperator.ComponentLocality

/-!
# One row at a time: monotone segments and optimal shares over a product of rows

Move the row of shares of one rule `R` along a segment from a row `a` to a row `b` and keep every
other row. The solved charges of the rules that reach `R` all rise, all fall or all stay, and the
direction is the same along the whole segment. The sign of `σ(R) = Σ_p (b_p − a_p)/Γ̄(p)`, the
number deciding a change of shares at a rule, tells which, `Γ̄(p)` the solved charge through the
production `p` of `R` at the row `a`; read at any other point of the segment the sum has the same
sign.

It follows that shares can be optimised one row at a time. Let every rule choose its row from its
own set of positive rows; the *allowed shares* are the results of such choices. If no allowed change
of a single row improves the solved charge of a rule `s`, then no allowed shares improve it at any
rule reachable from `s`. When the sets are convex, a local optimum at `s` is optimal in the same
sense.

## Main definitions

* `Skeleton.rowSegment` — the shares with the row of one rule moved along a segment.

## Main results

On a productive skeleton, at a positive charge, with positive unnormalised shares and any number of
productions at every rule:

* `Skeleton.sign_shareChangeSum_segment` — along the segment from the row `a` to the row `b` at `R`
  the sum `Σ_p (b_p − a_p)/Γ̄(p)`, `Γ̄(p)` read at a point of the segment, has the same sign at
  every point.
* `Skeleton.strictAntiOn_chargedLfp_segment`, `Skeleton.strictMonoOn_chargedLfp_segment`,
  `Skeleton.chargedLfp_segment_eq` — when that sign is positive, negative or zero, the solved
  charge of every rule that reaches `R` strictly falls, strictly rises or stays along the segment;
  `Skeleton.chargedLfp_segment_eq_of_not_reach` — a rule that does not reach `R` never moves.
* `Skeleton.forall_chargedLfp_le_iff_shareChangeSum_nonpos`,
  `Skeleton.forall_le_chargedLfp_iff_shareChangeSum_nonneg` — shares `m` make the solved charge of
  `s` smallest (largest) over a product of sets of rows iff, at every rule reachable from `s` and
  for every allowed row `k`, `Σ_p (k_p − m_p)/Γ̄(p) ≤ 0` (`≥ 0`).
* `Skeleton.chargedLfp_segment_mem_Icc` — along the straight segment between two positive
  unnormalised shares that differ at one rule only, the solved charge of every rule stays between
  its two end values.
* `Skeleton.chargedLfp_le_of_forall_update_le`, `Skeleton.le_chargedLfp_of_forall_le_update` —
  shares that no allowed change of one row improves are optimal over the product, at every rule
  reachable from `s`.
* `Skeleton.chargedLfp_le_of_isLocalMinOn`, `Skeleton.le_chargedLfp_of_isLocalMaxOn` — over a
  product of convex sets of rows, a local minimum or maximum of the solved charge of `s` is optimal
  over the product, at every rule reachable from `s`.

## Modeling decisions

* The rows allowed at a rule are a set of functions on its productions; the family of sets is a
  product, so the choice at one rule does not restrict the choice at another. Rows are positive and
  need not be normalised.
* A change of one row is `Function.update m R k`.
* Optimal means smallest or largest at the rule `s`; the conclusions hold at every rule reachable
  from `s` at once.

## Scope

* Existence of optimal shares is not treated here.
* Families in which the rows of two rules are tied to each other are not covered, and a local
  optimum over such a family need not be global (`TiedRowsWitness.isLocalMinOn_not_global`).

## Tags

solved charge, shares, monotonicity, local optimum, product of rows, reachability
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-! ### A segment of rows at one rule -/

section Segment

variable [DecidableEq V]

/-- The shares `m` with the row of `R` replaced by the point `(1 − t)·a + t·b` of the segment
between two rows. -/
def rowSegment (m : G.ProdFun) (R : V) (a b : G.Production R → ℝ) (t : ℝ) : G.ProdFun :=
  Function.update m R fun p => (1 - t) * a p + t * b p

/-- The row at `R` of a point of the segment. -/
theorem rowSegment_self (m : G.ProdFun) (R : V) (a b : G.Production R → ℝ) (t : ℝ)
    (p : G.Production R) : rowSegment m R a b t R p = (1 - t) * a p + t * b p := by
  rw [rowSegment, Function.update_self]

/-- The rows away from `R` do not move along the segment. -/
theorem rowSegment_of_ne (m : G.ProdFun) {R T : V} (hT : T ≠ R) (a b : G.Production R → ℝ)
    (t : ℝ) : rowSegment m R a b t T = m T := Function.update_of_ne hT _ _

/-- The points of a segment between two positive rows are positive shares. Here `m` are positive
unnormalised shares. -/
theorem isUnnormalizedShares_rowSegment (hm : G.IsUnnormalizedShares m) {R : V}
    {a b : G.Production R → ℝ} (ha : ∀ p, 0 < a p) (hb : ∀ p, 0 < b p) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : G.IsUnnormalizedShares (rowSegment m R a b t) := by
  intro T p
  rcases eq_or_ne T R with rfl | hT
  · rw [rowSegment_self]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; simpa using ha p
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (ha p).le)
        (mul_pos h (hb p))
  · rw [rowSegment_of_ne m hT]; exact hm T p

/-- The sum `σ(R)` for the change from the point `t` to the point `t'` of the segment is `t' − t`
times `Σ_p (b_p − a_p)/Γ̄(p)`, with `Γ̄(p)` the solved charge through `p` at the point `t`. -/
theorem shareChangeSum_rowSegment (R : V) (a b : G.Production R → ℝ) (t t' : ℝ) :
    G.shareChangeSum γ (rowSegment m R a b t) (rowSegment m R a b t') R =
      (t' - t) * ∑ p : G.Production R, (b p - a p) /
        G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b t)) R p := by
  rw [shareChangeSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rowSegment_self, rowSegment_self]
  ring

variable (hG : G.Productive) (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {R : V}
  {a b : G.Production R → ℝ} (ha : ∀ p, 0 < a p) (hb : ∀ p, 0 < b p)

include hG hγ hm ha hb

/-- **The direction does not change along the segment**: the sign of `Σ_p (b_p − a_p)/Γ̄(p)`, with
`Γ̄(p)` the solved charge through `p` at a point of the segment, is the same at every point. Here
`G` is productive, the charge is positive, `m` are positive unnormalised shares and the rows `a`,
`b` of `R` are positive. -/
theorem sign_shareChangeSum_segment {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    SignType.sign (∑ p : G.Production R, (b p - a p) /
        G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b t)) R p) =
      SignType.sign (∑ p : G.Production R, (b p - a p) /
        G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b 0)) R p) := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
  have h1 := sign_shareChangeSum hG hγ
    (isUnnormalizedShares_rowSegment hm ha hb (Set.left_mem_Icc.2 zero_le_one))
    (isUnnormalizedShares_rowSegment hm ha hb ht) (R := R) fun T hT p => by
      rw [rowSegment_of_ne m hT, rowSegment_of_ne m hT]
  have h2 : ∑ p : G.Production R, (rowSegment m R a b t R p - rowSegment m R a b 0 R p) /
      G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b t)) R p =
        t * ∑ p : G.Production R, (b p - a p) /
          G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b t)) R p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [rowSegment_self, rowSegment_self]
    ring
  rw [h2, shareChangeSum_rowSegment, sub_zero, sign_mul, sign_mul, sign_pos h, one_mul,
    one_mul] at h1
  exact h1

/-- **Falling segments.** If `Σ_p (b_p − a_p)/Γ̄(p) > 0` at the start of the segment, the solved
charge of every rule that reaches `R` strictly falls along it. Here `G` is productive, the charge is
positive, `m` are positive unnormalised shares and the rows `a`, `b` of `R` are positive; `Γ̄(p)` is
the solved charge through the production `p`. -/
theorem strictAntiOn_chargedLfp_segment (h0 : 0 < ∑ p : G.Production R, (b p - a p) /
      G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b 0)) R p) {T : V} (hT : G.Reach T R) :
    StrictAntiOn (fun t => G.chargedLfp γ (rowSegment m R a b t) T) (Set.Icc 0 1) := by
  intro t ht t' ht' htt'
  have h1 := shareChange_one_rule hG hγ (isUnnormalizedShares_rowSegment hm ha hb ht)
    (isUnnormalizedShares_rowSegment hm ha hb ht') (R := R) fun T hT p => by
      rw [rowSegment_of_ne m hT, rowSegment_of_ne m hT]
  refine ((h1.1 ?_ T).2).2 hT
  rw [shareChangeSum_rowSegment]
  refine mul_pos (sub_pos.2 htt') ?_
  rw [← sign_eq_one_iff, sign_shareChangeSum_segment hG hγ hm ha hb ht]
  exact sign_pos h0

/-- **Rising segments.** If `Σ_p (b_p − a_p)/Γ̄(p) < 0` at the start of the segment, the solved
charge of every rule that reaches `R` strictly rises along it. Here `G` is productive, the charge is
positive, `m` are positive unnormalised shares and the rows `a`, `b` of `R` are positive; `Γ̄(p)` is
the solved charge through the production `p`. -/
theorem strictMonoOn_chargedLfp_segment (h0 : ∑ p : G.Production R, (b p - a p) /
      G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b 0)) R p < 0) {T : V}
    (hT : G.Reach T R) :
    StrictMonoOn (fun t => G.chargedLfp γ (rowSegment m R a b t) T) (Set.Icc 0 1) := by
  intro t ht t' ht' htt'
  have h1 := shareChange_one_rule hG hγ (isUnnormalizedShares_rowSegment hm ha hb ht)
    (isUnnormalizedShares_rowSegment hm ha hb ht') (R := R) fun T hT p => by
      rw [rowSegment_of_ne m hT, rowSegment_of_ne m hT]
  refine ((h1.2.1 ?_ T).2).2 hT
  rw [shareChangeSum_rowSegment]
  refine mul_neg_of_pos_of_neg (sub_pos.2 htt') ?_
  rw [← sign_eq_neg_one_iff, sign_shareChangeSum_segment hG hγ hm ha hb ht]
  exact sign_neg h0

/-- **Constant segments.** If `Σ_p (b_p − a_p)/Γ̄(p) = 0` at the start of the segment, no solved
charge moves along it. Here `G` is productive, the charge is positive, `m` are positive unnormalised
shares and the rows `a`, `b` of `R` are positive; `Γ̄(p)` is the solved charge through the
production `p`. -/
theorem chargedLfp_segment_eq (h0 : ∑ p : G.Production R, (b p - a p) /
      G.prodChargeFun γ (G.chargedLfp γ (rowSegment m R a b 0)) R p = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    G.chargedLfp γ (rowSegment m R a b t) = G.chargedLfp γ (rowSegment m R a b 0) := by
  have h1 := shareChange_one_rule hG hγ
    (isUnnormalizedShares_rowSegment hm ha hb (Set.left_mem_Icc.2 zero_le_one))
    (isUnnormalizedShares_rowSegment hm ha hb ht) (R := R) fun T hT p => by
      rw [rowSegment_of_ne m hT, rowSegment_of_ne m hT]
  refine h1.2.2 ?_
  rw [shareChangeSum_rowSegment, h0, mul_zero]

omit hG hγ hm ha hb in
/-- A rule that does not reach `R` keeps its solved charge along the segment. -/
theorem chargedLfp_segment_eq_of_not_reach {T : V} (hT : ¬ G.Reach T R) (t t' : ℝ) :
    G.chargedLfp γ (rowSegment m R a b t) T = G.chargedLfp γ (rowSegment m R a b t') T :=
  chargedLfp_congr_reach (fun _ _ _ => rfl) fun U hU p => by
    have hne : U ≠ R := fun e => hT (e ▸ hU)
    rw [rowSegment_of_ne m hne, rowSegment_of_ne m hne]

end Segment

/-- **Between its end values.** On a productive skeleton, at a positive charge, let `m₀` and `m₁` be
positive unnormalised shares that agree at every rule but `R`. At every point of the straight
segment between them the solved charge of EVERY rule lies between its values at the two ends. -/
theorem chargedLfp_segment_mem_Icc {m₀ m₁ : G.ProdFun} (hG : G.Productive)
    (hγ : G.IsPositiveCharge γ) (h₀ : G.IsUnnormalizedShares m₀) (h₁ : G.IsUnnormalizedShares m₁)
    {R : V} (hoff : ∀ T, T ≠ R → m₁ T = m₀ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (T : V) :
    G.chargedLfp γ (fun A p => (1 - t) * m₀ A p + t * m₁ A p) T ∈
      Set.Icc (min (G.chargedLfp γ m₀ T) (G.chargedLfp γ m₁ T))
        (max (G.chargedLfp γ m₀ T) (G.chargedLfp γ m₁ T)) := by
  classical
  have hseg : ∀ u : ℝ, rowSegment m₀ R (m₀ R) (m₁ R) u =
      fun A p => (1 - u) * m₀ A p + u * m₁ A p := fun u => by
    funext A p
    by_cases hA : A = R
    · subst hA; exact rowSegment_self _ _ _ _ _ _
    · rw [rowSegment_of_ne m₀ hA, hoff A hA]; ring
  have e0 : rowSegment m₀ R (m₀ R) (m₁ R) 0 = m₀ := by rw [hseg]; funext A p; ring
  have e1 : rowSegment m₀ R (m₀ R) (m₁ R) 1 = m₁ := by rw [hseg]; funext A p; ring
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  rw [← hseg]
  by_cases hT : G.Reach T R
  · rcases lt_trichotomy (∑ p : G.Production R, (m₁ R p - m₀ R p) /
      G.prodChargeFun γ (G.chargedLfp γ (rowSegment m₀ R (m₀ R) (m₁ R) 0)) R p) 0 with h | h | h
    · have hmono := (strictMonoOn_chargedLfp_segment hG hγ h₀ (h₀ R) (h₁ R) h hT).monotoneOn
      have a := hmono i0 ht ht.1
      have b := hmono ht i1 ht.2
      simp only [e0, e1] at a b
      exact ⟨(min_le_left _ _).trans a, b.trans (le_max_right _ _)⟩
    · rw [chargedLfp_segment_eq hG hγ h₀ (h₀ R) (h₁ R) h ht, e0]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have hanti := (strictAntiOn_chargedLfp_segment hG hγ h₀ (h₀ R) (h₁ R) h hT).antitoneOn
      have a := hanti i0 ht ht.1
      have b := hanti ht i1 ht.2
      simp only [e0, e1] at a b
      exact ⟨(min_le_right _ _).trans b, a.trans (le_max_left _ _)⟩
  · rw [chargedLfp_segment_eq_of_not_reach (γ := γ) hT t 0, e0]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-! ### Optimal shares over a product of sets of rows -/

section Product

variable (hG : G.Productive) (hγ : G.IsPositiveCharge γ) {K : ∀ R, Set (G.Production R → ℝ)}
  (hK : ∀ R, ∀ k ∈ K R, ∀ p, 0 < k p) (hm : m ∈ Set.univ.pi K)

/-- The sum `σ(R)` for a change of the row of `R` in the shares `m` to `k`: `Σ_p (k_p − m_p)/Γ̄(p)`,
with `Γ̄(p)` the solved charge through `p` at `m`. -/
theorem shareChangeSum_update [DecidableEq V] (R : V) (k : G.Production R → ℝ) :
    G.shareChangeSum γ m (Function.update m R k) R =
      ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  rw [shareChangeSum, Function.update_self]

include hG hγ hK hm

/-- **Shares that pass the test at every reachable rule are smallest.** If at every rule reachable
from `s` every allowed row `k` has `Σ_p (k_p − m_p)/Γ̄(p) ≤ 0`, then no shares of the product give a
smaller solved charge than `m` at any rule reachable from `s`. Here `G` is productive, the charge is
positive, the allowed rows of every rule are positive and `m` are allowed shares, a choice of one
allowed row at every rule. `Γ̄(p)` is the solved charge through `p` at `m`. -/
theorem chargedLfp_le_of_shareChangeSum_nonpos {s : V}
    (h : ∀ R, G.Reach s R → ∀ k ∈ K R,
      ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p ≤ 0)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m T ≤ G.chargedLfp γ m' T := by
  classical
  have hmp : G.IsUnnormalizedShares m := fun R => hK R _ (hm R trivial)
  let c : G.ProdFun := fun R => if G.Reach s R then m' R else m R
  have hc : G.IsUnnormalizedShares c := fun R p => by
    simp only [c]; split_ifs
    exacts [hK R _ (hm' R trivial) p, hmp R p]
  have h1 : G.chargedLfp γ m' T = G.chargedLfp γ c T :=
    chargedLfp_congr_reach (fun _ _ _ => rfl) fun R hR p => by
      simp only [c, if_pos (hT.trans hR)]
  rw [h1]
  refine le_chargedLfp_of_shareChangeSum_nonpos hG hγ hmp hc (fun R => ?_) T
  by_cases hR : G.Reach s R
  · have := h R hR _ (hm' R trivial)
    simpa only [shareChangeSum, c, if_pos hR] using this
  · exact (shareChangeSum_eq_zero_of_eq fun p => by simp only [c, if_neg hR]).le

/-- **Shares that pass the reverse test at every reachable rule are largest.** If at every rule
reachable from `s` every allowed row `k` has `Σ_p (k_p − m_p)/Γ̄(p) ≥ 0`, then no shares of the
product give a larger solved charge than `m` at any rule reachable from `s`. Here `G` is productive,
the charge is positive, the allowed rows of every rule are positive and `m` are allowed shares, a
choice of one allowed row at every rule. `Γ̄(p)` is the solved charge through `p` at `m`. -/
theorem le_chargedLfp_of_shareChangeSum_nonneg {s : V}
    (h : ∀ R, G.Reach s R → ∀ k ∈ K R,
      0 ≤ ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m' T ≤ G.chargedLfp γ m T := by
  classical
  have hmp : G.IsUnnormalizedShares m := fun R => hK R _ (hm R trivial)
  let c : G.ProdFun := fun R => if G.Reach s R then m' R else m R
  have hc : G.IsUnnormalizedShares c := fun R p => by
    simp only [c]; split_ifs
    exacts [hK R _ (hm' R trivial) p, hmp R p]
  have h1 : G.chargedLfp γ m' T = G.chargedLfp γ c T :=
    chargedLfp_congr_reach (fun _ _ _ => rfl) fun R hR p => by
      simp only [c, if_pos (hT.trans hR)]
  rw [h1]
  refine chargedLfp_le_of_shareChangeSum_nonneg hG hγ hmp hc (fun R => ?_) T
  by_cases hR : G.Reach s R
  · have := h R hR _ (hm' R trivial)
    simpa only [shareChangeSum, c, if_pos hR] using this
  · exact (shareChangeSum_eq_zero_of_eq fun p => by simp only [c, if_neg hR]).ge

/-- If changing the row of `R` to the allowed row `k` does not lower the solved charge of a rule
that reaches `R`, then `Σ_p (k_p − m_p)/Γ̄(p) ≤ 0`. Here `G` is productive, the charge is positive,
the allowed rows of every rule are positive and `m` are allowed shares, a choice of one allowed row
at every rule. `Γ̄(p)` is the solved charge through `p` at `m`. -/
theorem shareChangeSum_nonpos_of_le_update [DecidableEq V] {s R : V} (hR : G.Reach s R)
    {k : G.Production R → ℝ} (hk : k ∈ K R)
    (h : G.chargedLfp γ m s ≤ G.chargedLfp γ (Function.update m R k) s) :
    ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p ≤ 0 := by
  have hmp : G.IsUnnormalizedShares m := fun R => hK R _ (hm R trivial)
  have hu : G.IsUnnormalizedShares (Function.update m R k) := fun T p => by
    rcases eq_or_ne T R with rfl | hT
    · rw [Function.update_self]; exact hK _ k hk p
    · rw [Function.update_of_ne hT]; exact hmp T p
  rw [← shareChangeSum_update]
  by_contra hc
  exact absurd h (not_le.2 (((shareChange_one_rule hG hγ hmp hu (R := R)
    fun T hT p => by rw [Function.update_of_ne hT]).1 (not_le.1 hc) s).2.2 hR))

/-- If changing the row of `R` to the allowed row `k` does not raise the solved charge of a rule
that reaches `R`, then `Σ_p (k_p − m_p)/Γ̄(p) ≥ 0`. Here `G` is productive, the charge is positive,
the allowed rows of every rule are positive and `m` are allowed shares, a choice of one allowed row
at every rule. `Γ̄(p)` is the solved charge through `p` at `m`. -/
theorem shareChangeSum_nonneg_of_update_le [DecidableEq V] {s R : V} (hR : G.Reach s R)
    {k : G.Production R → ℝ} (hk : k ∈ K R)
    (h : G.chargedLfp γ (Function.update m R k) s ≤ G.chargedLfp γ m s) :
    0 ≤ ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  have hmp : G.IsUnnormalizedShares m := fun R => hK R _ (hm R trivial)
  have hu : G.IsUnnormalizedShares (Function.update m R k) := fun T p => by
    rcases eq_or_ne T R with rfl | hT
    · rw [Function.update_self]; exact hK _ k hk p
    · rw [Function.update_of_ne hT]; exact hmp T p
  rw [← shareChangeSum_update]
  by_contra hc
  exact absurd h (not_le.2 (((shareChange_one_rule hG hγ hmp hu (R := R)
    fun T hT p => by rw [Function.update_of_ne hT]).2.1 (not_le.1 hc) s).2.2 hR))

/-- **Best rule by rule is best (smallest).** Let every rule choose its row from its own set of
positive rows, and let `m` be such shares. If no allowed change of the row of ONE rule reachable
from `s` lowers the solved charge of `s`, then no allowed shares give a smaller solved charge at any
rule reachable from `s`. Here `G` is productive and the charge is positive. -/
theorem chargedLfp_le_of_forall_update_le [DecidableEq V] {s : V}
    (h : ∀ R, G.Reach s R → ∀ k ∈ K R,
      G.chargedLfp γ m s ≤ G.chargedLfp γ (Function.update m R k) s)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m T ≤ G.chargedLfp γ m' T :=
  chargedLfp_le_of_shareChangeSum_nonpos hG hγ hK hm (fun R hR k hk =>
    shareChangeSum_nonpos_of_le_update hG hγ hK hm hR hk (h R hR k hk)) hm' hT

/-- **Best rule by rule is best (largest).** If no allowed change of the row of ONE rule reachable
from `s` raises the solved charge of `s`, then no allowed shares give a larger solved charge at any
rule reachable from `s`. Here `G` is productive, the charge is positive, the allowed rows of every
rule are positive and `m` are allowed shares, a choice of one allowed row at every rule. -/
theorem le_chargedLfp_of_forall_le_update [DecidableEq V] {s : V}
    (h : ∀ R, G.Reach s R → ∀ k ∈ K R,
      G.chargedLfp γ (Function.update m R k) s ≤ G.chargedLfp γ m s)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m' T ≤ G.chargedLfp γ m T :=
  le_chargedLfp_of_shareChangeSum_nonneg hG hγ hK hm (fun R hR k hk =>
    shareChangeSum_nonneg_of_update_le hG hγ hK hm hR hk (h R hR k hk)) hm' hT

/-- **The test for the smallest solved charge.** Over a product of sets of positive rows, `m` makes
the solved charge of `s` smallest iff at every rule `R` reachable from `s` every allowed row `k` has
`Σ_p (k_p − m_p)/Γ̄(p) ≤ 0`, `Γ̄(p)` the solved charge through `p` at `m`. Here `G` is productive,
the charge is positive and `m` are allowed shares. -/
theorem forall_chargedLfp_le_iff_shareChangeSum_nonpos (s : V) :
    (∀ m' ∈ Set.univ.pi K, G.chargedLfp γ m s ≤ G.chargedLfp γ m' s) ↔
      ∀ R, G.Reach s R → ∀ k ∈ K R,
        ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p ≤ 0 := by
  classical
  exact ⟨fun h R hR k hk => shareChangeSum_nonpos_of_le_update hG hγ hK hm hR hk
      (h _ ((Set.update_mem_pi_iff_of_mem hm).2 fun _ => hk)),
    fun h m' hm' => chargedLfp_le_of_shareChangeSum_nonpos hG hγ hK hm h hm'
      CountFlow.UsedReaches.refl⟩

/-- **The test for the largest solved charge.** Over a product of sets of positive rows, `m` makes
the solved charge of `s` largest iff at every rule `R` reachable from `s` every allowed row `k` has
`Σ_p (k_p − m_p)/Γ̄(p) ≥ 0`, `Γ̄(p)` the solved charge through `p` at `m`. Here `G` is productive,
the charge is positive and `m` are allowed shares. -/
theorem forall_le_chargedLfp_iff_shareChangeSum_nonneg (s : V) :
    (∀ m' ∈ Set.univ.pi K, G.chargedLfp γ m' s ≤ G.chargedLfp γ m s) ↔
      ∀ R, G.Reach s R → ∀ k ∈ K R,
        0 ≤ ∑ p : G.Production R, (k p - m R p) / G.prodChargeFun γ (G.chargedLfp γ m) R p := by
  classical
  exact ⟨fun h R hR k hk => shareChangeSum_nonneg_of_update_le hG hγ hK hm hR hk
      (h _ ((Set.update_mem_pi_iff_of_mem hm).2 fun _ => hk)),
    fun h m' hm' => le_chargedLfp_of_shareChangeSum_nonneg hG hγ hK hm h hm'
      CountFlow.UsedReaches.refl⟩

/-! ### Convex sets of rows: local optima are global -/

omit hG hγ hK in
/-- What holds at the allowed shares near `m` holds at some point, other than the start, of the
segment from the row of `m` at `R` to any allowed row, if the sets of rows are convex. Here `m` are
allowed shares. -/
theorem eventually_rowSegment [DecidableEq V] (hconv : ∀ R, Convex ℝ (K R)) {R : V}
    {k : G.Production R → ℝ} (hk : k ∈ K R) {P : G.ProdFun → Prop}
    (hP : ∀ᶠ m' in nhdsWithin m (Set.univ.pi K), P m') :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, P (rowSegment m R (m R) k t) := by
  have h0 : rowSegment m R (m R) k 0 = m := by
    rw [rowSegment, show (fun p => (1 - 0) * m R p + 0 * k p) = m R from funext fun p => by ring,
      Function.update_eq_self]
  have hcont : Continuous (rowSegment m R (m R) k) := by
    unfold rowSegment
    exact continuous_const.update R (by fun_prop)
  have htend : Filter.Tendsto (rowSegment m R (m R) k) (nhdsWithin 0 (Set.Ioc 0 1))
      (nhdsWithin m (Set.univ.pi K)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hcont.tendsto 0
      rw [h0] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine (Set.update_mem_pi_iff_of_mem hm).2 fun _ => ?_
      exact hconv R (hm R trivial) hk (sub_nonneg.2 ht.2) ht.1.le (by ring)
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  obtain ⟨t, h1, h2⟩ := ((htend.eventually hP).and self_mem_nhdsWithin).exists
  exact ⟨t, h2, h1⟩

/-- **A local minimum over a product of convex sets of rows is global.** If near `m` no allowed
shares give a smaller solved charge at `s`, then no allowed shares give a smaller solved charge at
any rule reachable from `s`. Here `G` is productive, the charge is positive, the allowed rows of
every rule are positive and `m` are allowed shares, a choice of one allowed row at every rule. -/
theorem chargedLfp_le_of_isLocalMinOn (hconv : ∀ R, Convex ℝ (K R)) {s : V}
    (h : IsLocalMinOn (fun m' => G.chargedLfp γ m' s) (Set.univ.pi K) m)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m T ≤ G.chargedLfp γ m' T := by
  classical
  refine chargedLfp_le_of_shareChangeSum_nonpos hG hγ hK hm (fun R hR k hk => ?_) hm' hT
  obtain ⟨t, ht, h1⟩ := eventually_rowSegment hm hconv hk h
  have h2 := shareChangeSum_nonpos_of_le_update hG hγ hK hm hR
    (k := fun p => (1 - t) * m R p + t * k p)
    (hconv R (hm R trivial) hk (sub_nonneg.2 ht.2) ht.1.le (by ring)) h1
  have h3 : ∑ p : G.Production R, ((1 - t) * m R p + t * k p - m R p) /
      G.prodChargeFun γ (G.chargedLfp γ m) R p = t * ∑ p : G.Production R, (k p - m R p) /
        G.prodChargeFun γ (G.chargedLfp γ m) R p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h3] at h2
  exact nonpos_of_mul_nonpos_right h2 ht.1

/-- **A local maximum over a product of convex sets of rows is global.** If near `m` no allowed
shares give a larger solved charge at `s`, then no allowed shares give a larger solved charge at any
rule reachable from `s`. Here `G` is productive, the charge is positive, the allowed rows of every
rule are positive and `m` are allowed shares, a choice of one allowed row at every rule. -/
theorem le_chargedLfp_of_isLocalMaxOn (hconv : ∀ R, Convex ℝ (K R)) {s : V}
    (h : IsLocalMaxOn (fun m' => G.chargedLfp γ m' s) (Set.univ.pi K) m)
    {m' : G.ProdFun} (hm' : m' ∈ Set.univ.pi K) {T : V} (hT : G.Reach s T) :
    G.chargedLfp γ m' T ≤ G.chargedLfp γ m T := by
  classical
  refine le_chargedLfp_of_shareChangeSum_nonneg hG hγ hK hm (fun R hR k hk => ?_) hm' hT
  obtain ⟨t, ht, h1⟩ := eventually_rowSegment hm hconv hk h
  have h2 := shareChangeSum_nonneg_of_update_le hG hγ hK hm hR
    (k := fun p => (1 - t) * m R p + t * k p)
    (hconv R (hm R trivial) hk (sub_nonneg.2 ht.2) ht.1.le (by ring)) h1
  have h3 : ∑ p : G.Production R, ((1 - t) * m R p + t * k p - m R p) /
      G.prodChargeFun γ (G.chargedLfp γ m) R p = t * ∑ p : G.Production R, (k p - m R p) /
        G.prodChargeFun γ (G.chargedLfp γ m) R p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h3] at h2
  exact nonneg_of_mul_nonneg_right h2 ht.1

end Product

end Skeleton

end PricedGrammars
