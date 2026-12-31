/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Countable.Law

/-!
# The core-rule doubling: a skeleton and the laws on it

At a rule `o` of a countable skeleton `G`, the *core-rule doubling* `G^{o↺}` adjoins one
production `o → ⟨o⟩⟨o⟩` to the productions of `o` and leaves every other rule as it is. Given a
law `Q` on `G` and `t ∈ [0, 1]`, the *doubled law* is the law on the doubled skeleton giving the
new production `t` and each other production of `o` its probability under `Q` times `1 − t`, and
agreeing with `Q` at every other rule: a family of witness laws, read as they stand, showing which
coordinates of a law at a one-rule core rule set occur together. Its mean matrix is `M_Q` off the
row of `o`, and `(1 − t)M_Q(o, ·) + 2t·𝟙_o` on that row; so the taboo kernel at `o` equals that of
`Q` off the row of `o`, and `1 − t` times it on that row.

## Main definitions

* `CountableSkeleton.coreRuleDoubling` — the skeleton `G^{o↺}`.
* `CountableSkeleton.coreRuleDoublingRows`, `CountableSkeleton.ProperLaw.coreRuleDoublingLaw` —
  the rows of the doubled law, and the doubled law at `t ≤ 1`.

## Main results

* `CountableSkeleton.ProperLaw.coreRuleDoublingLaw_rows`,
  `CountableSkeleton.coreRuleDoublingRows_inl`, `CountableSkeleton.coreRuleDoublingRows_inr` — its
  rows.
* `CountableSkeleton.ProperLaw.meanMatrix_coreRuleDoublingLaw_of_ne`,
  `CountableSkeleton.ProperLaw.meanMatrix_coreRuleDoublingLaw_self` — its mean matrix: `M_Q` at
  every row `R ≠ o`, and `(1 − t)M_Q(o, S) + 2t·[S = o]` on the row of `o`.
* `CountableSkeleton.ProperLaw.taboo_meanMatrix_coreRuleDoublingLaw` — the taboo kernel at `o`
  of the doubled law is that of `Q` off the row of `o`, and `1 − t` times it on that row.

## Modeling decisions

* **The adjoined production.** The productions of `G^{o↺}` at `R` are `G.Production R ⊕
  PLift (R = o)`: the second summand has one element at `o` and none elsewhere, so no decidable
  equality enters the production types. Its reference multiset is `2·𝟙_o`.
* **`t ∈ [0, 1]` in `[0, ∞]`**, with `t ≤ 1` carried; `1 − t` is truncated subtraction, and
  `(1 − t) + t = 1` under `t ≤ 1` makes the row at `o` a probability row.
* **A law on another skeleton.** The doubled law is a law of `G^{o↺}` with the stated rows, read
  as a law; nothing here prices it or installs it on `G`.

## Scope

* The block coordinates (first-return series, block series, unfinished mass at `{o}`) of the
  doubled law are not computed here beyond the kernel identities above; those are statements
  about this object.

## Tags

countable skeleton, core rule, first return, doubling, taboo kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The core-rule doubling** `G^{o↺}` of `G` at a rule `o`: `G` with the production
`o → ⟨o⟩⟨o⟩` adjoined at `o`. -/
def coreRuleDoubling (o : V) : CountableSkeleton V where
  Production R := G.Production R ⊕ PLift (R = o)
  countable R := by
    have := G.countable R
    infer_instance
  nonempty R := ⟨Sum.inl (G.nonempty R).some⟩
  mult R x := Sum.elim (G.mult R) (fun _ => Finsupp.single o 2) x

variable {G}

@[simp]
theorem coreRuleDoubling_mult_inl (o R : V) (p : G.Production R) :
    (G.coreRuleDoubling o).mult R (Sum.inl p) = G.mult R p := rfl

@[simp]
theorem coreRuleDoubling_mult_inr (o R : V) (h : PLift (R = o)) :
    (G.coreRuleDoubling o).mult R (Sum.inr h) = Finsupp.single o 2 := rfl

/-- A sum over the productions of `G^{o↺}` at `R` splits into the productions of `G` and the
adjoined one. -/
theorem tsum_coreRuleDoubling (o R : V) (f : (G.coreRuleDoubling o).Production R → ℝ≥0∞) :
    ∑' x, f x = ∑' p, f (Sum.inl p) + ∑' h : PLift (R = o), f (Sum.inr h) :=
  Summable.tsum_sum (f := (f : G.Production R ⊕ PLift (R = o) → ℝ≥0∞)) ENNReal.summable
    ENNReal.summable

/-- At `o` a sum over the productions of `G^{o↺}` is the sum over those of `G` plus the value at
the adjoined production. -/
theorem tsum_coreRuleDoubling_self (o : V) (f : (G.coreRuleDoubling o).Production o → ℝ≥0∞) :
    ∑' x, f x = ∑' p, f (Sum.inl p) + f (Sum.inr ⟨rfl⟩) := by
  rw [tsum_coreRuleDoubling]
  congr 1
  exact tsum_eq_single _ fun b hb => absurd (Subsingleton.elim b _) hb

/-- At a rule other than `o` the productions of `G^{o↺}` are those of `G`. -/
theorem tsum_coreRuleDoubling_of_ne {R o : V} (h : R ≠ o)
    (f : (G.coreRuleDoubling o).Production R → ℝ≥0∞) : ∑' x, f x = ∑' p, f (Sum.inl p) := by
  have : IsEmpty (PLift (R = o)) := ⟨fun x => h x.down⟩
  rw [tsum_coreRuleDoubling]
  convert add_zero _
  exact tsum_empty

open Classical in
/-- **The rows of the doubled law**: `t` on the new production, `Q(p|o)` times `1 − t` on each other
production `p` of `o`, `Q(p|R)` at every other rule. The subtraction is truncated: at `t ≥ 1` the
other productions of `o` get `0`. -/
def coreRuleDoublingRows (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (t : ℝ≥0∞) :
    ∀ R, (G.coreRuleDoubling o).Production R → ℝ≥0∞
  | R, Sum.inl p => (if R = o then 1 - t else 1) * Q R p
  | _, Sum.inr _ => t

open Classical in
/-- **The doubled rows on a production of `G`**: the core-rule doubling at a rule `o`, with the
value `t` on the adjoined production, gives a production `p` of a rule `R` the row `Q(p|R)` of the
row function `Q`, times `1 − t` at `R = o`. -/
@[simp]
theorem coreRuleDoublingRows_inl (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (t : ℝ≥0∞) (R : V)
    (p : G.Production R) :
    G.coreRuleDoublingRows Q o t R (Sum.inl p) = (if R = o then 1 - t else 1) * Q R p := rfl

/-- **The doubled rows on the adjoined production** `o → ⟨o⟩⟨o⟩` of the doubled rule `o` take the
value `t` the doubling is formed with. -/
@[simp]
theorem coreRuleDoublingRows_inr (Q : ∀ R, G.Production R → ℝ≥0∞) (o : V) (t : ℝ≥0∞) (R : V)
    (h : PLift (R = o)) : G.coreRuleDoublingRows Q o t R (Sum.inr h) = t := rfl

/-- **The doubled law** at `t ≤ 1`: the law on the doubled skeleton giving the new production
`o → ⟨o⟩⟨o⟩` probability `t` and each other production of `o` its probability under `Q` times
`1 − t`, and agreeing with `Q` at every other rule. -/
def ProperLaw.coreRuleDoublingLaw (Q : G.ProperLaw) (o : V) {t : ℝ≥0∞} (ht : t ≤ 1) :
    (G.coreRuleDoubling o).ProperLaw where
  productionLaw R := ⟨G.coreRuleDoublingRows Q.rows o t R, ENNReal.summable.hasSum_iff.mpr (by
      classical
      by_cases h : R = o
      · subst h
        rw [tsum_coreRuleDoubling_self]
        simp only [coreRuleDoublingRows_inl, coreRuleDoublingRows_inr, ENNReal.tsum_mul_left,
          Q.tsum_rows, mul_one]
        exact tsub_add_cancel_of_le ht
      · rw [tsum_coreRuleDoubling_of_ne h]
        simp only [coreRuleDoublingRows_inl, ENNReal.tsum_mul_left, Q.tsum_rows, if_neg h,
          mul_one])⟩

variable {Q : G.ProperLaw} {o : V} {t : ℝ≥0∞}

/-- **The rows of the doubled law** at `t ≤ 1` are the doubled rows
`CountableSkeleton.coreRuleDoublingRows` of the rows of `Q`. -/
@[simp]
theorem ProperLaw.coreRuleDoublingLaw_rows (ht : t ≤ 1) :
    (Q.coreRuleDoublingLaw o ht).rows = G.coreRuleDoublingRows Q.rows o t := rfl

/-- **Off the row of `o` the doubled law has the mean matrix of `Q`.** -/
theorem ProperLaw.meanMatrix_coreRuleDoublingLaw_of_ne (ht : t ≤ 1) {R : V} (hR : R ≠ o)
    (S : V) :
    (G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht).rows R S =
      G.meanMatrix Q.rows R S := by
  classical
  rw [meanMatrix_apply, tsum_coreRuleDoubling_of_ne hR, meanMatrix_apply]
  refine tsum_congr fun p => ?_
  rw [coreRuleDoublingLaw_rows, coreRuleDoublingRows_inl, if_neg hR, one_mul,
    coreRuleDoubling_mult_inl]

open Classical in
/-- **On the row of `o` the doubled law has mean matrix `(1 − t)M_Q(o, S) + 2t·[S = o]`.** -/
theorem ProperLaw.meanMatrix_coreRuleDoublingLaw_self (ht : t ≤ 1) (S : V) :
    (G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht).rows o S =
      (1 - t) * G.meanMatrix Q.rows o S + 2 * t * (if S = o then 1 else 0) := by
  rw [meanMatrix_apply, tsum_coreRuleDoubling_self, meanMatrix_apply,
    ← ENNReal.tsum_mul_left]
  congr 1
  · refine tsum_congr fun p => ?_
    rw [coreRuleDoublingLaw_rows, coreRuleDoublingRows_inl, if_pos rfl, coreRuleDoubling_mult_inl,
      mul_assoc]
  · rw [coreRuleDoublingLaw_rows, coreRuleDoublingRows_inr, coreRuleDoubling_mult_inr,
      Finsupp.single_apply]
    by_cases h : S = o
    · subst h
      simp [mul_comm]
    · simp [Ne.symm h, h]

open Classical in
/-- **The taboo kernel at `o` of the doubled law** is that of `Q` off the row of `o`, and `1 − t`
times it on the row of `o`. -/
theorem ProperLaw.taboo_meanMatrix_coreRuleDoublingLaw (ht : t ≤ 1) (R S : V) :
    NonnegKernel.taboo ((G.coreRuleDoubling o).meanMatrix (Q.coreRuleDoublingLaw o ht).rows) {o}
        R S =
      (if R = o then 1 - t else 1) * NonnegKernel.taboo (G.meanMatrix Q.rows) {o} R S := by
  by_cases hS : S = o
  · subst hS
    rw [NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton S),
      NonnegKernel.taboo_apply_of_mem _ (Set.mem_singleton S), mul_zero]
  · rw [NonnegKernel.taboo_apply_of_notMem _ (by simpa using hS),
      NonnegKernel.taboo_apply_of_notMem _ (by simpa using hS)]
    by_cases hR : R = o
    · subst hR
      rw [meanMatrix_coreRuleDoublingLaw_self ht, if_neg hS, mul_zero, add_zero, if_pos rfl]
    · rw [meanMatrix_coreRuleDoublingLaw_of_ne ht hR, if_neg hR, one_mul]

end CountableSkeleton

end PricedGrammars

end
