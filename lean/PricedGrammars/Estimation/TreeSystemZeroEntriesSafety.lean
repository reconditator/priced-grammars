/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.TreeSystemZeroEntries
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak
import PricedGrammars.Pricing.ChargedCertificate

/-!
# Which conditioned laws are safe, at a proper law with zero entries

On a finite skeleton `G`, not assumed productive, let `Q` be a proper law whose entries may be
zero and `q` a fixed point of its tree system in `[0,1]^V`. The conditioned law
`Q_fx(p|R) = Q(p|R) Π_S q_S ^ c_p(S) / q_R` lives on the rules with `q_R > 0`, with the productions
it charges. It is proper and strictly positive there, and, when no component of the support
skeleton of `Q` is single-reference, it is safe exactly when every component of block radius at
least one is a member of the family of `q` that reaches no other member, or reaches a member. The
*family of `q`* is the set of supercritical components on which `q < 1`, and a law is *safe* when it
is proper, strictly positive and subcritical.

## Main definitions

* `Skeleton.IsTreeFixedPoint.conditionedSkeleton`, `Skeleton.IsTreeFixedPoint.conditionedLaw` —
  the rules where the fixed point is positive with the productions of positive conditioned
  probability, and the conditioned law on them.

## Main results

* `Skeleton.treeSystem_fixedPoints_of_isProperLaw` — the whole statement at a proper law: finitely
  many fixed points iff no component is single-reference, every value on a single-reference
  component, the bijection with the dead families, and the safety of the conditioned laws.
* `Skeleton.conditionedLaw_isSafeLaw_iff` — the conditioned law is proper and strictly positive,
  and its safety criterion, without single-reference components.
* `Skeleton.IsTreeFixedPoint.conditionedLaw_isProperLaw`,
  `Skeleton.IsTreeFixedPoint.conditionedLaw_isPositiveLaw` — the first two at every proper law.
* `Skeleton.IsTreeFixedPoint.pos_of_mult_ne_zero` — a production kept by the conditioned skeleton
  references only rules where the fixed point is positive.
* `Skeleton.NoSingleReference.isSubcriticalLaw_iff` — the subcriticality criterion for the
  conditioned rows on all rules, at a proper strictly positive law without single-reference
  components.

## Modeling decisions

* The conditioned skeleton keeps the productions with `Q_fx(p|R) > 0`: those of positive
  probability all of whose references have a positive value. No reference is lost by restricting
  to the rules with `q > 0` (`Skeleton.IsTreeFixedPoint.pos_of_mult_ne_zero`).
* Safe is `Skeleton.IsSafeLaw`: proper, strictly positive and subcritical. Where `q` vanishes at
  every rule the conditioned skeleton has no rule and the conditioned law is safe
  (`Skeleton.IsTreeFixedPoint.conditionedLaw_isSafeLaw_of_eq_zero`).
* The criterion reads the block radii of `Q`, `Skeleton.componentRadius`; these are the block radii
  of the law on its support skeleton (`Skeleton.componentRadius_supportLaw`).
* The productions through a rule of value zero are dropped, so the strongly connected classes of
  the conditioned mean matrix are not assumed to be whole components; the criterion is proved class
  by class.

## Scope

Finite skeletons and proper laws. With a single-reference component the conditioned law is shown
proper and strictly positive (`Skeleton.IsTreeFixedPoint.conditionedLaw_isProperLaw`,
`Skeleton.IsTreeFixedPoint.conditionedLaw_isPositiveLaw`), and its safety is not treated here.

## Implementation notes

The defect odds `(1 - q_S) / q_S` are the weight vector of a leak certificate on each class that
contains a rule of value below one. If no row of such a class leaks, the class is a whole component
and that component is single-reference.

## Tags

tree system, fixed point, conditioned law, safe law, dead family, single-reference component
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### The conditioned rows and the conditioned skeleton -/

section Conditioned

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} {q : V → ℝ}

theorem treeConditionedRows_nonneg (hQ : G.IsProperLaw Q) (hq : IsTreeFixedPoint G Q q) (R : V)
    (p : G.Production R) : 0 ≤ treeConditionedRows G Q q R p :=
  div_nonneg (mul_nonneg (hQ.1 R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hq.1 S).1 _))
    (hq.1 R).1

/-- At a fixed point of the tree system, the conditioned row of a rule of positive value sums to
one. -/
theorem sum_treeConditionedRows (hq : IsTreeFixedPoint G Q q) {R : V} (hR : 0 < q R) :
    ∑ p, treeConditionedRows G Q q R p = 1 := by
  have hfix : q R = ∑ p : G.Production R, Q R p * ∏ S, q S ^ G.mult R p S := by
    have := congrFun hq.2 R
    rw [generatingMap_apply] at this
    exact this.symm
  simp only [treeConditionedRows]
  rw [← Finset.sum_div, ← hfix]
  exact div_self hR.ne'

/-- **The conditioned skeleton of a fixed point** of the tree system of a proper law: the rules
where the fixed point is positive, and at each the productions of positive conditioned probability,
with their references to those rules and their surcharges.
-/
noncomputable def IsTreeFixedPoint.conditionedSkeleton (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) : Skeleton {R : V // 0 < q R} where
  Production R := {p : G.Production R.1 // 0 < treeConditionedRows G Q q R.1 p}
  eFin _ := Fintype.ofFinite _
  nonempty R := by
    have h : 0 < ∑ p, treeConditionedRows G Q q R.1 p := by
      rw [sum_treeConditionedRows hq R.2]; exact one_pos
    obtain ⟨p, -, hp⟩ := (Finset.sum_pos_iff_of_nonneg
      fun p _ => treeConditionedRows_nonneg hQ hq R.1 p).1 h
    exact ⟨⟨p, hp⟩⟩
  mult R p S := G.mult R.1 p.1 S.1
  cost R p := G.cost R.1 p.1
  cost_nonneg R p := G.cost_nonneg R.1 p.1

/-- **The conditioned law** `Q_fx(p|R) = Q(p|R) Π_S q_S ^ c_p(S) / q_R` of a fixed point `q` of the
tree system of a proper law `Q`, on its conditioned skeleton. -/
noncomputable def IsTreeFixedPoint.conditionedLaw (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) : (hq.conditionedSkeleton hQ).ProdFun :=
  fun R p => treeConditionedRows G Q q R.1 p.1

/-- At a fixed point of the tree system of a proper law, a production of positive conditioned
probability has positive probability, sits at a rule of positive value and references only rules of
positive value. -/
theorem pos_of_treeConditionedRows_pos (hQ : G.IsProperLaw Q) (hq : IsTreeFixedPoint G Q q)
    {R : V} {p : G.Production R} (h : 0 < treeConditionedRows G Q q R p) :
    0 < Q R p ∧ 0 < q R ∧ ∀ S, G.mult R p S ≠ 0 → 0 < q S := by
  have hR : q R ≠ 0 := fun h0 => by simp [treeConditionedRows, h0] at h
  have hnum : Q R p * ∏ S, q S ^ G.mult R p S ≠ 0 := fun h0 => by
    simp [treeConditionedRows, h0] at h
  refine ⟨lt_of_le_of_ne (hQ.1 R p) (left_ne_zero_of_mul hnum).symm,
    lt_of_le_of_ne (hq.1 R).1 hR.symm, fun S hS => lt_of_le_of_ne (hq.1 S).1 fun h0 => ?_⟩
  refine right_ne_zero_of_mul hnum (Finset.prod_eq_zero (Finset.mem_univ S) ?_)
  rw [← h0, zero_pow hS]

/-- **No reference is lost**: at a fixed point of the tree system of a proper law, a production of
the conditioned skeleton references, in `G`, only rules where the fixed point is positive. -/
theorem IsTreeFixedPoint.pos_of_mult_ne_zero (hQ : G.IsProperLaw Q) (hq : IsTreeFixedPoint G Q q)
    (R : {R : V // 0 < q R}) (p : (hq.conditionedSkeleton hQ).Production R) {S : V}
    (hS : G.mult R.1 p.1 S ≠ 0) : 0 < q S :=
  (pos_of_treeConditionedRows_pos hQ hq p.2).2.2 S hS

/-- At a fixed point of the tree system of a proper law, a sum over the productions of the
conditioned skeleton is the sum over all productions of the rule, for a summand that vanishes where
the conditioned row does. -/
theorem IsTreeFixedPoint.sum_conditionedSkeleton (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) (R : {R : V // 0 < q R}) (f : G.Production R.1 → ℝ)
    (hf : ∀ p, treeConditionedRows G Q q R.1 p = 0 → f p = 0) :
    ∑ p : (hq.conditionedSkeleton hQ).Production R, f p.1 = ∑ p, f p := by
  classical
  refine (Finset.sum_subtype (Finset.univ.filter fun p => 0 < treeConditionedRows G Q q R.1 p)
    (fun p => by simp) f).symm.trans
    (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => hf p ?_)
  exact le_antisymm (not_lt.1 (by simpa using hp)) (treeConditionedRows_nonneg hQ hq R.1 p)

/-- The conditioned law of a fixed point of the tree system is strictly positive, at every proper
law. -/
theorem IsTreeFixedPoint.conditionedLaw_isPositiveLaw (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) :
    (hq.conditionedSkeleton hQ).IsPositiveLaw (hq.conditionedLaw hQ) := fun _ p => p.2

/-- The conditioned law of a fixed point of the tree system is proper, at every proper law. -/
theorem IsTreeFixedPoint.conditionedLaw_isProperLaw (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) :
    (hq.conditionedSkeleton hQ).IsProperLaw (hq.conditionedLaw hQ) :=
  ⟨fun _ p => p.2.le, fun R =>
    (hq.sum_conditionedSkeleton hQ R _ fun _ h => h).trans (sum_treeConditionedRows hq R.2)⟩

/-- At a fixed point of the tree system of a proper law, the mean matrix of the conditioned law is
the block of the mean matrix of the conditioned rows on the rules of positive value. -/
theorem IsTreeFixedPoint.meanMatrix_conditionedLaw (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) (R S : {R : V // 0 < q R}) :
    (hq.conditionedSkeleton hQ).meanMatrix (hq.conditionedLaw hQ) R S =
      G.meanMatrix (treeConditionedRows G Q q) R.1 S.1 :=
  hq.sum_conditionedSkeleton hQ R
    (fun p => treeConditionedRows G Q q R.1 p * (G.mult R.1 p S.1 : ℝ))
    fun p hp => by simp only [hp, zero_mul]

theorem meanMatrix_treeConditionedRows_nonneg (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) (i j : V) :
    0 ≤ G.meanMatrix (treeConditionedRows G Q q) i j :=
  G.meanMatrix_nonneg (treeConditionedRows_nonneg hQ hq) i j

/-- At a fixed point of the tree system of a proper law, a positive entry of the conditioned mean
matrix joins two rules of positive value. -/
theorem pos_of_meanMatrix_treeConditionedRows_pos (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) {i j : V}
    (h : 0 < G.meanMatrix (treeConditionedRows G Q q) i j) : 0 < q i ∧ 0 < q j := by
  obtain ⟨p, hp, hm⟩ := (meanMatrix_pos_iff G (treeConditionedRows_nonneg hQ hq) i j).1 h
  have := pos_of_treeConditionedRows_pos hQ hq hp
  exact ⟨this.2.1, this.2.2 j hm⟩

variable [DecidableEq V]

/-- **The conditioned law is subcritical iff the conditioned rows on all rules are**: the rows at
the rules of value zero vanish, and so do the columns. Here the law and the rows are conditioned at
a fixed point of the tree system of a proper law. -/
theorem IsTreeFixedPoint.isSubcriticalLaw_conditionedLaw_iff (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) :
    (hq.conditionedSkeleton hQ).IsSubcriticalLaw (hq.conditionedLaw hQ) ↔
      G.IsSubcriticalLaw (treeConditionedRows G Q q) := by
  unfold IsSubcriticalLaw
  rw [← Matrix.realRadius_lt_one_iff, ← Matrix.realRadius_lt_one_iff]
  set N := G.meanMatrix (treeConditionedRows G Q q) with hN
  set M' := (hq.conditionedSkeleton hQ).meanMatrix (hq.conditionedLaw hQ) with hM'
  let C : Finset V := Finset.univ.filter fun R => 0 < q R
  let e : C ≃ (Finset.univ : Finset {R : V // 0 < q R}) :=
    (Equiv.subtypeEquivRight fun R => by simp [C]).trans
      (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _).symm
  have h1 : Matrix.componentRadius M' Finset.univ = Matrix.componentRadius N C :=
    Matrix.componentRadius_eq_of_equiv N M' C Finset.univ e fun i j =>
      hq.meanMatrix_conditionedLaw hQ _ _
  have h2 : N.blockOn (C : Set V) = N := by
    ext i j
    simp only [Matrix.blockOn, Matrix.of_apply]
    split_ifs with h
    · rfl
    · by_contra hne
      have := pos_of_meanMatrix_treeConditionedRows_pos hQ hq
        (lt_of_le_of_ne (meanMatrix_treeConditionedRows_nonneg hQ hq i j) hne)
      exact h (by simpa [C] using this)
  rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq, Finset.coe_univ, Matrix.blockOn_univ,
    h2] at h1
  rw [h1]

/-- Where a fixed point of the tree system of a proper law vanishes at every rule, the conditioned
skeleton has no rule and the conditioned law is safe. -/
theorem IsTreeFixedPoint.conditionedLaw_isSafeLaw_of_eq_zero (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) (h0 : ∀ R, q R = 0) :
    (hq.conditionedSkeleton hQ).IsSafeLaw (hq.conditionedLaw hQ) := by
  have : IsEmpty {R : V // 0 < q R} := ⟨fun R => R.2.ne' (h0 R.1)⟩
  exact ⟨hq.conditionedLaw_isProperLaw hQ, hq.conditionedLaw_isPositiveLaw hQ,
    isSubcriticalLaw_of_isEmpty _ _⟩

end Conditioned

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} {q : V → ℝ}

omit [DecidableEq V] in
/-- **The slack of a production**: with `u_S = (1 - q_S) / q_S` and `P = Π_S q_S ^ c_S` at numbers
of references `c_S`, `P (1 + Σ c u) ≤ 1` for `q ∈ [0,1]^V`, strictly when the production has two
references of value below one, or one of value zero. -/
theorem prod_slack_of_nonneg (hq : ∀ S, 0 ≤ q S ∧ q S ≤ 1) (c : V → ℕ) :
    0 ≤ 1 - (∏ S, q S ^ c S) - (∏ S, q S ^ c S) * ∑ S, (c S : ℝ) * defectOdds q S ∧
    ((2 ≤ ∑ S ∈ Finset.univ.filter (fun S => q S < 1), c S) ∨ (∃ S, c S ≠ 0 ∧ q S = 0) →
      0 < 1 - (∏ S, q S ^ c S) - (∏ S, q S ^ c S) * ∑ S, (c S : ℝ) * defectOdds q S) := by
  classical
  by_cases h0 : ∃ S, c S ≠ 0 ∧ q S = 0
  · obtain ⟨S, hS, hS0⟩ := h0
    have hP : ∏ S, q S ^ c S = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ S) (by rw [hS0, zero_pow hS])
    rw [hP]
    norm_num
  · push Not at h0
    -- replace the values at the rules not referenced by one
    let q' : V → ℝ := fun S => if c S = 0 then 1 else q S
    have hq0 : ∀ S, 0 < q' S := fun S => by
      by_cases h : c S = 0
      · simp [q', h]
      · simpa [q', h] using lt_of_le_of_ne (hq S).1 (h0 S h).symm
    have hq1 : ∀ S, q' S ≤ 1 := fun S => by
      by_cases h : c S = 0
      · simp [q', h]
      · simpa [q', h] using (hq S).2
    have e1 : ∏ S, q' S ^ c S = ∏ S, q S ^ c S := Finset.prod_congr rfl fun S _ => by
      by_cases h : c S = 0 <;> simp [q', h]
    have e2 : ∑ S, (c S : ℝ) * defectOdds q' S = ∑ S, (c S : ℝ) * defectOdds q S :=
      Finset.sum_congr rfl fun S _ => by
        by_cases h : c S = 0 <;> simp [q', h, defectOdds]
    have e3 : ∑ S ∈ Finset.univ.filter (fun S => q' S < 1), c S =
        ∑ S ∈ Finset.univ.filter (fun S => q S < 1), c S := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h : c S = 0 <;> simp [q', h]
    have h := prod_slack hq0 hq1 c
    rw [e1, e2, e3] at h
    exact ⟨h.1, fun hc => h.2 (hc.resolve_right fun ⟨S, hS, hS0⟩ => h0 S hS hS0)⟩

omit [Fintype V] [DecidableEq V] in
theorem defectOdds_nonneg_of_nonneg (hq : ∀ S, 0 ≤ q S ∧ q S ≤ 1) (S : V) :
    0 ≤ defectOdds q S :=
  div_nonneg (sub_nonneg.2 (hq S).2) (hq S).1

omit [DecidableEq V] in
/-- **The slack of a row**: at a fixed point `q` of the tree system and a rule of positive value,
the conditioned mean of the defect odds is at most the defect odds of the rule, strictly when a
production has two references of value below one, or one of value zero. Here `Q` is proper and
strictly positive. -/
theorem row_slack_of_pos (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hq : IsTreeFixedPoint G Q q) {R : V} (hR : 0 < q R) :
    0 ≤ defectOdds q R -
        ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S ∧
    ((∃ p : G.Production R,
        2 ≤ ∑ S ∈ Finset.univ.filter (fun S => q S < 1), G.mult R p S ∨
          ∃ S, G.mult R p S ≠ 0 ∧ q S = 0) →
      0 < defectOdds q R -
        ∑ S, G.meanMatrix (treeConditionedRows G Q q) R S * defectOdds q S) := by
  rw [row_slack_eq hQ hq R]
  have hnn : ∀ p ∈ (Finset.univ : Finset (G.Production R)), 0 ≤ Q R p / q R *
      (1 - (∏ S, q S ^ G.mult R p S) - (∏ S, q S ^ G.mult R p S) *
        ∑ S, (G.mult R p S : ℝ) * defectOdds q S) := fun p _ =>
    mul_nonneg (div_nonneg (hpos R p).le hR.le) (prod_slack_of_nonneg hq.1 _).1
  exact ⟨Finset.sum_nonneg hnn, fun ⟨p, hp⟩ => Finset.sum_pos' hnn
    ⟨p, Finset.mem_univ _,
      mul_pos (div_pos (hpos R p) hR) ((prod_slack_of_nonneg hq.1 _).2 hp)⟩⟩

/-- At a fixed point of the tree system of a proper law, a path of the conditioned mean matrix is a
path of references. -/
theorem reach_of_reachable_treeConditionedRows (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) {i j : V}
    (h : Matrix.Reachable (G.meanMatrix (treeConditionedRows G Q q)) i j) :
    Condensation.ReachByStep G i j :=
  Condensation.reach_of_reaches_le_meanMatrix G (treeConditionedRows_nonneg hQ hq)
    (meanMatrix_treeConditionedRows_nonneg hQ hq) (fun _ _ => le_rfl) h

/-- At a fixed point of the tree system of a proper law, a path of the conditioned mean matrix
starts at a rule of positive value. -/
theorem pos_of_reachable_treeConditionedRows (hQ : G.IsProperLaw Q)
    (hq : IsTreeFixedPoint G Q q) {i j : V}
    (h : Matrix.Reachable (G.meanMatrix (treeConditionedRows G Q q)) i j) : 0 < q i := by
  obtain ⟨k, hk, hkpos⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_contra hi
  have hrow : ∀ m, G.meanMatrix (treeConditionedRows G Q q) i m = 0 := fun m => by
    by_contra hne
    exact hi (pos_of_meanMatrix_treeConditionedRows_pos hQ hq
      (lt_of_le_of_ne (meanMatrix_treeConditionedRows_nonneg hQ hq i m) (Ne.symm hne))).1
  rw [pow_succ', Matrix.mul_apply] at hkpos
  simp [hrow] at hkpos

/-! ### Safety without single-reference components, at a strictly positive law -/

namespace NoSingleReference

/-- **The strict row.** At a fixed point `q` of the tree system, on a class of the conditioned mean
matrix that contains a rule of value below one, some row keeps strictly less than its defect odds
inside the class; otherwise the class would be a whole component, and a single-reference one. Here
`Q` is proper and strictly positive and no component is single-reference. -/
theorem exists_strict_row (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) {R0 : V}
    (hR0 : R0 ∈ C) (hlt : q R0 < 1) :
    ∃ a ∈ C, 0 < defectOdds q a -
      ∑ S ∈ C, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S := by
  classical
  by_contra hno
  push Not at hno
  have hC0 : ∀ a ∈ C, 0 < q a := fun a ha =>
    pos_of_reachable_treeConditionedRows hQ hq (hC.connected a ha a ha)
  have hu0 := defectOdds_nonneg_of_nonneg hq.1
  have hNnn := meanMatrix_treeConditionedRows_nonneg hQ hq
  have hsplit : ∀ a, ∑ S, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S =
      ∑ S ∈ C, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S +
      ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S := fun a =>
    (Finset.sum_add_sum_compl C _).symm
  have hout : ∀ a, 0 ≤ ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S *
      defectOdds q S := fun a => Finset.sum_nonneg fun S _ => mul_nonneg (hNnn a S) (hu0 S)
  have hX : ∀ a ∈ C, defectOdds q a -
      ∑ S, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S = 0 ∧
      ∑ S ∈ Cᶜ, G.meanMatrix (treeConditionedRows G Q q) a S * defectOdds q S = 0 := by
    intro a ha
    have h1 := (row_slack_of_pos hQ hpos hq (hC0 a ha)).1
    have h2 := hno a ha
    have h3 := hsplit a
    have h4 := hout a
    constructor <;> linarith
  -- no reference of value zero, at most one of value below one
  have X0 : ∀ a ∈ C, ∀ (p : G.Production a) S, G.mult a p S ≠ 0 → 0 < q S := by
    intro a ha p S hS
    by_contra hcon
    have h0 : q S = 0 := le_antisymm (not_lt.1 hcon) (hq.1 S).1
    have := (row_slack_of_pos hQ hpos hq (hC0 a ha)).2 ⟨p, Or.inr ⟨S, hS, h0⟩⟩
    linarith [(hX a ha).1]
  have X1 : ∀ a ∈ C, ∀ p : G.Production a,
      ∑ S ∈ Finset.univ.filter (fun S => q S < 1), G.mult a p S ≤ 1 := by
    intro a ha p
    by_contra hcon
    push Not at hcon
    have := (row_slack_of_pos hQ hpos hq (hC0 a ha)).2 ⟨p, Or.inl hcon⟩
    linarith [(hX a ha).1]
  -- a reference leaving the class has value one
  have X2 : ∀ a ∈ C, ∀ p : G.Production a, ∀ S, G.mult a p S ≠ 0 → S ∉ C →
      q S = 1 := by
    intro a ha p S hS hSC
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun S _ => mul_nonneg (hNnn a S) (hu0 S))).1 (hX a ha).2 S (by simpa using hSC)
    have hrow : 0 < treeConditionedRows G Q q a p :=
      div_pos (mul_pos (hpos a p) (Finset.prod_pos fun T _ => by
        by_cases hT : G.mult a p T = 0
        · simp [hT]
        · exact pow_pos (X0 a ha p T hT) _)) (hC0 a ha)
    have hent := (meanMatrix_pos_iff G (treeConditionedRows_nonneg hQ hq) a S).2 ⟨p, hrow, hS⟩
    have hu : (1 - q S) / q S = 0 := (mul_eq_zero.1 hterm).resolve_left hent.ne'
    rcases div_eq_zero_iff.1 hu with h | h
    · linarith
    · exact absurd h (X0 a ha p S hS).ne'
  -- the class is the whole component of `R0`
  have hqD : ∀ S ∈ Condensation.component G R0, q S < 1 := fun S hS =>
    lt_one_of_mem_component_of_lt_one hQ hpos hq hlt hS
  have hCD : C = Condensation.component G R0 := by
    ext T
    constructor
    · intro hT
      exact (Condensation.mem_component_iff G R0 T).2 (Or.inr
        ⟨reach_of_reachable_treeConditionedRows hQ hq (hC.connected R0 hR0 T hT),
          reach_of_reachable_treeConditionedRows hQ hq (hC.connected T hT R0 hR0)⟩)
    · intro hT
      by_contra hTC
      have hreach : Condensation.ReachByStep G R0 T := by
        rcases eq_or_reach_of_mem_component hT with h | h
        · exact absurd (h ▸ hR0) hTC
        · exact h
      obtain ⟨a, ha, p, b, hbC, hab, hb⟩ := exists_exit_reach hreach hR0 hTC
      have hb1 := X2 a ha p b hab hbC
      rcases hb with rfl | hbT
      · exact (hqD _ hT).ne hb1
      · exact (hq.lt_one_of_reach hQ hpos (hqD T hT) hbT).ne hb1
  have hCcomp : ∃ R₀, Condensation.component G R₀ = C := ⟨R0, hCD.symm⟩
  have hqC : ∀ S ∈ C, q S < 1 := fun S hS => hqD S (hCD ▸ hS)
  exact hns C hCcomp (isSingleReference_of_affine hQ hpos hCcomp (b := q) (e := q)
    (fun a ha p S hS hSC => X2 a ha p S hS hSC)
    ⟨hq.1, fun _ _ => rfl, fun R _ => congrFun hq.2 R⟩ hqC fun a ha p =>
      (Finset.sum_le_sum_of_subset fun S hS => by simp [hqC S hS]).trans (X1 a ha p))

/-- At a fixed point `q` of the tree system, and a class of the conditioned mean matrix that
contains a rule of value below one, the block radius is below one. Here `Q` is proper and strictly
positive and no component is single-reference. -/
theorem class_radius_lt_one_of_lt_one (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) {R0 : V}
    (hR0 : R0 ∈ C) (hlt : q R0 < 1) :
    Matrix.componentRadius (G.meanMatrix (treeConditionedRows G Q q)) C < 1 := by
  classical
  have hC0 : ∀ a ∈ C, 0 < q a := fun a ha =>
    pos_of_reachable_treeConditionedRows hQ hq (hC.connected a ha a ha)
  have hu0 := defectOdds_nonneg_of_nonneg hq.1
  have hNnn := meanMatrix_treeConditionedRows_nonneg hQ hq
  have hqlt : ∀ S ∈ C, q S < 1 := fun S hS =>
    lt_one_of_mem_component_of_lt_one hQ hpos hq hlt ((Condensation.mem_component_iff G R0 S).2
      (Or.inr ⟨reach_of_reachable_treeConditionedRows hQ hq (hC.connected R0 hR0 S hS),
        reach_of_reachable_treeConditionedRows hQ hq (hC.connected S hS R0 hR0)⟩))
  set N := G.meanMatrix (treeConditionedRows G Q q) with hN
  have : Nonempty (C : Set V) := ⟨⟨R0, hR0⟩⟩
  have : Nonempty {x // x ∈ C} := ⟨⟨R0, hR0⟩⟩
  let A : Matrix {x // x ∈ C} {x // x ∈ C} ℝ :=
    N.submatrix ((↑) : {x // x ∈ C} → V) ((↑) : {x // x ∈ C} → V)
  let v : {x // x ∈ C} → ℝ := fun i => defectOdds q i
  have hA : ∀ i j, 0 ≤ A i j := fun i j => hNnn _ _
  have hv : ∀ i, 0 < v i := fun i => div_pos (sub_pos.2 (hqlt i i.2)) (hC0 i i.2)
  have hsubU : ∀ i : {x // x ∈ C}, ∑ j, A i j * v j ≤ v i := fun i => by
    have h1 : ∑ j, A i j * v j = ∑ S ∈ C, N i S * defectOdds q S :=
      Finset.sum_coe_sort C (fun S => N i S * defectOdds q S)
    have h2 : ∑ S ∈ C, N i S * defectOdds q S ≤ ∑ S, N i S * defectOdds q S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        fun S _ _ => mul_nonneg (hNnn _ _) (hu0 S)
    have h3 := (row_slack_of_pos hQ hpos hq (hC0 i i.2)).1
    change _ ≤ defectOdds q i
    linarith
  have hslack : ∀ T : Finset {x // x ∈ C}, T.Nonempty →
      ∃ R ∈ T, 0 < v R - ∑ S ∈ T, A R S * v S := by
    intro T hT
    by_cases hTu : T = Finset.univ
    · subst hTu
      obtain ⟨a, ha, hstrict⟩ := exists_strict_row hQ hpos hns hq hC hR0 hlt
      refine ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      have h1 : ∑ j, A ⟨a, ha⟩ j * v j = ∑ S ∈ C, N a S * defectOdds q S :=
        Finset.sum_coe_sort C (fun S => N a S * defectOdds q S)
      change 0 < defectOdds q a - _
      rw [h1]
      exact hstrict
    · obtain ⟨b, hb⟩ : ∃ b, b ∉ T := by
        by_contra hcon
        push Not at hcon
        exact hTu (Finset.eq_univ_of_forall hcon)
      obtain ⟨R1, hR1⟩ := hT
      have hirr := Matrix.IsBlockClass.isIrreducible_submatrix hNnn (T := C)
        (Matrix.IsClass.isBlockClass hNnn hC)
      have hsc := (Matrix.isIrreducible_iff_stronglyConnectedOn_univ hA).1 hirr
      obtain ⟨k, -, hkpos⟩ := hsc R1 (Set.mem_univ _) b (Set.mem_univ _)
      obtain ⟨a, haT, b', hb'T, hAab⟩ := exists_exit_matrix hA hb k R1 hR1 hkpos
      refine ⟨a, haT, ?_⟩
      have h1 : ∑ S ∈ insert b' T, A a S * v S ≤ ∑ S, A a S * v S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun S _ _ => mul_nonneg (hA _ _) (hv S).le
      rw [Finset.sum_insert hb'T] at h1
      have := hsubU a
      have := mul_pos hAab (hv b')
      linarith
  obtain ⟨δ, hδ0, hδ1, hdef⟩ := exists_delta A v hv hslack
  have hρ := Matrix.spectralRadius_lt_one_of_deficient_mulVec (A := A) (v := v) hA hv hδ0 hδ1
    (fun i => by simpa [Matrix.mulVec, dotProduct] using hsubU i) hdef
  have := Matrix.ofReal_componentRadius_submatrix N C
  rw [← this] at hρ
  exact (ENNReal.ofReal_lt_one).1 hρ

/-- When every component of block radius at least one is a member of the family of the fixed point
`q` of the tree system or reaches one, every class of the conditioned mean matrix has block radius
below one. Here `Q` is proper and strictly positive and no component is single-reference. -/
theorem class_radius_lt_one (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q)
    (H : ∀ C, G.IsRefComponent C → 1 ≤ G.componentRadius Q C →
        C ∈ treeFamily G Q q ∨ ∃ D ∈ treeFamily G Q q, G.CompReaches C D)
    {C : Finset V}
    (hC : Matrix.IsClass (G.meanMatrix (treeConditionedRows G Q q)) (C : Set V)) :
    Matrix.componentRadius (G.meanMatrix (treeConditionedRows G Q q)) C < 1 := by
  classical
  obtain ⟨R0, hR0⟩ := hC.nonempty
  have hR0' : R0 ∈ C := hR0
  by_cases h1 : q R0 = 1
  · have : Nonempty V := ⟨R0⟩
    set D := Condensation.component G R0 with hD
    have hR0D : R0 ∈ D := Condensation.mem_component_self G R0
    have hCD : ∀ i ∈ C, i ∈ D := fun i hi =>
      (Condensation.mem_component_iff G R0 i).2 (Or.inr
        ⟨reach_of_reachable_treeConditionedRows hQ hq (hC.connected R0 hR0 i hi),
          reach_of_reachable_treeConditionedRows hQ hq (hC.connected i hi R0 hR0)⟩)
    have hq1D : ∀ i ∈ D, q i = 1 := fun i hi => hq.eq_one_of_mem_component hQ hpos h1 hi
    have hlt : G.componentRadius Q D < 1 := by
      by_contra hnot
      rcases H D ⟨R0, rfl⟩ (not_lt.1 hnot) with hDF | ⟨E, hE, hDE⟩
      · exact (hDF.2 R0 hR0D).ne h1
      · obtain ⟨-, R, hR, S, hS, hreach⟩ := hDE
        exact (hE.2 S hS).ne (hq.eq_one_of_reach hQ hpos (hq1D R hR) hreach)
    have hMlt : Matrix.componentRadius (G.meanMatrix Q) D < 1 := by
      have := Matrix.ofReal_componentRadius_submatrix (G.meanMatrix Q) D
      unfold componentRadius at hlt
      rw [← this] at hlt
      exact (ENNReal.ofReal_lt_one).1 hlt
    refine lt_of_le_of_lt ?_ hMlt
    rw [Matrix.componentRadius_eq, Matrix.componentRadius_eq]
    refine Matrix.realRadius_mono
      (Matrix.blockOn_nonneg (meanMatrix_treeConditionedRows_nonneg hQ hq) _) fun i j => ?_
    unfold Matrix.blockOn
    simp only [Matrix.of_apply, Finset.mem_coe]
    by_cases h : i ∈ C ∧ j ∈ C
    · rw [if_pos h, if_pos ⟨hCD i h.1, hCD j h.2⟩]
      exact (condMean_eq_of_eq_one hQ hpos hq (hq1D i (hCD i h.1)) j).le
    · rw [if_neg h]
      split_ifs
      · exact G.meanMatrix_nonneg hQ.1 i j
      · exact le_rfl
  · exact class_radius_lt_one_of_lt_one hQ hpos hns hq hC hR0'
      (lt_of_le_of_ne (hq.1 R0).2 h1)

/-- **Subcriticality of the conditioned rows**: on all rules, the conditioned rows of a fixed point
`q` of the tree system are subcritical iff every component of block radius at least one is a member
of the family of `q` or reaches one. Here `Q` is proper and strictly positive and no component is
single-reference.
-/
theorem isSubcriticalLaw_iff (hQ : G.IsProperLaw Q) (hpos : G.IsPositiveLaw Q)
    (hns : ∀ C, G.IsRefComponent C → ¬ G.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) :
    G.IsSubcriticalLaw (treeConditionedRows G Q q) ↔
      ∀ C, G.IsRefComponent C → 1 ≤ G.componentRadius Q C →
        C ∈ treeFamily G Q q ∨ ∃ D ∈ treeFamily G Q q, G.CompReaches C D := by
  classical
  have hNnn := meanMatrix_treeConditionedRows_nonneg hQ hq
  constructor
  · intro hsub C hCref hrad
    by_contra hcon
    push Not at hcon
    obtain ⟨hCA, hCD⟩ := hcon
    obtain ⟨R0, hR0⟩ := id hCref
    have : Nonempty V := ⟨R0⟩
    have hq1C : ∀ R ∈ C, q R = 1 := by
      intro R hR
      by_contra hne
      obtain ⟨D, hD, hcase⟩ := (lt_one_iff_inOrReaches hQ hpos hns hq R).1
        (lt_of_le_of_ne (hq.1 R).2 hne)
      have hCcomp : Condensation.component G R = C := component_eq_of_mem_refComponent hCref hR
      rcases hcase with hRD | ⟨S, hSD, hreach⟩
      · have := component_eq_of_mem_refComponent hD.1.1 hRD
        exact hCA (by rw [← hCcomp, this]; exact hD)
      · by_cases hDC : D = C
        · exact hCA (hDC ▸ hD)
        · exact hCD D hD ⟨fun h => hDC h.symm, R, hR, S, hSD, hreach⟩
    have hMlt : spectralRadius ℂ
        ((G.meanMatrix (treeConditionedRows G Q q)).map Complex.ofReal) < 1 := hsub
    have hblock : (G.meanMatrix (treeConditionedRows G Q q)).blockOn (C : Set V) =
        (G.meanMatrix Q).blockOn (C : Set V) := by
      ext i j
      unfold Matrix.blockOn
      simp only [Matrix.of_apply]
      split_ifs with h
      · exact condMean_eq_of_eq_one hQ hpos hq (hq1C i h.1) j
      · rfl
    have h1 := Matrix.spectralRadius_blockOn_le hNnn (C : Set V)
    rw [hblock] at h1
    have h2 := Matrix.ofReal_componentRadius_submatrix (G.meanMatrix Q) C
    rw [Matrix.ofReal_componentRadius] at h2
    unfold componentRadius at hrad
    exact hrad.not_gt (h2 ▸ lt_of_le_of_lt h1 hMlt)
  · intro H
    unfold IsSubcriticalLaw
    rw [← Matrix.realRadius_lt_one_iff, Matrix.realRadius_lt_one_iff_forall_isClass_gap hNnn]
    exact fun C hC => (Matrix.componentRadius_lt_one_iff_exists_gap hNnn C).1
      (class_radius_lt_one hQ hpos hns hq H hC)

end NoSingleReference

/-! ### At a proper law, zero entries allowed -/

omit [DecidableEq V] in
/-- The mean matrix of the conditioned rows of a proper law, at any vector `q`, is the same on the
support skeleton. -/
theorem meanMatrix_treeConditionedRows_supportLaw (hQ : G.IsProperLaw Q) (q : V → ℝ) :
    hQ.supportSkeleton.meanMatrix (treeConditionedRows hQ.supportSkeleton hQ.supportLaw q) =
      G.meanMatrix (treeConditionedRows G Q q) := by
  ext R S
  exact sum_supportSkeleton hQ
    (fun p => treeConditionedRows G Q q R p * (G.mult R p S : ℝ))
    fun p hp => by simp only [treeConditionedRows, hp, zero_mul, zero_div]

/-- **Which conditioned laws are safe, at a proper law.** Let `Q` be a proper law, zero entries
allowed, on a finite skeleton, let no component of its support skeleton be single-reference, and
let `q` be a fixed point of the tree system in `[0,1]^V`. The conditioned law of `q`, on the rules
where `q > 0`, is proper and strictly positive, and it is safe iff every component of block radius
at least one is a member of the family of `q` that reaches no other member, or reaches a member. -/
theorem conditionedLaw_isSafeLaw_iff (hQ : G.IsProperLaw Q)
    (hns : ∀ C, hQ.supportSkeleton.IsRefComponent C → ¬ hQ.supportSkeleton.IsSingleReference C)
    (hq : IsTreeFixedPoint G Q q) :
    (hq.conditionedSkeleton hQ).IsProperLaw (hq.conditionedLaw hQ) ∧
    (hq.conditionedSkeleton hQ).IsPositiveLaw (hq.conditionedLaw hQ) ∧
    ((hq.conditionedSkeleton hQ).IsSafeLaw (hq.conditionedLaw hQ) ↔
      ∀ C, hQ.supportSkeleton.IsRefComponent C → 1 ≤ G.componentRadius Q C →
        C ∈ hQ.supportSkeleton.familyMinimal
            (treeFamily hQ.supportSkeleton hQ.supportLaw q) ∨
          ∃ D ∈ treeFamily hQ.supportSkeleton hQ.supportLaw q,
            hQ.supportSkeleton.CompReaches C D) := by
  have h1 := hq.conditionedLaw_isProperLaw hQ
  have h2 := hq.conditionedLaw_isPositiveLaw hQ
  refine ⟨h1, h2, ?_⟩
  have h3 : (hq.conditionedSkeleton hQ).IsSafeLaw (hq.conditionedLaw hQ) ↔
      (hq.conditionedSkeleton hQ).IsSubcriticalLaw (hq.conditionedLaw hQ) :=
    ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
  have h4 : hQ.supportSkeleton.IsSubcriticalLaw
      (treeConditionedRows hQ.supportSkeleton hQ.supportLaw q) ↔
      G.IsSubcriticalLaw (treeConditionedRows G Q q) := by
    unfold IsSubcriticalLaw
    rw [meanMatrix_treeConditionedRows_supportLaw]
  rw [h3, hq.isSubcriticalLaw_conditionedLaw_iff hQ, ← h4,
    NoSingleReference.isSubcriticalLaw_iff (isProperLaw_supportLaw hQ)
      (isPositiveLaw_supportLaw hQ) hns ((isTreeFixedPoint_supportLaw_iff hQ).2 hq)]
  refine forall_congr' fun C => imp_congr_right fun _ => ?_
  rw [componentRadius_supportLaw]
  refine imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h)
    · by_cases hr : ∃ D ∈ treeFamily hQ.supportSkeleton hQ.supportLaw q,
          hQ.supportSkeleton.CompReaches C D
      · exact Or.inr hr
      · exact Or.inl ⟨h, fun D hD hCD => hr ⟨D, hD, hCD⟩⟩
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h.1
    · exact Or.inr h

/-- **The tree system of a finite skeleton at a proper law, zero entries allowed.** The skeleton is
not assumed productive; reach, components and families are read on the support skeleton, the
productions of positive probability.

* The fixed points in `[0,1]^V` are finitely many iff no component is single-reference; on a
  single-reference component every value `t ∈ [0,1]` is taken by a fixed point.
* Without single-reference components, `q ↦ {C supercritical | q < 1 on C}` is a bijection from the
  fixed points onto the dead families, `q_R < 1` iff `R` lies in or reaches a member, and the
  conditioned law of `q`, on the rules where `q > 0`, is proper and strictly positive, and safe iff
  every component of block radius at least one is a member that reaches no other member, or reaches
  a member. -/
theorem treeSystem_fixedPoints_of_isProperLaw (G : Skeleton V) (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) :
    ({q : V → ℝ | IsTreeFixedPoint G Q q}.Finite ↔
      ∀ C, hQ.supportSkeleton.IsRefComponent C → ¬ hQ.supportSkeleton.IsSingleReference C) ∧
    (∀ C, hQ.supportSkeleton.IsRefComponent C → hQ.supportSkeleton.IsSingleReference C →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q, IsTreeFixedPoint G Q q ∧ ∀ R ∈ C, q R = t) ∧
    ((∀ C, hQ.supportSkeleton.IsRefComponent C → ¬ hQ.supportSkeleton.IsSingleReference C) →
      Set.BijOn (treeFamily hQ.supportSkeleton hQ.supportLaw) {q | IsTreeFixedPoint G Q q}
        {F | hQ.supportSkeleton.IsDeadFamily hQ.supportLaw F} ∧
      ∀ (q : V → ℝ) (hq : IsTreeFixedPoint G Q q),
        (∀ R, q R < 1 ↔
          InOrReaches hQ.supportSkeleton (treeFamily hQ.supportSkeleton hQ.supportLaw q) R) ∧
        (hq.conditionedSkeleton hQ).IsProperLaw (hq.conditionedLaw hQ) ∧
        (hq.conditionedSkeleton hQ).IsPositiveLaw (hq.conditionedLaw hQ) ∧
        ((hq.conditionedSkeleton hQ).IsSafeLaw (hq.conditionedLaw hQ) ↔
          ∀ C, hQ.supportSkeleton.IsRefComponent C → 1 ≤ G.componentRadius Q C →
            C ∈ hQ.supportSkeleton.familyMinimal
                (treeFamily hQ.supportSkeleton hQ.supportLaw q) ∨
              ∃ D ∈ treeFamily hQ.supportSkeleton hQ.supportLaw q,
                hQ.supportSkeleton.CompReaches C D)) :=
  ⟨finite_treeFixedPoints_iff hQ,
    fun _ hC h1 _ ht => exists_treeFixedPoint_eq_on_singleReference hQ hC h1 ht,
    fun hns => ⟨(treeFamily_bijOn_of_isProperLaw hQ hns).1, fun q hq =>
      ⟨(treeFamily_bijOn_of_isProperLaw hQ hns).2 q hq,
        conditionedLaw_isSafeLaw_iff hQ hns hq⟩⟩⟩

end Skeleton

end PricedGrammars
