/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareSlice
public import PricedGrammars.Solver.ExpectedChargeCertificates
public import PricedGrammars.StructureChange.KeptRestriction

/-!
# The rules and productions of a conditioned proper law, and the restriction along its support

A proper law `Q` on a finite skeleton `G` conditioned on finishing keeps, at each rule,
the productions of positive extinction-dual value (`Skeleton.extinctionDualRows`), and the rules
reached from the start along them. This module shows that these data are exactly those of the
restriction of `G` along the support of `Q` (`Skeleton.restrictToKept` at
`Skeleton.supportMask Q`), whenever the start finishes with positive probability.

## Main results

* `Skeleton.extinctionVector_pos_iff_isMaskProductive` — at a proper law on a skeleton,
  a rule finishes with positive probability exactly when it derives within the support of the law.
* `Skeleton.extinctionDualRows_pos_iff_mem_keptProductiveMask` — at a proper law on a skeleton,
  a production has positive extinction-dual value exactly when it lies in the support
  and every rule it references derives within the support.
* `Skeleton.restrictToKept_supportMask_data` — at a proper law on a skeleton and a start
  of positive finishing probability: the rules of the restriction along the support are exactly
  the rules reached from the start along productions of positive extinction-dual value, and at
  each of them its productions are exactly the productions of positive extinction-dual value.
* `Skeleton.extinctionVector_nonneg_of_isProperLaw`, `Skeleton.generatingMap_iterate_zero_nonneg`,
  `Skeleton.monotone_generatingMap_iterate_zero`, `Skeleton.bddAbove_generatingMap_iterate_zero`
  — the Kleene iterates of the generating map from `0` at a proper (or nonnegative) law.

## Modeling decisions

* The conditioned grammar is described by its data: its rules (a reach relation along a predicate
  on productions, `CountFlow.UsedReaches`) and its productions at each rule (positivity of the
  extinction-dual value). No masked skeleton is formed: a mask that keeps no production at a rule
  of finishing probability zero is not a kept set.
* The start's derivation within the support, which the restriction needs to be formed, is built
  from the start's positive finishing probability by
  `Skeleton.extinctionVector_pos_iff_isMaskProductive`.
* Finishing probabilities are the real-valued `Skeleton.extinctionVector` (the supremum of the
  Kleene iterates of `Skeleton.generatingMap` from `0`).

## Scope

* The law is proper in the three main results.
* The rows of the conditioned law are not read on the restriction here: only its rules and its
  productions are compared.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The iterates of the generating map from `0` are nonnegative at a nonnegative law. -/
theorem generatingMap_iterate_zero_nonneg {Q : G.ProdFun}
    (hQ0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) (k : ℕ) :
    (0 : V → ℝ) ≤ (G.generatingMap Q)^[k] 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact generatingMap_nonneg hQ0 ih

/-- The iterates of the generating map from `0` increase at a nonnegative law. -/
theorem monotone_generatingMap_iterate_zero {Q : G.ProdFun}
    (hQ0 : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p) :
    Monotone fun k : ℕ => (G.generatingMap Q)^[k] 0 := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact generatingMap_nonneg hQ0 le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact generatingMap_mono hQ0 (generatingMap_iterate_zero_nonneg hQ0 k) ih

/-- At a proper law the iterates of the generating map from `0` are bounded above, rule by
rule. -/
theorem bddAbove_generatingMap_iterate_zero {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    BddAbove (Set.range fun k : ℕ => (G.generatingMap Q)^[k] 0 R) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact generatingMap_iterate_zero_le_one hQ k R⟩

/-- The finishing probabilities of a proper law are nonnegative. -/
theorem extinctionVector_nonneg_of_isProperLaw {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    0 ≤ G.extinctionVector Q R :=
  le_ciSup_of_le (bddAbove_generatingMap_iterate_zero hQ R) 0 le_rfl

/-- **A rule finishes with positive probability exactly when it derives within the support of
the law**, at a proper law on a skeleton. -/
theorem extinctionVector_pos_iff_isMaskProductive {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} :
    0 < G.extinctionVector Q R ↔ G.IsMaskProductive (G.supportMask Q) R := by
  have hbdd := bddAbove_generatingMap_iterate_zero hQ
  constructor
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, 0 < (G.generatingMap Q)^[k] 0 R := by
      by_contra hne
      push Not at hne
      exact h.not_ge (ciSup_le hne)
    induction k generalizing R with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ k ih =>
      rw [Function.iterate_succ_apply', generatingMap_apply _ _ _] at hk
      obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ))
        (g := fun p => Q R p * ∏ S, (G.generatingMap Q)^[k] 0 S ^ G.mult R p S)
        (by rwa [Finset.sum_const_zero])
      have hprod0 : 0 ≤ ∏ S, (G.generatingMap Q)^[k] 0 S ^ G.mult R p S :=
        Finset.prod_nonneg fun S _ => pow_nonneg (generatingMap_iterate_zero_nonneg hQ.1 k S) _
      have hQp : 0 < Q R p := pos_of_mul_pos_left hp hprod0
      have hprod : 0 < ∏ S, (G.generatingMap Q)^[k] 0 S ^ G.mult R p S :=
        pos_of_mul_pos_right hp (hQ.1 R p)
      refine .step p ((G.mem_supportMask Q p).2 hQp) fun S hS => ?_
      have hne : (G.generatingMap Q)^[k] 0 S ^ G.mult R p S ≠ 0 :=
        Finset.prod_ne_zero_iff.1 hprod.ne' S (Finset.mem_univ S)
      have hpos : 0 < (G.generatingMap Q)^[k] 0 S :=
        lt_of_le_of_ne (generatingMap_iterate_zero_nonneg hQ.1 k S)
          (fun h0 => hne (by rw [← h0, zero_pow hS]))
      exact ih (lt_of_lt_of_le hpos (le_ciSup (hbdd S) k)) hpos
  · intro h
    suffices hk : ∃ k, 0 < (G.generatingMap Q)^[k] 0 R from
      let ⟨k, hk⟩ := hk; lt_of_lt_of_le hk (le_ciSup (hbdd R) k)
    induction h with
    | @step R p hp _ ih =>
      have hk : ∀ S, ∃ k, G.mult R p S ≠ 0 → 0 < (G.generatingMap Q)^[k] 0 S := fun S => by
        by_cases hS : G.mult R p S = 0
        · exact ⟨0, fun h => absurd hS h⟩
        · obtain ⟨k, hk⟩ := ih S hS
          exact ⟨k, fun _ => hk⟩
      choose kS hkS using hk
      refine ⟨(∑ S, kS S) + 1, ?_⟩
      rw [Function.iterate_succ_apply', generatingMap_apply _ _ _]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun p' _ => mul_nonneg (hQ.1 R p')
        (Finset.prod_nonneg fun S _ => pow_nonneg
          (generatingMap_iterate_zero_nonneg hQ.1 _ S) _)) (Finset.mem_univ p))
      refine mul_pos ((G.mem_supportMask Q p).1 hp) (Finset.prod_pos fun S _ => ?_)
      by_cases hS : G.mult R p S = 0
      · rw [hS, pow_zero]; exact one_pos
      · exact pow_pos (lt_of_lt_of_le (hkS S hS) (monotone_generatingMap_iterate_zero hQ.1
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ S)) S)) _

/-- **A production has positive extinction-dual value exactly when it is a kept productive
production of the support of the law**: it has positive value under the law and every rule it
references derives within the support. Here the law is proper. -/
theorem extinctionDualRows_pos_iff_mem_keptProductiveMask {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} (p : G.Production R) :
    0 < G.extinctionDualRows Q R p ↔ p ∈ G.keptProductiveMask (G.supportMask Q) R := by
  have hq := extinctionVector_nonneg_of_isProperLaw hQ
  rw [mem_keptProductiveMask, mem_supportMask, extinctionDualRows_apply]
  have hprod0 : 0 ≤ ∏ S, G.extinctionVector Q S ^ G.mult R p S :=
    Finset.prod_nonneg fun S _ => pow_nonneg (hq S) _
  constructor
  · intro h
    have hR : 0 < G.extinctionVector Q R :=
      lt_of_le_of_ne (hq R) fun h0 => by rw [← h0, div_zero] at h; exact lt_irrefl 0 h
    have hnum := (div_pos_iff_of_pos_right hR).1 h
    refine ⟨pos_of_mul_pos_left hnum hprod0, fun S hS => ?_⟩
    have hne : G.extinctionVector Q S ^ G.mult R p S ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (pos_of_mul_pos_right hnum (hQ.1 R p)).ne' S (Finset.mem_univ S)
    exact (extinctionVector_pos_iff_isMaskProductive hQ).1
      (lt_of_le_of_ne (hq S) fun h0 => hne (by rw [← h0, zero_pow hS]))
  · rintro ⟨hp, h⟩
    have hR : 0 < G.extinctionVector Q R :=
      (extinctionVector_pos_iff_isMaskProductive hQ).2
        (.step p ((mem_supportMask _ _ _).2 hp) h)
    refine div_pos (mul_pos hp (Finset.prod_pos fun S _ => ?_)) hR
    by_cases hS : G.mult R p S = 0
    · rw [hS, pow_zero]; exact one_pos
    · exact pow_pos ((extinctionVector_pos_iff_isMaskProductive hQ).2 (h S hS)) _

/-- **The restriction along the support of a law is the conditioned grammar, by its data.** At a
proper law on a skeleton and a start that finishes with positive probability, the rules
of the restriction along the support of the law are exactly the rules reached from the start along
productions of positive extinction-dual value, and at each of them the productions of the
restriction are exactly the productions of positive extinction-dual value. -/
theorem restrictToKept_supportMask_data {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s) :
    (∀ R, R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs) ↔
      CountFlow.UsedReaches G (fun T q => 0 < G.extinctionDualRows Q T q) s R) ∧
    ∀ (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)}) (p : G.Production R.1),
      (∃ p' : (G.restrictToKept (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Production R, p'.1 = p) ↔
        0 < G.extinctionDualRows Q R.1 p := by
  have hused : (fun T (q : G.Production T) => q ∈ G.keptProductiveMask (G.supportMask Q) T) =
      fun T q => 0 < G.extinctionDualRows Q T q := by
    funext T q
    exact propext (extinctionDualRows_pos_iff_mem_keptProductiveMask hQ q).symm
  refine ⟨fun R => by rw [mem_keptReachSet, hused], fun R p => ?_⟩
  rw [extinctionDualRows_pos_iff_mem_keptProductiveMask hQ]
  exact ⟨fun ⟨p', hp'⟩ => hp' ▸ p'.2, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩

end Skeleton

end PricedGrammars
