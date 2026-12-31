/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeLawResidueClasses
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
public import PricedGrammars.DerivationLaw.SizeLaw.ConditionedSystem
public import PricedGrammars.Witness.CriticalPairWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import PricedGrammars.DerivationLaw.SizeLaw.SizePeriodReturnSpan
import PricedGrammars.Witness.LargestDerivationWitness

/-!
# Witnesses: what the size period of a critical class depends on

The size period of a critical class is read on whole derivations of positive probability.

* It depends on the rules the class reaches. On `A → AA | w`, `w → w | e`, at even odds, `{A}` is a
  critical class that finishes surely and the sizes of `A` have size period one. On `A → AA | e` at
  even odds the class refers to itself in the same way, reaches nothing else, and the sizes have
  size period two. So the size period is not read off the references inside the class.
* It does not see a production of probability zero, and the return span does. On
  `A → AA | e | x`, `x → e`, the law `1/2, 1/2, 0` at `A` makes `{A}` a critical class that finishes
  surely, of size period two, and the return span of `{A}` is one. So the equality of the two needs
  a positive law.

## Main definitions

* `PricedGrammars.SizePeriodBelowWitness.branchAbove` — the skeleton `A → AA | w`, `w → w | e`.
* `PricedGrammars.SizePeriodBelowWitness.uniformLaw` — the law at even odds.
* `PricedGrammars.SizePeriodBelowWitness.branchBeside` — the skeleton `A → AA | e | x`, `x → e`.
* `PricedGrammars.SizePeriodBelowWitness.besideLaw` — the laws `1/2, 1/2 - t, t` at `A`.

## Main results

* `PricedGrammars.SizePeriodBelowWitness.isFinishingCriticalClass_branchAbove`,
  `PricedGrammars.SizePeriodBelowWitness.sizePeriod_branchAbove` — `{A}` is a critical class that
  finishes surely and the sizes of `A` have size period `1`.
* `PricedGrammars.SizePeriodBelowWitness.isFinishingCriticalClass_branchOrHalt`,
  `PricedGrammars.SizePeriodBelowWitness.sizePeriod_branchOrHalt` — the same for the class of
  `PricedGrammars.CriticalPair.branchOrHalt`, whose sizes have size period `2`.
* `PricedGrammars.SizePeriodBelowWitness.sizePeriod_besideLaw_zero`,
  `PricedGrammars.SizePeriodBelowWitness.returnSpan_branchBeside`,
  `PricedGrammars.SizePeriodBelowWitness.componentReturnSpan_branchBeside` — with the production
  `A → x` at probability zero the size period is `2` and the return span is `1`: the equality
  `PricedGrammars.Skeleton.sizePeriod_eq_returnSpan_of_isFinishingCriticalClass` fails without a
  positive law.

## Modeling decisions

* `A = 0` and `w = 1`, or `x = 1`, in `Fin 2`. The `cost` fields are `0` and are not read.
* The second grammar and its law are those of `PricedGrammars.CriticalPair`; nothing of them is
  defined here.

## Scope

* Three hand-built skeletons at named laws. No result about every grammar is stated.

## Tags

witness, size period, critical class
-/

@[expose] public section

open Filter Matrix PricedGrammars.DepthTail

noncomputable section

namespace PricedGrammars.SizePeriodBelowWitness

open Skeleton

/-! ### A chain that the class reaches -/

/-- **The skeleton** `A → AA | w`, `w → w | e` on `Fin 2` (`A = 0`, `w = 1`). -/
def branchAbove : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then if p.val = 0 then if S = 0 then 2 else 0 else if S = 1 then 1 else 0
    else if p.val = 0 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law at even odds. -/
def uniformLaw : branchAbove.ProdFun := fun _ _ => 1 / 2

/-- A sum over the productions of a rule. -/
theorem sum_production {M : Type*} [AddCommMonoid M] (R : Fin 2)
    (f : branchAbove.Production R → M) : ∑ p, f p = f (0 : Fin 2) + f (1 : Fin 2) :=
  Fin.sum_univ_two (f := f)

/-- The references of `branchAbove`. -/
theorem mult_branchAbove (R p S : Fin 2) : branchAbove.mult R p S =
    if R = 0 then if p = 0 then if S = 0 then 2 else 0 else if S = 1 then 1 else 0
    else if p = 0 ∧ S = 1 then 1 else 0 := by
  simp only [branchAbove, Fin.val_eq_zero_iff]

/-- The law at even odds is proper. -/
theorem isProperLaw_uniformLaw : branchAbove.IsProperLaw uniformLaw := by
  refine ⟨fun _ _ => by norm_num [uniformLaw], fun R => ?_⟩
  rw [sum_production]
  norm_num [uniformLaw]

/-- The mean matrix at even odds: `M(A, A) = 1`, `M(A, w) = 1/2`, `M(w, w) = 1/2`. -/
theorem meanMatrix_uniformLaw : branchAbove.meanMatrix uniformLaw = !![1, 1 / 2; 0, 1 / 2] := by
  ext R S
  rw [meanMatrix_apply, sum_production]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> norm_num [uniformLaw, mult_branchAbove]

/-- At even odds every rule of `A → AA | w`, `w → w | e` finishes with probability one. -/
theorem extinctionVector_uniformLaw (R : Fin 2) :
    branchAbove.extinctionVector uniformLaw R = 1 := by
  have h1 : branchAbove.extinctionVector uniformLaw 1 = 1 := by
    have h := extinctionVector_eq_sum isProperLaw_uniformLaw 1
    rw [sum_production] at h
    norm_num [uniformLaw, mult_branchAbove] at h
    linarith
  have h0 : branchAbove.extinctionVector uniformLaw 0 = 1 := by
    have h := extinctionVector_eq_sum isProperLaw_uniformLaw 0
    rw [sum_production] at h
    norm_num [uniformLaw, mult_branchAbove, h1] at h
    nlinarith [sq_nonneg (branchAbove.extinctionVector uniformLaw 0 - 1)]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl
  · exact h0
  · exact h1

/-- **The class `{A}` finishes surely**: it is critical and `q = 1` on it, at even odds on
`A → AA | w`, `w → w | e`. -/
theorem isFinishingCriticalClass_branchAbove :
    branchAbove.IsFinishingCriticalClass uniformLaw {0} := by
  have hM := meanMatrix_nonneg_of_isProperLaw isProperLaw_uniformLaw
  have hd : branchAbove.meanMatrix uniformLaw 0 0 = 1 := by rw [meanMatrix_uniformLaw]; rfl
  have hw : ForwardClosed (branchAbove.meanMatrix uniformLaw) {1} := fun R hR S hS => by
    obtain rfl : R = 1 := hR
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl
    · rw [meanMatrix_uniformLaw] at hS
      exact absurd hS (lt_irrefl 0)
    · rfl
  refine ⟨⟨⟨Set.singleton_nonempty 0, ?_, fun T h1 _ => ?_⟩, ?_⟩,
    fun R _ => extinctionVector_uniformLaw R⟩
  · rintro i rfl j rfl
    exact reachable_of_apply_pos (by rw [hd]; exact one_pos)
  · obtain ⟨c, rfl, k, -, hk⟩ := h1
    rcases Fin.exists_fin_two.1 ⟨T, rfl⟩ with rfl | rfl
    · rfl
    · exact absurd (hw.mem_of_pow_pos hM k rfl hk) (by decide)
  · rw [Matrix.spectralRadius_blockOn_singleton hM 0, hd, ENNReal.ofReal_one]

/-- From `w` one node and two nodes are sizes at even odds. -/
theorem one_mem_and_two_mem : 1 ∈ branchAbove.sizeSupport uniformLaw 1 ∧
    2 ∈ branchAbove.sizeSupport uniformLaw 1 := by
  have h1 : 1 ∈ branchAbove.sizeSupport uniformLaw 1 := by
    have h := one_add_sum_mult_mul_mem_sizeSupport (Q := uniformLaw) (R := 1) (p := (1 : Fin 2))
      (n := fun _ => 0) (by norm_num [uniformLaw]) fun S hS => by simp [mult_branchAbove] at hS
    simpa [mult_branchAbove] using h
  refine ⟨h1, ?_⟩
  have h := one_add_sum_mult_mul_mem_sizeSupport (Q := uniformLaw) (R := 1) (p := (0 : Fin 2))
    (n := fun _ => 1) (by norm_num [uniformLaw]) fun S hS => by
      have hS : S = 1 := by
        by_contra hne
        simp [mult_branchAbove, hne] at hS
      subst hS
      exact h1
  simpa [mult_branchAbove] using h

/-- **The sizes of `A` have size period one** at even odds. -/
theorem sizePeriod_branchAbove : sizePeriod (branchAbove.sizeSupport uniformLaw 0) = 1 := by
  have key : ∀ m, m ∈ branchAbove.sizeSupport uniformLaw 1 →
      1 + m ∈ branchAbove.sizeSupport uniformLaw 0 := fun m hm => by
    have h := one_add_sum_mult_mul_mem_sizeSupport (Q := uniformLaw) (R := 0) (p := (1 : Fin 2))
      (n := fun _ => m) (by norm_num [uniformLaw]) fun S hS => by
        have hS : S = 1 := by
          by_contra hne
          simp [mult_branchAbove, hne] at hS
        subst hS
        exact hm
    simpa [mult_branchAbove] using h
  have h := (dvd_sizePeriod_iff _ _).1 dvd_rfl (1 + 2) (key 2 one_mem_and_two_mem.2) (1 + 1)
    (key 1 one_mem_and_two_mem.1)
  exact Nat.cast_eq_one.1 (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) (by simpa using h))

/-! ### Nothing else to reach -/

open CriticalPair LargestDerivationWitness in
/-- **The class of `A → AA | e` is critical and finishes surely** at even odds. -/
theorem isFinishingCriticalClass_branchOrHalt :
    branchOrHalt.IsFinishingCriticalClass branchOrHaltLaw Set.univ := by
  refine ⟨isCriticalClass_univ_branchOrHalt, fun R _ => ?_⟩
  rw [extinctionVector_eq_toReal_mass isProperLaw_branchOrHaltLaw, mass_branchOrHaltLaw,
    ENNReal.toReal_one]

open CriticalPair LargestDerivationWitness in
/-- **The sizes of `A → AA | e` have size period two** at even odds. -/
theorem sizePeriod_branchOrHalt :
    sizePeriod (branchOrHalt.sizeSupport branchOrHaltLaw ()) = 2 := by
  have h1 : 1 ∈ branchOrHalt.sizeSupport branchOrHaltLaw () := by
    simpa using one_add_sum_mult_mul_mem_sizeSupport (Q := branchOrHaltLaw) (R := ())
      (p := (1 : Fin 2)) (n := fun _ => 0) (by norm_num) fun S hS => by simp at hS
  have h3 : 3 ∈ branchOrHalt.sizeSupport branchOrHaltLaw () := by
    simpa using one_add_sum_mult_mul_mem_sizeSupport (Q := branchOrHaltLaw) (R := ())
      (p := (0 : Fin 2)) (n := fun _ => 1) (by norm_num) fun S _ => h1
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (Int.natCast_dvd_natCast.1 ?_)
  · simpa using (dvd_sizePeriod_iff _ _).1 dvd_rfl 3 h3 1 h1
  · refine (dvd_sizePeriod_iff _ 2).2 fun n hn n' hn' => ?_
    obtain ⟨τ, rfl, -⟩ := mem_sizeSupport_iff.1 hn
    obtain ⟨τ', rfl, -⟩ := mem_sizeSupport_iff.1 hn'
    have h := odd_nodeCount_branchOrHalt τ
    have h' := odd_nodeCount_branchOrHalt τ'
    exact_mod_cast (h.natCast (R := ℤ)).sub_odd (h'.natCast (R := ℤ)) |>.two_dvd

/-! ### A production of probability zero -/

/-- **The skeleton** `A → AA | e | x`, `x → e` on `Fin 2` (`A = 0`, `x = 1`); `x` has three
copies of its production. -/
def branchBeside : Skeleton (Fin 2) where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 ∧ p.val = 0 ∧ S = 0 then 2 else if R = 0 ∧ p.val = 2 ∧ S = 1 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The references of `branchBeside`. -/
theorem mult_branchBeside (R : Fin 2) (p : Fin 3) (S : Fin 2) : branchBeside.mult R p S =
    if R = 0 ∧ p = 0 ∧ S = 0 then 2 else if R = 0 ∧ p = 2 ∧ S = 1 then 1 else 0 := by
  have h : (p.val = 0 ↔ p = 0) ∧ (p.val = 2 ↔ p = 2) := by omega
  simp only [branchBeside, h.1, h.2]

/-- The laws `1/2, 1/2 - t, t` at `A`, and `1/3, 1/3, 1/3` at `x`; they are laws for `0 ≤ t ≤ 1/2`.
-/
def besideLaw (t : ℝ) : branchBeside.ProdFun := fun R p =>
  if R = 0 then ![1 / 2, 1 / 2 - t, t] p else 1 / 3

/-- A sum over the productions of a rule of `branchBeside`. -/
theorem sum_production_branchBeside {M : Type*} [AddCommMonoid M] (R : Fin 2)
    (f : branchBeside.Production R → M) :
    ∑ p, f p = f (0 : Fin 3) + f (1 : Fin 3) + f (2 : Fin 3) :=
  Fin.sum_univ_three (f := f)

/-- The law is proper for `0 ≤ t ≤ 1/2`. -/
theorem isProperLaw_besideLaw {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    branchBeside.IsProperLaw (besideLaw t) := by
  refine ⟨fun R (p : Fin 3) => ?_, fun R => ?_⟩
  · unfold besideLaw
    split
    · fin_cases p <;> simp <;> linarith
    · norm_num
  · rw [sum_production_branchBeside]
    by_cases hR : R = 0 <;> simp [besideLaw, hR] <;> ring

/-- The mean matrix: `M(A, A) = 1`, `M(A, x) = t`, and `x` refers to nothing. -/
theorem meanMatrix_besideLaw (t : ℝ) :
    branchBeside.meanMatrix (besideLaw t) = !![1, t; 0, 0] := by
  ext R S
  rw [meanMatrix_apply, sum_production_branchBeside]
  rcases Fin.exists_fin_two.1 ⟨R, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;>
      simp [besideLaw, mult_branchBeside]

/-- **The class `{A}` is critical and finishes surely** at each of the laws `besideLaw t` with
`0 ≤ t ≤ 1/2` on `A → AA | e | x`, `x → e`. -/
theorem isFinishingCriticalClass_branchBeside {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    branchBeside.IsFinishingCriticalClass (besideLaw t) {0} := by
  have hQ := isProperLaw_besideLaw h0 h1
  have hM := meanMatrix_nonneg_of_isProperLaw hQ
  have hd : branchBeside.meanMatrix (besideLaw t) 0 0 = 1 := by rw [meanMatrix_besideLaw]; rfl
  have hw : ForwardClosed (branchBeside.meanMatrix (besideLaw t)) {1} := fun R hR S hS => by
    obtain rfl : R = 1 := hR
    rw [meanMatrix_besideLaw] at hS
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> exact absurd hS (lt_irrefl 0)
  refine ⟨⟨⟨Set.singleton_nonempty 0, ?_, fun T h1 _ => ?_⟩, ?_⟩, ?_⟩
  · rintro i rfl j rfl
    exact reachable_of_apply_pos (by rw [hd]; exact one_pos)
  · obtain ⟨c, rfl, k, -, hk⟩ := h1
    rcases Fin.exists_fin_two.1 ⟨T, rfl⟩ with rfl | rfl
    · rfl
    · exact absurd (hw.mem_of_pow_pos hM k rfl hk) (by decide)
  · rw [Matrix.spectralRadius_blockOn_singleton hM 0, hd, ENNReal.ofReal_one]
  · rintro R rfl
    have hx : branchBeside.extinctionVector (besideLaw t) 1 = 1 := by
      have h := extinctionVector_eq_sum hQ 1
      rw [sum_production_branchBeside] at h
      norm_num [besideLaw, mult_branchBeside] at h
      linarith
    have h := extinctionVector_eq_sum hQ 0
    rw [sum_production_branchBeside] at h
    simp [besideLaw, mult_branchBeside, hx] at h
    nlinarith [sq_nonneg (branchBeside.extinctionVector (besideLaw t) 0 - 1)]

/-- **The return span of `{A}` is one.** The span is read off the skeleton and does not depend on a
law. -/
theorem returnSpan_branchBeside : branchBeside.returnSpan {0} 0 = 1 := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  have hpos : branchBeside.IsPositiveLaw (besideLaw (1 / 4)) := fun R (p : Fin 3) => by
    unfold besideLaw
    split
    · fin_cases p <;> norm_num
    · norm_num
  rw [← sizePeriod_eq_returnSpan_of_isFinishingCriticalClass (isProperLaw_besideLaw h0 h1) hpos
    (by simpa using isFinishingCriticalClass_branchBeside h0 h1) (Finset.mem_singleton_self 0)]
  have hx : 1 ∈ branchBeside.sizeSupport (besideLaw (1 / 4)) 1 := by
    simpa [mult_branchBeside] using one_add_sum_mult_mul_mem_sizeSupport (R := 1)
      (p := (0 : Fin 3)) (n := fun _ => 0) (hpos 1 _) fun S hS => by
        simp [mult_branchBeside] at hS
  have hA : 1 ∈ branchBeside.sizeSupport (besideLaw (1 / 4)) 0 := by
    simpa [mult_branchBeside] using one_add_sum_mult_mul_mem_sizeSupport (R := 0)
      (p := (1 : Fin 3)) (n := fun _ => 0) (hpos 0 _) fun S hS => by
        simp [mult_branchBeside] at hS
  have hA' : 2 ∈ branchBeside.sizeSupport (besideLaw (1 / 4)) 0 := by
    simpa [mult_branchBeside] using one_add_sum_mult_mul_mem_sizeSupport (R := 0)
      (p := (2 : Fin 3)) (n := fun _ => 1) (hpos 0 _) fun S hS => by
        have hS : S = 1 := by
          by_contra hne
          simp [mult_branchBeside, hne] at hS
        subst hS
        exact hx
  have h := (dvd_sizePeriod_iff _ _).1 dvd_rfl 2 hA' 1 hA
  exact Nat.cast_eq_one.1 (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) (by simpa using h))

/-- The span of the class `{A}` with no rule named is one too. -/
theorem componentReturnSpan_branchBeside : branchBeside.componentReturnSpan {0} = 1 :=
  Nat.dvd_one.1 ((componentReturnSpan_dvd_returnSpan (Finset.mem_singleton_self 0)).trans
    returnSpan_branchBeside.dvd)

/-- **The sizes of `A` have size period two** when the production `A → x` has probability zero. -/
theorem sizePeriod_besideLaw_zero :
    sizePeriod (branchBeside.sizeSupport (besideLaw 0) 0) = 2 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hC := isFinishingCriticalClass_branchBeside le_rfl h0
  have h1 : 1 ∈ branchBeside.sizeSupport (besideLaw 0) 0 := by
    simpa [mult_branchBeside] using one_add_sum_mult_mul_mem_sizeSupport (Q := besideLaw 0) (R := 0)
      (p := (1 : Fin 3)) (n := fun _ => 0) (by norm_num [besideLaw]) fun S hS => by
        simp [mult_branchBeside] at hS
  have h3 : 3 ∈ branchBeside.sizeSupport (besideLaw 0) 0 := by
    simpa [mult_branchBeside] using one_add_sum_mult_mul_mem_sizeSupport (Q := besideLaw 0) (R := 0)
      (p := (0 : Fin 3)) (n := fun _ => 1) (by norm_num [besideLaw]) fun S hS => by
        have hS : S = 0 := by
          by_contra hne
          simp [mult_branchBeside, hne] at hS
        subst hS
        exact h1
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) ?_
  · simpa using (dvd_sizePeriod_iff _ _).1 dvd_rfl 3 h3 1 h1
  · refine (dvd_sizePeriod_sizeSupport_iff_exists_residues (isProperLaw_besideLaw le_rfl h0)
      (hC.2 0 rfl)).2 ⟨fun _ => 1, fun S _ (p : Fin 3) hp => ?_⟩
    rcases Fin.exists_fin_two.1 ⟨S, rfl⟩ with rfl | rfl <;> fin_cases p <;>
      simp [mult_branchBeside, besideLaw, Nat.ModEq] at hp ⊢

end PricedGrammars.SizePeriodBelowWitness
