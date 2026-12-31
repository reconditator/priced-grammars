/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.BranchingPerronPair
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.DerivationLaw.DepthTail.CriticalChainConstants

/-!
# A witness: a chain of three critical rules

Three rules, each with two productions of probability one half. One refers twice to the rule itself
and, above the first rule, once to the rule below; the other has no reference. Each rule is a
critical class of its own with a branching production, and the depth tail from the top rule is of
the order `n ^ (-1/4)` with the constant `2 ^ (1/4)`.

## Main results

* `PricedGrammars.CriticalChainWitness.tendsto_depthTail_threeRuleChain` —
  `n ^ (1/4) (1 - 𝔉^n(0)_2) → 2 ^ (1/4)`.

## Modeling decisions

* The skeleton `threeRuleChain` has two productions per rule and charge zero; only the law and
  the references enter the depth tail.

## Scope

* One grammar; no statement about other chains.
-/

@[expose] public section

open PricedGrammars.DepthTail Filter
open scoped Matrix Topology

namespace PricedGrammars.CriticalChainWitness

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V}

/-- The reference counts of `threeRuleChain`. -/
def threeRuleMult (R : Fin 3) (p : Fin 2) (S : Fin 3) : ℕ :=
  if p.val = 0 then (if S = R then 2 else if S.val + 1 = R.val then 1 else 0) else 0

/-- The skeleton with `0 → ⟨0⟩⟨0⟩ | a`, `1 → ⟨1⟩⟨1⟩⟨0⟩ | a`, `2 → ⟨2⟩⟨2⟩⟨1⟩ | a`, `a` a
production without references. -/
def threeRuleChain : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := threeRuleMult R p S
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- Every production of `threeRuleChain` has probability `1/2`. -/
noncomputable def threeRuleLaw : threeRuleChain.ProdFun := fun _ _ => 1 / 2

/-- The law `threeRuleLaw` on `threeRuleChain` is proper. -/
theorem isProperLaw_threeRuleLaw : threeRuleChain.IsProperLaw threeRuleLaw :=
  ⟨fun _ _ => by
    norm_num [threeRuleLaw], fun _ => (Fin.sum_univ_two _).trans (by norm_num [threeRuleLaw])⟩

/-- The mean matrix of the witness has ones on the diagonal, `1/2` just below it and zeros
elsewhere. Here the grammar is `threeRuleChain` and the law `threeRuleLaw`. -/
theorem meanMatrix_threeRuleLaw :
    (threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1).meanMatrix =
    !![1, 0, 0; 1 / 2, 1, 0; 0, 1 / 2, 1] := by
  change threeRuleChain.meanMatrix threeRuleLaw = _
  ext R S
  rw [Skeleton.meanMatrix_apply]
  refine (Fin.sum_univ_two _).trans ?_
  change (1 / 2 : ℝ) * (threeRuleMult R 0 S : ℝ) + 1 / 2 * (threeRuleMult R 1 S : ℝ) = _
  rcases Fin.fin3_cases R with rfl | rfl | rfl <;> rcases Fin.fin3_cases S with rfl | rfl | rfl <;>
    simp [threeRuleMult, Matrix.cons_val_two]

/-- The class constant of each rule of the witness is `1/2`. Here the grammar is `threeRuleChain`
and the law `threeRuleLaw`. -/
theorem hessianOne_threeRuleLaw (k : Fin 3) : (Pi.single k 1 : Fin 3 → ℝ) ⬝ᵥ
    (threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1).hessianOne
      (Pi.single k 1) / 2
      = 1 / 2 := by
  rw [single_one_dotProduct]
  change (∑ p : Fin 2, (1 / 2 : ℝ) * ((∑ S, (threeRuleMult k p S : ℝ) *
    (Pi.single k 1 : Fin 3 → ℝ) S) ^ 2 - ∑ S, (threeRuleMult k p S : ℝ) *
    (Pi.single k 1 : Fin 3 → ℝ) S ^ 2)) / 2 = 1 / 2
  rw [Fin.sum_univ_two]
  rcases Fin.fin3_cases k with rfl | rfl | rfl <;>
    norm_num [threeRuleMult, Fin.sum_univ_three, Pi.single_apply]

/-- Each rule of the witness is a critical class with a branching production, with Perron vectors
the indicator of the rule. Here the grammar is `threeRuleChain` and the law `threeRuleLaw`. -/
theorem isBranchingPerronPair_singleton (k : Fin 3) :
    IsBranchingPerronPair (threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1)
    {k} (Pi.single k 1) (Pi.single k 1) where
  isIrreducible := by
    classical
    refine (Matrix.isIrreducible_iff_exists_pow_pos
      (A := (threeRuleChain.offspringSystem threeRuleLaw
        isProperLaw_threeRuleLaw.1).meanMatrix.submatrix
        (Subtype.val : ({k} : Set (Fin 3)) → Fin 3) Subtype.val) fun i j =>
      (threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1).meanMatrix_nonneg i.1
        j.1).2 ?_
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain rfl : i = k := hi
    obtain rfl : j = i := hj
    refine ⟨1, one_pos, ?_⟩
    rw [pow_one, Matrix.submatrix_apply, meanMatrix_threeRuleLaw]
    rcases Fin.fin3_cases j with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
  isClassPerronPair := by
    refine ⟨fun R hR => ?_, fun R hR => ⟨Pi.single_eq_of_ne hR _, Pi.single_eq_of_ne hR _⟩,
      funext fun S => ?_, funext fun S => ?_, by simp⟩
    · obtain rfl : R = k := hR
      simp
    · rw [Matrix.single_one_vecMul]
      change Matrix.blockOn _ _ k S = _
      by_cases hS : S = k
      · subst hS
        rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S),
          meanMatrix_threeRuleLaw]
        rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
      · rw [Matrix.blockOn_of_notMem_right (show S ∉ ({k} : Set (Fin 3)) from hS),
          Pi.single_eq_of_ne hS]
    · rw [Matrix.mulVec_single_one]
      change Matrix.blockOn _ _ S k = _
      by_cases hS : S = k
      · subst hS
        rw [Matrix.blockOn_of_mem (Set.mem_singleton S) (Set.mem_singleton S),
          meanMatrix_threeRuleLaw]
        rcases Fin.fin3_cases S with rfl | rfl | rfl <;> norm_num [Matrix.cons_val_two]
      · rw [Matrix.blockOn_of_notMem_left (show S ∉ ({k} : Set (Fin 3)) from hS),
          Pi.single_eq_of_ne hS]
  exists_two_le := by
    refine ⟨k, rfl, (0 : Fin 2), ?_, ?_⟩
    · change (0 : ℝ) < threeRuleLaw k (0 : Fin 2); norm_num [threeRuleLaw]
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
      rw [if_pos (Set.mem_singleton k)]
      change 2 ≤ threeRuleMult k 0 k
      simp [threeRuleMult]

/-- **The depth tail of a chain of three critical rules**: from the rule `2`,
`n ^ (1/4) (1 - 𝔉^n(0)_2)` tends to `2 ^ (1/4)`. Here the grammar is `threeRuleChain`, the law
`threeRuleLaw` and `𝔉` the law's offspring map. -/
theorem tendsto_depthTail_threeRuleChain : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) *
    (1 - (threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1).evalReal^[n] 0 2))
      atTop
    (𝓝 (Real.sqrt (Real.sqrt 2))) := by
  classical
  set F := threeRuleChain.offspringSystem threeRuleLaw isProperLaw_threeRuleLaw.1 with hFd
  let e : ℕ → Fin 3 := fun k => if k = 0 then 0 else if k = 1 then 1 else 2
  let c : ℕ → ℝ := fun k => if k = 0 then 2 else if k = 1 then Real.sqrt 2
    else Real.sqrt (Real.sqrt 2)
  have h := tendsto_one_sub_iterate_div_of_chain (F := F)
    (Skeleton.isProbabilistic_offspringSystem isProperLaw_threeRuleLaw)
    (D := fun k => {e k}) (u := fun k => Pi.single (e k) 1) (v := fun k => Pi.single (e k) 1)
    (m := 2) (fun k _ => isBranchingPerronPair_singleton (e k)) (light := fun _ => False) (K := 0)
      (r := 1 / 2) le_rfl
    (by norm_num) (by norm_num) (fun S hS => hS.elim)
    (fun k hk R hR S hS hM => Or.inr (by
      obtain rfl : R = e k := hR
      rw [meanMatrix_threeRuleLaw] at hM
      have hS' : S ≠ e k := hS
      interval_cases k <;> rcases Fin.fin3_cases S with rfl | rfl | rfl <;>
        first
        | (exfalso; exact hS' rfl)
        | (refine ⟨0, ?_, rfl⟩; omega)
        | (refine ⟨1, ?_, rfl⟩; omega)
        | (exfalso; apply hM; norm_num [e, Matrix.cons_val_two])))
    (fun k hk => by
      interval_cases k <;> simp [e])
    (fun k hk => ⟨e (k + 1), rfl, e k, rfl, by
      rw [meanMatrix_threeRuleLaw]
      interval_cases k <;> norm_num [e, Matrix.cons_val_two]⟩)
    (c := c) (by
      change (2 : ℝ) = (_ / 2)⁻¹
      rw [hessianOne_threeRuleLaw]; norm_num)
    (fun k hk => by
      rw [hessianOne_threeRuleLaw, single_one_dotProduct, Matrix.mulVec_single_one,
        Matrix.col_apply, meanMatrix_threeRuleLaw]
      interval_cases k <;> norm_num [c, e, Matrix.cons_val_two])
    2 le_rfl
  have h2 := h.2 2 rfl
  have e1 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [e1] at h2
  simpa [c, e] using h2

end PricedGrammars.CriticalChainWitness
