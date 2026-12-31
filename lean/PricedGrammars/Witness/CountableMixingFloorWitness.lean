/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.LawClasses
import Mathlib.Algebra.Order.Ring.Star

/-!
# Witness: a finishing floor is not kept by the half-and-half law without boundedly many references
per production

The skeleton has rules `A`, `B` and `R_k` (`k ∈ ℕ`): `A → ε | ⟨B⟩`, `B → ε | ⟨A⟩`,
`R_k → ⟨A⟩^k | ⟨B⟩^k`; its productions have unboundedly many references. The law `Q` takes `ε` at
`A`, `⟨A⟩` at `B` and `⟨A⟩^k` at `R_k`; the law `Q'` takes `⟨B⟩` at `A`, `ε` at `B` and `⟨B⟩^k` at
`R_k`. Every derivation of either law has height at most two, so each has a finishing floor. The law
`Q½` with every row `(1/2, 1/2)` has `Q½(p|R) = Q(p|R)/2 + Q'(p|R)/2`, dominates `Q/2` and `Q'/2`,
and has no finishing floor: `Q½_{R_k}(height ≤ n + 1) = (1 - 2^{-n})^k → 0` as `k → ∞`. The law
`Q''` with the row of `Q'` at `A` and of `Q` elsewhere never finishes from `A`. So with unboundedly
many references per production a finishing floor does not pass under domination
(`PricedGrammars.CountableSkeleton.hasFinishingFloor_of_dominates` needs boundedly many references
per production).

## Main results

* `PricedGrammars.CountableSkeleton.MixingFloorWitness.hasFinishingFloor_firstLaw`,
  `PricedGrammars.CountableSkeleton.MixingFloorWitness.hasFinishingFloor_secondLaw` — both laws
  have a finishing floor (height two, mass one).
* `PricedGrammars.CountableSkeleton.MixingFloorWitness.halfLaw_rows` — the rows of `Q½` are the
  halves of those of `Q` and `Q'` added.
* `PricedGrammars.CountableSkeleton.MixingFloorWitness.not_hasFinishingFloor_halfLaw` — `Q½` has
  no finishing floor.
* `PricedGrammars.CountableSkeleton.MixingFloorWitness.not_hasBoundedRefs` — the productions have
  unboundedly many references.
* `PricedGrammars.CountableSkeleton.MixingFloorWitness.assemblyLaw_rows`,
  `PricedGrammars.CountableSkeleton.MixingFloorWitness.not_hasFinishingFloor_assemblyLaw` — the
  law `Q''` taking at each rule the row of `Q` or of `Q'` (`⟨B⟩` at `A`, `⟨A⟩` at `B`) has no
  finishing floor: per-rule assembly does not keep the general form of the floor.

## Modeling decisions

* The three laws are written out row by row; `Q½` is not formed from `Q` and `Q'`, and the
  relation between them is a theorem.

## Scope

A witness. Only the finishing floor is examined.

## Tags

witness, finishing floor, boundedly many references per production, class D
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace MixingFloorWitness

/-- **The skeleton**: `inl false` is `A`, `inl true` is `B`, `inr k` is `R_k`; every rule has two
productions, `false` and `true`: `A → ε | ⟨B⟩`, `B → ε | ⟨A⟩`, `R_k → ⟨A⟩^k | ⟨B⟩^k`. -/
abbrev mixSkeleton : CountableSkeleton (Bool ⊕ ℕ) where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult r := match r with
    | .inl false => fun b => if b then Finsupp.single (.inl true) 1 else 0
    | .inl true => fun b => if b then Finsupp.single (.inl false) 1 else 0
    | .inr k => fun b => if b then Finsupp.single (.inl true) k else Finsupp.single (.inl false) k

/-- **The law `Q`**: `ε` at `A`, `⟨A⟩` at `B`, `⟨A⟩^k` at `R_k`. -/
def firstLaw : mixSkeleton.ProperLaw where
  productionLaw r := match r with
    | .inl false => PMF.pure false
    | .inl true => PMF.pure true
    | .inr _ => PMF.pure false

/-- **The law `Q'`**: `⟨B⟩` at `A`, `ε` at `B`, `⟨B⟩^k` at `R_k`. -/
def secondLaw : mixSkeleton.ProperLaw where
  productionLaw r := match r with
    | .inl false => PMF.pure true
    | .inl true => PMF.pure false
    | .inr _ => PMF.pure true

/-- The row `(1/2, 1/2)` on two productions. -/
def halfRow : PMF Bool := PMF.ofFintype (fun _ => 2⁻¹) (by
  rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

/-- **The law `Q½`**: every row is `(1/2, 1/2)`. -/
def halfLaw : mixSkeleton.ProperLaw where
  productionLaw _ := halfRow

theorem halfLaw_apply (r : Bool ⊕ ℕ) (b : Bool) : halfLaw.rows r b = 2⁻¹ := rfl

/-- **`Q½` is the half-and-half of `Q` and `Q'`**, row by row. Here, on the skeleton `mixSkeleton`,
`Q` is `firstLaw`, `Q'` is `secondLaw` and `Q½` is `halfLaw`. -/
theorem halfLaw_rows (r : Bool ⊕ ℕ) (b : Bool) :
    halfLaw.rows r b = 2⁻¹ * firstLaw.rows r b + 2⁻¹ * secondLaw.rows r b := by
  rw [halfLaw_apply]
  rcases r with (_ | _) | _ <;> cases b <;>
    simp [firstLaw, secondLaw, ProperLaw.rows, PMF.pure_apply]

/-- `Q½` dominates `Q/2`. Here, on the skeleton `mixSkeleton`, `Q` is `firstLaw` and `Q½` is
`halfLaw`. -/
theorem half_mul_firstLaw_le (r : Bool ⊕ ℕ) (b : Bool) :
    2⁻¹ * firstLaw.rows r b ≤ halfLaw.rows r b := by
  rw [halfLaw_rows]; exact le_self_add

/-- `Q½` dominates `Q'/2`. Here, on the skeleton `mixSkeleton`, `Q'` is `secondLaw` and `Q½` is
`halfLaw`. -/
theorem half_mul_secondLaw_le (r : Bool ⊕ ℕ) (b : Bool) :
    2⁻¹ * secondLaw.rows r b ≤ halfLaw.rows r b := by
  rw [halfLaw_rows]; exact le_add_self

/-- **The productions of the skeleton `mixSkeleton` have unboundedly many references.** -/
theorem not_hasBoundedRefs : ¬ mixSkeleton.HasBoundedRefs := by
  rintro ⟨bd, hbd⟩
  have h := hbd (.inr (bd + 1)) false
  simp [refCount] at h

/-- **`Q` has a finishing floor**: every derivation has height at most two. Here, on the skeleton
`mixSkeleton`, `Q` is `firstLaw`. -/
theorem hasFinishingFloor_firstLaw : mixSkeleton.HasFinishingFloor firstLaw.rows := by
  refine ⟨2, 1, one_pos, fun r => ?_⟩
  rw [heightMass_eq_iterate]
  rcases r with (_ | _) | k <;>
    simp [Function.iterate_succ, generatingMap_apply, firstLaw, ProperLaw.rows, PMF.pure_apply,
      Finsupp.prod_single_index]

/-- **`Q'` has a finishing floor**: every derivation has height at most two. Here, on the skeleton
`mixSkeleton`, `Q'` is `secondLaw`. -/
theorem hasFinishingFloor_secondLaw : mixSkeleton.HasFinishingFloor secondLaw.rows := by
  refine ⟨2, 1, one_pos, fun r => ?_⟩
  rw [heightMass_eq_iterate]
  rcases r with (_ | _) | k <;>
    simp [Function.iterate_succ, generatingMap_apply, secondLaw, ProperLaw.rows, PMF.pure_apply,
      Finsupp.prod_single_index]

/-- The tree system of `Q½`, iterated from zero, has one value at `A` and at `B`, below one. Here,
on the skeleton `mixSkeleton`, `Q½` is `halfLaw`. -/
theorem iterate_halfLaw (n : ℕ) :
    (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl false) =
        (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl true) ∧
      (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl false) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨heq, hlt⟩ := ih
    simp only [Function.iterate_succ_apply', generatingMap_apply, tsum_fintype, Fintype.sum_bool,
      halfLaw_apply, if_true, Bool.false_eq_true, if_false, Finsupp.prod_zero_index,
      Finsupp.prod_single_index, pow_zero, pow_one]
    refine ⟨by rw [heq], ?_⟩
    calc 2⁻¹ * (mixSkeleton.generatingMap halfLaw.rows)^[n] 0 (.inl true) + 2⁻¹ * 1
        < 2⁻¹ * 1 + 2⁻¹ * 1 := by
          refine ENNReal.add_lt_add_right (by simp) ?_
          exact ENNReal.mul_lt_mul_right (by simp) (by simp) (heq ▸ hlt)
      _ = 1 := by rw [mul_one, ENNReal.inv_two_add_inv_two]

/-- **`Q½` has no finishing floor**. Here `Q½` is the law with every row `(1/2, 1/2)` on `A → ε |
⟨B⟩`, `B → ε | ⟨A⟩`, `R_k → ⟨A⟩^k | ⟨B⟩^k`: at each height the mass of the derivations of `R_k` of
at most that height tends to zero as `k → ∞`. -/
theorem not_hasFinishingFloor_halfLaw : ¬ mixSkeleton.HasFinishingFloor halfLaw.rows := by
  rintro ⟨n, c, hc, hfl⟩
  cases n with
  | zero =>
    have h := hfl (.inl false)
    rw [heightMass_eq_iterate, Function.iterate_zero, id, Pi.zero_apply] at h
    exact hc.ne' (le_antisymm h bot_le)
  | succ m =>
    obtain ⟨heq, hlt⟩ := iterate_halfLaw m
    set x := (mixSkeleton.generatingMap halfLaw.rows)^[m] 0 (.inl false) with hx
    have hk : ∀ k : ℕ, mixSkeleton.heightMass halfLaw.rows (m + 1) (.inr k) = x ^ k := fun k => by
      rw [heightMass_eq_iterate, Function.iterate_succ_apply', generatingMap_apply, tsum_fintype,
        Fintype.sum_bool]
      simp only [halfLaw_apply, if_true, Bool.false_eq_true, if_false]
      rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), ← heq, ← hx,
        ← mul_add, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    have hlim : Tendsto (fun k : ℕ => x ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hlt
    obtain ⟨k, hk'⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
    have h := hfl (.inr k)
    rw [hk] at h
    exact absurd h (not_le.2 hk')

/-- **The assembly `Q''`**: the row of `Q'` at `A` (`⟨B⟩`), the row of `Q` at `B` (`⟨A⟩`), and the
row of `Q` at every `R_k`. -/
def assemblyLaw : mixSkeleton.ProperLaw where
  productionLaw r := match r with
    | .inl false => PMF.pure true
    | .inl true => PMF.pure true
    | .inr _ => PMF.pure false

/-- **Each row of `Q''` is the row of `Q` or of `Q'` at that rule.** Here, on the skeleton
`mixSkeleton`, `Q` is `firstLaw`, `Q'` is `secondLaw` and `Q''` is their assembly `assemblyLaw`. -/
theorem assemblyLaw_rows (r : Bool ⊕ ℕ) :
    assemblyLaw.rows r = firstLaw.rows r ∨ assemblyLaw.rows r = secondLaw.rows r := by
  rcases r with (_ | _) | _
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- The tree system of `Q''`, iterated from zero, vanishes at `A` and at `B`: no derivation from `A`
or `B` finishes. Here, on the skeleton `mixSkeleton`, `Q''` is `assemblyLaw`. -/
theorem iterate_assemblyLaw (n : ℕ) :
    (mixSkeleton.generatingMap assemblyLaw.rows)^[n] 0 (.inl false) = 0 ∧
      (mixSkeleton.generatingMap assemblyLaw.rows)^[n] 0 (.inl true) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', generatingMap_apply, tsum_fintype, Fintype.sum_bool]
    simp only [assemblyLaw, ProperLaw.rows, PMF.pure_apply]
    simp only [mixSkeleton, ite_true, Bool.false_eq_true, ite_false, Finsupp.prod_zero_index]
    simp only [assemblyLaw] at ih
    simp [ih.1, ih.2]

/-- **Per-rule assembly does not keep a finishing floor**: `Q` and `Q'` have one
(`hasFinishingFloor_firstLaw`, `hasFinishingFloor_secondLaw`), `Q''` has none (its derivations from
`A` never finish). Here, on the skeleton `mixSkeleton`, `Q` is `firstLaw`, `Q'` is `secondLaw` and
`Q''` is their assembly `assemblyLaw`. -/
theorem not_hasFinishingFloor_assemblyLaw : ¬ mixSkeleton.HasFinishingFloor assemblyLaw.rows := by
  rintro ⟨n, c, hc, hfl⟩
  have h := hfl (.inl false)
  rw [heightMass_eq_iterate, (iterate_assemblyLaw n).1] at h
  exact hc.ne' (le_antisymm h bot_le)

end MixingFloorWitness

end CountableSkeleton

end PricedGrammars

end
