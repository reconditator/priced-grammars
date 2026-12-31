/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.LinePathBound

/-!
# A finite supercritical law with unfinished mass at a core rule

Two rules `A`, `B` (`false`, `true`): `A → ⟨B⟩ | a` at `(1/2, 1/2)` and
`B → ⟨B⟩⟨B⟩ | ⟨A⟩ | b` at `(4/5, 1/10, 1/10)`. The local rate at `B` is at least
`M(B, B) = 8/5 > 1`. Cut at the core rule set `{A}`, the killed region's tree system reads
`q(B) = (4/5)·q(B)² + 1/5`, `q(A) = (1/2)·q(B) + 1/2`, whose least solution is
`(q(A), q(B)) = (5/8, 1/4)`: the row mass at `A` is `5/8` and the unfinished mass
`em_{{A}}(A) = 3/8`. At a finite law above rate one the unfinished mass at a core rule can be
positive.

## Main definitions

* `CountableSkeleton.SupercriticalCoreRuleWitness.supercriticalPair` — the skeleton.
* `CountableSkeleton.SupercriticalCoreRuleWitness.supercriticalPairRow`,
  `CountableSkeleton.SupercriticalCoreRuleWitness.supercriticalPairLaw` — the rows and the law.

## Main results

All names are in the witness namespace
`PricedGrammars.CountableSkeleton.SupercriticalCoreRuleWitness`.

* `eight_fifths_le_localRate` — `8/5 ≤ ρ_loc(B)`.
* `rowMass_supercriticalPairLaw` — the row mass at `{A}` is `(5/8, 1/4)` at `(A, B)`.
* `unfinishedMass_supercriticalPairLaw` — `em_{{A}}(A) = 3/8`.

## Modeling decisions

* The rows are real numbers read in `[0, ∞]` through `ENNReal.ofReal`; nothing is priced here (a
  read law). The row mass at each rule is the finishing probability of the killed region
  (`CountableSkeleton.rowMass_eq_extinctionVector`).

## Scope

A witness: one finite law.

## Tags

witness, core rule set, unfinished mass, supercritical, finite skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SupercriticalCoreRuleWitness

/-- The productions: two at `A` (`false`), three at `B` (`true`). -/
abbrev SupercriticalPairProd : Bool → Type
  | false => Fin 2
  | true => Fin 3

/-- The references of the productions: `⟨B⟩ | a` at `A`, `⟨B⟩⟨B⟩ | ⟨A⟩ | b` at `B`. -/
def supercriticalPairMult : ∀ b, SupercriticalPairProd b → Bool →₀ ℕ
  | false => ![Finsupp.single true 1, 0]
  | true => ![Finsupp.single true 2, Finsupp.single false 1, 0]

/-- **The skeleton** `A → ⟨B⟩ | a`, `B → ⟨B⟩⟨B⟩ | ⟨A⟩ | b` (`A = false`, `B = true`). -/
abbrev supercriticalPair : CountableSkeleton Bool where
  Production := SupercriticalPairProd
  countable b := by cases b <;> infer_instance
  nonempty b := by cases b <;> infer_instance
  mult := supercriticalPairMult

/-- The rows `(1/2, 1/2)` at `A` and `(4/5, 1/10, 1/10)` at `B`. -/
def supercriticalPairRow : ∀ b, SupercriticalPairProd b → ℝ
  | false => ![1 / 2, 1 / 2]
  | true => ![4 / 5, 1 / 10, 1 / 10]

/-- **The law of the supercritical pair**, with the rows `supercriticalPairRow`. -/
def supercriticalPairLaw : supercriticalPair.ProperLaw where
  productionLaw
    | false => PMF.ofFintype (fun p : Fin 2 => ENNReal.ofReal (supercriticalPairRow false p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by
          fin_cases p <;> norm_num [supercriticalPairRow]]
        rw [Fin.sum_univ_two]
        norm_num [supercriticalPairRow])
    | true => PMF.ofFintype (fun p : Fin 3 => ENNReal.ofReal (supercriticalPairRow true p)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => by
          fin_cases p <;> norm_num [supercriticalPairRow]]
        rw [Fin.sum_univ_three]
        simp [supercriticalPairRow, Matrix.cons_val]
        norm_num)

theorem supercriticalPairLaw_rows (b : Bool) (p : SupercriticalPairProd b) :
    supercriticalPairLaw.rows b p = ENNReal.ofReal (supercriticalPairRow b p) := by
  cases b <;> rfl

/-- **The local rate at `B` is at least `8/5`**: `M(B, B) = 2·(4/5)`. Here the law is that of the
supercritical pair. -/
theorem eight_fifths_le_localRate :
    ENNReal.ofReal (8 / 5) ≤ supercriticalPair.localRate supercriticalPairLaw.rows true := by
  rw [localRate_eq]
  have h := NonnegKernel.pow_apply_self_le_convergenceNorm_pow
    (supercriticalPair.meanMatrix supercriticalPairLaw.rows) true 1
  rw [pow_one, pow_one] at h
  refine le_trans (le_of_eq ?_) h
  rw [meanMatrix_apply, tsum_fintype]
  change _ = ∑ p : Fin 3,
    supercriticalPairLaw.rows true p * (supercriticalPairMult true p true : ℝ≥0∞)
  rw [Fin.sum_univ_three]
  simp only [supercriticalPairLaw_rows, supercriticalPairMult, supercriticalPairRow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Finsupp.single_eq_same, Finsupp.single_apply]
  simp only [Bool.false_eq_true, if_false, Nat.cast_zero, mul_zero, add_zero]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ### The row mass at `{A}` -/

/-- The tree system of the supercritical pair's law on the region killed at `{A}`, at `A`:
`(1/2)·s(B) + 1/2`. -/
theorem generatingMap_killed_false (s : Bool → ℝ≥0∞) :
    (supercriticalPair.killedRegion {false}).generatingMap supercriticalPairLaw.rows s false =
      ENNReal.ofReal (1 / 2) * s true + ENNReal.ofReal (1 / 2) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 2, supercriticalPairLaw.rows false p *
    ((supercriticalPair.killedRegion {false}).mult false p).prod (fun S k => s S ^ k) = _
  have h0 : (supercriticalPair.killedRegion {false}).mult false 0 = Finsupp.single true 1 := by
    ext S; rw [killedRegion_mult_apply]; cases S <;> simp [supercriticalPairMult]
  have h1 : (supercriticalPair.killedRegion {false}).mult false 1 = 0 := by
    ext S; rw [killedRegion_mult_apply]; cases S <;> simp [supercriticalPairMult]
  rw [Fin.sum_univ_two, h0, h1, Finsupp.prod_single_index (by simp), Finsupp.prod_zero_index,
    pow_one, mul_one, supercriticalPairLaw_rows, supercriticalPairLaw_rows]
  simp [supercriticalPairRow]

/-- The tree system of the supercritical pair's law on the region killed at `{A}`, at `B`:
`(4/5)·s(B)² + 1/10 + 1/10`. -/
theorem generatingMap_killed_true (s : Bool → ℝ≥0∞) :
    (supercriticalPair.killedRegion {false}).generatingMap supercriticalPairLaw.rows s true =
      ENNReal.ofReal (4 / 5) * s true ^ 2 + ENNReal.ofReal (1 / 10) +
        ENNReal.ofReal (1 / 10) := by
  rw [generatingMap_apply, tsum_fintype]
  change ∑ p : Fin 3, supercriticalPairLaw.rows true p *
    ((supercriticalPair.killedRegion {false}).mult true p).prod (fun S k => s S ^ k) = _
  have h0 : (supercriticalPair.killedRegion {false}).mult true 0 = Finsupp.single true 2 := by
    ext S; rw [killedRegion_mult_apply]; cases S <;> simp [supercriticalPairMult]
  have h1 : (supercriticalPair.killedRegion {false}).mult true 1 = 0 := by
    ext S; rw [killedRegion_mult_apply]; cases S <;> simp [supercriticalPairMult]
  have h2 : (supercriticalPair.killedRegion {false}).mult true 2 = 0 := by
    ext S; rw [killedRegion_mult_apply]; cases S <;> simp [supercriticalPairMult]
  rw [Fin.sum_univ_three, h0, h1, h2, Finsupp.prod_single_index (by simp),
    Finsupp.prod_zero_index, mul_one, mul_one, supercriticalPairLaw_rows,
    supercriticalPairLaw_rows, supercriticalPairLaw_rows]
  simp [supercriticalPairRow]

/-- **The row mass at `{A}`** is `5/8` at `A` and `1/4` at `B` for the supercritical pair and its
law. -/
theorem rowMass_supercriticalPairLaw :
    supercriticalPair.rowMass supercriticalPairLaw.rows {false} =
      fun b => if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (5 / 8) := by
  rw [rowMass_eq_extinctionVector]
  have hq := generatingMap_extinctionVector (G := supercriticalPair.killedRegion {false})
    supercriticalPairLaw.rows
  set q := (supercriticalPair.killedRegion {false}).extinctionVector supercriticalPairLaw.rows
  set s : Bool → ℝ≥0∞ := fun b => if b then ENNReal.ofReal (1 / 4) else ENNReal.ofReal (5 / 8)
  have hfix : ∀ b,
      (supercriticalPair.killedRegion {false}).generatingMap supercriticalPairLaw.rows s b =
        s b := by
    intro b
    cases b
    · rw [generatingMap_killed_false]
      simp only [s, if_true, Bool.false_eq_true, if_false]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    · rw [generatingMap_killed_true]
      simp only [s, if_true]
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hle : q ≤ s := extinctionVector_le_of_generatingMap_le fun b => (hfix b).le
  have hB : q true = ENNReal.ofReal (1 / 4) := by
    have hBle : q true ≤ ENNReal.ofReal (1 / 4) := by simpa [s] using hle true
    have heq := congrFun hq true
    rw [generatingMap_killed_true] at heq
    have hfin : q true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBle
    set x := (q true).toReal with hx
    have hxq : q true = ENNReal.ofReal x := (ENNReal.ofReal_toReal hfin).symm
    rw [hxq] at heq hBle ⊢
    have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_pow hx0, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num)] at heq
    have hx14 : x ≤ 1 / 4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hBle
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) hx0).1 heq
    congr 1
    nlinarith
  ext b
  cases b
  · have heq := congrFun hq false
    rw [generatingMap_killed_false, hB, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at heq
    simp only [s, Bool.false_eq_true, if_false]
    rw [← heq]
    norm_num
  · simp only [s, if_true]
    exact hB

/-- **The unfinished mass at the core rule `A` is `3/8`** for the supercritical pair and its law. -/
theorem unfinishedMass_supercriticalPairLaw :
    supercriticalPair.unfinishedMass supercriticalPairLaw.rows {false} false =
      ENNReal.ofReal (3 / 8) := by
  rw [unfinishedMass, rowMass_supercriticalPairLaw]
  simp only [Bool.false_eq_true, if_false]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
  norm_num

end SupercriticalCoreRuleWitness

end CountableSkeleton

end PricedGrammars
