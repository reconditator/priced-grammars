/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses

/-!
# The size law of an irreducible critical grammar, as a case

At a proper law `Q` whose mean matrix is irreducible with strictly positive left and right fixed
vectors `u`, `v`, and with a production of positive probability having two references, every rule
finishes with probability one and the set of all rules is the one critical class. Every rule has
critical height one, and its size constant is `v_R √(Σ_T u_T / B)` with
`B = ½ Σ_T u_T Σ_p Q(p | T) ((Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²)`. The size law with any number of
critical classes then gives the size law of the irreducible grammar, along all sizes and along a
residue class.

## Main results

All at a proper law `Q` with irreducible mean matrix, `u`, `v` strictly positive fixed vectors of it
and a production of positive probability with at least two references.

* `PricedGrammars.Skeleton.extinctionVector_eq_one_of_isIrreducible` — every rule finishes with
  probability one.
* `PricedGrammars.Skeleton.isCriticalClass_iff_of_isIrreducible`,
  `PricedGrammars.Skeleton.isFinishingCriticalClass_iff_of_isIrreducible` — the set of all rules is
  the one critical class, and it finishes surely.
* `PricedGrammars.Skeleton.criticalHeight_of_isIrreducible` — every rule has critical height one.
* `PricedGrammars.Skeleton.sizeConstant_of_isIrreducible` — the size constant.

Two examples derive from the size law with any number of critical classes the statement of
`PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible_four_pi`, along all sizes,
and the asymptotic of `PricedGrammars.Skeleton.residueSizeLaw`, along a residue class.

## Modeling decisions

* `u` and `v` have any normalisation, as in the two theorems named above.

## Scope

* The residues of the rules satisfy the congruences of `PricedGrammars.Skeleton.residueSizeLaw`;
  they are not restated here.

## Tags

size law, irreducible, critical, Perron vector, size period, residue class
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u v : V → ℝ} (hu : ∀ R, 0 < u R)
  (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u) (hvm : G.meanMatrix Q *ᵥ v = v)
  (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
include hQ hM hu hum hnl

omit [DecidableEq V] in
/-- At an irreducible mean matrix with a strictly positive left fixed vector, and a production of
positive probability with at least two references, every rule finishes with probability one. Here
`Q` is a proper law. -/
theorem extinctionVector_eq_one_of_isIrreducible (R : V) : G.extinctionVector Q R = 1 := by
  rw [extinctionVector_eq_toReal_mass hQ, forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl,
    ENNReal.toReal_one]

/-- The set of all rules is the one critical class that finishes surely; there is a rule, by the
hypothesis on the production. Here `Q` is a proper law with irreducible mean matrix and a strictly
positive left fixed vector, and some production of positive probability has at least two references.
-/
theorem isFinishingCriticalClass_iff_of_isIrreducible (C : Set V) :
    G.IsFinishingCriticalClass Q C ↔ C = Set.univ := by
  have hconn : ∀ R S, Reachable (G.meanMatrix Q) R S := fun R S =>
    (isIrreducible_iff_stronglyConnectedOn_univ hM.nonneg).1 hM R trivial S trivial
  constructor
  · rintro ⟨⟨hC, -⟩, -⟩
    obtain ⟨c, hc⟩ := hC.nonempty
    exact Set.eq_univ_of_forall fun R => hC.maximal R ⟨c, hc, hconn R c⟩ ⟨c, hc, hconn c R⟩
  · rintro rfl
    have : Nonempty V := ⟨hnl.choose⟩
    refine ⟨⟨⟨Set.univ_nonempty, fun R _ S _ => hconn R S, fun _ _ _ => trivial⟩, ?_⟩,
      fun R _ => extinctionVector_eq_one_of_isIrreducible hQ hM hu hum hnl R⟩
    rw [blockOn_univ]
    exact spectralRadius_eq_one_of_isIrreducible_vecMul_eq hM hu hum

/-- The whole rule set is the one critical class. Here `Q` is a proper law with irreducible mean
matrix and a strictly positive left fixed vector, and some production of positive probability has at
least two references. -/
theorem isCriticalClass_iff_of_isIrreducible (C : Set V) :
    IsCriticalClass (G.meanMatrix Q) C ↔ C = Set.univ := by
  rw [← isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl C]
  exact ⟨fun h => ⟨h, fun R _ => extinctionVector_eq_one_of_isIrreducible hQ hM hu hum hnl R⟩,
    fun h => h.1⟩

/-- The one critical class has height one. Here `Q` is a proper law with irreducible mean matrix and
a strictly positive left fixed vector, and some production of positive probability has at least two
references. -/
theorem classHeight_univ_of_isIrreducible : classHeight (G.meanMatrix Q) Set.univ = 1 := by
  have hiff := isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl
  have hC := (hiff Set.univ).2 rfl
  have h0 := meanMatrix_nonneg_of_isProperLaw hQ
  refine le_antisymm (not_lt.1 fun h => ?_) (one_le_classHeight h0 hC.1)
  obtain ⟨C, hC', h2, -⟩ := exists_classAbove_of_two_le h0 h
  exact h2.1 ((hiff C).1 (hC.of_classAbove hQ hC' h2)).symm

/-- Every rule has critical height one. Here `Q` is a proper law with irreducible mean matrix and a
strictly positive left fixed vector, and some production of positive probability has at least two
references. -/
theorem criticalHeight_of_isIrreducible (R : V) : G.criticalHeight Q R = 1 := by
  classical
  have hiff := isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl
  refine le_antisymm (criticalHeight_le_one_of_unique_isFinishingCriticalClass hQ hiff R) ?_
  obtain ⟨n, hn⟩ := MonotonePolySystem.sizes_nonempty (leastSolution_conditionedSystem hQ) (R, 0)
  rw [sizes_conditionedSystem hQ
    ((extinctionVector_eq_one_of_isIrreducible hQ hM hu hum hnl R).symm ▸
    one_pos)] at hn
  obtain ⟨τ, hτ, hp⟩ := mem_sizeSupport_iff.1 hn
  rw [← classHeight_univ_of_isIrreducible hQ hM hu hum hnl]
  exact Finset.le_sup (f := classHeight (G.meanMatrix Q)) (Finset.mem_filter.2
    ⟨Finset.mem_univ _, (hiff _).2 rfl, n, τ, hτ, hp, .root τ, trivial⟩)

omit [DecidableEq V] in
/-- All rules have the same size period, a positive number. Here `Q` is a proper law with
irreducible mean matrix and a strictly positive left fixed vector, and some production of positive
probability has at least two references. -/
theorem exists_sizePeriod_eq_of_isIrreducible :
    ∃ d, 0 < d ∧ ∀ R, sizePeriod (G.sizeSupport Q R) = d := by
  classical
  obtain ⟨d, hd, h⟩ := exists_sizePeriod_eq_of_isFinishingCriticalClass hQ
    ((isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl Set.univ).2 rfl)
  exact ⟨d, hd, fun R => h R (Set.mem_univ R)⟩

include hv hvm

/-- The size constant of an irreducible critical grammar for the normalisation `u ⬝ v = 1` is
`c_R = v_R √((Σ_T u_T) / B)`, `B` the class constant. Here `Q` is a proper law with irreducible mean
matrix, `u` and `v` are strictly positive left and right fixed vectors of it, and some production of
positive probability has at least two references. -/
theorem sizeConstant_of_isIrreducible_of_dotProduct_eq_one (huv : u ⬝ᵥ v = 1) (R : V) :
    G.sizeConstant Q hQ R =
      v R * √((∑ T, u T) / classConstant (G.offspringSystem Q hQ.1) u v) := by
  have hpair : IsClassPerronPair (G.meanMatrix Q) Set.univ u v :=
    ⟨fun i _ => ⟨hu i, hv i⟩, fun i hi => absurd trivial hi, by rwa [blockOn_univ],
      by rwa [blockOn_univ], huv⟩
  rw [sizeConstant_eq_of_mem_isFinishingCriticalClass hQ
    ((isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl _).2 rfl) hpair
      (Set.mem_univ R),
    classHeight_univ_of_isIrreducible hQ hM hu hum hnl]
  simp

/-- **The size constant of an irreducible critical grammar** is `c_R = v_R √(Σ_T u_T / B)`,
`B = ½ Σ_T u_T Σ_p Q(p | T) ((Σ_S c_p(S) v_S)² − Σ_S c_p(S) v_S²)`, for `u`, `v` of any
normalisation. Here `Q` is a proper law with irreducible mean matrix, `u` and `v` are strictly
positive left and right fixed vectors of it, and some production of positive probability has at
least two references. -/
theorem sizeConstant_of_isIrreducible (R : V) :
    G.sizeConstant Q hQ R = v R * √((∑ T, u T) / ((∑ T, u T * ∑ p : G.Production T,
      Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2)) := by
  have : Nonempty V := ⟨R⟩
  have hs : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty
  set t := (u ⬝ᵥ v)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hs
  have h := sizeConstant_of_isIrreducible_of_dotProduct_eq_one (v := t • v) hQ hM hu
    (fun S => mul_pos ht0 (hv S)) hum (by rw [mulVec_smul, hvm]) hnl
    (by rw [dotProduct_smul, smul_eq_mul, ht, inv_mul_cancel₀ hs.ne']) R
  have hB : classConstant (G.offspringSystem Q hQ.1) u (t • v) =
      t ^ 2 * classConstant (G.offspringSystem Q hQ.1) u v := by
    rw [classConstant, classConstant, MonotonePolySystem.hessianOne_smul, dotProduct_smul,
      smul_eq_mul, mul_div_assoc]
  rw [h, hB, mul_comm (t ^ 2), ← div_div, Real.sqrt_div' _ (sq_nonneg t), Real.sqrt_sq ht0.le,
    Pi.smul_apply, smul_eq_mul, mul_comm t, mul_assoc, mul_div_cancel₀ _ ht0.ne']
  rfl

omit [DecidableEq V] hQ hM hu hum hnl hv hvm in
/-- `√(a / b) / (2 √π) = √(a / (4 π b))`. -/
theorem _root_.Real.sqrt_div_div_two_mul_sqrt_pi (a b : ℝ) :
    √(a / b) / (2 * √Real.pi) = √(a / (4 * Real.pi * b)) := by
  have h : a / (4 * Real.pi * b) = a / b / (2 ^ 2 * Real.pi) := by
    rw [div_div]
    congr 1
    ring
  rw [h, Real.sqrt_div' (a / b) (by positivity), Real.sqrt_mul (by positivity) Real.pi,
    Real.sqrt_sq two_pos.le]

omit [DecidableEq V] in
/- **The size law along all sizes**: when every rule has two consecutive sizes,
`Q_R(|τ| = n) ~ v_R √(Σ_T u_T / (4π B)) n^{−3/2}`. The irreducible case of the size law gives the
statement of `PricedGrammars.Skeleton.isEquivalent_toReal_strataSum_of_isIrreducible_four_pi`
again. -/
example
    (haper : ∀ R, ∃ n, 0 < G.strataSum Q R n 1 ∧ 0 < G.strataSum Q R (n + 1) 1) (R : V) :
    IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
      (fun n : ℕ => v R * √((∑ T, u T) / (4 * Real.pi * ((∑ T, u T * ∑ p : G.Production T,
        Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 - ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  classical
  have hk := criticalHeight_of_isIrreducible hQ hM hu hum hnl R
  have h := isEquivalent_toReal_strataSum_of_sizePeriod_eq_one hQ hk.ge fun C _ _ _ S _ => by
    obtain ⟨n, h1, h2⟩ := haper S
    have h3 := (dvd_sizePeriod_iff _ _).1 dvd_rfl (n + 1) (show n + 1 ∈ G.sizeSupport Q S from h2)
      n (show n ∈ G.sizeSupport Q S from h1)
    rw [Nat.cast_succ, add_sub_cancel_left] at h3
    exact Nat.cast_eq_one.1 (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) h3)
  rw [hk, Real.inv_two_div_Gamma_one_sub, extinctionVector_eq_one_of_isIrreducible hQ hM hu hum hnl,
    sizeConstant_of_isIrreducible hQ hM hu hv hum hvm hnl] at h
  refine h.congr_right (.of_forall fun n => ?_)
  rw [← Real.sqrt_div_div_two_mul_sqrt_pi,
    show -(1 + ((2 : ℝ) ^ 1)⁻¹) = -(3 / 2 : ℝ) by norm_num]
  ring

omit [DecidableEq V] in
/- **The size law along the residue class of a rule**: with `d` the size period of the rules, the
sizes of `R` lie in one residue class `r` modulo `d`, the probability of every other size is zero,
and along `n = r + d m`
`Q_R(|τ| = n) ~ d · v_R √(Σ_T u_T / (4π B)) n^{−3/2}`. The irreducible case of the size law gives
the asymptotic of `PricedGrammars.Skeleton.residueSizeLaw` again. -/
example (R : V) :
    ∃ r < sizePeriod (G.sizeSupport Q R),
      (∀ n, n % sizePeriod (G.sizeSupport Q R) ≠ r → G.strataSum Q R n 1 = 0) ∧
      IsEquivalent atTop
        (fun m : ℕ => (G.strataSum Q R (r + sizePeriod (G.sizeSupport Q R) * m) 1).toReal)
        (fun m : ℕ => sizePeriod (G.sizeSupport Q R) * (v R * √((∑ T, u T) / (4 * Real.pi *
          ((∑ T, u T * ∑ p : G.Production T, Q T p * ((∑ S, (G.mult T p S : ℝ) * v S) ^ 2 -
            ∑ S, (G.mult T p S : ℝ) * v S ^ 2)) / 2))) *
              ((r + sizePeriod (G.sizeSupport Q R) * m : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
  classical
  obtain ⟨r, hr, h0, h⟩ := sizeLaw_of_unique_isFinishingCriticalClass hQ
    (isFinishingCriticalClass_iff_of_isIrreducible hQ hM hu hum hnl) (Set.mem_univ R)
  refine ⟨r, hr, h0, h.congr_right (.of_forall fun m => ?_)⟩
  rw [← Real.sqrt_div_div_two_mul_sqrt_pi, sizeConstant_of_isIrreducible hQ hM hu hv hum hvm hnl]
  ring

end PricedGrammars.Skeleton
