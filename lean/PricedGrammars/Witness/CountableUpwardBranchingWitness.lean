/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.OneCounterPattern
import Mathlib.Algebra.Order.Ring.Star

/-!
# A one-counter pattern whose global rate at the boundary misses the interior

`R_0 → a` and `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | b` at even odds. From `R_0` nothing grows, so the global
rate there is zero, while the least interior mean is one. The mean matrix is not irreducible.

## Main results

* `CountableSkeleton.UpwardBranchingWitness.globalRate_ne_max` — the global rate at `R_0` is zero
  and the least interior mean one.

## Modeling decisions

* One rule per level, one boundary level; the law is uniform on the productions of every rule.

## Scope

* One pattern, at the boundary rule.

## Tags

witness, one-counter pattern, global rate, irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open Filter Topology Finset

namespace PricedGrammars

namespace CountableSkeleton

namespace UpwardBranchingWitness

open OneCounterPattern

/-- **The pattern**: `R_0 → a`, and `R_n → ⟨R_{n+1}⟩⟨R_{n+1}⟩ | b` in the interior. -/
def upBranching : OneCounterPattern Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Bool
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := 0
  interiorMult _ b := if b then Finsupp.single (1, ()) 2 else 0
  neg_nBd_le_shift _ b y hy := by
    cases b
    · simp at hy
    · by_cases h : y = (1, ())
      · rw [h]; norm_num
      · rw [if_pos rfl, Finsupp.single_eq_of_ne h] at hy; exact absurd rfl hy

/-- Each rule of the one-counter grammar of `upBranching` has finitely many productions. -/
instance (R : ℕ × Unit) : Finite ((oneCounter upBranching).Production R) := by
  have : Finite (upBranching.BoundaryProduction R.1 R.2) := inferInstanceAs (Finite Unit)
  have : Finite (upBranching.InteriorProduction R.2) := inferInstanceAs (Finite Bool)
  exact inferInstanceAs (Finite {_s : _ ⊕ _ // _})

/-- Each rule of the one-counter grammar of `upBranching` has at least one production. -/
instance (R : ℕ × Unit) : Nonempty ((oneCounter upBranching).Production R) :=
  (oneCounter upBranching).nonempty R

/-- **The law** of the pattern `upBranching`: uniform on the productions of every rule. -/
def evenLaw : (oneCounter upBranching).ProperLaw where
  productionLaw R :=
    letI := Fintype.ofFinite ((oneCounter upBranching).Production R)
    PMF.uniformOfFintype _

/-- The rows of `evenLaw`: every production has probability one over the number of productions at
its rule. -/
theorem evenLaw_rows (R : ℕ × Unit) (p : (oneCounter upBranching).Production R) :
    evenLaw.rows R p = (Nat.card ((oneCounter upBranching).Production R) : ℝ≥0∞)⁻¹ := by
  let i := Fintype.ofFinite ((oneCounter upBranching).Production R)
  change PMF.uniformOfFintype _ p = _
  rw [PMF.uniformOfFintype_apply, Nat.card_eq_fintype_card]

/-- The interior rows of `evenLaw` are `1/2`. -/
theorem evenLaw_interior {n : ℕ} (hn : upBranching.nBd ≤ n) (p : Bool) :
    evenLaw.rows (n, ()) (upBranching.interiorProd hn (φ := ()) p) = 2⁻¹ := by
  rw [evenLaw_rows, ← Nat.card_congr (upBranching.interiorEquiv hn ())]
  change ((Nat.card Bool : ℕ) : ℝ≥0∞)⁻¹ = _
  simp

/-- **The global rate can lie below the least interior mean**: on the productive pattern
`upBranching` at `evenLaw`, a strictly positive homogeneous law, the global rate at `R_0` is zero
and the least interior mean is one. -/
theorem globalRate_ne_max :
    (oneCounter upBranching).Productive ∧ IsPositiveLaw evenLaw ∧
      upBranching.IsLawHomogeneous evenLaw ∧
      (oneCounter upBranching).globalRate evenLaw.rows (0, ()) = 0 ∧
      upBranching.interiorMeanMin evenLaw.rows () = 1 := by
  have hM : ∀ S, (oneCounter upBranching).meanMatrix evenLaw.rows (0, ()) S = 0 := fun S => by
    rw [meanMatrix_apply]
    refine ENNReal.tsum_eq_zero.2 fun p => ?_
    match p with
    | ⟨Sum.inl b, h⟩ => exact mul_eq_zero.2 (Or.inr Nat.cast_zero)
    | ⟨Sum.inr b, h⟩ => exact absurd (h.2 (by simp [upBranching])) (by simp)
  refine ⟨fun R => ?_, fun R p => ?_, fun n hn φ p => ?_, ?_, ?_⟩
  · by_cases hR : R.1 < upBranching.nBd
    · exact .step (R := R) ⟨Sum.inl (() : Unit), iff_of_true rfl hR⟩
        fun S hS => absurd rfl hS
    · exact .step (R := R) ⟨Sum.inr false, iff_of_false Bool.false_ne_true hR⟩
        fun S hS => absurd rfl hS
  · have := evenLaw_rows R p
    rw [ProperLaw.rows_apply] at this
    rw [this]; simp
  · obtain rfl : φ = () := rfl
    rw [evenLaw_interior hn p]
    exact (evenLaw_interior le_rfl p).symm
  · rw [globalRate, NonnegKernel.rowGrowthRate]
    refine (Filter.limsup_congr (v := fun _ => 0) ?_).trans (Filter.limsup_const _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [(NonnegKernel.pow_succ_smul _ _ _).2, NonnegKernel.smul_apply]
    simp_rw [hM, zero_mul, tsum_zero]
    exact ENNReal.zero_rpow_of_pos (by positivity)
  · have hz : ∀ z : ℝ, upBranching.interiorMean evenLaw.rows () z = z := fun z => by
      rw [interiorMean]
      change ∑ p : Bool, _ = _
      rw [Fintype.sum_bool]
      have h1 : ∀ p : Bool,
          (upBranching.interiorRow evenLaw.rows () p).toReal = 2⁻¹ := fun p => by
        exact (congrArg ENNReal.toReal (evenLaw_interior le_rfl p)).trans (by simp)
      rw [h1, h1]
      have h2 : upBranching.shiftPolynomial (φ := ()) false z = 0 := by
        change ∑ y ∈ (0 : ℤ × Unit →₀ ℕ).support, _ = _
        simp
      have h3 : upBranching.shiftPolynomial (φ := ()) true z = 2 * z := by
        change ∑ y ∈ (Finsupp.single ((1 : ℤ), ()) 2).support,
          ((Finsupp.single ((1 : ℤ), ()) 2 : ℤ × Unit →₀ ℕ) y : ℝ) * z ^ y.1 = _
        rw [Finsupp.support_single _ two_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]
        simp
      rw [h2, h3]; ring
    rw [interiorMeanMin]
    simp_rw [hz]
    refine le_antisymm (ciInf_le_of_le ⟨1, ?_⟩ ⟨1, Set.mem_Ici.2 le_rfl⟩ le_rfl)
      (le_ciInf fun z => z.2)
    rintro _ ⟨z, rfl⟩; exact z.2

end UpwardBranchingWitness

end CountableSkeleton

end PricedGrammars
