/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterPattern
public import PricedGrammars.Witness.CountableKilledLinearWalkWitness
import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Countable.Finishing
import PricedGrammars.Witness.CountableOneCounterFinishingWitness

/-!
# Strict positivity at a nondegenerate interior: a witness

The pattern `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩` (`n ≥ 1`), one
rule per level, boundary `1`, at the law `(1, 0)` on `R_0` and `(7/10, 3/10, 0)` in the interior.
The skeleton is productive and its interior is nondegenerate (the third interior production has two
references); the law is law-homogeneous with an irreducible mean matrix, `ρ_loc ≤ 11/12` at every
rule, `mp_min ≤ 1` and `ρ_glob ≤ 1` at every rule; yet the finishing probabilities are zero. So
strict positivity cannot be dropped from
`OneCounterPattern.isFinishing_iff_globalRate_le_one_of_not_isDegenerateInterior` (finishing iff
`ρ_glob ≤ 1`) nor from
`OneCounterPattern.isFinishing_iff_interiorMeanMin_le_one_of_nondegenerate` (at `ρ_loc < 1`,
finishing iff `mp_min ≤ 1`).

## Main definitions

* `OneCounterPattern.OneCounterNondegenerateWitness.branchPattern` — the pattern.
* `OneCounterPattern.OneCounterNondegenerateWitness.branchLaw` — the law.

## Main results

* `OneCounterPattern.OneCounterNondegenerateWitness.positive_needed_nondegenerate_witness`

## Modeling decisions

* Nondegeneracy is the skeleton's property (`OneCounterPattern.IsDegenerateInterior` reads the
  references of the interior productions). Here the branching production has probability zero: the
  interior is nondegenerate as a skeleton, and the law moves as a walk with up-drift `2/5`.
* `ρ_loc` is bounded by the test vector `n ↦ (2/3)^n`, which the mean matrix maps to at most
  `11/12` times itself.

## Scope

* Witness only. No witness is given in which a branching production has positive probability.

## Tags

one-counter pattern, finishing, nondegenerate interior, witness
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterNondegenerateWitness

open CountableSkeleton OneCounterFinishingWitness OneCounterWalkWitness

/-- The interior reference multisets: one reference up, one reference down, two references up. -/
def branchMult : Fin 3 → (ℤ × Unit) →₀ ℕ :=
  ![Finsupp.single (1, ()) 1, Finsupp.single (-1, ()) 1, Finsupp.single (1, ()) 2]

/-- **The pattern** `R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩`. -/
abbrev branchPattern : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Fin 2
  InteriorProduction _ := Fin 3
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult n _ p := (KilledLinearWalkWitness.mult n p).mapDomain fun m => (m, ())
  interiorMult _ p := branchMult p
  neg_nBd_le_shift _ p y hy := by
    fin_cases p <;> simp only [branchMult, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Finsupp.single_apply_ne_zero] at hy <;> obtain ⟨rfl, -⟩ := hy <;> simp

/-- The rows: `(1, 0)` at `R_0`, `(7/10, 3/10, 0)` in the interior. -/
def branchRows : ∀ R, (oneCounter branchPattern).Production R → ℝ≥0∞ :=
  fun _ s => Sum.elim (fun b => (PMF.pure (0 : Fin 2)) b)
    (fun p => ((![7 / 10, 3 / 10, 0] : Fin 3 → ℝ≥0) p : ℝ≥0∞)) s.1

theorem tsum_branchRows (R : ℕ × Unit) : ∑' s, branchRows R s = 1 := by
  obtain ⟨n, ⟨⟩⟩ := R
  by_cases hn : n < 1
  · rw [← (branchPattern.boundaryEquiv hn ()).tsum_eq]
    exact (PMF.pure (0 : Fin 2)).tsum_coe
  · rw [← (branchPattern.interiorEquiv (not_lt.1 hn) ()).tsum_eq, tsum_fintype,
      Fin.sum_univ_three]
    change ((7 / 10 : ℝ≥0) : ℝ≥0∞) + ((3 / 10 : ℝ≥0) : ℝ≥0∞) + ((0 : ℝ≥0) : ℝ≥0∞) = 1
    rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
    congr 1
    rw [← NNReal.coe_inj]
    push_cast
    norm_num

/-- **The law** of the witness. -/
def branchLaw : (oneCounter branchPattern).ProperLaw where
  productionLaw R := ⟨branchRows R, ENNReal.summable.hasSum_iff.mpr (tsum_branchRows R)⟩

theorem interiorMultAt_branch (n : ℕ) :
    branchPattern.interiorMultAt (n + 1) (φ := ()) (0 : Fin 3) = Finsupp.single (n + 2, ()) 1 ∧
      branchPattern.interiorMultAt (n + 1) (φ := ()) (1 : Fin 3) = Finsupp.single (n, ()) 1 := by
  constructor <;> ext ⟨m, ⟨⟩⟩ <;>
    simp only [interiorMultAt_apply, Finsupp.single_apply, Prod.mk.injEq, and_true] <;>
    simp only [branchMult, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finsupp.single_apply, Prod.mk.injEq, and_true]
  · simp only [show (1 = (m : ℤ) - ((n + 1 : ℕ) : ℤ)) ↔ (n + 2 = m) by omega]
  · simp only [show (-1 = (m : ℤ) - ((n + 1 : ℕ) : ℤ)) ↔ (n = m) by omega]

/-- The mean matrix of the nondegenerate-interior witness law at an interior rule:
`(M f)(R_{n+1}) = (7/10) f(R_{n+2}) + (3/10) f(R_n)`. -/
theorem meanMatrix_smul_branch_succ (f : ℕ × Unit → ℝ≥0∞) (n : ℕ) :
    ((oneCounter branchPattern).meanMatrix branchLaw.rows • f) (n + 1, ()) =
      ((7 / 10 : ℝ≥0) : ℝ≥0∞) * f (n + 2, ()) + ((3 / 10 : ℝ≥0) : ℝ≥0∞) * f (n, ()) := by
  rw [meanMatrix_smul_apply,
    ← (branchPattern.interiorEquiv (Nat.le_add_left 1 n) ()).tsum_eq, tsum_fintype,
    Fin.sum_univ_three]
  change ((7 / 10 : ℝ≥0) : ℝ≥0∞) *
      ∑ S ∈ (branchPattern.interiorMultAt (n + 1) (φ := ()) (0 : Fin 3)).support,
        ((branchPattern.interiorMultAt (n + 1) (φ := ()) (0 : Fin 3)) S : ℝ≥0∞) * f S +
    ((3 / 10 : ℝ≥0) : ℝ≥0∞) *
      ∑ S ∈ (branchPattern.interiorMultAt (n + 1) (φ := ()) (1 : Fin 3)).support,
        ((branchPattern.interiorMultAt (n + 1) (φ := ()) (1 : Fin 3)) S : ℝ≥0∞) * f S +
    ((0 : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [(interiorMultAt_branch n).1, (interiorMultAt_branch n).2]
  simp

/-- The mean matrix of the nondegenerate-interior witness law at `R_0`: `(M f)(R_0) = f(R_1)`. -/
theorem meanMatrix_smul_branch_zero (f : ℕ × Unit → ℝ≥0∞) :
    ((oneCounter branchPattern).meanMatrix branchLaw.rows • f) (0, ()) = f (1, ()) := by
  rw [meanMatrix_smul_apply, ← (branchPattern.boundaryEquiv (n := 0) zero_lt_one ()).tsum_eq,
    tsum_fintype, Fin.sum_univ_two]
  change (PMF.pure (0 : Fin 2)) 0 * ((KilledLinearWalkWitness.mult 0 0).mapDomain
      fun m => (m, ())).sum (fun S k => (k : ℝ≥0∞) * f S) +
    (PMF.pure (0 : Fin 2)) 1 * _ = _
  rw [Finsupp.sum_mapDomain_index_inj fst_mk_injective]
  simp [KilledLinearWalkWitness.mult]

theorem meanMatrix_branch_apply (S T : ℕ × Unit) :
    (oneCounter branchPattern).meanMatrix branchLaw.rows S T =
      ((oneCounter branchPattern).meanMatrix branchLaw.rows • fun j => if j = T then 1 else 0)
        S := by
  rw [smul_apply]
  simp

/-- **Strict positivity cannot be dropped at a nondegenerate interior**: on
`R_0 → ⟨R_1⟩ | a`, `R_n → ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩ | ⟨R_{n+1}⟩⟨R_{n+1}⟩` at `(1, 0)` and
`(7/10, 3/10, 0)`: a productive skeleton with a nondegenerate interior, a law-homogeneous law with
an irreducible mean matrix, `ρ_loc ≤ 11/12` and `ρ_glob ≤ 1` at every rule and `mp_min ≤ 1`; the
law is not strictly positive and its finishing probabilities are zero. -/
theorem positive_needed_nondegenerate_witness :
    (oneCounter branchPattern).Productive ∧ ¬ IsPositiveLaw branchLaw ∧
      branchPattern.IsLawHomogeneous branchLaw ∧
      ((oneCounter branchPattern).meanMatrix branchLaw.rows).IsIrreducible ∧
      ¬ branchPattern.IsDegenerateInterior ∧
      (∀ o, (oneCounter branchPattern).localRate branchLaw.rows o ≤ 11 / 12) ∧
      branchPattern.interiorMeanMin branchLaw.rows () ≤ 1 ∧
      (∀ o, (oneCounter branchPattern).globalRate branchLaw.rows o ≤ 1) ∧
      (oneCounter branchPattern).extinctionVector branchLaw.rows = 0 := by
  have hQ : branchPattern.IsLawHomogeneous branchLaw := fun _ _ _ _ => rfl
  -- irreducibility
  have hirr : ((oneCounter branchPattern).meanMatrix branchLaw.rows).IsIrreducible := by
    refine isIrreducible_of_adjacent (fun n => ?_) fun n => ?_
    · rw [meanMatrix_branch_apply]
      rcases n with _ | n
      · rw [meanMatrix_smul_branch_zero]; simp
      · rw [meanMatrix_smul_branch_succ]; simp
    · rw [meanMatrix_branch_apply, meanMatrix_smul_branch_succ]; simp
  -- the local rate
  have hloc : ∀ o, (oneCounter branchPattern).localRate branchLaw.rows o ≤ 11 / 12 := by
    intro o
    set x : ℕ × Unit → ℝ≥0∞ := fun R => (((2 / 3 : ℝ≥0) ^ R.1 : ℝ≥0) : ℝ≥0∞)
    refine convergenceNorm_le_of_smul_le (x := x) (fun R => ?_) (by simp [x])
      ENNReal.coe_ne_top
    obtain ⟨n, ⟨⟩⟩ := R
    rcases n with _ | n
    · rw [meanMatrix_smul_branch_zero]
      simp only [x, Pi.smul_apply, smul_eq_mul, pow_one, pow_zero, ENNReal.coe_one, mul_one]
      rw [show (11 / 12 : ℝ≥0∞) = ((11 / 12 : ℝ≥0) : ℝ≥0∞) by simp]
      exact_mod_cast (show (2 / 3 : ℝ≥0) ≤ 11 / 12 by
        rw [← NNReal.coe_le_coe]; push_cast; norm_num)
    · rw [meanMatrix_smul_branch_succ]
      simp only [x, Pi.smul_apply, smul_eq_mul]
      rw [show (11 / 12 : ℝ≥0∞) = ((11 / 12 : ℝ≥0) : ℝ≥0∞) by simp]
      have key : (7 / 10 : ℝ≥0) * (2 / 3) ^ (n + 2) + 3 / 10 * (2 / 3) ^ n =
          11 / 12 * (2 / 3) ^ (n + 1) := by
        rw [← NNReal.coe_inj]; push_cast; ring
      exact le_of_eq (by exact_mod_cast key)
  -- `mp_min ≤ 1`
  have hmp : branchPattern.interiorMeanMin branchLaw.rows () ≤ 1 := by
    refine (branchPattern.interiorMeanMin_le branchLaw.rows () le_rfl).trans (le_of_eq ?_)
    simp only [interiorMean, Fin.sum_univ_three, shiftPolynomial_one]
    change ((7 / 10 : ℝ≥0) : ℝ≥0∞).toReal * ((branchMult 0).degree : ℝ) +
      ((3 / 10 : ℝ≥0) : ℝ≥0∞).toReal * ((branchMult 1).degree : ℝ) +
      ((0 : ℝ≥0) : ℝ≥0∞).toReal * ((branchMult 2).degree : ℝ) = 1
    simp [branchMult, Finsupp.degree_apply]
    norm_num
  -- the finishing probabilities vanish
  have hq : (oneCounter branchPattern).extinctionVector branchLaw.rows = 0 := by
    refine extinctionVector_eq_zero_of_mult_ne_zero fun R ⟨s, hs⟩ hQ0 => ?_
    rcases s with b | p
    · have hR : R.1 = 0 := by simpa using hs
      change (PMF.pure (0 : Fin 2)) b ≠ 0 at hQ0
      have hb : b = 0 := by simpa [PMF.pure_apply] using hQ0
      subst hb
      change (KilledLinearWalkWitness.mult R.1 0).mapDomain (fun m => (m, ())) ≠ 0
      simp [KilledLinearWalkWitness.mult]
    · change branchPattern.interiorMultAt R.1 p ≠ 0
      intro h0
      have h2 := branchPattern.sum_interiorMultAt (n := R.1)
        (Nat.one_le_iff_ne_zero.2 (by simpa using hs)) p (fun _ => 1)
      rw [h0] at h2
      fin_cases p <;> simp [branchMult] at h2
  refine ⟨fun R => ?_, fun hpos => ?_, hQ, hirr, fun hdeg => ?_, hloc, hmp, fun o => ?_, hq⟩
  · -- productivity: `R_0 → a`, and `R_{n+1} → ⟨R_n⟩`
    obtain ⟨n, ⟨⟩⟩ := R
    induction n with
    | zero =>
      refine .step (branchPattern.boundaryEquiv (n := 0) zero_lt_one () 1) fun S hS => ?_
      exfalso
      apply hS
      change ((KilledLinearWalkWitness.mult 0 1).mapDomain fun m => (m, ())) S = 0
      simp [KilledLinearWalkWitness.mult]
    | succ n ih =>
      refine .step (branchPattern.interiorProd (Nat.le_add_left 1 n) (1 : Fin 3)) fun S hS => ?_
      rw [mult_interiorProd, (interiorMultAt_branch n).2, Finsupp.single_apply_ne_zero] at hS
      rw [hS.1]
      exact ih
  · have := hpos (0, ()) (branchPattern.boundaryEquiv (n := 0) zero_lt_one () 1)
    change 0 < (PMF.pure (0 : Fin 2)) 1 at this
    simp at this
  · have := hdeg () (2 : Fin 3)
    simp [branchMult, Finsupp.degree_apply] at this
  · rw [globalRate_oneCounter_eq_max hQ hirr, max_le_iff]
    exact ⟨(hloc o).trans (ENNReal.div_le_of_le_mul (by norm_num)), ENNReal.ofReal_le_one.2 hmp⟩

end OneCounterNondegenerateWitness

end OneCounterPattern

end PricedGrammars

end
