/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Countable.PopulationCertificate
public import PricedGrammars.Witness.CountableBlockClimbWitness
public import PricedGrammars.Witness.CountableCappedCounterWitness
public import PricedGrammars.Witness.CountableMergeWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.PopulationProductCertificate

/-!
# Population certificates: a certifying loop that never finishes, and no additive certificate

Three witness grammars for the population Lyapunov certificates
(`CountableSkeleton.IsPopulationLyapunov`).

* **The loop** `R → ⟨R⟩ | a` at `(1, 0)`: one rule, productive (it has a terminal production), and
  its law never finishes (`q(R) = 0`). The population size `pop ↦ pop(R)` is a population Lyapunov
  certificate (an additive one, at `y = 𝟙`), and so is the product form `pop ↦ 2^{pop(R)}`; the
  mean matrix is the identity, of spectral radius one. So soundness of population certificates is
  false without "every rule can finish", and so is the spectral statement on product certificates.
* **The critical binary row** `R → a | ⟨R⟩⟨R⟩` at `(1/2, 1/2)` (the library's
  `CountableSkeleton.CappedCounterWitness.binaryLoop` and
  `CountableSkeleton.CappedCounterWitness.halfLaw`): its law finishes, its mean matrix has spectral
  radius one, and it has no product certificate.
* **The block climb** (`PricedGrammars.CountableSkeleton.BlockClimbWitness`): its law finishes,
  so it has a
  population Lyapunov certificate, but it has no additive one: the vector `y` of an additive
  certificate is finite and excessive for the mean matrix, and every such vector decays along the
  block exits, which puts infinitely many populations in one sublevel set.

## Main definitions

* `CountableSkeleton.PopulationLoopWitness.loopLaw` — the law at `(1, 0)` of the loop
  `CountableSkeleton.MergeWitness.passRule`.

## Main results

* `CountableSkeleton.PopulationLoopWitness.not_isFinishing_loopLaw`,
  `CountableSkeleton.PopulationLoopWitness.extinctionVector_loopLaw` — the loop never finishes,
  `q = 0`.
* `CountableSkeleton.PopulationLoopWitness.isAdditiveCertificate_loopLaw` — the population size is
  an additive certificate.
* `CountableSkeleton.PopulationLoopWitness.isProductCertificate_loopLaw` — `pop ↦ 2^{pop(R)}` is a
  product certificate.
* `CountableSkeleton.PopulationLoopWitness.meanMatrix_loopLaw`,
  `CountableSkeleton.PopulationLoopWitness.realRadius_loopLaw` — the mean matrix is the identity,
  of spectral radius one.
* `CountableSkeleton.CriticalBinaryWitness.isFinishing_and_not_isProductCertificate` — the
  critical binary law finishes, has spectral radius one and no product certificate.
* `CountableSkeleton.BlockClimbWitness.not_isAdditiveCertificate_blockLaw` — the block climb's law
  finishes, has a population Lyapunov certificate, and has no additive certificate.

## Modeling decisions

* The loop is the library's one-rule skeleton `CountableSkeleton.MergeWitness.passRule`: its
  productions are `Bool`, `true` is `⟨R⟩` and `false` the terminal production `a`; the law is the
  point mass at `true`, read as a law. It is the member at `p = 1` of the family
  `CountableSkeleton.OneRuleFinishingWitness.passRuleLaw` on the same skeleton.
* "No additive certificate" quantifies over every vector `y : V → [0, ∞]`.

## Scope

* The loop is a witness for the hypothesis "every rule can finish"; it says nothing about laws at
  which every rule can finish. A law at which every rule can finish and a product certificate
  exists, with local and global rate equal to one at every rule, is on the return chain:
  `CountableSkeleton.ReturningPassChainWitness.harmonicLaw` (in that namespace,
  `isProductCertificate_certVector`, `localRate_harmonicLaw`, `globalRate_harmonicLaw`).
* The block climb has infinitely many rules; no witness with finitely many rules is given for the
  incompleteness of additive certificates.

## Tags

witness, countable skeleton, population, Lyapunov function, additive certificate, product form
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PopulationLoopWitness

open MergeWitness (passRule)

/-- **The law at `(1, 0)`** on the loop `R → ⟨R⟩ | a` (`MergeWitness.passRule`): the production
`⟨R⟩` with probability one. -/
def loopLaw : passRule.ProperLaw where
  productionLaw _ := PMF.pure true

theorem loopLaw_rows (R : Unit) (b : Bool) : loopLaw.rows R b = if b then 1 else 0 := by
  cases b <;> simp [ProperLaw.rows_apply, loopLaw, PMF.pure_apply]

/-- **The mean matrix of the loop `R → ⟨R⟩ | a` at `(1, 0)` is the identity.** -/
theorem meanMatrix_loopLaw : passRule.meanMatrix loopLaw.rows = 1 := by
  ext R S
  rw [meanMatrix_apply, tsum_bool, loopLaw_rows, loopLaw_rows]
  simp

/-- **The loop `R → ⟨R⟩ | a` at `(1, 0)` is critical**: the spectral radius of its mean matrix is
one. -/
theorem realRadius_loopLaw :
    (NonnegKernel.toMatrix (passRule.meanMatrix loopLaw.rows)).realRadius = 1 := by
  rw [meanMatrix_loopLaw]
  refine Matrix.realRadius_eq_of_mulVec_eq (v := 1) (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ => one_pos) zero_le_one fun i => ?_
  simp [Matrix.mulVec, dotProduct, NonnegKernel.toMatrix_apply]

/-- The tree system of the loop `R → ⟨R⟩ | a` at `(1, 0)` is the identity. -/
theorem generatingMap_loopLaw (s : Unit → ℝ≥0∞) : passRule.generatingMap loopLaw.rows s = s := by
  funext R
  rw [generatingMap_apply, tsum_bool, loopLaw_rows, loopLaw_rows]
  simp [Finsupp.prod_single_index]

/-- **The loop `R → ⟨R⟩ | a` at `(1, 0)` never finishes**: its finishing probabilities are zero. -/
theorem extinctionVector_loopLaw : passRule.extinctionVector loopLaw.rows = 0 :=
  le_antisymm (extinctionVector_le_of_generatingMap_le (generatingMap_loopLaw 0).le) bot_le

/-- **The loop `R → ⟨R⟩ | a` at `(1, 0)` does not finish**: its law draws `⟨R⟩` with probability
one. -/
theorem not_isFinishing_loopLaw : ¬ passRule.IsFinishing loopLaw.rows := by
  intro h
  have h1 := congrFun h ()
  rw [extinctionVector_loopLaw] at h1
  exact zero_ne_one h1

/-- **Finitely many populations of the loop have at most `c` members**: a population is read by its
size. -/
theorem finite_setOf_apply_le (c : ℕ) : {x : Unit →₀ ℕ | x () ≤ c}.Finite := by
  refine ((Set.finite_le_nat c).preimage ?_).subset fun x hx => hx
  intro x _ y _ hxy
  exact Finsupp.ext fun u => by cases u; exact hxy

/-- **The population size is an additive certificate of the loop `R → ⟨R⟩ | a` at `(1, 0)`**
(`y = 𝟙`), though the loop never finishes. -/
theorem isAdditiveCertificate_loopLaw : passRule.IsAdditiveCertificate loopLaw.rows 1 := by
  refine ⟨fun x => by simp, fun c hc => ?_, fun x _ => ?_⟩
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc
    refine ((finite_setOf_apply_le n).subset fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
      Pi.one_apply, mul_one] at hx ⊢
    exact (Nat.cast_lt.1 (hx.trans_lt hn)).le
  · rw [NonnegKernel.smul_apply, tsum_populationStep_mul_tsum loopLaw, meanMatrix_loopLaw,
      one_smul]

/-- **The product form `2^{pop(R)}` is a product certificate of the loop `R → ⟨R⟩ | a` at
`(1, 0)`**, though the loop never finishes and its mean matrix has spectral radius one. -/
theorem isProductCertificate_loopLaw : passRule.IsProductCertificate loopLaw.rows 2 := by
  have hprod : ∀ x : Unit →₀ ℕ, (x.prod fun R k => (2 : Unit → ℝ≥0∞) R ^ k) = 2 ^ x () := by
    intro x
    conv_lhs => rw [Finsupp.unique_single x]
    rw [Finsupp.prod_single_index (by simp)]
    rfl
  refine ⟨fun x => by rw [hprod]; exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top,
    fun c hc => ?_, fun x _ => ?_⟩
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc
    refine ((finite_setOf_apply_le n).subset fun x hx => ?_)
    simp only [Set.mem_ofPred_eq, hprod] at hx ⊢
    have h1 : ((x () : ℕ) : ℝ≥0∞) ≤ 2 ^ x () := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    exact (Nat.cast_lt.1 ((h1.trans hx).trans_lt hn)).le
  · rw [NonnegKernel.smul_apply, tsum_populationStep_mul_prod_pow, generatingMap_loopLaw]

end PopulationLoopWitness

namespace CriticalBinaryWitness

open CappedCounterWitness in
/-- **A critical law that finishes, with no product certificate**: the law `(1/2, 1/2)` on
`R → a | ⟨R⟩⟨R⟩` (`CappedCounterWitness.binaryLoop`, `CappedCounterWitness.halfLaw`) finishes, its
mean matrix has spectral radius one, and no vector is a product certificate; so product
certificates are incomplete for finishing. -/
theorem isFinishing_and_not_isProductCertificate :
    binaryLoop.IsFinishing halfLaw.rows ∧
      (NonnegKernel.toMatrix (binaryLoop.meanMatrix halfLaw.rows)).realRadius = 1 ∧
      ∀ s, ¬ binaryLoop.IsProductCertificate halfLaw.rows s := by
  have hT : ∀ t : Unit → ℝ≥0∞,
      binaryLoop.generatingMap halfLaw.rows t () = 2⁻¹ + 2⁻¹ * t () ^ 2 := by
    intro t
    rw [generatingMap_apply, tsum_fintype, Fintype.sum_bool, halfLaw_rows, halfLaw_rows]
    simp [Finsupp.prod_single_index, add_comm]
  have hfin : binaryLoop.IsFinishing halfLaw.rows := by
    funext R
    cases R
    set x := binaryLoop.extinctionVector halfLaw.rows ()
    have hx1 : x ≤ 1 := extinctionVector_le_one halfLaw ()
    have hxt : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hx1
    have hfix : x = 2⁻¹ + 2⁻¹ * x ^ 2 := by
      rw [← hT]; exact (congrFun (generatingMap_extinctionVector halfLaw.rows) ()).symm
    have hr := congrArg ENNReal.toReal hfix
    rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hxt)),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
    have h1 : x.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx1
    have hxr : x.toReal = 1 := by nlinarith [sq_nonneg (x.toReal - 1)]
    rw [Pi.one_apply, ← ENNReal.ofReal_toReal hxt, hxr, ENNReal.ofReal_one]
  have hM : binaryLoop.meanMatrix halfLaw.rows = 1 := by
    ext R S
    rw [meanMatrix_apply, tsum_fintype, Fintype.sum_bool, halfLaw_rows, halfLaw_rows]
    simp [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hρ : (NonnegKernel.toMatrix (binaryLoop.meanMatrix halfLaw.rows)).realRadius = 1 := by
    rw [hM]
    refine Matrix.realRadius_eq_of_mulVec_eq (v := 1) (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ => one_pos) zero_le_one fun i => ?_
    simp [Matrix.mulVec, dotProduct, NonnegKernel.toMatrix_apply]
  refine ⟨hfin, hρ, fun s => not_isProductCertificate_of_realRadius_eq_one (fun R => ?_) hρ s⟩
  rw [hfin]
  exact zero_lt_one

end CriticalBinaryWitness

namespace BlockClimbWitness

/-- **The block climb has a population certificate but no additive one**: its law finishes, so on
its countably many rules it has a population Lyapunov certificate; yet no vector `y` gives an
additive certificate `pop ↦ ⟨pop, y⟩`. -/
theorem not_isAdditiveCertificate_blockLaw :
    blockSkeleton.IsFinishing blockLaw.rows ∧
      (∃ f, blockSkeleton.IsPopulationLyapunov blockLaw.rows f) ∧
      ∀ y, ¬ blockSkeleton.IsAdditiveCertificate blockLaw.rows y := by
  refine ⟨isFinishing_blockLaw,
    exists_isPopulationLyapunov_of_isFinishing blockLaw isFinishing_blockLaw, fun y hy => ?_⟩
  obtain ⟨hfin, hexc⟩ := hy.isExcessive
  have hlim := tendsto_exit_of_isExcessive hexc (hfin (BlockRule.gate 0))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one)))
  set e : ℕ → BlockRule →₀ ℕ := fun j =>
    Finsupp.single (BlockRule.block (j + N) (lastLevel (j + N))) 1
  have he : Function.Injective e := by
    intro i j hij
    have h := Finsupp.single_left_injective one_ne_zero hij
    simp only [BlockRule.block.injEq] at h
    omega
  have hsingle : ∀ (R : BlockRule),
      (∑' S, ((Finsupp.single R 1 : BlockRule →₀ ℕ) S : ℝ≥0∞) * y S) = y R := by
    intro R
    rw [tsum_eq_single R fun S hS => by simp [Ne.symm hS]]
    simp
  refine Set.infinite_of_injective_forall_mem he (fun j => ?_) (hy.finite_sublevel 1
    ENNReal.one_ne_top)
  simp only [Set.mem_ofPred_eq, e, hsingle]
  exact (hN (j + N) (Nat.le_add_left N j)).le

end BlockClimbWitness

end CountableSkeleton

end PricedGrammars
