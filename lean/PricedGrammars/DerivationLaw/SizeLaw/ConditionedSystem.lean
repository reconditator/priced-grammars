/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.ResidueCopy
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailReducible
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.DerivationLaw.Census.MultitypeSizeLaw
import PricedGrammars.DerivationLaw.SizeLaw.ConditionedCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The law conditioned on finishing, as a polynomial system

Let `Q` be a proper law on a skeleton with rules `V`, and `q_R` the probability that a derivation
from `R` finishes. The conditioned system of `Q` is the residue copy at the modulus `1` of the
offspring system of `Q`, a polynomial system on `V × ZMod 1` with one pair above each rule. At a
rule with `q_R > 0` its equation is that of the law conditioned on finishing: the production `p` has
the coefficient `Q(p|R) Π_S q_S ^ c_p(S) / q_R`. At a rule with `q_R = 0` there is nothing to
condition on, and the rule gets a dummy equation: the constant monomial with coefficient `1`, one
size, `1`. With the dummy every equation is a probability law, and the system finishes with
probability one at every rule, so the results for systems that finish apply to it. The dummy does
not enter the size law: the probability of exactly `n` nodes from `R` is `q_R` times the `n`-th
coefficient of the tree function, zero at such a rule. The critical classes of the conditioned
system are the critical classes of the mean matrix `M_Q` whose rules finish with probability one.

## Main definitions

* `PricedGrammars.Skeleton.conditionedSystem` — the conditioned system.
* `PricedGrammars.Skeleton.IsFinishingCriticalClass` — a critical class of `M_Q` that finishes
  surely: `q = 1` on it.

## Main results

All at a proper law `Q`; probabilities may be zero and a rule may finish with probability below one,
or never.

* `PricedGrammars.Skeleton.leastSolution_conditionedSystem` — the conditioned system finishes with
  probability one.
* `PricedGrammars.Skeleton.toReal_strataSum_eq_mul_treeCoeff_conditionedSystem` — the probability of
  exactly `n` nodes.
* `PricedGrammars.Skeleton.isCriticalClass_conditionedSystem_iff` — its critical classes are the
  critical classes of `M_Q` that finish surely.
* `PricedGrammars.Skeleton.coeff_conditionedSystem_eq_coeff_dual` — a production has the same
  coefficient in the conditioned system as in the dual system of the offspring system.

## Modeling decisions

* The finishing probability `q_R` is `G.extinctionVector Q R`, the total mass of the finite
  derivations from `R` (`Skeleton.extinctionVector_eq_toReal_mass`); it is the extinction vector of
  the offspring system (`Skeleton.extinctionProb_offspringSystem`).
* The conditioned system lives on `V × ZMod 1`; the rule `R` is read as `(R, j)` with `j : ZMod 1`
  arbitrary, and a set `C` of rules as `Prod.fst ⁻¹' C`.
* At a rule that never finishes only the dummy monomial has a positive coefficient; no monomial of
  positive coefficient refers to such a rule and it lies in no class.
* The conditioned system is computed from `Q` by conditioning. It is an object of the proof, not a
  law the pricing installs.

## Scope

* No asymptotic statement is made here.

## Tags

grammar, derivation size, conditioning on finishing, critical class, Galton–Watson process
-/

@[expose] public section

open Matrix PricedGrammars.DepthTail
open scoped ENNReal

noncomputable section

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V]

/-- The **conditioned system** of a proper law `Q`: the residue copy at the modulus `1` of the
offspring system of `Q`, that is, the law conditioned on finishing, with the dummy equation (the one
constant monomial, coefficient `1`) at a rule that never finishes. -/
def conditionedSystem (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    MonotonePolySystem (V × ZMod 1) :=
  (G.offspringSystem Q hQ.1).residueCopy 1

/-- A **critical class that finishes surely**: a critical class of the mean matrix `M_Q` at whose
rules `q = 1`. -/
def IsFinishingCriticalClass [DecidableEq V] (G : Skeleton V) (Q : G.ProdFun) (C : Set V) : Prop :=
  IsCriticalClass (G.meanMatrix Q) C ∧ ∀ R ∈ C, G.extinctionVector Q R = 1

variable {G : Skeleton V} {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
include hQ

/-- **The conditioned system of a proper law finishes with probability one.** -/
theorem leastSolution_conditionedSystem : (G.conditionedSystem Q hQ).leastSolution = 1 :=
  MonotonePolySystem.leastSolution_residueCopy 1 (isProbabilistic_offspringSystem hQ)

/-- **The probability of exactly `n` nodes** from `R` is the finishing probability of `R` times the
`n`-th coefficient of the conditioned system. Here `Q` is a proper law. -/
theorem toReal_strataSum_eq_mul_treeCoeff_conditionedSystem (R : V) (j : ZMod 1) (n : ℕ) :
    (G.strataSum Q R n 1).toReal =
      G.extinctionVector Q R * (G.conditionedSystem Q hQ).treeCoeff (R, j) n := by
  rw [toReal_strataSum_eq_treeCoeff_offspringSystem hQ.1, ← extinctionProb_offspringSystem hQ,
    ← MonotonePolySystem.residueMass_one (isProbabilistic_offspringSystem hQ) R j]
  exact ((MonotonePolySystem.residueMass_mul_treeCoeff_residueCopy 1
    (isProbabilistic_offspringSystem hQ) R j n).trans (if_pos (Subsingleton.elim _ _))).symm

/-- The probability of exactly `n` nodes from `R`, in `[0, ∞]`. Here `Q` is a proper law. -/
theorem strataSum_eq_ofReal_mul_treeCoeff_conditionedSystem (R : V) (j : ZMod 1) (n : ℕ) :
    G.strataSum Q R n 1 =
      ENNReal.ofReal (G.extinctionVector Q R * (G.conditionedSystem Q hQ).treeCoeff (R, j) n) := by
  rw [← toReal_strataSum_eq_mul_treeCoeff_conditionedSystem hQ R j n, ENNReal.ofReal_toReal]
  rw [strataSum_eq_ofReal_treeCoeff_offspringSystem hQ.1]
  exact ENNReal.ofReal_ne_top

/-- The coefficients of the conditioned system: the production `p` of `R` has the coefficient
`Q(p|R) Π_S q_S ^ c_p(S) / q_R`, which is `0` at `q_R = 0`. Here `Q` is a proper law. -/
theorem coeff_conditionedSystem (R : V) (p : G.Production R)
    (α : (G.offspringSystem Q hQ.1).Slot R p → ZMod 1) (j : ZMod 1) (h : 1 + ∑ z, α z = j) :
    (G.conditionedSystem Q hQ).coeff (R, j) (some ⟨⟨p, α⟩, h⟩) =
      Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R := by
  simp_rw [← extinctionProb_offspringSystem hQ]
  exact MonotonePolySystem.coeff_residueCopy_one (isProbabilistic_offspringSystem hQ) R p α j h

/-- **The conditioned system and the dual system.** A production has the same coefficient in the
conditioned system as in `MonotonePolySystem.dual`, the offspring system rescaled by the finishing
probabilities. The conditioned system has one monomial more at every rule, the constant one, with
the coefficient `0` unless the rule never finishes. Here `Q` is a proper law. -/
theorem coeff_conditionedSystem_eq_coeff_dual (R : V) (p : G.Production R)
    (α : (G.offspringSystem Q hQ.1).Slot R p → ZMod 1) (j : ZMod 1) (h : 1 + ∑ z, α z = j) :
    (G.conditionedSystem Q hQ).coeff (R, j) (some ⟨⟨p, α⟩, h⟩) =
      (G.offspringSystem Q hQ.1).dual.coeff R p :=
  MonotonePolySystem.coeff_residueCopy_one (isProbabilistic_offspringSystem hQ) R p α j h

variable [DecidableEq V]

/-- **The critical classes of the conditioned system are the critical classes of the law that finish
surely.** Here `Q` is a proper law. -/
theorem isCriticalClass_conditionedSystem_iff {C : Set V} :
    IsCriticalClass (G.conditionedSystem Q hQ).meanMatrix (Prod.fst ⁻¹' C) ↔
      G.IsFinishingCriticalClass Q C := by
  refine (MonotonePolySystem.isCriticalClass_residueCopy_one_iff
    (isProbabilistic_offspringSystem hQ)).trans ?_
  simp_rw [extinctionProb_offspringSystem hQ]
  rfl

/-- At a proper law every rule reached along `M_Q` from a rule that finishes with probability one
finishes with probability one. -/
theorem extinctionVector_eq_one_of_reachable {R S : V} (hR : G.extinctionVector Q R = 1)
    (h : Reachable (G.meanMatrix Q) R S) : G.extinctionVector Q S = 1 := by
  rw [← extinctionProb_offspringSystem hQ] at hR ⊢
  exact MonotonePolySystem.extinctionProb_eq_one_of_reachable (isProbabilistic_offspringSystem hQ)
    hR h

/-- A rule that finishes with probability one reaches the same rules along the conditioned system as
along `M_Q`. Here `Q` is a proper law. -/
theorem reachable_conditionedSystem_iff {R S : V} (hR : G.extinctionVector Q R = 1) (j i : ZMod 1) :
    Reachable (G.conditionedSystem Q hQ).meanMatrix (R, j) (S, i) ↔
      Reachable (G.meanMatrix Q) R S := by
  rw [← extinctionProb_offspringSystem hQ] at hR
  exact MonotonePolySystem.reachable_residueCopy_one_iff (isProbabilistic_offspringSystem hQ) hR j i

end PricedGrammars.Skeleton
