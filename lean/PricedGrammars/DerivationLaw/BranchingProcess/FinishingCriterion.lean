/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
public import PricedGrammars.DerivationLaw.Visitation.LawVisits
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.Solver.ExpectedChargeCertificates
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.LawVisitsFinishing
import PricedGrammars.DerivationLaw.BranchingProcess.ProperLawRadius
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.NonRigidReturnStrict
import PricedGrammars.DerivationLaw.Visitation.ComponentOccupancyClosedForm
import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.Pricing.ConditionedSubcritical
import PricedGrammars.Pricing.ImportedLawSupport
import PricedGrammars.Pricing.NamedLawSupport
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The finishing criterion at a strictly positive law

For a proper, strictly positive law `Q` on a productive skeleton, every rule finishes
with positive probability, and a derivation finishes almost surely from every rule exactly when
the mean matrix `M_Q` has spectral radius at most one. On a skeleton preconditioned at a start
`s`, finishing almost surely from `s` is the same thing, the expected number of nodes of a
derivation from `s` is finite exactly when the radius is below one, and the law is supercritical
exactly when a derivation from `s` fails to finish with positive probability. The file also reads
the tree system at `w = Q`, bounds the block radius of every component that is not branching, and
reads a proper law with zeros on its preconditioned support.

## Main results

* `Skeleton.extinctionVector_pos_of_productive` — on a productive skeleton, a strictly
  positive proper law gives every rule a positive finishing probability.
* `Skeleton.extinctionVector_eq_one_of_usedReaches`,
  `Skeleton.extinctionVector_lt_one_of_usedReaches` — under a proper law, zeros allowed, almost-sure
  finishing at `s` passes to every rule `s` reaches through productions of positive probability,
  and a finishing probability below one passes back along the same chains.
* `Skeleton.extinctionVector_eq_one_of_reach` — under a strictly positive proper law on a
  skeleton, almost-sure finishing at `s` passes to every rule `s` reaches.
* `Skeleton.forall_extinctionVector_eq_one_iff` — productive, strictly positive and proper: `q ≡ 1`
  iff `ρ(M_Q) ≤ 1`, `q` the finishing probabilities.
* `Skeleton.finishing_criterion` — productive, preconditioned at `s`, strictly
  positive and proper: `q_s = 1` iff `q ≡ 1` iff `ρ(M_Q) ≤ 1`; `Σ_k Σ_S (M_Q^k)(s, S)` is finite
  iff `ρ(M_Q) < 1` iff `G.IsSubcriticalLaw Q`; `ρ(M_Q) = 1` iff `q_s = 1` with an infinite
  series; `1 < ρ(M_Q)` iff `q_s < 1`.
* `Skeleton.componentRadius_lt_one_of_not_isBranchingComponent` — productive,
  strictly positive and proper: the block of a component that is not branching (a linear or an
  acyclic one) has radius below one.
* `Skeleton.treeSystem_at_law` — productive, strictly positive and proper: the tree
  operator at `w = ofReal ∘ Q` fixes `𝟙`, its tree total is `ofReal ∘ q`, its Jacobian at `𝟙` is
  `M_Q`, and every component has a production of positive probability whose in-component
  references do not number exactly one.
* `Skeleton.finishing_criterion_support` — proper (zeros allowed): the
  preconditioned support of `Q` at `s` is preconditioned at its start, the
  restriction of `Q` is proper and strictly positive there with the finishing probabilities of
  `Q`, and, when the support is productive, every rule of it finishes with positive probability
  and `q_s = 1` iff `ρ ≤ 1`, `q_s < 1` iff `1 < ρ`, at the mean matrix of the restriction.

## Modeling decisions

* The finishing probabilities are `Skeleton.extinctionVector`; their `ℝ≥0∞` reading
  `LawVisitation.finishProb` and the tree total `TreeSystem.treeTotal` at `w = ofReal ∘ Q` are tied
  to them by `Skeleton.finishProb_eq_ofReal_extinctionVector` and
  `TreeSystem.ofReal_extinctionVector_eq_treeTotal`.
* The spectral radius is the real number `Matrix.realRadius`; `Matrix.realRadius_le_one_iff` and
  `Matrix.realRadius_lt_one_iff` (module `PricedGrammars.Classical.NonnegMatrix.RealRadius`) tie it
  to the complex spectral radius of `Skeleton.IsSubcriticalLaw`.
* The expected number of nodes of a derivation from `s` is the series `Σ_k Σ_S (M_Q^k)(s, S)` of
  the expected generation sizes, and "finite" is its summability, read through
  `Matrix.summable_sum_pow_apply_iff_realRadius_lt_one` (module
  `PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries`); no derivation measure is read.
* The law `Q` is an external law read on the skeleton; nothing here forms or edits it. A law
  with zeros is read through its preconditioned support
  `(G.maskSub hQ.support).precondition s` with the restriction
  `(G.maskSub hQ.support).restrictProdFun s (G.supportRestrict Q Q hQ.isKeptSet_supportMask)`;
  the support of a proper law is a kept set (`IsProperLaw.support`: its row sums to one at
  every rule), so no hypothesis is added for the mask.

## Scope

* Strict positivity is a standing hypothesis of the criterion; a law with zeros is covered only
  through its preconditioned support, and only when that support is productive.
* Productivity is assumed for positive finishing probabilities and for `ρ ≤ 1 ⇒ q ≡ 1`;
  preconditioning at `s` is needed for `q_s = 1 ⇒ q ≡ 1` and for the size and supercritical clauses
  (`UnreachedRuleWitness` shows the criterion failing at a start that does not reach a branching
  rule).
* Only proper laws are read; nothing is said about laws whose rows do not sum to one.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Every rule of a productive skeleton can finish** under a strictly positive proper law: its
finishing probability is positive. -/
theorem extinctionVector_pos_of_productive (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) (R : V) :
    0 < G.extinctionVector Q R :=
  (RootConditioning.prob_pos hQpos (someDeriv hG R)).trans_le (prob_le_extinctionVector hQ _)

/-- **Finishing with probability one spreads along the productions of positive probability** under a
proper law, zeros allowed: if a derivation from `s` finishes almost surely, so does one from every
rule `s` reaches through productions of positive probability. -/
theorem extinctionVector_eq_one_of_usedReaches {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s R : V}
    (hR : CountFlow.UsedReaches G (fun T p => 0 < Q T p) s R)
    (hs : G.extinctionVector Q s = 1) : G.extinctionVector Q R = 1 := by
  induction hR with
  | refl => exact hs
  | step _ p hp hm ih => exact extinctionVector_eq_one_of_mult_ne_zero hQ ih hp hm

/-- **A finishing probability below one passes back along the productions of positive probability**
under a proper law, zeros allowed: it is below one at every rule that reaches, through productions
of positive probability, a rule where it is below one. -/
theorem extinctionVector_lt_one_of_usedReaches {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {s R : V}
    (hR : CountFlow.UsedReaches G (fun T p => 0 < Q T p) s R)
    (h : G.extinctionVector Q R < 1) : G.extinctionVector Q s < 1 :=
  lt_of_le_of_ne (extinctionVector_mem_Icc hQ s).2 fun hs =>
    h.ne (extinctionVector_eq_one_of_usedReaches hQ hR hs)

/-- **Finishing with probability one spreads along reach** under a strictly positive proper law: if
a derivation from `s` finishes almost surely, so does one from every rule `s` reaches. -/
theorem extinctionVector_eq_one_of_reach {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {s R : V} (hR : G.Reach s R)
    (hs : G.extinctionVector Q s = 1) : G.extinctionVector Q R = 1 := by
  induction hR with
  | refl => exact hs
  | step _ p _ hm ih => exact extinctionVector_eq_one_of_mult_ne_zero hQ ih (hQpos _ p) hm

/-- The finishing probability of a proper law, read as `LawVisitation.finishProb`, is the
`ℝ≥0∞` image of the finishing probability `G.extinctionVector`. -/
theorem finishProb_eq_ofReal_extinctionVector {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (R : V) :
    LawVisitation.finishProb Q R = ENNReal.ofReal (G.extinctionVector Q R) :=
  (TreeSystem.finishProb_eq_treeTotal Q hQ.1 R).trans
    (TreeSystem.ofReal_extinctionVector_eq_treeTotal Q hQ R).symm

variable [DecidableEq V]

/-- **Every rule finishes with probability one iff the radius is at most one**, at a strictly
positive proper law on a productive skeleton. -/
theorem forall_extinctionVector_eq_one_iff (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    (∀ R, G.extinctionVector Q R = 1) ↔ (G.meanMatrix Q).realRadius ≤ 1 := by
  rw [Matrix.realRadius_le_one_iff]
  constructor
  · intro h
    refine spectralRadius_le_one_of_tsum_ofReal_prob_eq_one hQ fun R => ?_
    rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ, h, ENNReal.ofReal_one]
  · intro hρ R
    have hpos : ∀ R, 0 < LawVisitation.finishProb Q R := fun R => by
      rw [finishProb_eq_ofReal_extinctionVector hQ, ENNReal.ofReal_pos]
      exact extinctionVector_pos_of_productive hG hQ hQpos R
    have h1 := LawVisitation.finishProb_eq_one_of_spectralRadius_le_one hQ hρ hpos R
    rwa [finishProb_eq_ofReal_extinctionVector hQ, ENNReal.ofReal_eq_one] at h1

/-- On a skeleton preconditioned at `s`, a strictly positive law reaches every rule from `s` in
its mean matrix: some power of `M_Q` has a positive `(s, R)` entry. -/
theorem exists_pow_meanMatrix_pos_of_isPreconditioned {s : V} (hpre : G.IsPreconditioned s)
    {Q : G.ProdFun} (hQpos : G.IsPositiveLaw Q) (R : V) :
    ∃ k, 0 < (G.meanMatrix Q ^ k) s R := by
  rcases (G.reach_iff_eq_or_reach).1 (hpre R) with rfl | h
  · exact ⟨0, by simp⟩
  · obtain ⟨k, -, hk⟩ := CutDrawnComparison.reachable_meanMatrix_of_reach hQpos h
    exact ⟨k, hk⟩

/-- **The finishing criterion at a proper, strictly positive law** on a productive skeleton
preconditioned at `s`: `q_s = 1` iff `q ≡ 1` iff `ρ(M_Q) ≤ 1`, with `q` the finishing probabilities
and `M_Q` the mean matrix; the expected number of nodes of a derivation from `s`,
`Σ_k Σ_S (M_Q^k)(s, S)`, is finite iff `ρ(M_Q) < 1`, which is `G.IsSubcriticalLaw Q`; the law is
critical iff a derivation from `s` finishes almost surely with an infinite expected node count, and
supercritical iff `q_s < 1`. -/
theorem finishing_criterion (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hQpos : G.IsPositiveLaw Q) :
    (G.extinctionVector Q s = 1 ↔ ∀ R, G.extinctionVector Q R = 1) ∧
    ((∀ R, G.extinctionVector Q R = 1) ↔ (G.meanMatrix Q).realRadius ≤ 1) ∧
    (Summable (fun k : ℕ => ∑ S, (G.meanMatrix Q ^ k) s S) ↔ (G.meanMatrix Q).realRadius < 1) ∧
    (G.IsSubcriticalLaw Q ↔ Summable (fun k : ℕ => ∑ S, (G.meanMatrix Q ^ k) s S)) ∧
    ((G.meanMatrix Q).realRadius = 1 ↔
      G.extinctionVector Q s = 1 ∧ ¬ Summable (fun k : ℕ => ∑ S, (G.meanMatrix Q ^ k) s S)) ∧
    (1 < (G.meanMatrix Q).realRadius ↔ G.extinctionVector Q s < 1) := by
  have h1 : G.extinctionVector Q s = 1 ↔ ∀ R, G.extinctionVector Q R = 1 :=
    ⟨fun h R => extinctionVector_eq_one_of_reach hQ hQpos (hpre R) h, fun h => h s⟩
  have h2 := forall_extinctionVector_eq_one_iff hG hQ hQpos
  have h3 := Matrix.summable_sum_pow_apply_iff_realRadius_lt_one
    (G.meanMatrix_nonneg fun R p => (hQpos R p).le)
    (exists_pow_meanMatrix_pos_of_isPreconditioned hpre hQpos)
  have h4 : G.IsSubcriticalLaw Q ↔ Summable (fun k : ℕ => ∑ S, (G.meanMatrix Q ^ k) s S) :=
    (Matrix.realRadius_lt_one_iff _).symm.trans h3.symm
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · rw [h1, h2, h3]
    constructor
    · intro h
      exact ⟨h.le, h.not_lt⟩
    · rintro ⟨hle, hlt⟩
      exact le_antisymm hle (not_lt.1 hlt)
  · constructor
    · exact NaturalDomain.extinctionVector_lt_one_of_one_lt_realRadius hpre hQ hQpos
    · intro h
      by_contra hle
      exact h.ne (h1.2 (h2.2 (not_lt.1 hle)))

/-- **A component that is not branching has block radius below one** at a strictly positive
proper law on a productive skeleton. -/
theorem componentRadius_lt_one_of_not_isBranchingComponent (hG : G.Productive)
    {Q : G.ProdFun} (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) {R : V}
    (hR : ¬ Condensation.IsBranchingComponent G R) :
    (G.meanMatrix Q).componentRadius (Condensation.component G R) < 1 := by
  rw [Matrix.componentRadius_eq, Matrix.realRadius_lt_one_iff]
  exact NaturalDomain.spectralRadius_blockOn_component_lt_one hG hQ hQpos R hR

/-- **The tree system at a strictly positive proper law** on a productive skeleton: the tree
operator at `w = ofReal ∘ Q` fixes `𝟙`, its least fixed point (the tree total) is the finishing
probability vector `q`, its Jacobian at `𝟙` is the mean matrix `M_Q`, and every component has a
production of positive probability whose references into the component do not number exactly
one. -/
theorem treeSystem_at_law (hG : G.Productive) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hQpos : G.IsPositiveLaw Q) :
    TreeSystem.treeStep (G := G) (fun T p => ENNReal.ofReal (Q T p)) 1 = 1 ∧
    (∀ R, TreeSystem.treeTotal (G := G) (fun T p => ENNReal.ofReal (Q T p)) R =
      ENNReal.ofReal (G.extinctionVector Q R)) ∧
    TreeSystem.treeJacobian (G := G) (fun T p => ENNReal.ofReal (Q T p)) 1 = G.meanMatrix Q ∧
    ∀ R, ∃ T ∈ Condensation.component G R, ∃ p : G.Production T,
      0 < Q T p ∧ ∑ S ∈ Condensation.component G R, G.mult T p S ≠ 1 := by
  refine ⟨?_, fun R => (TreeSystem.ofReal_extinctionVector_eq_treeTotal Q hQ R).symm, ?_, ?_⟩
  · funext R
    rw [TreeSystem.treeStep_one _,
      ← ENNReal.ofReal_sum_of_nonneg fun p _ => hQ.1 R p, hQ.2 R, ENNReal.ofReal_one]
    rfl
  · refine (TreeSystem.treeJacobian_one _).trans ?_
    congr 1
    funext T p
    exact ENNReal.toReal_ofReal (hQ.1 T p)
  · intro R
    obtain ⟨T, hT, p, hp⟩ := Condensation.exists_isExit_of_productive G hG R
    refine ⟨T, hT, p, hQpos T p, ?_⟩
    have h0 := (Condensation.isExit_iff_stayMult_eq_zero G T p).1 hp
    rw [Condensation.stayMult, Condensation.component_eq_of_mem G hT] at h0
    rw [h0]
    exact zero_ne_one

/-- **A law with zeros, read on its preconditioned support.** For a proper law `Q` on a skeleton,
the preconditioned support `G_Q` at `s` is a skeleton preconditioned at its start, on which the
restriction of `Q` is proper and strictly positive with the finishing probabilities of `Q`; when
`G_Q` is productive, every rule of `G_Q` finishes with positive probability under `Q`, and `q_s = 1`
iff `ρ(M_{Q|G_Q}) ≤ 1`, `q_s < 1` iff `1 < ρ(M_{Q|G_Q})`, `q_s` the finishing probability of `s` and
`M_{Q|G_Q}` the mean matrix of the restriction. -/
theorem finishing_criterion_support (s : V) {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) :
    let GQ := (G.maskSub hQ.support).precondition s
    let QQ := (G.maskSub hQ.support).restrictProdFun s
      (G.supportRestrict Q Q hQ.isKeptSet_supportMask)
    GQ.IsPreconditioned ((G.maskSub hQ.support).reachStart s) ∧
    GQ.IsProperLaw QQ ∧ GQ.IsPositiveLaw QQ ∧
    (∀ R, GQ.extinctionVector QQ R = G.extinctionVector Q R.1) ∧
    (GQ.Productive →
      (∀ R : {R : V // R ∈ (G.maskSub hQ.support).reachSet s},
        0 < G.extinctionVector Q R.1) ∧
      (G.extinctionVector Q s = 1 ↔ (GQ.meanMatrix QQ).realRadius ≤ 1) ∧
      (G.extinctionVector Q s < 1 ↔ 1 < (GQ.meanMatrix QQ).realRadius)) := by
  intro GQ QQ
  have hpre : GQ.IsPreconditioned ((G.maskSub hQ.support).reachStart s) :=
    (G.maskSub hQ.support).isPreconditioned_precondition s
  have hQQ : GQ.IsProperLaw QQ := ImportedLaw.isProperLaw_restrict hQ s
  have hQQpos : GQ.IsPositiveLaw QQ :=
    ImportedLaw.isPositiveLaw_restrict_keptSet hQ.isKeptSet_supportMask s
  have hw : ∀ T (p : G.Production T), p ∉ hQ.support T → ENNReal.ofReal (Q T p) = 0 :=
    fun T p hp => by
      rw [coe_supportOf, mem_supportMask, not_lt] at hp
      exact ENNReal.ofReal_eq_zero.2 hp
  have heq : ∀ R, GQ.extinctionVector QQ R = G.extinctionVector Q R.1 := by
    intro R
    have h := (TreeSystem.ofReal_extinctionVector_eq_treeTotal QQ hQQ R).trans
      (((TreeSystem.treeTotal_precondition s
          (fun T (p : (G.maskSub hQ.support).Production T) => ENNReal.ofReal (Q T p.1)) R).trans
        (TreeSystem.treeTotal_maskSub_of_eq_zero hQ.support hw R.1)).trans
        (TreeSystem.ofReal_extinctionVector_eq_treeTotal Q hQ R.1).symm)
    exact (ENNReal.ofReal_eq_ofReal_iff (extinctionVector_mem_Icc hQQ R).1
      (extinctionVector_mem_Icc hQ R.1).1).1 h
  refine ⟨hpre, hQQ, hQQpos, heq, fun hG' => ?_⟩
  have hc := finishing_criterion hG' hpre hQQ hQQpos
  have hs := heq ((G.maskSub hQ.support).reachStart s)
  refine ⟨fun R => heq R ▸ extinctionVector_pos_of_productive hG' hQQ hQQpos R, ?_, ?_⟩
  · rw [← hc.2.1, ← hc.1]
    exact hs ▸ Iff.rfl
  · rw [hc.2.2.2.2.2]
    exact hs ▸ Iff.rfl

end Skeleton

end PricedGrammars
