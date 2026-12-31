/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import PricedGrammars.Countable.LawRates
public import PricedGrammars.Countable.RecursiveMarkovChain
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.ConditionedLawChart
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.FiniteRuleFinishing
import PricedGrammars.Countable.LocalSurvival

/-!
# Returning with probability one: the criterion at finitely many vertices

On a countable skeleton with finitely many rules, a strictly positive law finishes from a start
`s` exactly when every rule reached from `s` can finish (`q > 0` there) and the mean matrix on the
rules reached from `s` has spectral radius at most one, all those means being finite: the
reached rules form a system closed under references, on which the law's finishing probabilities are
its own, which is productive exactly when every rule of it can finish, and on which the criterion
for finitely many rules applies. A rule that reaches one that cannot finish does not finish with
probability one. Read at the vertex law of a recursive Markov chain with at most one outlet per
routine and finitely many vertices, this is the criterion for the run from `v` to return with
probability one.

## Main results

* `CountableSkeleton.extinctionVector_eq_one_iff_reachSet` — finitely many rules, `Q` strictly
  positive, every mean between reached rules finite: `q(s) = 1` iff every rule reached from `s`
  has `q > 0` and the mean matrix on the reached rules has spectral radius at most one.
* `CountableSkeleton.rates_le_one_of_linftyNorm_le_one` — means summing to at most one in every
  row bound every rate by one.
* `CountableSkeleton.extinctionVector_lt_one_of_reach_eq_zero` — any countable skeleton, `Q`
  strictly positive: a rule reaching a rule with `q = 0` has `q < 1`.
* `RecursiveMarkovChain.vertexLaw_returns_iff` — returning with probability one at
  finitely many vertices: the per-vertex criterion, strict positivity, and, where every vertex can
  finish, `q ≡ 1` iff the mean matrix has spectral radius at most one.

## Modeling decisions

* **Can finish** is a property of the law: `q > 0` at the rule. At a strictly positive law it is
  productivity of the rule.
* **The law on the reached rules** is `CountableSkeleton.ProperLaw.restrictTo`, whose finishing
  probabilities are the law's there (`CountableSkeleton.extinctionVector_restrictTo_of_closed`).
* **The mean matrix** on the reached rules is the real matrix of the finite means
  (`ENNReal.toReal` of the mean matrix); its finiteness is a hypothesis of the general theorem and
  a theorem at the vertex law (every production has at most two references).
* **Finitely many rules** is `[Fintype V]`; the reached set carries its classical instances.

## Scope

* The decision of `ρ ≤ 1` by linear systems is stated for the finite skeletons
  (`PricedGrammars.Skeleton`); it is not read here at the vertex skeleton, a countable skeleton.
* At countably many vertices the criterion fails; the chain with no calls of the witness module
  shows it.

## Tags

recursive Markov chain, finishing, spectral radius, reach, preconditioning, finite rules
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A rule reaching a rule that cannot finish does not finish with probability one**, at a
strictly positive law on any countable skeleton. -/
theorem extinctionVector_lt_one_of_reach_eq_zero {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {s w : V} (hsw : G.Reach s w) (hw : G.extinctionVector Q.rows w = 0) :
    G.extinctionVector Q.rows s < 1 := by
  refine lt_of_le_of_ne (extinctionVector_le_one Q s) fun h => ?_
  have := extinctionVector_eq_one_of_reach hQ hsw h
  rw [hw] at this
  exact zero_ne_one this

/-- **Every rate is at most one when the means of a row sum to at most one**: if the mean matrix
of `Q` has `l∞` norm at most one, the global rate, its liminf form, the local rate, the bounded
spectral radius and the bounded Collatz–Wielandt number are all at most one; any countable
skeleton. -/
theorem rates_le_one_of_linftyNorm_le_one {Q : ∀ R, G.Production R → ℝ≥0∞}
    (h : (G.meanMatrix Q).linftyNorm ≤ 1) :
    G.boundedSpectralRadius Q ≤ 1 ∧ (∀ R, G.globalRate Q R ≤ 1) ∧
      (∀ R, G.lowerGlobalRate Q R ≤ 1) ∧ (∀ R, G.localRate Q R ≤ 1) ∧
      ∀ R, G.boundedCollatzWielandt Q R ≤ 1 := by
  have hb : G.boundedSpectralRadius Q ≤ 1 := by
    rw [boundedSpectralRadius_eq, NonnegKernel.boundedSpectralRadius_eq_linftySpectralRadius
      (ne_top_of_le_ne_top ENNReal.one_ne_top h)]
    exact (NonnegKernel.linftySpectralRadius_le_linftyNorm _).trans h
  have hg : ∀ R, G.globalRate Q R ≤ 1 := fun R =>
    (NonnegKernel.rowGrowthRate_le_boundedSpectralRadius _ R).trans hb
  exact ⟨hb, hg, fun R => (NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate _ R).trans (hg R),
    fun R => (NonnegKernel.convergenceNorm_le_rowGrowthRate _ R).trans (hg R),
    fun R => ((NonnegKernel.boundedCollatzWielandt_le_lowerRowGrowthRate _ R).trans
      (NonnegKernel.lowerRowGrowthRate_le_rowGrowthRate _ R)).trans (hg R)⟩

open scoped Classical in
/-- **Finishing from a start at finitely many rules**: for a strictly positive law whose means
between the rules reached from `s` are finite, `q(s) = 1` iff every rule reached from `s` can
finish (`q > 0`) and the mean matrix on the rules reached from `s` has spectral radius at most
one. -/
theorem extinctionVector_eq_one_iff_reachSet [Fintype V] {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (s : V)
    (hfin : ∀ R S, G.Reach s R → G.meanMatrix Q.rows R S ≠ ⊤) :
    G.extinctionVector Q.rows s = 1 ↔
      (∀ R, G.Reach s R → 0 < G.extinctionVector Q.rows R) ∧
        spectralRadius ℂ ((Matrix.of fun R S : G.reachSet s =>
          (G.meanMatrix Q.rows R.1 S.1).toReal).map Complex.ofReal) ≤ 1 := by
  set A := G.reachSet s
  have hq := extinctionVector_restrictTo_of_closed Q (reachSet_closed (G := G) s)
  have hmean : ∀ R S : A, (G.componentSkeleton A).meanMatrix (Q.restrictTo A).rows R S =
      G.meanMatrix Q.rows R.1 S.1 := fun R S => by
    have h := congrFun (congrFun (meanMatrix_componentSkeleton Q.rows A) R) S
    rw [NonnegKernel.restrict_apply] at h
    exact h
  have hprod : (∀ R, G.Reach s R → 0 < G.extinctionVector Q.rows R) →
      (G.componentSkeleton A).Productive := fun h R =>
    isProductive_of_extinctionVector_ne_zero (by rw [hq]; exact (h R.1 R.2).ne')
  have hcrit := fun hP : (G.componentSkeleton A).Productive =>
    isFinishing_iff_spectralRadius_le_one hP (ProperLaw.isPositiveLaw_restrictTo hQ A)
      (M := Matrix.of fun R S : A => (G.meanMatrix Q.rows R.1 S.1).toReal)
      (fun _ _ => ENNReal.toReal_nonneg)
      (fun R S _ => by rw [hmean, Matrix.of_apply, ENNReal.ofReal_toReal (hfin _ _ R.2)])
      (fun R S h => absurd (by rw [← hmean]; exact h) (hfin _ S.1 R.2))
  constructor
  · intro h1
    have hall : ∀ R, G.Reach s R → G.extinctionVector Q.rows R = 1 := fun R hR =>
      extinctionVector_eq_one_of_reach hQ hR h1
    have hpos : ∀ R, G.Reach s R → 0 < G.extinctionVector Q.rows R := fun R hR => by
      rw [hall R hR]; exact one_pos
    refine ⟨hpos, ((hcrit (hprod hpos)).1 ?_).2⟩
    funext R
    rw [hq, Pi.one_apply, hall R.1 R.2]
  · rintro ⟨hpos, hρ⟩
    have hfinish := (hcrit (hprod hpos)).2
      ⟨fun R S h => absurd (by rw [← hmean]; exact h) (hfin _ S.1 R.2), hρ⟩
    have := congrFun hfinish ⟨s, G.self_mem_reachSet s⟩
    rwa [hq] at this

end CountableSkeleton

namespace RecursiveMarkovChain

open CountableSkeleton

variable {V : Type*} {Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt} [Countable V]

/-- Every production of the vertex skeleton has at most two references to any vertex. -/
theorem vertexSkeleton_mult_le_two (v : V) (p : 𝔠.vertexSkeleton.Production v) (w : V) :
    𝔠.vertexSkeleton.mult v p w ≤ 2 := by
  classical
  rcases hk : 𝔠.kind v
  · rw [vertexSkeleton_mult_outlet hk]; simp
  · rw [vertexSkeleton_mult_ordinary hk, Finsupp.single_apply]; split_ifs <;> omega
  · rw [vertexSkeleton_mult_call hk, Finsupp.add_apply, Finsupp.single_apply, callReturnMult]
    split_ifs <;> simp [Finsupp.single_apply] <;> split_ifs <;> omega

/-- **The means of the vertex law are finite** (at most two). -/
theorem meanMatrix_vertexLaw_ne_top (v w : V) :
    𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows v w ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := 2) ENNReal.ofNat_ne_top ?_
  rw [meanMatrix_apply]
  calc ∑' p, 𝔠.vertexLaw.rows v p * (𝔠.vertexSkeleton.mult v p w : ℝ≥0∞)
      ≤ ∑' p, 𝔠.vertexLaw.rows v p * 2 := ENNReal.tsum_le_tsum fun p => by
        gcongr
        exact_mod_cast vertexSkeleton_mult_le_two v p w
    _ = 2 := by rw [ENNReal.tsum_mul_right, 𝔠.vertexLaw.tsum_rows, one_mul]

open scoped Classical in
/-- **Returning with probability one at finitely many vertices**, three facts together: the
finishing probability `q(v)` of the vertex law is one (with at most one outlet per routine: the run
from `v` returns with probability one) iff every vertex reached from `v` can finish and the mean
matrix of the vertex law on the vertices reached from `v` has spectral radius at most one; a vertex
that reaches one that cannot finish has `q < 1`; and where every vertex can finish, `q ≡ 1` iff the
mean matrix has spectral radius at most one. -/
theorem vertexLaw_returns_iff [Fintype V] :
    (∀ v, 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v = 1 ↔
      (∀ w, 𝔠.vertexSkeleton.Reach v w → 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w) ∧
        spectralRadius ℂ ((Matrix.of fun R S : 𝔠.vertexSkeleton.reachSet v =>
          (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R.1 S.1).toReal).map Complex.ofReal) ≤ 1) ∧
    (∀ v w, 𝔠.vertexSkeleton.Reach v w →
      𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows w = 0 →
        𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v < 1) ∧
    ((∀ v, 0 < 𝔠.vertexSkeleton.extinctionVector 𝔠.vertexLaw.rows v) →
      (𝔠.vertexSkeleton.IsFinishing 𝔠.vertexLaw.rows ↔
        spectralRadius ℂ ((Matrix.of fun R S : V =>
          (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R S).toReal).map Complex.ofReal) ≤ 1)) := by
  refine ⟨fun v => extinctionVector_eq_one_iff_reachSet isPositiveLaw_vertexLaw v
      fun R S _ => meanMatrix_vertexLaw_ne_top R S,
    fun v w hvw hw => extinctionVector_lt_one_of_reach_eq_zero isPositiveLaw_vertexLaw hvw hw,
    fun hpos => ?_⟩
  rw [isFinishing_iff_spectralRadius_le_one
    (fun v => isProductive_of_extinctionVector_ne_zero (hpos v).ne') isPositiveLaw_vertexLaw
    (M := Matrix.of fun R S : V => (𝔠.vertexSkeleton.meanMatrix 𝔠.vertexLaw.rows R S).toReal)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun R S _ => by rw [Matrix.of_apply, ENNReal.ofReal_toReal (meanMatrix_vertexLaw_ne_top R S)])
    (fun R S h => absurd h (meanMatrix_vertexLaw_ne_top R S))]
  exact ⟨fun h => h.2, fun h => ⟨fun R S h' => absurd h' (meanMatrix_vertexLaw_ne_top R S), h⟩⟩

end RecursiveMarkovChain

end PricedGrammars
