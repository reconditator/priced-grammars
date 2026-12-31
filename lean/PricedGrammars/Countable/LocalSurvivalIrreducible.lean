/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.CoreRuleSetFinishing
import PricedGrammars.Countable.LocalSurvival

/-!
# Local survival and the local rate at an irreducible mean matrix

For a strictly positive law `Q` on a productive countable skeleton with irreducible mean matrix,
the local extinction probability `q(R, {o})` is one from every rule when the local rate `ρ_loc`
is at most one, and below one from every rule when it exceeds one. So local survival at some
rule, at every rule, and `ρ_loc > 1` are one condition, and `ρ_loc > 1` forces `q < 1` at every
rule with no moment condition. At `ρ_loc ≤ 1` every finite set of rules is visited finitely often.

## Main results

* `CountableSkeleton.localExtinctionProb_singleton_eq_one_of_localRate_le_one` — `G` productive,
  `Q` strictly positive, `M_Q` irreducible, `ρ_loc(o) ≤ 1`: `q(R, {o}) = 1` at every rule.
* `CountableSkeleton.localExtinctionProb_singleton_lt_one_of_one_lt_localRate` — the same
  hypotheses with `ρ_loc(o) > 1`: `q(R, {o}) < 1` at every rule.
* `CountableSkeleton.hasLocalSurvival_iff_one_lt_localRate`,
  `CountableSkeleton.exists_hasLocalSurvival_iff_forall` (with `V` nonempty) — on the same
  hypotheses on `G`, `Q` and `M_Q`: local survival at `o` iff `ρ_loc(o) > 1`; at some rule iff at
  every rule.
* `CountableSkeleton.extinctionVector_lt_one_of_one_lt_localRate` — on the same hypotheses,
  `ρ_loc > 1` forces `q < 1` at every rule.
* `CountableSkeleton.localExtinctionProb_eq_one_of_finite` — on the same hypotheses with
  `ρ_loc ≤ 1`: `q(R, A) = 1` for every finite set `A` and every rule.
* `CountableSkeleton.extinctionVector_lt_localExtinctionProb_iff` — on the same hypotheses with
  `ρ_loc ≤ 1`, `V₀` a core rule set: `q(R) < q(R, V₀)` iff the law has an open block at `V₀`.

## Modeling decisions

* The two one-rule criteria are the class-local criteria of
  `PricedGrammars.Countable.ComponentLocalExtinction` at a matrix whose one class is everything.

## Scope

* Irreducibility of `M_Q` and strict positivity of `Q` are hypotheses throughout; the class-local
  forms without irreducibility are in `PricedGrammars.Countable.ComponentLocalExtinction`.
* That local survival at one rule is local survival at every rule needs neither a productive
  skeleton nor strict positivity (`PricedGrammars/Countable/LocalSurvivalSpreads.lean`).
* At `ρ_loc > 1` the open-block bit is not treated.

## Tags

countable skeleton, local survival, local extinction, local rate, irreducible
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **No local survival at a local rate at most one**: on a productive skeleton, for a strictly
positive law with `M_Q` irreducible and `ρ_loc(o) ≤ 1`, the local extinction probability at
`{o}` is one from every rule: `o` is visited at finitely many depths (read on the tree
system). It is the case where `o` reaches every rule of
`CountableSkeleton.localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one`. -/
theorem localExtinctionProb_singleton_eq_one_of_localRate_le_one (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) (R : V) : G.localExtinctionProb Q.rows {o} R = 1 :=
  localExtinctionProb_singleton_eq_one_of_reach_of_localRate_le_one hG hQ hloc
    (reach_of_isIrreducible hQ hirr o R)

/-- **Local survival above local rate one**: on a productive skeleton, for a strictly positive
law with `M_Q` irreducible and `ρ_loc(o) > 1`, the local extinction probability at `{o}` is below
one from every rule. It is the case where every rule reaches `o` of
`CountableSkeleton.localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach`. -/
theorem localExtinctionProb_singleton_lt_one_of_one_lt_localRate (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible)
    {o : V} (hloc : 1 < G.localRate Q.rows o) (R : V) :
    G.localExtinctionProb Q.rows {o} R < 1 :=
  localExtinctionProb_singleton_lt_one_of_one_lt_localRate_of_reach hG hQ hloc
    (reach_of_isIrreducible hQ hirr R o)

/-- **Local survival at `o` is local rate above one**: on a productive skeleton, for a strictly
positive law with `M_Q` irreducible, `o` is visited at infinitely many depths with positive
probability from some rule (read on the tree system, `HasLocalSurvival`) iff `ρ_loc(o) > 1`. -/
theorem hasLocalSurvival_iff_one_lt_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.HasLocalSurvival Q.rows o ↔ 1 < G.localRate Q.rows o := by
  refine ⟨fun ⟨R, hR⟩ => not_le.1 fun hle => ?_, fun h =>
    ⟨o, localExtinctionProb_singleton_lt_one_of_one_lt_localRate hG hQ hirr h o⟩⟩
  rw [localExtinctionProb_singleton_eq_one_of_localRate_le_one hG hQ hirr hle R] at hR
  exact lt_irrefl _ hR

/-- **Local survival at some rule is local survival at every rule**: on a productive skeleton,
for a strictly positive law with `M_Q` irreducible. -/
theorem exists_hasLocalSurvival_iff_forall [Nonempty V] (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) :
    (∃ o, G.HasLocalSurvival Q.rows o) ↔ ∀ o, G.HasLocalSurvival Q.rows o := by
  refine ⟨fun ⟨o, ho⟩ o' => ?_, fun h => ⟨_, h (Classical.arbitrary _)⟩⟩
  · rw [hasLocalSurvival_iff_one_lt_localRate hG hQ hirr] at ho ⊢
    rwa [localRate_eq, hirr.convergenceNorm_eq o' o, ← localRate_eq]

/-- **Local rate above one forces survival with positive probability from every rule**, with no
moment condition: on a productive skeleton, for a strictly positive law with `M_Q` irreducible
and `ρ_loc(o) > 1`, `q(R) < 1` at every rule. -/
theorem extinctionVector_lt_one_of_one_lt_localRate (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : 1 < G.localRate Q.rows o) (R : V) : G.extinctionVector Q.rows R < 1 :=
  (extinctionVector_le_localExtinctionProb Q.rows {o} R).trans_lt
    (localExtinctionProb_singleton_lt_one_of_one_lt_localRate hG hQ hirr hloc R)

/-- **Every rule is visited finitely often at local rate at most one**: on a productive skeleton,
for a strictly positive law with `M_Q` irreducible and `ρ_loc ≤ 1` (at one rule, hence at every
rule), the local extinction probability at every one-rule set is one from every rule. -/
theorem localExtinctionProb_singleton_eq_one (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) (T R : V) : G.localExtinctionProb Q.rows {T} R = 1 := by
  refine localExtinctionProb_singleton_eq_one_of_localRate_le_one hG hQ hirr ?_ R
  rwa [localRate_eq, hirr.convergenceNorm_eq T o, ← localRate_eq]

/-- **Every finite set of rules is visited finitely often at local rate at most one**: on a
productive skeleton, for a strictly positive law with `M_Q` irreducible and `ρ_loc ≤ 1`, the local
extinction probability at every finite set of rules is one from every rule. -/
theorem localExtinctionProb_eq_one_of_finite (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {A : Set V} (hA : A.Finite) (R : V) :
    G.localExtinctionProb Q.rows A R = 1 := by
  induction A, hA using Set.Finite.induction_on generalizing R with
  | empty =>
    refine le_antisymm (localExtinctionProb_le_one Q _ R) ?_
    refine le_trans ?_ (avoidanceVector_le_localExtinctionProb Q.rows ∅ R)
    rw [avoidanceVector, iInf_apply]
    refine le_iInf fun n => ?_
    have h : (G.avoidanceMap Q.rows ∅)^[n] 1 = 1 := by
      refine Function.iterate_fixed ?_ n
      funext S
      rw [avoidanceMap_apply, if_neg (Set.notMem_empty S), generatingMap_one]
    rw [h]
    exact le_rfl
  | @insert T A _ _ ih =>
    refine le_antisymm (localExtinctionProb_le_one Q _ R) ?_
    have h := localExtinctionProb_add_tsub_one_le Q {T} A R
    rw [localExtinctionProb_singleton_eq_one hG hQ hirr hloc T R, ih R, Set.singleton_union]
      at h
    simpa using h

/-- **Survival with finitely many visits to a core rule set is the open-block bit**, at local
rate at most one: on a productive skeleton, for a strictly positive law with `M_Q` irreducible
and `ρ_loc ≤ 1`, at every core rule set `V₀` and every rule `R`, `q(R) < q(R, V₀)` (read: the
derivation survives and visits `V₀` at finitely many depths with positive probability) iff
the law has an open block at `V₀`. -/
theorem extinctionVector_lt_localExtinctionProb_iff (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) {o : V}
    (hloc : G.localRate Q.rows o ≤ 1) {V₀ : Set V} (hV₀ : IsCoreRuleSet V₀) (R : V) :
    G.extinctionVector Q.rows R < G.localExtinctionProb Q.rows V₀ R ↔
      G.HasOpenBlock Q.rows V₀ := by
  rw [localExtinctionProb_eq_one_of_finite hG hQ hirr hloc hV₀.1 R, ← not_iff_not,
    ← isFinishing_iff_not_hasOpenBlock hG hQ hirr hloc hV₀, not_lt]
  refine ⟨fun h => funext fun T => ?_, fun h => (congrFun h R).ge⟩
  exact extinctionVector_eq_one_of_reach hQ
    ((isIrreducible_meanMatrix_iff hQ).1 hirr R T).to_reflTransGen
    (le_antisymm (extinctionVector_le_one Q R) h)
end CountableSkeleton

end PricedGrammars

end
