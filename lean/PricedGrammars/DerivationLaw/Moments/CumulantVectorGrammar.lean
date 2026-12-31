/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.IndependentSumCumulants
public import PricedGrammars.DerivationLaw.Moments.CumulantSources
import PricedGrammars.DerivationLaw.Moments.CumulantRecursion

/-!
# Moments and cumulants at a rule without references

At subcritical proper rows on a grammar, at a rule whose productions carry no
reference, a derivation is a single production, so the mixed moments of a statistic from that rule
are the row moments and its cumulants are their partition logarithms.

## Main results

* `Skeleton.momentSet_of_forall_mult_eq_zero` — the mixed moment of `|B|` copies of the
  statistic `f` from `R` is `Σ_p Q(p|R)·f(p)^{|B|}`.
* `Skeleton.cumulantVector_of_forall_mult_eq_zero` — the cumulant of order `k` from `R` is
  the partition logarithm, on `Fin k`, of those row moments.

## Modeling decisions

* The statistic is the path statistic of a production function `f`; the rows are proper and
  subcritical on a grammar.

## Scope

* Only rules whose productions carry no reference are treated; at other rules the moments mix the
  cumulants of the children (`Skeleton.momentSet_eq_sum_expSum`) and are not stated here.

## Tags

cumulant, moment, derivation law
-/

@[expose] public section

namespace PricedGrammars.Skeleton

open SetPartition in
/-- **The moments at a rule without references.** At subcritical proper rows on a skeleton,
at a rule `R` whose productions carry no reference, the mixed moment of `|B|`
copies of the statistic `f` from `R` is `Σ_p Q(p|R)·f(p)^{|B|}`. -/
theorem momentSet_of_forall_mult_eq_zero {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S = (0 : ℕ)) {ι : Type*} (B : Finset ι) :
    SetPartition.momentSet (G.derivationMeasure Q hQ R) (fun τ
        ↦ PricedGrammars.Skeleton.Derivation.pathStat
    f τ) B = ∑ p, Q R p * f R p ^ B.card := by
  classical
  rw [momentSet_eq_sum_expSum hQ hsub f R B]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  rw [SetPartition.expSum_of_card_ne_one _ (fun C hC => ?_) B]
  · simp [condStat_apply, prodCharge, hR]
  · rw [G.blockQuantity_of_ne_one _ _ hC, offspringAggregate_apply]
    simp [hR]

section

open SetPartition
variable {V : Type*} [Fintype V] {G : Skeleton V} [DecidableEq V] {Q : G.ProdFun}

/-- **The cumulants at a rule without references.** At subcritical proper rows `Q` on a skeleton, at
a rule `R` whose productions carry no reference, the cumulant of order `k` of the statistic from `R`
is the partition logarithm, on `Fin k`, of the row moments `Σ_p Q(p|R)·f(p)^{|B|}`. -/
theorem cumulantVector_of_forall_mult_eq_zero (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) (f : G.ProdFun) {R : V}
    (hR : ∀ (p : G.Production R) (S : V), G.mult R p S = 0) (k : ℕ) :
    G.cumulantVector Q hQ f k R =
      SetPartition.logSum (fun B : Finset (Fin k) => ∑ p, Q R p * f R p ^ B.card) Finset.univ := by
  rw [cumulantVector_apply, cumulant_eq_logSum]
  congr 1
  funext B
  exact momentSet_of_forall_mult_eq_zero hQ hsub f hR B

end

end PricedGrammars.Skeleton
