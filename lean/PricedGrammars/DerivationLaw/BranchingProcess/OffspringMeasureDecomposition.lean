/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The derivation law splits at the root into independent offspring

A derivation is a root production `p` together with one derivation for every reference of `p` (a
reference is a child rule `S` with an index below `c_p(S)`); the family of these derivations is the
offspring of the root. Under subcritical proper rows `Q`, the derivation law is the `Q(p|R)`-mixture
over the root production of the product, over the references, of the derivation laws of the child
rules, carried to derivations by assembling the root. Integrals against the derivation law split
accordingly.

## Main definitions

* `Skeleton.assembleNode p c` — the derivation with root production `p` and offspring `c`.
* `Skeleton.offspringMeasure Q hQ p` — the product of the derivation measures over the child
  references of `p`, the law of the offspring of a root applying `p`.

## Main results

* `Skeleton.derivationMeasure_eq_sum_map` — the root split of the derivation law.
* `Skeleton.integral_derivationMeasure_eq_sum` — the integral of an integrable function of
  the derivation is the `Q(p|R)`-average of its integrals against the offspring measures.

## Modeling decisions

* **The law is read, not built.** The derivation law is the `derivationMeasure`; the root
  split is proved by comparing the masses of single derivations, which the law gives as
  the product of the row values along the derivation.
* **Rows are any proper subcritical assignment** (a priced grammar's output, a cut law); no row
  is reweighted, and the charge plays no role.

## Scope

The split is at the root only; iterating it is left to the callers.

## Tags

branching process, derivation, root decomposition, product measure, independence
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The derivation assembled at the root** from a production `p` of `R` and one derivation
for every reference `(S, i)`, `i < c_p(S)`, of `p`. -/
def assembleNode {R : V} (p : G.Production R)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) : G.Derivation R :=
  Derivation.node p fun S i => c ⟨S, i⟩

/-- **The offspring measure** of a production `p` of `R` under proper rows `Q`: the product, over
the references `(S, i)` of `p`, of the derivation measures from `S`. JUNK VALUE: at rows that are
not subcritical these measures are zero, and so is the product when `p` has a reference. -/
noncomputable def offspringMeasure (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {R : V} (p : G.Production
    R) :
    Measure ((z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :=
  Measure.pi fun z => G.derivationMeasure Q hQ z.1

/-- Unfolding the offspring measure under proper rows. -/
lemma offspringMeasure_eq (Q : G.ProdFun) (hQ : G.IsProperLaw Q) {R : V} (p : G.Production R) :
    G.offspringMeasure Q hQ p = Measure.pi fun z => G.derivationMeasure Q hQ z.1 := rfl

/-- Under subcritical proper rows the offspring measure is a probability measure. -/
lemma isProbabilityMeasure_offspringMeasure {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} (p : G.Production R) :
    IsProbabilityMeasure (G.offspringMeasure Q hQ p) := by
  have : ∀ z : Σ S : V, Fin (G.mult R p S), IsProbabilityMeasure (G.derivationMeasure Q hQ z.1) :=
    fun z => isProbabilityMeasure_derivationMeasure hQ hsub z.1
  rw [offspringMeasure]
  infer_instance

/-- The offspring measure gives a single offspring tuple the product of the derivation masses. Here
`Q` is proper and subcritical. -/
lemma offspringMeasure_singleton {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} (p : G.Production R)
    (c : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1) :
    G.offspringMeasure Q hQ p {c} = ∏ z, ENNReal.ofReal ((c z).prob Q) := by
  have : ∀ z : Σ S : V, Fin (G.mult R p S), IsProbabilityMeasure (G.derivationMeasure Q hQ z.1) :=
    fun z => isProbabilityMeasure_derivationMeasure hQ hsub z.1
  rw [offspringMeasure, ← Set.univ_pi_singleton, Measure.pi_pi]
  exact Finset.prod_congr rfl fun z _ => RootConditioning.derivationMeasure_singleton G hQ hsub (c
      z)

/-- **The root split of the derivation law.** The derivation law
of subcritical proper rows `Q` is the mixture, over the productions `p` of the rule with mixing
probabilities `Q(p|R)`, of the offspring measures of `p` carried to derivations by assembling the
root. -/
theorem derivationMeasure_eq_sum_map {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} :
    G.derivationMeasure Q hQ R =
      ∑ p, ENNReal.ofReal (Q R p) • (G.offspringMeasure Q hQ p).map (assembleNode p) := by
  rw [Measure.ext_iff_singleton]
  intro τ
  cases τ with
  | node p ch =>
    rw [Measure.coe_finsetSum, Finset.sum_apply,
      RootConditioning.derivationMeasure_singleton G hQ hsub, Derivation.prob_node,
      Finset.sum_eq_single p]
    · rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _)
        (MeasurableSet.singleton _)]
      have hpre : assembleNode p ⁻¹' {Derivation.node p ch} =
          {(fun z => ch z.1 z.2 : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1)} := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro h
          exact RootConditioning.node_injective p h
        · rintro rfl
          rfl
      rw [hpre, offspringMeasure_singleton hQ hsub, smul_eq_mul,
        ENNReal.ofReal_mul (hQ.1 R p),
        ENNReal.ofReal_prod_of_nonneg fun z _ => Derivation.prob_nonneg hQ.1 _]
    · intro p' _ hp'
      rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _)
        (MeasurableSet.singleton _)]
      have hpre : assembleNode p' ⁻¹' {Derivation.node p ch} = ∅ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hp' (Derivation.node.inj h).1
      rw [hpre, measure_empty, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h

/-- **Integrating over the derivation law by the root split.** The integral of an integrable
function of the derivation is the `Q(p|R)`-average, over the root production `p`, of its integral
against the offspring measure of `p`. Here `Q` is proper and subcritical. -/
theorem integral_derivationMeasure_eq_sum {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {R : V} (g : G.Derivation R → ℝ)
    (hg : Integrable g (G.derivationMeasure Q hQ R)) :
    ∫ τ, g τ ∂G.derivationMeasure Q hQ R =
      ∑ p, Q R p * ∫ c, g (assembleNode p c) ∂G.offspringMeasure Q hQ p := by
  rw [derivationMeasure_eq_sum_map hQ hsub] at hg ⊢
  rw [integral_finsetSum_measure ((integrable_finsetSum_measure).mp hg)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofReal (hQ.1 R p),
    smul_eq_mul]

end Skeleton

end PricedGrammars
