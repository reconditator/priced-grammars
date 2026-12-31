/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.EmpiricalMutualInformation
public import PricedGrammars.DerivationLaw.Entropy.SiblingInformation
import PricedGrammars.DerivationLaw.BranchingProcess.SiblingIndependenceMasses

/-!
# The sibling mutual information of a finite corpus is biased upward

Under the masses of proper rows the sub-derivations at two references of a selected node are
independent, so their sibling mutual information is zero. Read on a corpus of `n ≥ 2` derivations
drawn independently from the same law, where the selected node applies its production with positive
probability, the sibling mutual information of the empirical law of the corpus has a positive
expectation, unless one of the two functions read at the references takes a single value on the
derivations of positive probability from the rule its reference is to. So a corpus can be expected
to read a positive value where the law it is drawn from has none.

## Main results

* `Skeleton.selectedChild_ae_eq_const_iff` — given that the selected node applies `p`, a function of
  the sub-derivation at a reference is almost surely constant iff it takes one value on the
  derivations of positive probability from the referenced rule.
* `Skeleton.lintegral_siblingMutualInfo_empiricalMeasure_pos_iff` — the expected sibling mutual
  information of a corpus of `n ≥ 2` independent derivations is positive iff each of the two
  functions takes two values on derivations of positive probability from the rule of its reference.
* `Skeleton.lintegral_siblingMutualInfo_empiricalMeasure_derivationMeasure_pos_iff` — the same at
  the law `Skeleton.derivationMeasure`.
* `Skeleton.siblingMutualInfo_empiricalMeasure_eq_zero_of_le_one` — a corpus of at most one
  derivation reads zero.

## Modeling decisions

* **The corpus** is `ω : Fin n → G.Derivation s` under the product measure; its empirical law is
  `InformationTheory.empiricalMeasure ω`, and the value read on the corpus is
  `Skeleton.siblingMutualInfo` of that law. JUNK VALUE: a corpus in which the selected node never
  applies `p` reads zero.
* **The law is read by its masses**, `μ {τ} = ENNReal.ofReal (τ.prob Q)`, so the proper rows `Q` may
  be subcritical, critical or supercritical.
* **The expectation** is a lower integral in `[0, ∞]`; every function on corpora is measurable,
  since there are countably many derivations.

## Scope

The sign of the bias, not its size: no value or rate in `n` is proved here. The positivity
statements assume that the conditioning event has positive mass under the law; the corpus members in
which the selected node does not apply `p` are dropped by the conditioning.

## Tags

sibling, mutual information, corpus, plug-in estimate, bias, empirical law
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory InformationTheory

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V} {Q : G.ProdFun}
  {μ : Measure (G.Derivation s)}

/-- **When a reading at a reference is constant.** Given that the selected node applies `p`, an
event of positive mass, a function `f` of the sub-derivation at the reference `k` is almost surely
constant iff it takes one value on the derivations of positive probability from the referenced rule.
Here `μ` has the masses of proper rows `Q`.
-/
theorem selectedChild_ae_eq_const_iff (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0) (k : Σ S : V, Fin (G.mult R p S))
    (f : (Σ T : V, G.Derivation T) → ℝ) :
    (∃ a, (fun τ => f (G.selectedChild sel k τ)) =ᵐ[ProbabilityTheory.cond μ
        (G.selectedApplies sel p)] Function.const _ a) ↔
      ∀ σ τ : G.Derivation k.1, 0 < σ.prob Q → 0 < τ.prob Q → f ⟨k.1, σ⟩ = f ⟨k.1, τ⟩ := by
  obtain ⟨ν, hν⟩ := exists_measure_singleton_eq_prob Q k.1
  have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hν
  have hiff : ∀ a, ((fun τ => f (G.selectedChild sel k τ)) =ᵐ[ProbabilityTheory.cond μ
      (G.selectedApplies sel p)] Function.const _ a) ↔
        ∀ τ : G.Derivation k.1, 0 < τ.prob Q → f ⟨k.1, τ⟩ = a := by
    intro a
    have h1 : ((fun τ => f (G.selectedChild sel k τ)) =ᵐ[ProbabilityTheory.cond μ
        (G.selectedApplies sel p)] Function.const _ a) ↔
          ∀ᵐ x ∂(ProbabilityTheory.cond μ (G.selectedApplies sel p)).map (G.selectedChild sel k),
            f x = a := by
      rw [ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete]
      rfl
    rw [h1, map_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE k hν,
      ae_map_iff Measurable.of_discrete.aemeasurable MeasurableSet.of_discrete,
      ProbabilityTheory.cond, Measure.restrict_univ, Measure.ae_ennreal_smul_measure_iff
        (ENNReal.inv_ne_zero.2 (measure_ne_top ν Set.univ)), ae_iff_of_countable]
    refine forall_congr' fun τ => ?_
    rw [hν, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  constructor
  · rintro ⟨a, ha⟩ σ τ hσ hτ
    rw [(hiff a).1 ha σ hσ, (hiff a).1 ha τ hτ]
  · intro h
    by_cases hex : ∃ σ : G.Derivation k.1, 0 < σ.prob Q
    · obtain ⟨σ, hσ⟩ := hex
      exact ⟨f ⟨k.1, σ⟩, (hiff _).2 fun τ hτ => h τ σ hτ hσ⟩
    · exact ⟨0, (hiff _).2 fun τ hτ => absurd ⟨τ, hτ⟩ hex⟩

/-- **The sibling mutual information of a finite corpus is biased upward.** Let `μ` have the masses
of proper rows `Q`, let the selected node apply `p` with positive probability, and let `i ≠ j` be
two references of `p`. The sibling mutual information of `μ` is zero
(`siblingMutualInfo_eq_zero_of_singleton_eq_prob`); its expected value on a corpus of `n ≥ 2`
derivations drawn independently with `μ` is positive iff `f` takes two values on the derivations of
positive probability from the rule of `i`, and `g` on those from the rule of `j`. -/
theorem lintegral_siblingMutualInfo_empiricalMeasure_pos_iff (hQ : G.IsProperLaw Q)
    (hμ : ∀ τ, μ {τ} = ENNReal.ofReal (τ.prob Q)) (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (hE : μ (G.selectedApplies sel p) ≠ 0)
    {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j) (f g : (Σ T : V, G.Derivation T) → ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫⁻ ω, G.siblingMutualInfo (empiricalMeasure ω) sel p i j f g
          ∂Measure.pi (fun _ : Fin n => μ) ↔
      (∃ σ τ : G.Derivation i.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ f ⟨i.1, σ⟩ ≠ f ⟨i.1, τ⟩) ∧
        ∃ σ τ : G.Derivation j.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ g ⟨j.1, σ⟩ ≠ g ⟨j.1, τ⟩ := by
  have hfin := isFiniteMeasure_of_singleton_eq_prob hQ hμ
  have hind : ProbabilityTheory.IndepFun (fun τ => f (G.selectedChild sel i τ))
      (fun τ => g (G.selectedChild sel j τ))
        (ProbabilityTheory.cond μ (G.selectedApplies sel p)) :=
    (indepFun_selectedChild_cond_of_singleton_eq_prob hQ hμ sel p hE hij).comp
      (φ := f) (ψ := g) Measurable.of_discrete Measurable.of_discrete
  have h := lintegral_klDiv_empiricalMeasure_cond_pos_iff (ν := μ)
    (E := G.selectedApplies sel p) MeasurableSet.of_discrete hE
    Measurable.of_discrete Measurable.of_discrete hind hn
  rw [selectedChild_ae_eq_const_iff hQ hμ sel p hE i f,
    selectedChild_ae_eq_const_iff hQ hμ sel p hE j g] at h
  simp only [siblingMutualInfo_eq, SiblingInformation.mutualInfo_eq]
  rw [h]
  push Not
  rfl

/-- **The sibling mutual information of a finite corpus is biased upward**, at the derivation law of
proper rows: where the selected node applies `p` with positive probability, the expected value at
two distinct references of `p` on a corpus of `n ≥ 2` independent derivations is positive iff each
of `f`, `g` takes two values on derivations of positive probability from the rule of its reference.
The law itself has sibling mutual information zero at two distinct references
(`siblingMutualInfo_derivationMeasure`). -/
theorem lintegral_siblingMutualInfo_empiricalMeasure_derivationMeasure_pos_iff
    (hQ : G.IsProperLaw Q) (sel : G.NodeSelection s) {R : V} (p : G.Production R)
    (hE : G.derivationMeasure Q hQ s (G.selectedApplies sel p) ≠ 0)
    {i j : Σ S : V, Fin (G.mult R p S)} (hij : i ≠ j) (f g : (Σ T : V, G.Derivation T) → ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    0 < ∫⁻ ω, G.siblingMutualInfo (empiricalMeasure ω) sel p i j f g
          ∂Measure.pi (fun _ : Fin n => G.derivationMeasure Q hQ s) ↔
      (∃ σ τ : G.Derivation i.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ f ⟨i.1, σ⟩ ≠ f ⟨i.1, τ⟩) ∧
        ∃ σ τ : G.Derivation j.1, 0 < σ.prob Q ∧ 0 < τ.prob Q ∧ g ⟨j.1, σ⟩ ≠ g ⟨j.1, τ⟩ := by
  have hne : G.derivationMeasure Q hQ s ≠ 0 := fun h => hE (by rw [h]; rfl)
  exact lintegral_siblingMutualInfo_empiricalMeasure_pos_iff hQ
    (singleton_eq_prob_of_eq_derivationMeasure hQ hne rfl) sel p hE hij f g hn

/-- A corpus of at most one derivation has sibling mutual information zero. -/
theorem siblingMutualInfo_empiricalMeasure_eq_zero_of_le_one (sel : G.NodeSelection s) {R : V}
    (p : G.Production R) (i j : Σ S : V, Fin (G.mult R p S))
    (f g : (Σ T : V, G.Derivation T) → ℝ) {n : ℕ} (hn : n ≤ 1) (ω : Fin n → G.Derivation s) :
    G.siblingMutualInfo (empiricalMeasure ω) sel p i j f g = 0 := by
  rw [siblingMutualInfo_eq, SiblingInformation.mutualInfo_eq]
  exact klDiv_empiricalMeasure_cond_eq_zero_of_le_one _ Measurable.of_discrete
    Measurable.of_discrete hn ω

end Skeleton

end PricedGrammars
