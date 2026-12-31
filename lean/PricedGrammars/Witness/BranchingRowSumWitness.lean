/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# A branching component where the row sum tends to two while every pricing stays safe

In a component of the dependency graph where every production keeps at most one occurrence inside
the component, the in-component row sum of a probability row is at most one, and that bound
certifies the component block's radius. This module shows that the certificate has no analogue in a
BRANCHING component: there a row sum well above one is compatible with a perfectly safe pricing, so
safety in a branching component is a statement about the spectral radius of the whole mean matrix
and not about row sums.

The witness is the two-rule skeleton `R₁ → ⟨R₂,R₂⟩ | ⟨⟩`, `R₂ → ⟨R₁⟩ | ⟨⟩`, whose two rules form a
single component. On the closed face of the share simplex where `R₁` keeps only its branching
production and `R₂` only its terminal one, the surviving support is productive, so the pricing
outputs along any approach to that face by share vectors converge to the output priced at the
face itself. At the face `R₁`'s branching production carries probability one and has two
references, so `R₁`'s row sum tends to `2`; yet every approaching output is subcritical, because
on a productive skeleton the pricing output at a share vector always is.

The limit computation cites a general fact proved elsewhere,
`UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare`: a pricing output priced at a
CLOSED share vector — a boundary point of the simplex, where some productions carry share zero — is
still a proper law at every rule, provided the charge is positive and the state is a nonnegative
fixed point of the charged operator there. No declaration of this module states it.

## Main results

* `BranchingRowSum.skeleton`, `BranchingRowSum.face` — the witness skeleton and the closed share
  vector on its face.
* `BranchingRowSum.productive`, `BranchingRowSum.component_eq_univ`,
  `BranchingRowSum.isClosedShare_face`, `BranchingRowSum.productive_face` — the skeleton is
  productive, is a single component, and the face is a closed share vector with productive
  support.
* `BranchingRowSum.isSubcriticalLaw_chart` — every pricing output of the skeleton at a positive
  charge and a share vector is subcritical.
* `BranchingRowSum.sum_meanMatrix_zero`, `BranchingRowSum.chart_face_zero_zero`,
  `BranchingRowSum.tendsto_sum_meanMatrix_chart` — the row sum at the first rule is twice the
  probability of its branching production, that probability is one at the face, and the row sums
  along the approach tend to `2`.
* `BranchingRowSum.rowSum_above_one_with_subcritical_outputs` — the witness, assembled.

## Modeling decisions

* **No probability is edited.** The approaching objects are SHARE VECTORS; the laws that appear are
  outputs of the pricing at those shares, never rows that are reweighted, floored or mixed. The row
  sum that tends to two is a computed feature of an output, not a share step.
* **The face is reached as a limit, not installed.** The closed share vector is a boundary point
  of the share simplex; the statement quantifies over sequences of share vectors converging to it,
  and the closed-face limit theory supplies the convergence of the outputs.
* **The skeleton is a labelled witness**, stated concretely on two rules with two productions
  each. It exists only to show that the linear-class row-sum bound has no branching analogue; no
  general statement is read off it.
* **The row sum is the mean matrix's**, `Skeleton.meanMatrix` of the output at the first rule,
  summed over all rules. Since the skeleton is one component, this is also the in-component row sum.

## Scope

Nothing here claims that a branching component with a large row sum is safe in general: the witness
exhibits one family where it is. No rate of convergence is given, the limiting output at the face
is not claimed to be subcritical (at the face the surviving productions form a skeleton of their
own and the question is a different one), and no statement is made about the component radius of the
approaching outputs beyond subcriticality of the whole mean matrix. The cited proper-law lemma
assumes a nonnegative fixed point at the closed share vector; it does not produce one.

## Tags

skeleton, share simplex, closed face, pricing output, mean matrix, row sum, subcritical,
witness
-/

@[expose] public section

open Filter Topology

open scoped BigOperators

namespace PricedGrammars

namespace BranchingRowSum

/-! ### The two-rule skeleton and the closed face -/

/-- The witness skeleton: rule `0` has a production referencing rule `1` twice and a terminal
production; rule `1` has a production referencing rule `0` once and a terminal production. -/
@[reducible] def skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S :=
    if R = 0 then (if (p : ℕ) = 0 then (if S = 1 then 2 else 0) else 0)
    else (if (p : ℕ) = 0 then (if S = 0 then 1 else 0) else 0)
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The closed share vector on the face where rule `0` keeps only its branching production and
rule `1` keeps only its terminal production, each carrying the whole production count `2`. -/
@[reducible] noncomputable def face : skeleton.ProdFun :=
  fun R p => if R = 0 then (if (p : ℕ) = 0 then 2 else 0)
    else (if (p : ℕ) = 0 then 0 else 2)

/-- Every rule of the witness skeleton has two productions. -/
lemma n_eq (R : Fin 2) : skeleton.n R = 2 := Fintype.card_fin 2

/-- The second production of either rule of the witness skeleton is terminal. -/
lemma mult_one (R S : Fin 2) : skeleton.mult R 1 S = 0 := by
  fin_cases R <;> rfl

/-- The first production of rule `0` of the witness skeleton carries rule `1` twice and nothing
else. -/
lemma mult_zero_zero (S : Fin 2) : skeleton.mult 0 0 S = if S = 1 then 2 else 0 := rfl

/-- The first production of rule `1` of the witness skeleton carries rule `0` once and nothing else.
-/
lemma mult_one_zero (S : Fin 2) : skeleton.mult 1 0 S = if S = 0 then 1 else 0 := rfl

/-- The witness skeleton is productive: either rule halts through its terminal production. -/
theorem productive : skeleton.Productive := fun R =>
  .step 1 fun S hS => absurd (mult_one R S) hS

/-! ### The face is closed, productive, and the whole skeleton is one component -/

/-- At the closed share vector `face`, the branching production of rule `0` of the witness skeleton
carries the whole production count. -/
lemma face_zero_zero : face 0 0 = 2 := rfl

/-- At the closed share vector `face`, the terminal production of rule `0` of the witness skeleton
carries share zero. -/
lemma face_zero_one : face 0 1 = 0 := rfl

/-- At the closed share vector `face`, the terminal production of rule `1` of the witness skeleton
carries the whole production count. -/
lemma face_one_one : face 1 1 = 2 := rfl

/-- The vector `face` is a closed share vector of the witness skeleton. -/
theorem isClosedShare_face : skeleton.IsClosedShare face := by
  refine ⟨fun R p => ?_, fun R => ?_⟩
  · simp only [face]
    split <;> split <;> norm_num
  · rw [n_eq, Fin.sum_univ_two]
    by_cases h : R = 0
    · rw [h, face_zero_zero, face_zero_one]
      norm_num
    · change (if R = 0 then (2 : ℝ) else 0) + (if R = 0 then (0 : ℝ) else 2) = 2
      rw [if_neg h, if_neg h]
      norm_num

/-- Rule `0` of the witness skeleton references rule `1`. -/
lemma refs_zero_one : Condensation.Refs skeleton 0 1 := ⟨0, by rw [mult_zero_zero]; norm_num⟩

/-- Rule `1` of the witness skeleton references rule `0`. -/
lemma refs_one_zero : Condensation.Refs skeleton 1 0 := ⟨0, by rw [mult_one_zero]; norm_num⟩

/-- The two rules of the witness skeleton form a single component of the dependency graph. -/
theorem component_eq_univ : Condensation.component skeleton 0 = Finset.univ := by
  refine Finset.eq_univ_of_forall fun S => ?_
  by_cases h : S = 0
  · rw [h]
    exact Condensation.mem_component_self skeleton 0
  · have hS : S = 1 := by
      revert h
      revert S
      decide
    rw [hS]
    exact (Condensation.mem_component_iff skeleton 0 1).mpr
      (Or.inr ⟨Relation.TransGen.single refs_zero_one, Relation.TransGen.single refs_one_zero⟩)

/-- At the closed share vector `face` the branching production of rule `0` of the witness skeleton
survives. -/
lemma mem_supportMask_zero : (0 : skeleton.Production 0) ∈ skeleton.supportMask face 0 :=
  (skeleton.mem_supportMask face 0).mpr (by rw [face_zero_zero]; norm_num)

/-- At the closed share vector `face` the terminal production of rule `1` of the witness skeleton
survives. -/
lemma mem_supportMask_one : (1 : skeleton.Production 1) ∈ skeleton.supportMask face 1 :=
  (skeleton.mem_supportMask face 1).mpr (by rw [face_one_one]; norm_num)

/-- The witness skeleton restricted to the productions that the closed share vector `face` keeps is
productive: rule `1` halts there, and rule `0` reaches only rule `1`. -/
theorem productive_face : (skeleton.maskSub isClosedShare_face.support).Productive := by
  have hp1 : (skeleton.maskSub isClosedShare_face.support).IsProductive 1 :=
    .step ⟨1, mem_supportMask_one⟩ fun S hS => absurd (mult_one 1 S) hS
  intro R
  by_cases h : R = 0
  · rw [h]
    refine .step ⟨0, mem_supportMask_zero⟩ fun S hS => ?_
    have hS1 : S = 1 := by
      by_contra hne
      exact hS (by
        change skeleton.mult 0 0 S = 0
        rw [mult_zero_zero, if_neg hne])
    rw [hS1]
    exact hp1
  · have hR : R = 1 := by
      revert h
      revert R
      decide
    rw [hR]
    exact hp1

/-! ### Subcriticality of every output, and the row sum that tends to two -/

/-- **Every pricing output of the witness skeleton at a share vector is subcritical.** The skeleton
is productive and every rule has a production, so the from-zero solve is a genuine fixed point and
the output it prices is safe — whatever the share vector, however close to the closed share vector
`face`. Here `γ` is a positive charge. -/
theorem isSubcriticalLaw_chart (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ)
    {m : skeleton.ProdFun} (hm : skeleton.IsShareVector m) :
    skeleton.IsSubcriticalLaw (skeleton.chart γ m) :=
  UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ hm.1
    (fun R => le_of_eq (hm.2 R))
    (ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
        hm.1 productive)

/-- **The row sum at rule `0`** of the mean matrix of an assignment on the witness skeleton is twice
the probability its branching production carries: that production is the only one of rule `0` with a
reference, and it has two. -/
theorem sum_meanMatrix_zero (Q : skeleton.ProdFun) :
    ∑ S, skeleton.meanMatrix Q 0 S = 2 * Q 0 0 := by
  have h00 : skeleton.mult 0 0 0 = 0 := rfl
  have h01 : skeleton.mult 0 0 1 = 2 := rfl
  have h10 : skeleton.mult 0 1 0 = 0 := rfl
  have h11 : skeleton.mult 0 1 1 = 0 := rfl
  rw [Fin.sum_univ_two, Skeleton.meanMatrix_apply, Skeleton.meanMatrix_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, h00, h01, h10, h11]
  norm_num
  ring

/-- **At the closed share vector `face` the branching production of rule `0` of the witness skeleton
carries all the probability.** The terminal production of rule `0` is priced at zero because its
share is zero, and the output is a proper law at the closed share vector. Here `γ` is a positive
charge. -/
theorem chart_face_zero_zero (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ) :
    skeleton.chart γ face 0 0 = 1 := by
  have hfix := skeleton.isNonnegFixedPoint_chargedLfp_of_isClosedShare γ hγ face
    isClosedShare_face productive_face
  have hsum := (UnnormalizedSharePricing.isProperLaw_pricingOutput_of_isClosedShare hγ
      isClosedShare_face
    hfix).2 0
  rw [Fin.sum_univ_two] at hsum
  have hzero : skeleton.pricingOutput γ face (skeleton.chargedLfp γ face) 0 1 = 0 := by
    rw [Skeleton.pricingOutput_apply, face_zero_one, zero_mul, zero_div]
  rw [hzero, add_zero] at hsum
  exact hsum

/-- **The row sum of rule `0` in the mean matrix of the witness skeleton tends to two along the
approach.** The pricing outputs converge to the output priced at the closed share vector `face`,
where rule `0` carries its branching production with probability one and that production has two
references. Here `γ` is a positive charge and the share vectors `m t` tend to `face`. -/
theorem tendsto_sum_meanMatrix_chart (γ : skeleton.ProdFun) (hγ : skeleton.IsPositiveCharge γ)
    {m : ℕ → skeleton.ProdFun} (hm : ∀ t, skeleton.IsShareVector (m t))
    (hlim : Tendsto m atTop (𝓝 face)) :
    Tendsto (fun t => ∑ S, skeleton.meanMatrix (skeleton.chart γ (m t)) 0 S) atTop (𝓝 2) := by
  have hchart : Tendsto (fun t => skeleton.chart γ (m t)) atTop (𝓝 (skeleton.chart γ face)) := by
    have h := (skeleton.tendsto_chargedLfp_and_chart_of_productive_maskSub γ hγ face
      isClosedShare_face (fun t => (hm t).1) hlim productive_face).2
    rwa [skeleton.maskLaw_faceShares_eq_chart γ face isClosedShare_face.2.isKeptSet_supportMask
      isClosedShare_face.1] at h
  have hpt : Tendsto (fun t => skeleton.chart γ (m t) 0 0) atTop
      (𝓝 (skeleton.chart γ face 0 0)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hchart 0) 0
  have hmul := hpt.const_mul (2 : ℝ)
  rw [chart_face_zero_zero γ hγ, mul_one] at hmul
  simpa only [sum_meanMatrix_zero] using hmul

/-- **Row sums are not certificates in a branching component.** On the witness skeleton the whole
rule set is one component; the face where rule `0` keeps only its branching production and rule `1`
only its terminal one is a closed share vector with a productive support. Along any approach to that
face by share vectors, rule `0`'s row sum tends to `2`, while every one of the approaching pricing
outputs is subcritical. A row sum above one in a branching component is therefore compatible with
safety, and safety there is not read off row sums. Here `γ` is a positive charge. -/
theorem rowSum_above_one_with_subcritical_outputs (γ : skeleton.ProdFun)
    (hγ : skeleton.IsPositiveCharge γ) (m : ℕ → skeleton.ProdFun)
    (hm : ∀ t, skeleton.IsShareVector (m t)) (hlim : Tendsto m atTop (𝓝 face)) :
    skeleton.IsClosedShare face ∧
    Condensation.component skeleton 0 = Finset.univ ∧
    (skeleton.maskSub isClosedShare_face.support).Productive ∧
    (∀ t, skeleton.IsSubcriticalLaw (skeleton.chart γ (m t))) ∧
    Tendsto (fun t => ∑ S, skeleton.meanMatrix (skeleton.chart γ (m t)) 0 S) atTop (𝓝 2) :=
  ⟨isClosedShare_face, component_eq_univ, productive_face,
    fun t => isSubcriticalLaw_chart γ hγ (hm t), tendsto_sum_meanMatrix_chart γ hγ hm hlim⟩

end BranchingRowSum

end PricedGrammars
