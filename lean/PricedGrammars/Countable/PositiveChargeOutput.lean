/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.LeastShareScaleByClass
import PricedGrammars.Countable.SolverObjects

/-!
# Outputs of finite positive fixed points at a positive charge: a finite tree-law visitation

For a law `Q` with mean matrix `M_Q` and tree-law visitation `Gr_Q = Σ_k M_Q^k`: if `Q` is the
pricing output of a finite solved charge `x` of shares of share scale at most one at a charge
positive on every production, then `x` lies above the expected charge `Γ̄^γ_Q`, which is at least
`Gr_Q(o, o) d^γ_Q(o)`, so `Gr_Q(o, o)` is finite. Conversely, on countably many rules with `M_Q`
irreducible, a finite `Gr_Q(o, o)` gives a positive rule-constant charge and a finite positive `y`
with `d^γ_Q + M_Q y = y`, and the family of a strictly positive law at `y` is a share profile with
solved charge `y` and output `Q`.

## Main results

* `CountableSkeleton.treeLawVisitation_mul_chargePerNode_le_expectedCharge` — any row function
  and charge: `Gr_Q(R, S) d^γ_Q(S) ≤ Γ̄^γ_Q(R)`.
* `CountableSkeleton.treeLawVisitation_ne_top_of_pricingOutput_eq` — a positive charge, shares of
  share scale at most one at every rule, `x` finite at every rule, pricing output a law `Q`:
  `Gr_Q(o, o) < ∞` at every rule `o`.
* `CountableSkeleton.exists_isShareProfile_pricingOutput_eq_iff_treeLawVisitation_ne_top` —
  countably many rules, a strictly positive law with irreducible `M_Q`: `Q` is the pricing output of
  a solved charge of a share profile at some positive charge iff `Gr_Q(o, o) < ∞`.

## Modeling decisions

* **"The output of a finite positive fixed point at some positive charge"** is a charge positive
  on every production, a share profile `sp` and a solved charge `x` of `sp` (finite, positive, a
  fixed point of the charged operator) with pricing output `Q`. No charge floor is asked.
* **`Gr_Q < ∞`** is read at one diagonal entry `(o, o)`; at an irreducible `M_Q` it is finite at one
  entry iff at every entry (`NonnegKernel.IsIrreducible.green_eq_top_iff`).
* **Hypotheses as used.** The "only if" direction uses a positive charge, share scale at most one
  and a finite `x` only. The "if" direction uses countably many rules (an enumeration of the rules
  builds the charge), irreducibility of `M_Q` and strict positivity of `Q` (the shares of the family
  are positive only where `Q` is).

## Scope

* The fixed point built in the "if" direction is a solved charge of the share profile; that it is
  the least fixed point of the charged operator at that profile is not claimed.

## Tags

countable skeleton, pricing output, solved charge, share profile, tree-law visitation, R-transient
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The expected charge bounds the tree-law visitation times the charge per node**: for any row
function and any charge, `Gr_Q(R, S) d^γ_Q(S) ≤ Γ̄^γ_Q(R)`. -/
theorem treeLawVisitation_mul_chargePerNode_le_expectedCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R S : V) :
    (G.meanMatrix Q).green R S * G.chargePerNode γ Q S ≤ G.expectedCharge γ Q R := by
  rw [green_apply, expectedCharge_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [smul_apply]
  exact ENNReal.le_tsum (f := fun j => (G.meanMatrix Q ^ n) R j * G.chargePerNode γ Q j) S

/-- **The output of a finite fixed point at share scale at most one has a finite tree-law
visitation**: at a charge positive on every production, if shares `m` of share scale at most one at
every rule and a vector `x` finite at every rule have pricing output the law `Q`, then `Gr_Q(o, o) <
∞` at every rule `o`. -/
theorem treeLawVisitation_ne_top_of_pricingOutput_eq {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}
    (hms : ∀ R, G.shareScale m R ≤ 1) (hfin : ∀ S, x S ≠ ⊤) {Q : G.ProperLaw}
    (hQ : G.pricingOutput γ m x = Q.rows) (o : V) : (G.meanMatrix Q.rows).green o o ≠ ⊤ := by
  have hle : G.expectedCharge γ Q.rows o ≤ x o := by
    rw [← hQ]
    exact expectedCharge_le_of_shareScale_le_one hγ hms hfin o
  have h := (treeLawVisitation_mul_chargePerNode_le_expectedCharge γ Q.rows o o).trans hle
  intro htop
  rw [htop, ENNReal.top_mul (chargePerNode_pos hγ Q o).ne'] at h
  exact hfin o (top_le_iff.mp h)

/-- **A law is the output of a finite positive fixed point at a positive charge iff its tree-law
visitation is finite**: on countably many rules, for a strictly positive law with an irreducible
mean matrix, `Q` is the pricing output of a solved charge of a share profile at some charge positive
on every production iff `Gr_Q(o, o) < ∞`. -/
theorem exists_isShareProfile_pricingOutput_eq_iff_treeLawVisitation_ne_top [Countable V] (Q :
    G.ProperLaw)
    (hQ : IsPositiveLaw Q) (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    (∃ (γ : ∀ R, G.Production R → ℝ≥0) (sp : ∀ R, G.Production R → ℝ≥0∞) (x : V → ℝ≥0∞),
        G.IsPositiveCharge γ ∧ G.IsShareProfile sp ∧ G.IsSolvedCharge γ sp x ∧
          G.pricingOutput γ sp x = Q.rows) ↔
      (G.meanMatrix Q.rows).green o o ≠ ⊤ := by
  constructor
  · rintro ⟨γ, sp, x, hγ, hsp, hx, hout⟩
    exact treeLawVisitation_ne_top_of_pricingOutput_eq hγ (fun R => (hsp.2 R).le) hx.ne_top hout o
  · intro hG
    have hG1 : ((1 : ℝ≥0∞)⁻¹ • G.meanMatrix Q.rows).green o o ≠ ⊤ := by
      rwa [inv_one, one_smul]
    obtain ⟨γ, hγ, -, y, hy, hyeq⟩ :=
      exists_isDialVector_eq_of_treeLawVisitation_ne_top Q hirr one_ne_zero ENNReal.one_ne_top o hG1
    obtain ⟨hp, hout⟩ := lawFamily_prices hγ hQ hy.1 hy.2.1
    refine ⟨γ, _, y, hγ, ⟨hp.shares, ?_⟩, hp.solved, hout⟩
    exact (shareScale_lawFamily_eq_iff Q hy.1 hy.2.1 1).mpr hyeq

end CountableSkeleton

end PricedGrammars
