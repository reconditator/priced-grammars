/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
import PricedGrammars.ChargedOperator.ChargedUnproductiveDivergence
import PricedGrammars.ChargedOperator.ReachClosedOperator
import PricedGrammars.Pricing.ExpectedChargeSupersolutions

/-!
# The preconditioned skeleton carries the pricing of the reachable rules

The preconditioned skeleton `G.precondition s` keeps the rules reachable from a start rule `s`
with their productions and their references. Since the reach (the reachable set of `s`) is closed
under references, every object of the pricing read at a reachable rule — the conditional mean of a
production, the charged operator at shares, its iterates, the from-zero solve, the production
charges and the pricing output — is the same on the preconditioned skeleton, at the restricted
charge, shares and state, as on `G`. The identities for the conditional mean, the charged operator
and its iterates are `Skeleton.precondition_prodCharge`,
`Skeleton.precondition_chargedPhiAtShares` and
`Skeleton.precondition_iterate_chargedPhiAtShares` of
`PricedGrammars.ChargedOperator.ReachClosedOperator`, used here; this file states the
rest.
In particular a fixed point of `G` restricts to a fixed point of the
preconditioned skeleton, whatever the charge and the shares are on the productions of rules
outside the reach. The file also records when given rows that agree with one row table on a
reference-closed set of rules and with a subcritical one elsewhere are subcritical.

## Main results

* `Skeleton.isNonnegFixedPoint_precondition` — a fixed point of `G` restricts to a
  fixed point of the preconditioned skeleton.
* `Skeleton.precondition_chargedLfp` — the from-zero solve of the preconditioned
  skeleton is the from-zero solve of `G` at every reachable rule.
* `Skeleton.precondition_prodChargeFun`, `Skeleton.precondition_pricingOutput` —
  the production charges and the pricing output agree at every production of a reachable rule.
* `Skeleton.precondition_pricing` — the fixed point, solve and output clauses together.
* `Skeleton.not_exists_isNonnegFixedPoint_precondition` — at a charge positive on
  every production, a reachable rule that does not derive leaves the preconditioned skeleton with no
  nonnegative fixed point, at every share vector of the preconditioned skeleton.
* `ImportedLaw.meanMatrix_precondition` — the mean matrix of a preconditioned skeleton is the
  principal submatrix of the ambient one on the surviving rules.
* `Skeleton.isSubcriticalLaw_ite_of_supersolution` — for nonnegative rows `Q`, `Q'` with `Q'`
  subcritical, a set `D` closed under the references of positive mean of `Q`, and a nonnegative
  supersolution `1 + M_Q e ≤ e` on `D`, the rows equal to `Q` on `D` and to `Q'` elsewhere are
  subcritical.

## Modeling decisions

* **The restriction of a state** is its composition with the inclusion of `G.reachSet s`; the
  restriction of a charge or of shares is `G.restrictProdFun s`.
* **No hypothesis on the charge, the shares or the skeleton** is carried by the transport
  statements: values off the reach are left free, and each is an identity of the objects as
  defined.
* **The iterates.** Their transport from an arbitrary restricted start state is
  `Skeleton.precondition_iterate_chargedPhiAtShares` (another module); the from-zero
  solve here is its case at the zero state.

## Scope

Transport identities between `G` and its preconditioned skeleton at the rules reachable from
`s`: no positivity, no productivity, no existence or uniqueness of a fixed point is assumed or
produced there. The refusal clause is the only transport statement with hypotheses: it asks for
a positive charge and a reachable non-productive rule, and produces the absence of a nonnegative
fixed point, no rate and no defect. The subcriticality statement
`Skeleton.isSubcriticalLaw_ite_of_supersolution` asks for nonnegative rows, a reference-closed
set, a nonnegative supersolution on it and subcritical rows outside it, and gives subcriticality
only, with no bound on the expected charge. The fixed-point clause goes from `G` to the
preconditioned skeleton only; no extension of a fixed point of the preconditioned skeleton to the
rules outside the reach is claimed. The
solve clause is an equality of suprema in `ℝ` and says nothing about their boundedness.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **A fixed point restricts to the preconditioned skeleton.** A nonnegative fixed point of
`G` at a charge `γ` and shares `m`, read on the rules reachable from `s`, is a nonnegative
fixed point of the preconditioned skeleton at the restricted charge and shares. -/
theorem isNonnegFixedPoint_precondition (s : V) {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (G.precondition s).IsNonnegFixedPoint (G.restrictProdFun s γ) (G.restrictProdFun s m)
      (fun T => Γ (T : V)) :=
  ⟨fun T => hΓ.1 T.1, fun T => (G.precondition_chargedPhiAtShares s γ m Γ T.1 T.2).trans (hΓ.2 T.1)⟩

/-- **The from-zero solve is unchanged by preconditioning.** At every rule reachable from `s`,
the from-zero solve of the preconditioned skeleton at the restricted charge and shares equals the
from-zero solve of `G`. -/
theorem precondition_chargedLfp (s : V) (γ m : G.ProdFun) (R : V) (hR : R ∈ G.reachSet s) :
    (G.precondition s).chargedLfp (G.restrictProdFun s γ) (G.restrictProdFun s m) ⟨R, hR⟩ =
      G.chargedLfp γ m R := by
  rw [chargedLfp_apply, chargedLfp_apply]
  exact iSup_congr fun k => congrFun (G.precondition_iterate_chargedPhiAtShares s γ m 0 k) ⟨R, hR⟩

/-- **The production charges are unchanged by preconditioning.** At every production of a rule
reachable from `s`, the production charge of the preconditioned skeleton at the restricted charge
and state equals the production charge of `G`. -/
theorem precondition_prodChargeFun (s : V) (γ : G.ProdFun) (Γ : V → ℝ) (R : V)
    (hR : R ∈ G.reachSet s) (p : G.Production R) :
    (G.precondition s).prodChargeFun (G.restrictProdFun s γ) (fun T => Γ (T : V)) ⟨R, hR⟩ p =
      G.prodChargeFun γ Γ R p :=
  G.precondition_prodCharge s γ Γ R hR p

/-- **The pricing output is unchanged by preconditioning.** At every production of a rule
reachable from `s`, the pricing output of the preconditioned skeleton at the restricted charge,
shares and state equals the pricing output of `G`. -/
theorem precondition_pricingOutput (s : V) (γ m : G.ProdFun) (x : V → ℝ) (R : V)
    (hR : R ∈ G.reachSet s) (p : G.Production R) :
    (G.precondition s).pricingOutput (G.restrictProdFun s γ) (G.restrictProdFun s m)
        (fun T => x (T : V)) ⟨R, hR⟩ p = G.pricingOutput γ m x R p :=
  congrArg (fun c => m R p * x R / ((G.n R : ℝ) * c)) (G.precondition_prodCharge s γ x R hR p)

/-- **The preconditioned skeleton carries the pricing of the reachable rules.** A fixed point of
`G` restricts to a fixed point of `G.precondition s` at the restricted charge and shares; the
from-zero solve of the preconditioned skeleton equals that of `G` at every reachable rule; and the
production charges and the pricing output at a restricted state agree with those of `G` at every
production of a reachable rule. -/
theorem precondition_pricing (s : V) :
    (∀ γ m : G.ProdFun, ∀ Γ : V → ℝ, G.IsNonnegFixedPoint γ m Γ →
      (G.precondition s).IsNonnegFixedPoint (G.restrictProdFun s γ) (G.restrictProdFun s m)
        (fun T => Γ (T : V))) ∧
    (∀ γ m : G.ProdFun, ∀ (R : V) (hR : R ∈ G.reachSet s),
      (G.precondition s).chargedLfp (G.restrictProdFun s γ) (G.restrictProdFun s
          m) ⟨R, hR⟩ =
        G.chargedLfp γ m R) ∧
    (∀ γ m : G.ProdFun, ∀ Γ : V → ℝ, ∀ (R : V) (hR : R ∈ G.reachSet s) (p : G.Production R),
      (G.precondition s).prodChargeFun (G.restrictProdFun s γ) (fun T => Γ (T : V)) ⟨R, hR⟩ p =
          G.prodChargeFun γ Γ R p ∧
        (G.precondition s).pricingOutput (G.restrictProdFun s γ) (G.restrictProdFun s m)
            (fun T => Γ (T : V)) ⟨R, hR⟩ p = G.pricingOutput γ m Γ R p) :=
  ⟨fun _ _ _ hΓ => G.isNonnegFixedPoint_precondition s hΓ,
    fun γ m R hR => G.precondition_chargedLfp s γ m R hR,
    fun γ m Γ R hR p =>
      ⟨G.precondition_prodChargeFun s γ Γ R hR p, G.precondition_pricingOutput s γ m Γ R hR p⟩⟩

/-! ### Refusal on the preconditioned skeleton -/

/-- **A reachable rule that is not productive leaves the preconditioned skeleton unpriced.** At a
charge positive on every production, if some rule reachable from `s` is not productive, then no
share vector of `G.precondition s` admits a nonnegative fixed point of the operator of
`G.precondition s` at the restricted charge. -/
theorem not_exists_isNonnegFixedPoint_precondition (s : V) {γ : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hfail : ∃ R, G.Reach s R ∧ ¬ G.IsProductive R)
    (m : (G.precondition s).ProdFun) (hm : (G.precondition s).IsShareVector m) :
    ¬ ∃ Γ : {R : V // R ∈ G.reachSet s} → ℝ,
      (G.precondition s).IsNonnegFixedPoint (G.restrictProdFun s γ) m Γ :=
  not_exists_isNonnegFixedPoint_of_not_isProductive (fun R p => hγ R.1 p) hm
    (G.not_isProductive_precondition_of_not_isProductive s hfail.choose_spec.1
      hfail.choose_spec.2)

end Skeleton

/-! ### The mean matrix of a preconditioned skeleton -/

namespace ImportedLaw

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The mean matrix of a preconditioned skeleton is a principal submatrix** of the ambient mean
matrix, on the rules the start rule reaches. -/
theorem meanMatrix_precondition (s : V) (f : G.ProdFun) :
    (G.precondition s).meanMatrix (G.restrictProdFun s f)
      = (G.meanMatrix f).submatrix Subtype.val Subtype.val := rfl

end ImportedLaw

open MeasureTheory PricedGrammars.DerivationLaw InformationTheory in
open scoped BigOperators ENNReal in
/-- **Joining a subcritical block to a subcritical law.** Let `Q`, `Q'` be nonnegative rows, `Q'`
subcritical, and `D` a set of rules containing every rule that a rule of `D` references with
positive mean under `Q`. If the mean matrix of `Q` has a nonnegative supersolution
`1 + Σ_S M_Q(R,S)·e(S) ≤ e(R)` at the rules of `D`, the rows equal to `Q` on `D` and to `Q'`
elsewhere are subcritical. -/
theorem Skeleton.isSubcriticalLaw_ite_of_supersolution {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {Q Q' : G.ProdFun} {D : Finset V}
    (hQ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q R p)
    (hQ' : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ Q' R p) (hQ'sub : G.IsSubcriticalLaw Q')
    (hcl : ∀ R ∈ D, ∀ (S : V), G.meanMatrix Q R S ≠ (0 : ℝ) → S ∈ D) {e : V → ℝ}
    (he : (0 : V → ℝ) ≤ e) (hsup : ∀ R ∈ D, (1 : ℝ) + ∑ S, G.meanMatrix Q R S * e S ≤ e R) :
    G.IsSubcriticalLaw fun R p ↦ if R ∈ D then Q R p else Q' R p := by
  have hQd : ∀ R (p : G.Production R), 0 ≤ (if R ∈ D then Q R p else Q' R p) := fun R p => by
    split_ifs
    exacts [hQ R p, hQ' R p]
  obtain ⟨y, hy0, hy⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ').1 hQ'sub
  have hM' : ∀ R S, 0 ≤ G.meanMatrix Q' R S := fun R S => by
    rw [meanMatrix_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hQ' R p) (Nat.cast_nonneg _)
  set C : ℝ := ∑ R, ∑ S, G.meanMatrix Q' R S * e S with hCdef
  have hCR : ∀ R, ∑ S, G.meanMatrix Q' R S * e S ≤ C := fun R =>
    Finset.single_le_sum (f := fun R => ∑ S, G.meanMatrix Q' R S * e S)
      (fun R _ => Finset.sum_nonneg fun S _ => mul_nonneg (hM' R S) (he S)) (Finset.mem_univ R)
  have hC : 0 ≤ C := Finset.sum_nonneg fun R _ =>
    Finset.sum_nonneg fun S _ => mul_nonneg (hM' R S) (he S)
  set K : ℝ := 1 + C with hKdef
  have hK : 0 ≤ K := by positivity
  refine (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQd).2
    ⟨fun R => if R ∈ D then e R else K * y R, fun R => ?_, fun R => ?_⟩
  · simp only [Pi.zero_apply]
    split_ifs
    exacts [he R, mul_nonneg hK (hy0 R)]
  have hrow : ∀ S, G.meanMatrix (fun R p => if R ∈ D then Q R p else Q' R p) R S =
      if R ∈ D then G.meanMatrix Q R S else G.meanMatrix Q' R S := fun S => by
    simp only [meanMatrix_apply]
    split_ifs <;> rfl
  simp only [Matrix.mulVec, dotProduct, hrow]
  by_cases hR : R ∈ D
  · simp only [if_pos hR]
    refine le_trans (le_of_eq ?_) (hsup R hR)
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ D
    · rw [if_pos hS]
    · have h0 : G.meanMatrix Q R S = 0 := by
        by_contra h
        exact hS (hcl R hR S h)
      rw [h0, zero_mul, zero_mul]
  · simp only [if_neg hR]
    have hyR := hy R
    simp only [Matrix.mulVec, dotProduct] at hyR
    have hle : ∑ S, G.meanMatrix Q' R S * (if S ∈ D then e S else K * y S) ≤
        ∑ S, G.meanMatrix Q' R S * e S + K * ∑ S, G.meanMatrix Q' R S * y S := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have hxS : (if S ∈ D then e S else K * y S) ≤ e S + K * y S := by
        split_ifs
        · linarith [mul_nonneg hK (hy0 S)]
        · linarith [show (0 : ℝ) ≤ e S from he S]
      calc G.meanMatrix Q' R S * (if S ∈ D then e S else K * y S)
          ≤ G.meanMatrix Q' R S * (e S + K * y S) := mul_le_mul_of_nonneg_left hxS (hM' R S)
        _ = _ := by ring
    have hKy : K * ∑ S, G.meanMatrix Q' R S * y S ≤ K * (y R - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    linarith [hCR R]

end PricedGrammars
