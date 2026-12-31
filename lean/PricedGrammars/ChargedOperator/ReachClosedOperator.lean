/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedAtShares
public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# The reach of a start rule is closed, and the charged operator reads only it

The rules reachable from a start rule `s` (`G.Reach s`, `s` included) are closed under
references: a production of a reachable rule references only reachable rules. Consequently the
charged operator at shares `G.chargedPhiAtShares γ m`, evaluated at a reachable rule, reads the
charge and the shares only on the productions of that rule and the state only on reachable rules;
and
the operator of the preconditioned skeleton `G.precondition s`, at the restricted charge and
shares, agrees rule by rule with the operator of `G` at every reachable rule.

## Main results

* `Skeleton.chargedPhiAtShares_congr_of_reach` — two charges agreeing on the productions of
  reachable rules and two states agreeing on reachable rules give the same operator value at
  every reachable rule.
* `Skeleton.precondition_prodCharge` — the production charge of a production of a reachable
  rule is unchanged by preconditioning.
* `Skeleton.precondition_chargedPhiAtShares` — the operator of the preconditioned skeleton at
  the restricted charge and shares is the operator of `G` at every reachable rule.
* `Skeleton.precondition_iterate_chargedPhiAtShares` — the iterates of the preconditioned
  operator from a restricted state are the restrictions of the iterates of the operator of `G`.
* `Skeleton.reach_closed_chargedPhiAtShares` — the two facts together with the closure of the
  reach under references (`Skeleton.reach_of_reach_of_mult_ne_zero`).

## Modeling decisions

* **Reach is reflexive**: it is the `Skeleton.Reach`, the closure of `{s}` under
  references; membership in `G.reachSet s` is the same predicate (`mem_reachSet`).
* **Agreement of shares is not assumed in the congruence**: the shares `m` are one production
  function on both sides; only the charge and the state vary.
* **The restricted state** of the preconditioned skeleton is the ambient state read at the
  underlying rule.

## Scope

Locality facts about the charged operator at shares: no positivity, no productivity and no fixed
point is assumed or produced. The congruence is stated at the rules reachable from `s`, not at
every rule; outside the reach the operator may read values the hypotheses leave free.
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The operator at a reachable rule reads only the reach.** Two charges agreeing on the
productions of every rule reachable from `s`, and two states agreeing on every rule reachable
from `s`, give the same value of the charged operator at shares at every rule reachable from
`s`. -/
theorem chargedPhiAtShares_congr_of_reach (s : V) {γ γ' : G.ProdFun} (m : G.ProdFun)
    (hγ : ∀ R, G.Reach s R → ∀ p : G.Production R, γ' R p = γ R p) {x y : V → ℝ}
    (hxy : ∀ R, G.Reach s R → x R = y R) {R : V} (hR : G.Reach s R) :
    G.chargedPhiAtShares γ m x R = G.chargedPhiAtShares γ' m y R := by
  have hmean : ∀ p : G.Production R, G.prodCharge γ x p = G.prodCharge γ' y p := by
    intro p
    simp only [prodCharge, hγ R hR p]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hm : G.mult R p S = 0
    · simp [hm]
    · rw [hxy S (G.reach_of_reach_of_mult_ne_zero hR p hm)]
  simp only [chargedPhiAtShares, hmean]

/-- **The conditional mean is unchanged by preconditioning.** For a production of a rule
reachable from `s`, the conditional mean on the preconditioned skeleton at the restricted charge
and the restricted state equals the conditional mean on `G`. -/
theorem precondition_prodCharge (s : V) (γ : G.ProdFun) (x : V → ℝ) (R : V)
    (hR : R ∈ G.reachSet s) (p : G.Production R) :
    (G.precondition s).prodCharge (G.restrictProdFun s γ) (fun T => x (T : V)) (R := ⟨R, hR⟩) p
      = G.prodCharge γ x p := by
  simp only [prodCharge, restrictProdFun_apply, precondition_mult]
  congr 1
  rw [← Finset.sum_subtype (G.reachSet s) (fun _ => Iff.rfl)
    (fun S => (G.mult R p S : ℝ) * x S)]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  have hm : G.mult R p S = 0 := by
    by_contra hm
    exact hS ((G.mem_reachSet).2
      (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 hR) p hm))
  simp [hm]

/-- **The preconditioned skeleton prices the reachable rules as the original does.** At every
rule reachable from `s`, the charged operator at shares of `G.precondition s` at the restricted
charge and shares and the restricted state equals the operator of `G`. -/
theorem precondition_chargedPhiAtShares (s : V) (γ m : G.ProdFun) (x : V → ℝ) (R : V)
    (hR : R ∈ G.reachSet s) :
    (G.precondition s).chargedPhiAtShares (G.restrictProdFun s γ) (G.restrictProdFun s m)
        (fun T => x (T : V)) ⟨R, hR⟩ = G.chargedPhiAtShares γ m x R := by
  have hmean : ∀ p : G.Production R,
      (G.precondition s).prodCharge (G.restrictProdFun s γ) (fun T => x (T : V)) (R := ⟨R, hR⟩) p
        = G.prodCharge γ x p := by
    intro p
    simp only [prodCharge, restrictProdFun_apply, precondition_mult]
    congr 1
    rw [← Finset.sum_subtype (G.reachSet s) (fun _ => Iff.rfl)
      (fun S => (G.mult R p S : ℝ) * x S)]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hm : G.mult R p S = 0 := by
      by_contra hm
      exact hS ((G.mem_reachSet).2
        (G.reach_of_reach_of_mult_ne_zero ((G.mem_reachSet).1 hR) p hm))
    simp [hm]
  change ((G.n R : ℝ) / ∑ p : G.Production R, m R p *
      ((G.precondition s).prodCharge (G.restrictProdFun s γ) (fun T => x (T : V)) (R := ⟨R, hR⟩)
        p)⁻¹) = G.chargedPhiAtShares γ m x R
  simp only [hmean]
  rfl

/-- **The iterates of the preconditioned operator are restricted iterates.** From the
restriction of any state `x`, the `k`-th iterate of the charged operator at shares of the
preconditioned skeleton, at the restricted charge and shares, is the restriction of the `k`-th
iterate of the operator of `G` from `x`. -/
theorem precondition_iterate_chargedPhiAtShares (s : V) (γ m : G.ProdFun) (x : V → ℝ) (k : ℕ) :
    ((G.precondition s).chargedPhiAtShares (G.restrictProdFun s γ) (G.restrictProdFun s m))^[k]
        (fun T => x (T : V)) =
      fun T : {R : V // R ∈ G.reachSet s} => ((G.chargedPhiAtShares γ m)^[k] x) (T : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext T
    exact G.precondition_chargedPhiAtShares s γ m _ T.1 T.2

/-- **The reach is closed and the operator reads only it.** A production of a rule reachable
from `s` references only reachable rules; the charged operator at shares at a reachable rule is
unchanged when the charge is changed off the productions of reachable rules and the state off
the reachable rules; and the operator of the preconditioned skeleton at the restricted charge
and shares agrees with the operator of `G` at every reachable rule. -/
theorem reach_closed_chargedPhiAtShares (s : V) :
    (∀ R, G.Reach s R → ∀ (p : G.Production R) S, G.mult R p S ≠ 0 → G.Reach s S) ∧
    (∀ γ γ' m : G.ProdFun, (∀ R, G.Reach s R → ∀ p : G.Production R, γ' R p = γ R p) →
      ∀ x y : V → ℝ, (∀ R, G.Reach s R → x R = y R) →
        ∀ R, G.Reach s R → G.chargedPhiAtShares γ m x R = G.chargedPhiAtShares γ' m y R) ∧
    (∀ γ m : G.ProdFun, ∀ x : V → ℝ, ∀ (R : V) (hR : R ∈ G.reachSet s),
      (G.precondition s).chargedPhiAtShares (G.restrictProdFun s γ) (G.restrictProdFun s m)
          (fun T => x (T : V)) ⟨R, hR⟩ = G.chargedPhiAtShares γ m x R) :=
  ⟨fun _ hR p _ hm => G.reach_of_reach_of_mult_ne_zero hR p hm,
    fun _ _ m hγ _ _ hxy _ hR => G.chargedPhiAtShares_congr_of_reach s m hγ hxy hR,
    fun γ m x R hR => G.precondition_chargedPhiAtShares s γ m x R hR⟩

end Skeleton

end PricedGrammars
