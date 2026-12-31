/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Divergence.TwoLawDivergence
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Skeleton.ChargedDerivation

/-!
# Two laws that agree on the reach of a start: every order is finite

Two row assignments `P` and `Q` on one skeleton give the two-law powered sum
`Z^{(α)}(s) = Σ_τ P(τ)^α·Q(τ)^{1−α}` over the complete derivations `τ` from a start `s` of
positive probability under `P`, its divergence order `α_c = sup {α ≥ 1 : Z^{(α)}(s) < ∞}`,
and on each cyclic component `C` the component order `α_C = sup {α ≥ 1 : ρ(M^{(α)}|_C) ≤ 1}` of the
two-law mean matrix `M^{(α)}(R, S) = Σ_p P(p|R)^α·Q(p|R)^{1−α}·c_p(S)`.

When `P` is proper and subcritical and `Q` agrees with `P` on every row the start reaches, a
derivation from `s` reads only those rows, so it has the same probability under both laws and
`Z^{(α)}(s)` is the total probability, one, at every order; on every cyclic component the start
reaches, `M^{(α)}` agrees with the mean matrix of `P`, whose radius is below one. Both orders are
therefore infinite.

## Main results

* `Skeleton.twoLawPoweredSum_eq_one_of_eqOn_downClosure`: at proper subcritical `P` and any
  rows `Q` equal to `P` on the down-closure of `s`, `Z^{(α)}(s) = 1` at every real order `α`.
* `Skeleton.componentRadius_twoLaw_lt_one_of_eqOn_downClosure`: under the same hypotheses,
  `ρ(M^{(a)}|_C) < 1` at every real order `a` and every cyclic component `C` meeting the
  down-closure.
* `Skeleton.twoLaw_orders_eq_top_of_eqOn_downClosure`: under the same hypotheses,
  `α_c = ⊤` and `α_C = ⊤` at every cyclic component `C` the start reaches.

## Modeling decisions

* The rows the start reaches are `Condensation.downClosure G s` (reflexive); agreement is equality
  of every production's value at those rules, and nothing is assumed about `Q` elsewhere.
* `P` is only required proper and subcritical (zeros allowed); `Q` is arbitrary rows. No
  strict positivity is read: a derivation of zero probability under `P`
  contributes `0` to `Z^{(α)}` by its definition, and on the component a zero row value stays zero
  in `M^{(a)}` (`0^a·0^{1−a} = 0` for real powers).
* The orders are `EReal` suprema, `⊤` for infinity, as in `Skeleton.twoLawDivergenceOrder`.

## Scope

* The results are one-sided in the hypothesis: agreement on the whole reach of `s` is assumed;
  nothing is said about two laws that differ somewhere below `s`.
* The class-order statement covers the cyclic components meeting the down-closure of `s` only;
  at a component the start does not reach, `M^{(a)}` reads rows where `P` and `Q` may differ.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Agreement on the reach gives a two-law powered sum of one.** At proper subcritical `P` and
rows `Q` equal to `P` on every rule of the down-closure of `s`, `Z^{(α)}(s) = 1` at every real
order: every derivation from `s` has the same probability under both laws. -/
theorem twoLawPoweredSum_eq_one_of_eqOn_downClosure {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) {s : V}
    (hagree : ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, P R p = Q R p) (α : ℝ) :
    G.twoLawPoweredSum P Q α s = 1 := by
  rw [twoLawPoweredSum_eq, ← tsum_ofReal_prob_eq_one hP hPs s]
  refine tsum_congr fun τ => ?_
  have hτ : τ.prob Q = τ.prob P :=
    (prob_congr_of_reachClosed (fun _ hT _ _ h => PoweredDivergence.mem_downClosure_of_mult hT h)
      hagree τ ((Condensation.mem_downClosure G s s).2 (Or.inl rfl))).symm
  rw [hτ]
  split_ifs with h
  · rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top]
    simp
  · rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)]

/-- **Agreement on the reach keeps every reachable component subcritical.** At proper subcritical
`P` and rows `Q` equal to `P` on the down-closure of `s`, the two-law mean matrix has radius below
one on every cyclic component meeting the down-closure, at every real order `a`. -/
theorem componentRadius_twoLaw_lt_one_of_eqOn_downClosure {P Q : G.ProdFun}
    (hP : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) {s : V}
    (hagree : ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, P R p = Q R p)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G)
    (hCs : ∃ R ∈ C, R ∈ Condensation.downClosure G s) (a : ℝ) :
    Matrix.componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C < 1 := by
  obtain ⟨T, hTC, hTs⟩ := hCs
  have h : Matrix.componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C =
      Matrix.componentRadius (G.meanMatrix P) C :=
    Matrix.componentRadius_eq_of_equiv _ _ C C (Equiv.refl _) fun i j => by
      have hi := mem_downClosure_of_mem_cycComponents hC hTC hTs i.2
      simp only [Equiv.refl_apply, meanMatrix_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hagree _ hi p, ← Real.rpow_add' (hP.1 _ p) (by simp), add_sub_cancel,
        Real.rpow_one]
  rw [h, ← poweredMatrix_one]
  exact PoweredComponent.componentRadius_one_lt_one hP hPs C

/-- **Two laws that agree on the reach have infinite orders.** At proper subcritical `P` and rows
`Q` equal to `P` on every rule of the down-closure of `s`: the divergence order `α_c` is `⊤`, and
so is the component order `α_C` of every cyclic component `C` the start reaches. -/
theorem twoLaw_orders_eq_top_of_eqOn_downClosure {P Q : G.ProdFun} (hP : G.IsProperLaw P)
    (hPs : G.IsSubcriticalLaw P) (s : V)
    (hagree : ∀ R ∈ Condensation.downClosure G s, ∀ p : G.Production R, P R p = Q R p) :
    G.twoLawDivergenceOrder P Q s = ⊤ ∧
    ∀ C ∈ Condensation.cycComponents G, (∃ R ∈ C, R ∈ Condensation.downClosure G s) →
      sSup ((fun a : ℝ => (a : EReal)) '' {a : ℝ | 1 ≤ a ∧
        Matrix.componentRadius (G.meanMatrix (fun R p => P R p ^ a * Q R p ^ (1 - a))) C ≤ 1}) =
          ⊤ := by
  have key : ∀ S : Set ℝ, (∀ a : ℝ, 1 ≤ a → a ∈ S) →
      sSup ((fun a : ℝ => (a : EReal)) '' S) = ⊤ := by
    intro S hS
    refine sSup_eq_top.2 fun b hb => ?_
    induction b using EReal.rec with
    | bot => exact ⟨(1 : ℝ), ⟨1, hS 1 le_rfl, rfl⟩, EReal.bot_lt_coe 1⟩
    | coe x =>
      refine ⟨((max 1 (x + 1) : ℝ) : EReal), ⟨_, hS _ (le_max_left _ _), rfl⟩, ?_⟩
      exact EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le (lt_add_one x) (le_max_right _ _))
    | top => exact absurd hb (lt_irrefl _)
  refine ⟨?_, fun C hC hCs => key _ fun a ha =>
    ⟨ha, (componentRadius_twoLaw_lt_one_of_eqOn_downClosure hP hPs hagree hC hCs a).le⟩⟩
  rw [twoLawDivergenceOrder_eq]
  exact key _ fun a ha => ⟨ha, by
    rw [twoLawPoweredSum_eq_one_of_eqOn_downClosure hP hPs hagree]
    exact ENNReal.one_ne_top⟩

end Skeleton

end PricedGrammars
