/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.FragmentFillLikelihood
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.FragmentCut
import PricedGrammars.Skeleton.ReturnGraftClosure

/-!
# Pumping a return on a cycle, and likelihood ratios constant through cyclic components

At a node of a derivation whose rule lies on a cycle of the grammar, a completed return of positive
size can be spliced in any number of times: each splice lengthens the derivation by the return's
size and multiplies its likelihood under any rows by the return's own factor. Hence a likelihood
ratio of two strictly positive laws that is a function of the size alone, constant from a level `J`
on, is that constant at every derivation carrying a node at a rule of a cyclic component: pumping
moves the ratio geometrically, and a geometric sequence that is eventually constant is constant.
These are the grammar ingredients of the statements that at positive strength the ramp over a repeat
measure onto the untruncated family, at a stage of at least two draws, is the law of no pricing when
the start reaches a cyclic component, and that a pricing whose law is a truncated ramp has one ratio
through the cyclic components (`Skeleton.derivationMeasure_ne_rampTruncatedProjection_top`,
`Skeleton.ratio_eq_of_derivationMeasure_eq_rampTruncatedProjection`, in `RampProjectionPricing`).

## Main results

* `Skeleton.exists_pump_at_node` — pumping a return at a node of a derivation, for a
  productive grammar.
* `Skeleton.ratio_eq_of_eventually_const` — a likelihood ratio that is a function of the
  size, constant from a level on, is that constant at every derivation carrying a node at a rule
  of a cyclic component (productive grammar, strictly positive laws).

## Modeling decisions

* **Rows, not pricings.** The pumping identity holds for any rows, and the ratio statement for
  any strictly positive laws (`Skeleton.IsPositiveLaw`); a pricing at a positive charge and
  a share vector enters through its output rows, which are proper, strictly positive and
  subcritical.
* **Laws named, not built.** Nothing here forms a law or edits a probability.

## Scope

Grammar facts only: nothing here names a projection, a repeat measure or a pricing, and the
conclusions about the ramp are stated in `RampProjectionPricing`. The ratio statement constrains
only derivations carrying a node at a rule of a cyclic component; on derivations through acyclic
components alone it says nothing.

## Tags

pumping, cycle, return, likelihood ratio, derivation, cyclic component
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Pumping a return at a node.** At a node of a derivation whose rule lies on a cycle there is a
completed return of positive size at that rule such that, for every `k`, splicing it `k` times at
the node gives a derivation `k` return sizes longer whose likelihood under any rows is the
derivation's own times the `k`-th power of the return's factor. Here `G` is productive. -/
theorem exists_pump_at_node (hG : G.Productive) {R : V} (τ : G.Derivation R)
    (x : DerivationNodes.Node τ) (hx : Condensation.ReachByStep G x.rule x.rule) :
    ∃ ρ : G.CompletedReturn Finset.univ x.rule, 0 < ρ.size ∧ ∀ k : ℕ, ∃ τk : G.Derivation R,
      nodeCount τk = nodeCount τ + k * ρ.size ∧
        ∀ Q : G.ProdFun, τk.prob Q = τ.prob Q * ρ.toFragment.nodeProd Q ^ k := by
  obtain ⟨ρ, hρ⟩ := exists_pos_size_completedReturn_univ hG hx
  obtain ⟨β, u, hs, hβ, hsize, -⟩ := x.exists_spliceAt_eq (fun _ _ => (0 : ℝ))
  refine ⟨ρ, hρ, fun k => ⟨β.spliceAt u hs (ρ.splice^[k] x.subtree), ?_, fun Q => ?_⟩⟩
  · rw [Fragment.nodeCount_spliceAt, CompletedReturn.nodeCount_iterate_splice, ← hsize]
    ring
  · have hτ := Fragment.prob_spliceAt Q β u hs x.subtree
    rw [hβ] at hτ
    rw [Fragment.prob_spliceAt, CompletedReturn.prob_iterate_splice, hτ]
    ring

/-- **A ratio that is eventually constant in the size is that constant through every cyclic
component.** If the likelihood ratio of `Q` against `P` at the derivations from `s` is a function
`g` of the size, constant from `J` on, then at every derivation carrying a node at a rule of a
cyclic component the ratio is `g J`: pumping a return there moves the ratio geometrically, and it
must stay at the constant `g J` from the `J`-th pump on. Here `G` is productive and `P` and `Q`
strictly positive. -/
theorem ratio_eq_of_eventually_const [DecidableEq V] (hG : G.Productive) {P Q : G.ProdFun}
    (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) {s : V} {g : ℕ → ℝ} {J : ℕ}
    (hg : ∀ n, J ≤ n → g n = g J)
    (hratio : ∀ τ : G.Derivation s, τ.prob Q / τ.prob P = g (nodeCount τ))
    (τ : G.Derivation s)
    (hτ : ∃ x : DerivationNodes.Node τ, ¬ Condensation.IsAcyclicComponent G x.rule) :
    τ.prob Q / τ.prob P = g J := by
  obtain ⟨x, hx⟩ := hτ
  have hxc : Condensation.ReachByStep G x.rule x.rule :=
    not_not.1 fun h => hx ((isAcyclicComponent_iff_not_reach_self G _).2 h)
  obtain ⟨ρ, hρ, hk⟩ := exists_pump_at_node hG τ x hxc
  set c := ρ.toFragment.nodeProd Q / ρ.toFragment.nodeProd P with hc
  have hcpos : 0 < c := div_pos (Fragment.nodeProd_pos hQ _) (Fragment.nodeProd_pos hP _)
  have hr : 0 < τ.prob Q / τ.prob P := div_pos (RootConditioning.prob_pos hQ τ)
      (RootConditioning.prob_pos hP τ)
  have hkr : ∀ k, J ≤ k → τ.prob Q / τ.prob P * c ^ k = g J := by
    intro k hkJ
    obtain ⟨τk, hsize, hprob⟩ := hk k
    have hJ : J ≤ nodeCount τk := by
      rw [hsize]
      exact le_add_left (le_trans hkJ (Nat.le_mul_of_pos_right k hρ))
    rw [← hg _ hJ, ← hratio τk, hprob Q, hprob P, mul_div_mul_comm, div_pow]
  have e1 := hkr J le_rfl
  have e2 := hkr (J + 1) (Nat.le_succ J)
  have hgJ : 0 < g J := e1 ▸ mul_pos hr (pow_pos hcpos J)
  rw [pow_succ, ← mul_assoc, e1] at e2
  have hc1 : c = 1 := mul_left_cancel₀ hgJ.ne' (e2.trans (mul_one _).symm)
  rwa [hc1, one_pow, mul_one] at e1

end Skeleton

end PricedGrammars
