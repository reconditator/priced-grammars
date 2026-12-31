/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.Classical.NonnegMatrix.OwnRate
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Pricing.ConditionedSkeleton

/-!
# The distinguished line of the limit near the root, at every proper law

Given that a derivation from a rule of positive critical height finishes and has a node at depth
`n`, its start converges in law as `n → ∞`. The limit is the tree with a distinguished line, the
line forgotten: at a rule `R` on the line the line goes through the production `p` to a reference to
`S` with probability `Q_fin(p|R) κ_S / κ_R`, and off the line the productions are drawn by `Q_fin`,
the rows of `Q` conditioned on finishing. The line stays at the rules of the critical height of its
root.

## Main results

* `PricedGrammars.Skeleton.CutDerivation.lineProb_eq_of_nonneg` — the probability of a cut
  derivation with its line telescopes, for nonnegative rows that need not sum to one.
* `PricedGrammars.Skeleton.sum_lineProb_extinctionDualRows` — summed over the lines of a cut
  derivation it is the limit of the conditioned law.
* `PricedGrammars.Skeleton.criticalHeight_lineEnd_of_lineProb_ne_zero` — the line stays at one
  critical height.

## Modeling decisions

* The rows conditioned on finishing are `extinctionDualRows`. At a rule that never finishes they are
  zero, so they are nonnegative and not a proper law in general.
* `κ` is the tail vector of the law of the finite derivations, `finishingSystem`.

## Scope

* Finite skeletons, every proper law, every rule of positive critical height, a cut at a fixed
  height. No law on infinite trees is stated.

## Tags

conditioned derivation, distinguished line, size-biased tree, critical height
-/

@[expose] public section

open PricedGrammars.DepthTail
open scoped Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- Below a rule where `v` vanishes, `v` vanishes at the ends of the lines of every cut derivation
of positive weight: nonnegative rows, `v ≥ 0` fixed by their mean matrix on a set of rules closed
under references. Here the root lies in the set. -/
theorem CutDerivation.lineEnd_mul_prob_eq_zero_of_nonneg {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p)
    {v : V → ℝ} (hv : ∀ S, 0 ≤ v S) {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ R ∈ L, (G.meanMatrix Q *ᵥ v) R = v R) {m : ℕ} {R : V} (c : G.CutDerivation m R)
    (ℓ : Line c) (hR : R ∈ L) (h0 : v R = 0) : v (lineEnd c ℓ) * c.prob Q = 0 := by
  classical
  induction c with
  | @pending R => exact mul_eq_zero_of_left h0 _
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change v (lineEnd (ch c.1 c.2) ℓ) *
      (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) = 0
    rcases (hQ R p).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, mul_zero]
    · have hM := meanMatrix_pos_of_pos_of_mult_ne_zero (hQ _) hp (Fin.pos c.2).ne'
      have h := ih c.1 c.2 ℓ (hL R hR _ hM.ne')
        (Matrix.apply_eq_zero_of_mulVec_apply_eq (G.offspringSystem Q hQ).meanMatrix_nonneg hv
          (hvL R hR) h0 hM)
      rw [← Finset.mul_prod_erase Finset.univ
        (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
      linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h

variable [DecidableEq V]

/-- **The weight of a cut derivation with its line telescopes**, for nonnegative rows `Q` that need
not sum to one: with `v ≥ 0` fixed by the mean matrix of `Q` on a set of rules closed under
references and `v_R > 0` at the root, it is the value of `v` at the end of the line times the weight
of the cut derivation, over `v_R`. Here the root lies in the set. -/
theorem CutDerivation.lineProb_eq_of_nonneg {Q : G.ProdFun} (hQ : ∀ R p, 0 ≤ Q R p) {v : V → ℝ}
    (hv : ∀ S, 0 ≤ v S) {L : Set V} (hL : ∀ R ∈ L, ∀ S, G.meanMatrix Q R S ≠ 0 → S ∈ L)
    (hvL : ∀ R ∈ L, (G.meanMatrix Q *ᵥ v) R = v R) {m : ℕ} {R : V} (c : G.CutDerivation m R)
    (ℓ : Line c) (hR : R ∈ L) (h0 : 0 < v R) :
    lineProb Q v c ℓ = v (lineEnd c ℓ) * c.prob Q / v R := by
  induction c with
  | @pending R =>
    change (1 : ℝ) = v R * 1 / v R
    rw [mul_one, div_self h0.ne']
  | @node m R p ch ih =>
    obtain ⟨c, ℓ⟩ := ℓ
    change Q R p * (v c.1 / v R) * lineProb Q v (ch c.1 c.2) ℓ *
      ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2) =
        v (lineEnd (ch c.1 c.2) ℓ) *
          (Q R p * ∏ c' : Σ S : V, Fin (G.mult R p S), prob Q (ch c'.1 c'.2)) / v R
    rw [← Finset.mul_prod_erase Finset.univ
      (fun c' : Σ S : V, Fin (G.mult R p S) => prob Q (ch c'.1 c'.2)) (Finset.mem_univ c)]
    rcases (hQ R p).eq_or_lt with hp | hp
    · rw [← hp]
      simp
    · have hcL := hL R hR _ (meanMatrix_pos_of_pos_of_mult_ne_zero (hQ _) hp (Fin.pos c.2).ne').ne'
      rcases (hv c.1).eq_or_lt with hc | hc
      · have h := lineEnd_mul_prob_eq_zero_of_nonneg hQ hv hL hvL (ch c.1 c.2) ℓ hcL hc.symm
        rw [← hc, zero_div, mul_zero, zero_mul, zero_mul]
        symm
        rw [div_eq_zero_iff]
        left
        linear_combination (Q R p * ∏ c' ∈ Finset.univ.erase c, prob Q (ch c'.1 c'.2)) * h
      · rw [ih c.1 c.2 ℓ hcL hc]
        have h1 := h0.ne'
        have h2 := hc.ne'
        field_simp

variable {Q : G.ProdFun}

/-- The weight of a cut derivation with its line, at the rows conditioned on finishing and the tail
vector: the value of `κ` at the end of the line times the probability of the cut derivation under
these rows, over `κ_R`. Here `Q` is a proper law, `κ` is the tail vector at critical height `k + 1`
of the law of the finite derivations and `κ_R > 0`. -/
theorem lineProb_extinctionDualRows (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) {m : ℕ}
    (c : G.CutDerivation m R) (ℓ : CutDerivation.Line c) :
    CutDerivation.lineProb (G.extinctionDualRows Q) κ c ℓ =
      κ (CutDerivation.lineEnd c ℓ) * c.prob (G.extinctionDualRows Q) / κ R := by
  have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  refine CutDerivation.lineProb_eq_of_nonneg (extinctionDualRows_nonneg hQ) hκ.nonneg
    (L := {R | ruleHeight (G.finishingSystem Q hQ).meanMatrix R ≤ k + 1}) (fun T hT S hS => ?_)
    (fun T hT => ?_) c ℓ ((hκ.pos_iff R).1 hR).2 hR
  · exact Nat.le_of_lt_succ (ruleHeight_lt_of_apply_ne_zero (G.finishingSystem Q
      hQ).meanMatrix_nonneg
      (k := k + 2) (Nat.lt_succ_of_le hT) (hM ▸ hS))
  · rw [← hM]
    exact hκ.mulVec_apply (isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)) hT

/-- **The limit near the root is a tree with a distinguished line, the line forgotten, at every
proper law.** Over the lines of a cut derivation `c`, the products of the steps
`Q_fin(p|R) κ_S / κ_R` along the line and of the probabilities under `Q_fin` off the line, `Q_fin`
the rows conditioned on finishing, sum to `Q(c) Π_S q_S ^ j_S / q_R` times `⟨j, κ⟩ / κ_R`, `j` the
number of labels of `c` at the cut by rule: the limit of the law of the derivation cut at height `m`
(`tendsto_cond_cutAtHeight_of_criticalHeight`). Here `q` are the finishing probabilities, `κ` is the
tail vector at critical height `k + 1` of the law of the finite derivations, and `κ_R > 0`. -/
theorem sum_lineProb_extinctionDualRows (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) {m : ℕ}
    (c : G.CutDerivation m R) :
    ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb (G.extinctionDualRows Q) κ c ℓ =
      c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
        (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) / κ R) := by
  have hq : 0 < G.extinctionVector Q R := by
    refine extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) ?_
    rw [← ruleHeight_extinctionDualRows hQ, ← meanMatrix_finishingLaw]
    exact (Nat.le_add_left 1 k).trans ((hκ.pos_iff R).1 hR).1
  rw [Finset.sum_congr rfl fun ℓ _ => lineProb_extinctionDualRows hQ hκ hR c ℓ,
    ← Finset.sum_div, ← Finset.sum_mul, CutDerivation.sum_lineEnd,
    ← CutDerivation.prob_extinctionDualRows_mul hQ c]
  field_simp

/-- **The distinguished line stays at rules of the critical height of its root**, at every proper
law. Here `κ` is the tail vector at critical height `k + 1` of the law of the finite derivations,
`κ_R > 0`, and the line has nonzero weight at the rows conditioned on finishing. -/
theorem criticalHeight_lineEnd_of_lineProb_ne_zero (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) {m : ℕ}
    (c : G.CutDerivation m R) (ℓ : CutDerivation.Line c)
    (h : CutDerivation.lineProb (G.extinctionDualRows Q) κ c ℓ ≠ 0) :
    G.criticalHeight Q (CutDerivation.lineEnd c ℓ) = k + 1 := by
  rw [lineProb_extinctionDualRows hQ hκ hR] at h
  have h1 : 0 < κ (CutDerivation.lineEnd c ℓ) := (hκ.nonneg _).lt_of_ne fun h0 => h (by
    rw [← h0, zero_mul, zero_div])
  rw [← ruleHeight_extinctionDualRows hQ, ← meanMatrix_finishingLaw]
  exact (hκ.pos_iff_ruleHeight_eq _).1 h1

end PricedGrammars.Skeleton
