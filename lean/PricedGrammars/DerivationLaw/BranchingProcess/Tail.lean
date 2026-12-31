/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Extinction

/-!
# The generating function of tree size: subinvariance and finiteness

The generating function `mgf L z R = 𝔼[z^{|τ|}]` of the total progeny of the
random complete derivation, its height-truncated approximants and their one-level unfolding, and
the bound by any supersolution of the tilted census system, for an arbitrary offspring law
`L` and an arbitrary `z ∈ [0, ∞]`.

The tilted census system is `y = z · F(y)` — the system whose real iteration from `0` has
supremum `Skeleton.tiltStar`, and whose order-theoretic core
(`Skeleton.tiltStar_le`) says that a finite supersolution bounds the least solution.
This file supplies the probabilistic half: the generating function is defined as a sum
against the derivation law, and every supersolution bounds it.

## Main definitions

* `nodeCount` — the total progeny of a complete derivation (its expanding nodes).
* `mgf` — `𝔼[z^{|τ|}]` against the derivation law.
* `mgfAt` — its height-truncated approximants.
* `IsTiltSupersolution` — a supersolution of the tilted census system (finiteness is a
  separate hypothesis where needed).

## Main results

* `mgf_le` — subinvariance, probabilistically: `mgf` is below every
  supersolution.
* `mgf_ne_top` — finiteness from a supersolution that is finite at every rule.
* `mgf_one` — at `z = 1` the generating function is the total mass `mass L R`.
* `mgfAt_succ` — one level of the fixed-point equation for the truncated
  generating function.

## Modeling decisions

* `mgf` is the sum `∑' w, derivMass L w * z ^ nodeCount w` over complete derivations, in `ℝ≥0∞`;
  it is an expectation against a probability law exactly when `mass L R = 1` (for
  instance under subcriticality, `mass_eq_one`). The statements here do not assume it.
* `z` is the counting variable of the generating function. The tilted system multiplies
  each production probability by `z` inside `F`; it is not an offspring law and nothing here
  installs it as one.
* Total progeny `nodeCount` counts every node of a complete derivation, one per production used.

## Scope

* Finiteness of `mgf` at a given `z` is proved here only through a finite supersolution
  (`mgf_ne_top`); existence of such a supersolution for `z > 1` is not established in this
  module.
* The fixed-point equation is proved for the truncated approximants `mgfAt` only; no
  fixed-point equation for `mgf` itself and no tail bound on the total progeny are stated
  here.

## Implementation notes

At `z = 1` the content specialises to
`PricedGrammars.DerivationLaw.BranchingProcess.Extinction`
(`mgf_one`). The subinvariance argument runs through the height-truncated `mgfAt`, on which
the one-level unfolding is an induction on height.

## Tags

branching process, generating function, total progeny, subinvariance, tilt
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The **total progeny** of a complete derivation: the number of nodes,
one per production applied. -/
def nodeCount : ∀ {R : V}, G.Derivation R → ℕ
  | R, .node p ch =>
      1 + ∑ c : Σ U : V, Fin (G.mult R p U), nodeCount (ch c.1 c.2)

omit [DecidableEq V] in
/-- Structural recursion for the total progeny at a node: the root itself plus
the progeny of its offspring. -/
lemma nodeCount_node {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) :
    nodeCount (.node p ch)
      = 1 + ∑ c : Σ U : V, Fin (G.mult R p U), nodeCount (ch c.1 c.2) := rfl

omit [DecidableEq V] in
/-- The total progeny at a node, with the offspring summed rule by rule and then occurrence by
occurrence. -/
@[simp]
lemma nodeCount_node_sum {R : V} (p : G.Production R)
    (ch : ∀ U, Fin (G.mult R p U) → G.Derivation U) :
    nodeCount (.node p ch) = 1 + ∑ U, ∑ i, nodeCount (ch U i) := by
  rw [nodeCount_node, Fintype.sum_sigma]

/-- The **generating function of the total progeny**, `𝔼[z^{|τ|}]`. -/
noncomputable def mgf (L : ProperLaw G) (z : ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * z ^ (nodeCount w)

/-! ### Subinvariance and finiteness -/

/-- A supersolution of the tilted census system `y = z·F(y)`. -/
def IsTiltSupersolution (L : ProperLaw G) (z : ℝ≥0∞) (y : V → ℝ≥0∞) : Prop :=
  ∀ R,
    ∑ p : G.Production R, (L.productionLaw R p * z) * ∏ S : V, (y S) ^ (G.mult R p S) ≤ y R

/-- The height-truncated generating function. -/
noncomputable def mgfAt (L : ProperLaw G) (z : ℝ≥0∞) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, if height w ≤ n then derivMass L w * z ^ (nodeCount w) else 0

omit [DecidableEq V] in
/-- No derivation has height `0`, so the truncation at level `0`
vanishes. -/
lemma mgfAt_zero (L : ProperLaw G) (z : ℝ≥0∞) {R : V}
    : mgfAt L z 0 R = 0 := by
  have hz : ∀ w : G.Derivation R,
      (if height w ≤ 0 then derivMass L w * z ^ (nodeCount w) else 0) = (0 : ℝ≥0∞) := by
    intro w
    cases w with
    | node p ch => exact if_neg (height_node_ne_zero p ch)
  rw [mgfAt, tsum_congr hz, tsum_zero]

omit [DecidableEq V] in
/-- One level of the fixed-point equation for the truncated generating function:
`mgfAt` at level `n + 1` is `z · F` applied to `mgfAt` at level `n`. -/
lemma mgfAt_succ (L : ProperLaw G) (z : ℝ≥0∞) {R : V}
    (n : ℕ) :
    mgfAt L z (n + 1) R
      = ∑ p : G.Production R, (L.productionLaw R p * z)
          * ∏ S : V, (mgfAt L z n S) ^ (G.mult R p S) := by
  refine tsum_derivation _
    (fun _ w => if height w ≤ n then derivMass L w * z ^ (nodeCount w) else 0)
    (fun p => L.productionLaw R p * z) ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n
  · rw [if_pos ((height_node_le_succ p ch n).mpr H)]
    have hprod : (∏ c : Σ S : V, Fin (G.mult R p S),
          (if height (ch c.1 c.2) ≤ n then
            derivMass L (ch c.1 c.2) * z ^ (nodeCount (ch c.1 c.2)) else 0))
        = ∏ c : Σ S : V, Fin (G.mult R p S),
            (derivMass L (ch c.1 c.2) * z ^ (nodeCount (ch c.1 c.2))) :=
      Finset.prod_congr rfl fun c _ => if_pos (H c)
    rw [hprod]
    change (L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U),
        derivMass L (ch c.1 c.2)) * z ^ (1 + ∑ c : Σ U : V, Fin (G.mult R p U),
          nodeCount (ch c.1 c.2)) = _
    rw [pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    ring
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((height_node_le_succ p ch n).mp hle c)]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]

omit [DecidableEq V] in
/-- A supersolution dominates every height-truncated generating function. -/
lemma mgfAt_le (L : ProperLaw G) (z : ℝ≥0∞) {y : V → ℝ≥0∞}
    (hy : IsTiltSupersolution L z y) (n : ℕ) (R : V) : mgfAt L z n R ≤ y R := by
  induction n generalizing R with
  | zero =>
      rw [mgfAt_zero L z]; exact bot_le
  | succ n ih =>
      rw [mgfAt_succ L z]
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hy R)
      exact mul_le_mul' le_rfl
        (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (ih S) _)

omit [DecidableEq V] in
/-- **Subinvariance, probabilistically.** Any supersolution of the tilted census
system dominates the generating function of the total progeny. -/
theorem mgf_le (L : ProperLaw G) (z : ℝ≥0∞) {y : V → ℝ≥0∞}
    (hy : IsTiltSupersolution L z y) (R : V) : mgf L z R ≤ y R := by
  classical
  rw [mgf, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  calc ∑ w ∈ s, derivMass L w * z ^ (nodeCount w)
      = ∑ w ∈ s, (if height w ≤ s.sup height then derivMass L w * z ^ (nodeCount w)
          else 0) :=
        Finset.sum_congr rfl fun w hw => (if_pos (Finset.le_sup hw)).symm
    _ ≤ mgfAt L z (s.sup height) R := ENNReal.sum_le_tsum s
    _ ≤ y R := mgfAt_le L z hy _ R

omit [DecidableEq V] in
/-- **Finiteness from a finite supersolution.** -/
theorem mgf_ne_top (L : ProperLaw G) (z : ℝ≥0∞) {y : V → ℝ≥0∞}
    (hy : IsTiltSupersolution L z y) (hfin : ∀ R, y R ≠ ⊤) (R : V) :
    mgf L z R ≠ ⊤ :=
  ne_top_of_le_ne_top (hfin R) (mgf_le L z hy R)

omit [DecidableEq V] in
/-- At `z = 1` the generating function is the total mass; under subcriticality
`mass_eq_one` then gives `mgf L 1 = 1`. -/
lemma mgf_one (L : ProperLaw G) (R : V) : mgf L 1 R = mass L R := by
  rw [mgf, mass]
  exact tsum_congr fun w => by rw [one_pow, mul_one]

end PricedGrammars.DerivationLaw
