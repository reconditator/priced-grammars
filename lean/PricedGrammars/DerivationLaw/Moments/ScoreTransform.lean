/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.DerivationLaw.BranchingProcess.Tail

/-!
# The score gauge `Z_θ` and the joint transform

The **size** gauge `mgf L z R = 𝔼_R[z^{|τ|}]` (`PricedGrammars.DerivationLaw.mgf`) is
defined in `Tail`. This file defines the **score** gauge

```text
Z_θ(R) = 𝔼_R[e^{θ·score(τ)}],   score(τ) = Σ_p score_p·count_p(τ),
```

and with it the **joint** transform `Ξ(θ,u) = 𝔼[e^{θ·score + u|τ|}]`. Both are one object at
different arguments: a per-production multiplicative factor `ζ : ∀ T, G.Production T → ℝ≥0∞`
accumulated over the nodes of a complete derivation. `derivFactor` is that accumulator and
`scoreMgf` its total against the derivation masses of an offspring law, with `ζ ≡ z` recovering
the size gauge (`scoreMgf_const`).

The file also defines the offspring law `scoreTiltedLaw` obtained from a base law and a factor
`ζ` through the gauge, and writes out its rows.

## Main definitions

* `derivFactor`: the per-production multiplicative factor accumulated over a complete
  derivation.
* `scoreMgf`: the score gauge `Z(R) = Σ_τ derivMass(τ)·Π_nodes ζ`, at full per-production
  generality.
* `scoreGaugeAt`: the gauge restricted to derivations of height at most `n`.
* `IsScoreSupersolution`: a supersolution of the gauge's closure system.
* `DerivationLaw.scoreTiltedLaw`: the offspring law whose row at `R` is
  `P(p∣R)·ζ_p·Π_S Z(S)^{c_p(S)} / Z(R)`, defined where the gauge is finite and nonzero at every
  rule.

## Main results

* `derivFactor_node`, `derivFactor_const`, `derivFactor_mono`, `derivFactor_mul` —
  the multiplicative accumulator, multiplicative in the per-production factor.
* `scoreMgf_recursion` — **the score closure equation** at a rule:
  `Z(R) = Σ_p P(p|R)·ζ_p·Π_S Z(S)^{c_p(S)}`, proved as an identity satisfied by the gauge itself
  (no finiteness assumed, in `ℝ≥0∞`).
* `scoreMgf_const`, `scoreMgf_mono` — the size gauge is the constant instance; the gauge is
  monotone in the factor.
* `scoreGaugeAt_zero`, `scoreGaugeAt_succ` —
  the truncations and the closure equation one height level at a time;
  `scoreMgf_eq_iSup_scoreGaugeAt` — the gauge is the supremum of its truncations.
* `scoreGaugeAt_le`, `scoreMgf_le` — any supersolution of the closure system dominates every
  truncation and the gauge itself.
* `DerivationLaw.sum_scoreTiltedProduction`, `DerivationLaw.productionLaw_scoreTiltedLaw` —
  where the gauge is finite and nonzero at every rule, the tilted law's rows sum to one, and are
  written out.

## Modeling decisions

* Values are in `ℝ≥0∞`, so the gauge is always defined (possibly `⊤`) and the closure equation
  holds with no finiteness hypothesis.
* `scoreMgf L ζ R` is the sum over **complete (finite) derivations** of
  `derivMass L τ · derivFactor ζ τ`, where `derivMass L τ` is the derivation's mass under `L`. It is
  an expectation when the law is proper (total mass one, e.g. subcritical); otherwise it is the
  corresponding sum over finite derivations, with no renormalization.
* `scoreTiltedLaw` is computed from the base law's offspring rows by multiplying by `ζ` and by the
  gauge at the offspring and dividing by the gauge at the parent: an exponential change of measure
  studied as mathematics. It is not the pricing output of a charge and a share vector.

## Scope

* No finiteness criterion for the gauge is proved here; the domination `scoreMgf_le` turns a
  finite supersolution into a finite bound, but no supersolution is constructed.
* The tilted law needs the gauge finite and nonzero at **every** rule; nothing is said about it
  where either fails. Its derivation masses and its subcriticality are not addressed in this
  file.

## Tags

skeleton, score gauge, moment generating function, tilt
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

open PricedGrammars
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace ScoreTransform

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The multiplicative accumulator -/

/-- The **per-production factor accumulated over a complete derivation**: the product
of `ζ` over the derivation's internal (expanding) nodes. With `ζ_p = e^{θ·score_p}`
this is `e^{θ·score(τ)}`; with `ζ ≡ z` it is `z^{|τ|}`. -/
noncomputable def derivFactor (ζ : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | R, .node p ch =>
      ζ R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivFactor ζ (ch c.1 c.2)

omit [DecidableEq V] in
/-- The accumulated factor at a node is the production's own factor times the product
over the children. -/
theorem derivFactor_node (ζ : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    derivFactor ζ (.node p ch)
      = ζ R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivFactor ζ (ch c.1 c.2) := rfl

omit [DecidableEq V] in
/-- The constant factor is the total-progeny power: `derivFactor` generalises
`z ^ nodeCount`. -/
theorem derivFactor_const (z : ℝ≥0∞) :
    ∀ {R : V} (w : G.Derivation R), derivFactor (fun _ _ => z) w = z ^ nodeCount w
  | R, .node p ch => by
      rw [derivFactor_node, nodeCount_node, pow_add, pow_one,
        ← Finset.prod_pow_eq_pow_sum]
      exact congrArg (z * ·) (Finset.prod_congr rfl fun c _ => derivFactor_const z (ch c.1 c.2))

omit [DecidableEq V] in
/-- The accumulator is monotone in the per-production factor. -/
theorem derivFactor_mono {ζ ζ' : ∀ T : V, G.Production T → ℝ≥0∞} (hζ : ∀ T p, ζ T p ≤ ζ' T p) :
    ∀ {R : V} (w : G.Derivation R), derivFactor ζ w ≤ derivFactor ζ' w
  | R, .node p ch => by
      rw [derivFactor_node, derivFactor_node]
      exact mul_le_mul' (hζ R p)
        (Finset.prod_le_prod' fun c _ => derivFactor_mono hζ (ch c.1 c.2))

omit [DecidableEq V] in
/-- **The accumulated factor is multiplicative in the per-production factor.** -/
theorem derivFactor_mul (ζ ζ' : ∀ T : V, G.Production T → ℝ≥0∞) :
    ∀ {R : V} (w : G.Derivation R),
      derivFactor (fun T p => ζ T p * ζ' T p) w = derivFactor ζ w * derivFactor ζ' w
  | R, .node p ch => by
      rw [derivFactor_node, derivFactor_node, derivFactor_node,
        Finset.prod_congr rfl fun c (_ : c ∈ Finset.univ) => derivFactor_mul ζ ζ' (ch c.1 c.2),
        Finset.prod_mul_distrib]
      ring

/-! ### The score gauge -/

/-- **`Z_θ(R) = 𝔼_R[e^{θ·score(τ)}]`**, at full per-production generality: the sum, over the finite
derivations from `R`, of their mass under `L` times the accumulated factor; it is an expectation
where those masses sum to one. At `ζ ≡ z` this is `PricedGrammars.DerivationLaw.mgf`; at
`ζ_p = z·e^{θ·score_p}` it is the joint transform `Ξ(θ, ln z)`. -/
noncomputable def scoreMgf (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)
    (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w * derivFactor ζ w

omit [DecidableEq V] in
/-- **The closure equation, as an identity about the expectation.** The score
gauge solves `Z(R) = Σ_p P(p|R)·ζ_p·Π_S Z(S)^{c_p(S)}` — the score-tilt ray's
defining system, with `|τ|` replaced by the additive score: the exponent is
algebraic, so the size identity holds verbatim. -/
theorem scoreMgf_recursion (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)
    {R : V} :
    scoreMgf L ζ R
      = ∑ p : G.Production R, (L.productionLaw R p * ζ R p)
          * ∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S) := by
  refine tsum_derivation _
    (fun _ w => derivMass L w * derivFactor ζ w)
    (fun p => L.productionLaw R p * ζ R p) ?_
  intro p ch
  rw [derivFactor_node]
  change (L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U), derivMass L (ch c.1 c.2))
      * (ζ R p * ∏ c : Σ U : V, Fin (G.mult R p U), derivFactor ζ (ch c.1 c.2)) = _
  rw [Finset.prod_mul_distrib]
  ring

omit [DecidableEq V] in
/-- The size gauge is the constant instance of the score gauge. -/
theorem scoreMgf_const (L : ProperLaw G) (z : ℝ≥0∞) (R : V) :
    scoreMgf L (fun _ _ => z) R = mgf L z R := by
  rw [scoreMgf, mgf]
  exact tsum_congr fun w => by rw [derivFactor_const]

omit [DecidableEq V] in
/-- The score gauge is monotone in the per-production factor. -/
theorem scoreMgf_mono (L : ProperLaw G) {ζ ζ' : ∀ T : V, G.Production T → ℝ≥0∞}
    (hζ : ∀ T p, ζ T p ≤ ζ' T p) (R : V) : scoreMgf L ζ R ≤ scoreMgf L ζ' R :=
  ENNReal.tsum_le_tsum fun w => mul_le_mul' le_rfl (derivFactor_mono hζ w)


/-! ### The gauge truncated by derivation height -/

/-- **The score gauge truncated by derivation height**: the same total, over the
derivations of height at most `n` only. -/
noncomputable def scoreGaugeAt (L : ProperLaw G)
    (ζ : ∀ T : V, G.Production T → ℝ≥0∞) (n : ℕ) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, if height w ≤ n then derivMass L w * derivFactor ζ w else 0
omit [DecidableEq V] in
omit [DecidableEq V] in
/-- **The truncation at height zero vanishes**: no derivation has height zero. -/
theorem scoreGaugeAt_zero (L : ProperLaw G)
    (ζ : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} :
    scoreGaugeAt L ζ 0 R = 0 := by
  have hz : ∀ w : G.Derivation R,
      (if height w ≤ 0 then derivMass L w * derivFactor ζ w else 0) = (0 : ℝ≥0∞) := by
    intro w
    cases w with
    | node p ch => exact if_neg (height_node_ne_zero p ch)
  rw [scoreGaugeAt, tsum_congr hz, tsum_zero]
omit [DecidableEq V] in
/-- **One level of the closure system for the truncations.** -/
theorem scoreGaugeAt_succ (L : ProperLaw G)
    (ζ : ∀ T : V, G.Production T → ℝ≥0∞) {R : V} (n : ℕ) :
    scoreGaugeAt L ζ (n + 1) R
      = ∑ p : G.Production R, (L.productionLaw R p * ζ R p)
          * ∏ S : V, (scoreGaugeAt L ζ n S) ^ (G.mult R p S) := by
  refine tsum_derivation _
    (fun _ w => if height w ≤ n then derivMass L w * derivFactor ζ w else 0)
    (fun p => L.productionLaw R p * ζ R p) ?_
  intro p ch
  by_cases H : ∀ c : Σ S : V, Fin (G.mult R p S), height (ch c.1 c.2) ≤ n
  · rw [if_pos ((height_node_le_succ p ch n).mpr H)]
    have hprod : (∏ c : Σ S : V, Fin (G.mult R p S),
          (if height (ch c.1 c.2) ≤ n then
            derivMass L (ch c.1 c.2) * derivFactor ζ (ch c.1 c.2) else 0))
        = ∏ c : Σ S : V, Fin (G.mult R p S),
            (derivMass L (ch c.1 c.2) * derivFactor ζ (ch c.1 c.2)) :=
      Finset.prod_congr rfl fun c _ => if_pos (H c)
    rw [hprod, derivFactor_node]
    change (L.productionLaw R p * ∏ c : Σ U : V, Fin (G.mult R p U),
        derivMass L (ch c.1 c.2))
        * (ζ R p * ∏ c : Σ U : V, Fin (G.mult R p U), derivFactor ζ (ch c.1 c.2))
        = _
    rw [Finset.prod_mul_distrib]
    ring
  · obtain ⟨c, hc⟩ := not_forall.mp H
    rw [if_neg fun hle => hc ((height_node_le_succ p ch n).mp hle c)]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]
omit [DecidableEq V] in
/-- **The gauge is the limit of its truncations.** Every finite partial total of
the gauge is dominated by the truncation at the largest height it mentions, and
every truncation is dominated by the gauge. -/
theorem scoreMgf_eq_iSup_scoreGaugeAt (L : ProperLaw G)
    (ζ : ∀ T : V, G.Production T → ℝ≥0∞) (R : V) :
    scoreMgf L ζ R = ⨆ n : ℕ, scoreGaugeAt L ζ n R := by
  classical
  refine le_antisymm ?_ (iSup_le fun n => ?_)
  · rw [scoreMgf, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hs : ∑ w ∈ s, derivMass L w * derivFactor ζ w
        = ∑ w ∈ s, (if height w ≤ s.sup height then derivMass L w * derivFactor ζ w
            else 0) :=
      Finset.sum_congr rfl fun w hw => (if_pos (Finset.le_sup hw)).symm
    rw [hs]
    exact le_trans (ENNReal.sum_le_tsum s)
      (le_iSup (fun m : ℕ => scoreGaugeAt L ζ m R) (s.sup height))
  · rw [scoreGaugeAt, scoreMgf]
    refine ENNReal.tsum_le_tsum fun w => ?_
    split_ifs
    · exact le_rfl
    · exact bot_le

/-! ### Subinvariance for the score gauge -/

/-- **A supersolution of the score gauge's closure system**: at every rule at
least its own one-step image. -/
def IsScoreSupersolution (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)
    (y : V → ℝ≥0∞) : Prop :=
  ∀ R,
    ∑ p : G.Production R, (L.productionLaw R p * ζ R p)
      * ∏ S : V, (y S) ^ (G.mult R p S) ≤ y R

omit [DecidableEq V] in
/-- A supersolution dominates every truncation. -/
theorem scoreGaugeAt_le (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)
    {y : V → ℝ≥0∞} (hy : IsScoreSupersolution L ζ y) (n : ℕ) (R : V) :
    ScoreTransform.scoreGaugeAt L ζ n R ≤ y R := by
  induction n generalizing R with
  | zero =>
      rw [ScoreTransform.scoreGaugeAt_zero L ζ]
      exact bot_le
  | succ n ih =>
      rw [ScoreTransform.scoreGaugeAt_succ L ζ]
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hy R)
      exact mul_le_mul' le_rfl
        (Finset.prod_le_prod' fun S _ => pow_le_pow_left' (ih S) _)

omit [DecidableEq V] in
/-- **Subinvariance for the score gauge.** Any supersolution of the closure
system dominates the gauge itself, truncation by truncation. -/
theorem scoreMgf_le (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)
    {y : V → ℝ≥0∞} (hy : IsScoreSupersolution L ζ y) (R : V) :
    scoreMgf L ζ R ≤ y R := by
  rw [ScoreTransform.scoreMgf_eq_iSup_scoreGaugeAt]
  exact iSup_le fun n => scoreGaugeAt_le L ζ hy n R

end ScoreTransform

namespace DerivationLaw

open ScoreTransform

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The law a general statistic tilts to -/

section ScoreTilted

variable (L : ProperLaw G) (ζ : ∀ T : V, G.Production T → ℝ≥0∞)

omit [DecidableEq V] in
/-- The tilted production masses of a general multiplier sum to one at every rule. Here the gauge
`scoreMgf L ζ` is finite and nonzero at every rule. -/
lemma sum_scoreTiltedProduction (hne : ∀ S, scoreMgf L ζ S ≠ 0) (htop : ∀ S, scoreMgf L ζ S ≠ ⊤)
    {R : V} :
    (∑ p : G.Production R, L.productionLaw R p * ζ R p
        * (∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S)) / scoreMgf L ζ R) = 1 := by
  have hsplit : ∀ p : G.Production R,
      L.productionLaw R p * ζ R p * (∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S)) / scoreMgf L ζ R
        = (L.productionLaw R p * ζ R p * ∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S))
            * (scoreMgf L ζ R)⁻¹ := fun p => div_eq_mul_inv _ _
  rw [Finset.sum_congr rfl fun p _ => hsplit p, ← Finset.sum_mul,
    ← scoreMgf_recursion L ζ, ← div_eq_mul_inv, ENNReal.div_self (hne R) (htop R)]

/-- **The tilted law at a general statistic.** Its row at `R` is the base row multiplied by each
production's own multiplier and by the gauge at each of its offspring, divided by the gauge at the
parent; the masses sum to one at every rule because the gauge solves its closure equation. It is
computed from the base law's rows, not as the pricing output of a charge and a share vector. It is
defined where the gauge `scoreMgf L ζ` is finite and nonzero at every rule. -/
noncomputable def scoreTiltedLaw (hne : ∀ S, scoreMgf L ζ S ≠ 0)
    (htop : ∀ S, scoreMgf L ζ S ≠ ⊤) : ProperLaw G where
  productionLaw R := PMF.ofFintype
    (fun p => L.productionLaw R p * ζ R p
      * (∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S)) / scoreMgf L ζ R)
    (sum_scoreTiltedProduction L ζ hne htop)

omit [DecidableEq V] in
/-- The production weights of the tilted law, written out. Here the gauge `scoreMgf L ζ` is finite
and nonzero at every rule. -/
@[simp] lemma productionLaw_scoreTiltedLaw {hne : ∀ S, scoreMgf L ζ S ≠ 0}
    {htop : ∀ S, scoreMgf L ζ S ≠ ⊤} {R : V} (p : G.Production R) :
    (scoreTiltedLaw L ζ hne htop).productionLaw R p
      = L.productionLaw R p * ζ R p
          * (∏ S : V, (scoreMgf L ζ S) ^ (G.mult R p S)) / scoreMgf L ζ R := by
  rfl

end ScoreTilted

end DerivationLaw

end PricedGrammars
