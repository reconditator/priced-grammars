/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.OffspringMeasureDecomposition
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.PricedRadiusMargin

/-!
# The tail of the dearest chain of calls at a general charge

Depth measured in charge: a node of a derivation has `x` of charge above it when the charges of
the productions at its strict ancestors sum to `x`, and the charged height is the largest sum of
charges along a root-to-leaf chain. This file bounds the probability that a derivation has a node
with at least `x` of charge above it by `e^{−θx}` times a constant, at every proper subcritical
law and every charge, through a supersolution of the mean matrix discounted by the charge,
`M_θ(R, S) = Σ_p Q(p|R)·e^{θγ(p)}·c_p(S)`. At a priced grammar (positive charge `γ`, share
vector `m`, solved charges `Γ̄`, least charge `γ_min`) the solved charges are such a
supersolution exactly when the row inequality
`Σ_p (m_p/n_R)·e^{θγ(p)}·(1 − γ(p)/Γ̄(p)) ≤ 1` holds at every rule, a condition read off the
shares and the solved charges; the bound is then `e^{−θx}·Γ̄(R)/γ_min`.

## Main definitions

* `Skeleton.Derivation.HasChargeDepth γ x τ` — some node of `τ` has at least `x` of charge above
  it.
* `Skeleton.Derivation.chargedHeight γ τ` — the largest sum of charges along a root-to-leaf
  chain of `τ`.
* `Skeleton.chargeDiscountedMeanMatrix Q γ θ` — the mean matrix discounted by the charge,
  `M_θ(R, S) = Σ_p Q(p|R)·e^{θγ(p)}·c_p(S)`.

## Main results

* `Skeleton.Derivation.hasChargeDepth_unitCharge_iff` — at the unit charge the event is "a node
  at depth `n`", `n < height τ`; `Skeleton.Derivation.chargedHeight_unitCharge` — the charged
  height is the height.
* `Skeleton.Derivation.le_chargedHeight_of_hasChargeDepth` (a nonnegative function in place of the
  charge) and `Skeleton.Derivation.hasChargeDepth_sub_of_lt_chargedHeight` (charges at most `b`,
  `x ≥ 0`) — the sandwich between the event and the charged height.
* `Skeleton.derivationMeasure_hasChargeDepth_le_div` — the supersolution bound: proper
  subcritical rows `Q`, any charge, `θ ≥ 0`, `h ≥ 0` with `M_θ h ≤ h` and `c ≤ h` at every rule
  (`c > 0`) give the bound `e^{−θx}·h(R)/c`;
  `Skeleton.derivationMeasure_hasChargeDepth_le` — its form for a positive `h`, with
  `c = min h`.
* `Skeleton.PricedGrammar.derivationMeasure_hasChargeDepth_le` — at every priced grammar and
  every `θ ≥ 0` satisfying the row inequality, the bound `e^{−θx}·Γ̄(R)/γ_min` (the skeleton
  has at least one production, so that `γ_min` is defined).
* `Skeleton.PricedGrammar.exists_pos_chargeDepthRow` — at every priced grammar some `θ > 0`
  satisfies the row inequality.
* `Skeleton.PricedGrammar.derivationMeasure_lt_height_le_of_unitCharge` — at the unit charge
  the bound is the geometric depth tail
  `P(n < height) ≤ (Γ̄(R)/γ_min)·(1 − min_{R′} d(R′)/Γ̄(R′))^n`, constant included, obtained from
  the charge-depth bound.
* `Skeleton.PricedGrammar.derivationMeasure_lt_chargedHeight_le` — the charged-height tail
  `P(chargedHeight > x) ≤ e^{θb}·e^{−θx}·Γ̄(R)/γ_min` at a priced grammar, for `θ ≥ 0` and `x ≥ 0`,
  with charges at most `b`, under the row inequality.

## Modeling decisions

* **The event counts strict ancestors.** The root has `0` of charge above it, so the event holds
  at every `x ≤ 0`.
* **The matrix is discounted, not the law.** `chargeDiscountedMeanMatrix Q γ θ` is the
  `Skeleton.meanMatrix` of the assignment `Q(p|R)·e^{θγ(p)}`, a reading of the rows and the
  charge; no row is formed, edited or normalised, and the only law read at a priced grammar is
  its pricing output.
* **The row inequality is the rate.** The admissible rates are all `θ ≥ 0` satisfying it; no
  supremum of them is defined. It is the inequality `M_θ Γ̄ ≤ Γ̄` rewritten through
  `P(p|R)·Γ̄(p) = m_p·Γ̄(R)/n_R`
  (`Skeleton.PricedGrammar.chargeDiscountedMeanMatrix_output_mulVec_solvedCharge`).
* **Probabilities are read in `ℝ`** through `ENNReal.toReal` of the derivation measure.

## Scope

* Finite skeletons only; countable skeletons are not covered here.
* The bounds are upper bounds. The rate given by the row inequality is not claimed to be the
  exact decay rate of the tail, and no lower bound is proved.
* The supersolution bound assumes proper subcritical rows and `θ ≥ 0`; the charged-height tail
  is stated for `x ≥ 0` only.
* The reduction at the unit charge reproduces the geometric bound of
  `Skeleton.PricedGrammar.sum_meanMat_pow_le` composed with the first-moment bound; it
  does not reprove the identity of the tail with the tree operator's iterate.

## Tags

priced grammar, charge, height, charged height, tail bound, supersolution, mean matrix
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

open MeasureTheory Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

namespace Derivation

/-- Some node of the derivation has at least `x` of charge above it: the charges of the
productions at its strict ancestors sum to at least `x`. -/
def HasChargeDepth (γ : G.ProdFun) : ∀ {R : V}, ℝ → G.Derivation R → Prop
  | R, x, .node p ch =>
      x ≤ 0 ∨ ∃ c : Σ S : V, Fin (G.mult R p S), HasChargeDepth γ (x - γ R p) (ch c.1 c.2)

/-- The charged height of a derivation: the largest sum of charges of the productions along a
root-to-leaf chain (at a node with no child it is the charge of its production). -/
noncomputable def chargedHeight (γ : G.ProdFun) : ∀ {R : V}, G.Derivation R → ℝ
  | R, .node p ch =>
      γ R p + ⨆ c : Σ S : V, Fin (G.mult R p S), chargedHeight γ (ch c.1 c.2)

/-- Unfolding the event at a node: either `x ≤ 0` (the root itself), or some child has a node
with at least `x − γ(p)` of charge above it inside the child. -/
theorem hasChargeDepth_node (γ : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) (x : ℝ) :
    (Derivation.node p ch).HasChargeDepth γ x ↔
      x ≤ 0 ∨ ∃ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).HasChargeDepth γ (x - γ R p) :=
  Iff.rfl

/-- **At the unit charge the event is the depth event**: some node has at least `n` of unit
charge above it exactly when the derivation has a node at depth `n`, i.e. `n < height τ`. -/
theorem hasChargeDepth_unitCharge_iff : ∀ {R : V} (τ : G.Derivation R) (n : ℕ),
    τ.HasChargeDepth G.unitCharge (n : ℝ) ↔ n < DerivationLaw.height τ
  | R, .node p ch, n => by
    rw [hasChargeDepth_node, DerivationLaw.height_node]
    rcases n with _ | k
    · simp
    · have hk : ((k + 1 : ℕ) : ℝ) ≤ 0 ↔ False := by
        simp only [iff_false, not_le]; positivity
      have hih : ∀ c : Σ S : V, Fin (G.mult R p S),
          (ch c.1 c.2).HasChargeDepth G.unitCharge (((k + 1 : ℕ) : ℝ) - G.unitCharge R p) ↔
            k < DerivationLaw.height (ch c.1 c.2) := fun c => by
        have := hasChargeDepth_unitCharge_iff (ch c.1 c.2) k
        rwa [show (((k + 1 : ℕ) : ℝ) - G.unitCharge R p) = (k : ℝ) by
          simp [unitCharge]]
      rw [hk, false_or, exists_congr hih, Nat.add_comm 1, Nat.add_lt_add_iff_right,
        Finset.lt_sup_iff]
      simp

/-- Unfolding the charged height at a node. -/
theorem chargedHeight_node (γ : G.ProdFun) {R : V} (p : G.Production R)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p ch).chargedHeight γ =
      γ R p + ⨆ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).chargedHeight γ :=
  rfl

/-- At the unit charge the charged height is the height. -/
theorem chargedHeight_unitCharge : ∀ {R : V} (τ : G.Derivation R),
    τ.chargedHeight G.unitCharge = (DerivationLaw.height τ : ℝ)
  | R, .node p ch => by
    rw [chargedHeight_node, DerivationLaw.height_node, Nat.cast_add, Nat.cast_one]
    congr 1
    simp_rw [chargedHeight_unitCharge]
    rcases isEmpty_or_nonempty (Σ S : V, Fin (G.mult R p S)) with hE | hE
    · simp [Finset.univ_eq_empty]
    · obtain ⟨c₀, -, hc₀⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Σ S : V,
        Fin (G.mult R p S))) Finset.univ_nonempty fun c => DerivationLaw.height (ch c.1 c.2)
      rw [hc₀]
      refine le_antisymm (ciSup_le fun c => ?_)
        (le_ciSup (f := fun c : Σ S : V, Fin (G.mult R p S) =>
          ((DerivationLaw.height (ch c.1 c.2) : ℕ) : ℝ)) (Set.finite_range _).bddAbove c₀)
      rw [← hc₀]
      exact_mod_cast Finset.le_sup (f := fun c => DerivationLaw.height (ch c.1 c.2))
        (Finset.mem_univ c)

/-- At a nonnegative function in place of the charge the charged height is nonnegative. -/
theorem chargedHeight_nonneg {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) :
    ∀ {R : V} (τ : G.Derivation R), 0 ≤ τ.chargedHeight γ
  | R, .node p ch => by
    rw [chargedHeight_node]
    refine add_nonneg (hγ R p) ?_
    rcases isEmpty_or_nonempty (Σ S : V, Fin (G.mult R p S)) with hE | hE
    · simp
    · exact le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary _)
        (chargedHeight_nonneg hγ _)

/-- **Lower half of the sandwich**: at a nonnegative function in place of the charge, a node with
at least `x` of charge above it gives a root-to-leaf chain of charge at least `x`. -/
theorem le_chargedHeight_of_hasChargeDepth {γ : G.ProdFun} (hγ : ∀ R p, 0 ≤ γ R p) :
    ∀ {R : V} (τ : G.Derivation R) (x : ℝ), τ.HasChargeDepth γ x → x ≤ τ.chargedHeight γ
  | R, .node p ch, x, hx => by
    rcases (hasChargeDepth_node γ p ch x).1 hx with h0 | ⟨c, hc⟩
    · exact h0.trans (chargedHeight_nonneg hγ _)
    · rw [chargedHeight_node]
      have h1 := le_chargedHeight_of_hasChargeDepth hγ (ch c.1 c.2) _ hc
      have h2 : (ch c.1 c.2).chargedHeight γ ≤
          ⨆ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).chargedHeight γ :=
        le_ciSup (f := fun c : Σ S : V, Fin (G.mult R p S) => (ch c.1 c.2).chargedHeight γ)
          (Set.finite_range _).bddAbove c
      linarith

/-- **Upper half of the sandwich**: if every production's charge is at most `b`, a chain of
charge above `x ≥ 0` carries a node with at least `x − b` of charge above it. -/
theorem hasChargeDepth_sub_of_lt_chargedHeight {γ : G.ProdFun} {b : ℝ}
    (hb : ∀ R p, γ R p ≤ b) :
    ∀ {R : V} (τ : G.Derivation R) (x : ℝ), 0 ≤ x → x < τ.chargedHeight γ →
      τ.HasChargeDepth γ (x - b)
  | R, .node p ch, x, hx, hlt => by
    rw [hasChargeDepth_node]
    by_cases hxb : x - b ≤ 0
    · exact Or.inl hxb
    right
    rw [chargedHeight_node] at hlt
    have hpb := hb R p
    rcases isEmpty_or_nonempty (Σ S : V, Fin (G.mult R p S)) with hE | hE
    · rw [Real.iSup_of_isEmpty] at hlt
      exact absurd hlt (by linarith)
    · obtain ⟨c, hc⟩ := (lt_ciSup_iff (Set.finite_range _).bddAbove).1
        (show x - γ R p < ⨆ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).chargedHeight γ by
          linarith)
      refine ⟨c, ?_⟩
      have := hasChargeDepth_sub_of_lt_chargedHeight hb (ch c.1 c.2) (x - γ R p)
        (by linarith) hc
      rwa [sub_right_comm]

/-- A derivation of height at most zero has no node with at least `x` of charge above it, whatever
`x`. -/
theorem not_hasChargeDepth_of_height_le_zero (γ : G.ProdFun) {R : V} (τ : G.Derivation R)
    (hτ : DerivationLaw.height τ ≤ 0) (x : ℝ) : ¬ τ.HasChargeDepth γ x := by
  cases τ with
  | node p ch => exact absurd hτ (DerivationLaw.height_node_ne_zero p ch)

end Derivation

variable (G) in
/-- The mean matrix discounted by the charge at the rate `θ`:
`M_θ(R, S) = Σ_p Q(p|R)·e^{θ·γ(p)}·c_p(S)`, the mean matrix of the rows `Q` with each production
counted `e^{θ·γ(p)}` times. It is a reading of `Q` and `γ`; the rows `Q` are not changed. -/
noncomputable def chargeDiscountedMeanMatrix (Q γ : G.ProdFun) (θ : ℝ) : Matrix V V ℝ :=
  G.meanMatrix fun R p => Q R p * Real.exp (θ * γ R p)

/-- The discounted mean matrix applied to a vector `h`:
`(M_θ h)(R) = Σ_p Q(p|R)·e^{θγ(p)}·Σ_S c_p(S)·h(S)`. -/
theorem chargeDiscountedMeanMatrix_mulVec (Q γ : G.ProdFun) (θ : ℝ) (h : V → ℝ) (R : V) :
    (G.chargeDiscountedMeanMatrix Q γ θ *ᵥ h) R =
      ∑ p : G.Production R, Q R p * Real.exp (θ * γ R p) * ∑ S, (G.mult R p S : ℝ) * h S :=
  Skeleton.mulVec_meanMatrix_apply G _ h R

variable [DecidableEq V]

/-- **The supersolution bound on the charge-depth tail.** Let `Q` be proper subcritical rows,
`γ` any charge, `θ ≥ 0`, and `h ≥ 0` a supersolution of the discounted mean matrix,
`M_θ h ≤ h`, with `c ≤ h(S)` at every rule `S` for some `c > 0`. Then a
derivation from `R` has a node with at least `x` of charge above it with probability at most
`e^{−θx}·h(R)/c`. Proved by truncating at the height and splitting at the root. -/
theorem derivationMeasure_hasChargeDepth_le_div {Q γ : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) {θ : ℝ} (hθ : 0 ≤ θ) {h : V → ℝ} (hh : ∀ R, 0 ≤ h R)
    {c : ℝ} (hc : 0 < c) (hch : ∀ R, c ≤ h R)
    (hsup : ∀ R, (G.chargeDiscountedMeanMatrix Q γ θ *ᵥ h) R ≤ h R) (R : V) (x : ℝ) :
    (G.derivationMeasure Q hQ R {τ | τ.HasChargeDepth γ x}).toReal
      ≤ Real.exp (-(θ * x)) * h R / c := by
  have hprob := isProbabilityMeasure_derivationMeasure hQ hsub
  set B : V → ℝ → ℝ := fun R x => Real.exp (-(θ * x)) * h R / c with hB
  have hB0 : ∀ R x, 0 ≤ B R x := fun R x =>
    div_nonneg (mul_nonneg (Real.exp_pos _).le (hh R)) hc.le
  have key : ∀ (n : ℕ) (R : V) (x : ℝ), G.derivationMeasure Q hQ R
      {τ | DerivationLaw.height τ ≤ n ∧ τ.HasChargeDepth γ x} ≤ ENNReal.ofReal (B R x) := by
    intro n
    induction n with
    | zero =>
      intro R x
      have : {τ : G.Derivation R | DerivationLaw.height τ ≤ 0 ∧ τ.HasChargeDepth γ x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ hτ =>
          Derivation.not_hasChargeDepth_of_height_le_zero γ τ hτ.1 x hτ.2
      rw [this, measure_empty]
      exact bot_le
    | succ n ih =>
      intro R x
      by_cases hx : x ≤ 0
      · refine (prob_le_one).trans ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        change 1 ≤ Real.exp (-(θ * x)) * h R / c
        rw [mul_div_assoc]
        refine one_le_mul_of_one_le_of_one_le ?_ ((one_le_div hc).2 (hch R))
        exact Real.one_le_exp (by nlinarith)
      replace hx : 0 < x := not_le.mp hx
      set E : ∀ S : V, ℝ → Set (G.Derivation S) := fun S y =>
        {τ | DerivationLaw.height τ ≤ n ∧ τ.HasChargeDepth γ y} with hE
      have hpre : ∀ p : G.Production R, assembleNode p ⁻¹'
          {τ | DerivationLaw.height τ ≤ n + 1 ∧ τ.HasChargeDepth γ x} ⊆
          ⋃ z : Σ S : V, Fin (G.mult R p S),
            (fun f : (z : Σ S : V, Fin (G.mult R p S)) → G.Derivation z.1 => f z) ⁻¹'
              E z.1 (x - γ R p) := by
        intro p f hf
        obtain ⟨hn, hd⟩ := hf
        rw [assembleNode, DerivationLaw.height_node_le_succ] at hn
        rw [assembleNode, Derivation.hasChargeDepth_node] at hd
        rcases hd with h0 | ⟨z, hz⟩
        · exact absurd h0 (not_le.mpr hx)
        · exact Set.mem_iUnion.2 ⟨z, hn z, hz⟩
      have hterm : ∀ p : G.Production R,
          (G.offspringMeasure Q hQ p).map (assembleNode p)
              {τ | DerivationLaw.height τ ≤ n + 1 ∧ τ.HasChargeDepth γ x} ≤
            ∑ z : Σ S : V, Fin (G.mult R p S), ENNReal.ofReal (B z.1 (x - γ R p)) := by
        intro p
        rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
        refine (measure_mono (hpre p)).trans ((measure_iUnion_fintype_le _ _).trans ?_)
        refine Finset.sum_le_sum fun z _ => ?_
        have hpi : IsProbabilityMeasure (G.offspringMeasure Q hQ p) :=
          isProbabilityMeasure_offspringMeasure hQ hsub p
        rw [offspringMeasure_eq, (measurePreserving_eval _ z).measure_preimage
          MeasurableSet.of_discrete.nullMeasurableSet]
        exact ih z.1 _
      have hreal : ∑ p : G.Production R, Q R p *
          ∑ z : Σ S : V, Fin (G.mult R p S), B z.1 (x - γ R p) ≤ B R x := by
        have hz : ∀ p : G.Production R, Q R p *
            ∑ z : Σ S : V, Fin (G.mult R p S), B z.1 (x - γ R p) =
              Real.exp (-(θ * x)) / c *
                (Q R p * Real.exp (θ * γ R p) * ∑ S, (G.mult R p S : ℝ) * h S) := by
          intro p
          rw [Fintype.sum_sigma]
          simp only [hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [show -(θ * (x - γ R p)) = -(θ * x) + θ * γ R p by ring, Real.exp_add]
          ring
        rw [Finset.sum_congr rfl fun p _ => hz p, ← Finset.mul_sum,
          ← chargeDiscountedMeanMatrix_mulVec]
        change _ ≤ Real.exp (-(θ * x)) * h R / c
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (hsup R)
          (div_nonneg (Real.exp_pos _).le hc.le)
      rw [derivationMeasure_eq_sum_map hQ hsub, Measure.coe_finsetSum, Finset.sum_apply]
      calc _ ≤ ∑ p : G.Production R, ENNReal.ofReal (Q R p) *
            ∑ z : Σ S : V, Fin (G.mult R p S), ENNReal.ofReal (B z.1 (x - γ R p)) :=
            Finset.sum_le_sum fun p _ => by
              rw [Measure.smul_apply, smul_eq_mul]
              gcongr
              exact hterm p
        _ = ENNReal.ofReal (∑ p : G.Production R, Q R p *
            ∑ z : Σ S : V, Fin (G.mult R p S), B z.1 (x - γ R p)) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ.1 R p)
              (Finset.sum_nonneg fun z _ => hB0 _ _)]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [ENNReal.ofReal_mul (hQ.1 R p),
              ENNReal.ofReal_sum_of_nonneg fun z _ => hB0 _ _]
        _ ≤ ENNReal.ofReal (B R x) := ENNReal.ofReal_le_ofReal hreal
  refine ENNReal.toReal_le_of_le_ofReal (hB0 R x) ?_
  have hU : {τ : G.Derivation R | τ.HasChargeDepth γ x} =
      ⋃ n : ℕ, {τ | DerivationLaw.height τ ≤ n ∧ τ.HasChargeDepth γ x} := by
    ext τ
    simp only [Set.mem_iUnion]
    exact ⟨fun hτ => ⟨_, le_rfl, hτ⟩, fun ⟨_, _, hτ⟩ => hτ⟩
  rw [hU, Monotone.measure_iUnion]
  · exact iSup_le fun n => key n R x
  · intro m n hmn τ hτ
    exact ⟨hτ.1.trans hmn, hτ.2⟩

/-- **The supersolution bound, positive form**: for proper subcritical rows `Q`, any charge `γ`,
`θ ≥ 0` and a positive supersolution `M_θ h ≤ h`, the probability of a node with at least `x`
of charge above it is at most `e^{−θx}·h(R)/min_S h(S)`. -/
theorem derivationMeasure_hasChargeDepth_le {Q γ : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {θ : ℝ} (hθ : 0 ≤ θ) {h : V → ℝ}
    (hpos : ∀ R, 0 < h R) (hsup : ∀ R, (G.chargeDiscountedMeanMatrix Q γ θ *ᵥ h) R ≤ h R)
    (R : V) (x : ℝ) :
    (G.derivationMeasure Q hQ R {τ | τ.HasChargeDepth γ x}).toReal
      ≤ Real.exp (-(θ * x)) * h R / ⨅ S, h S := by
  have : Nonempty V := ⟨R⟩
  obtain ⟨S₀, hS₀⟩ := exists_eq_ciInf_of_finite (f := h)
  exact derivationMeasure_hasChargeDepth_le_div hQ hsub hθ (fun R => (hpos R).le)
    (hS₀ ▸ hpos S₀) (fun R => ciInf_le (Set.finite_range _).bddBelow R) hsup R x

namespace PricedGrammar

omit [DecidableEq V] in
/-- At a priced grammar, the charge per node over the solved charge at a rule is the average over
the contribution shares `m_p/n_R` of `γ(p)/Γ̄(p)`. -/
theorem chargePerNode_div_solvedCharge_eq (P : G.PricedGrammar) {R : V} :
    P.chargePerNode R / P.solvedCharge R =
      ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p) := by
  have hW : 0 < P.solvedCharge R := by
    rw [← P.chargedPhiAtShares_solvedCharge R]
    exact chargedPhiAtShares_pos P.isShareVector.1 fun p =>
      P.prodCharge_charge_solvedCharge_pos p
  rw [div_eq_iff hW.ne', Finset.sum_mul, chargePerNode_eq, chargePerNodeOfOutput_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have h := P.output_mul_prodSolvedCharge R p
  rw [output_eq] at h
  rw [eq_div_of_mul_eq hp.ne' h]
  ring

omit [DecidableEq V] in
/-- The output of a priced grammar is `P(p|R) = (m_p·Γ̄(R)/n_R)/Γ̄(p)`. -/
theorem output_eq_div (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.output R p = P.shares R p * P.solvedCharge R / (G.n R : ℝ) / P.prodSolvedCharge R p :=
  eq_div_of_mul_eq (P.prodCharge_charge_solvedCharge_pos p).ne'
    (P.output_mul_prodSolvedCharge R p)

omit [DecidableEq V] in
/-- The discounted mean matrix of a priced grammar applied to its solved charges is the
solved charge times the row `Σ_p (m_p/n_R)·e^{θγ(p)}·(1 − γ(p)/Γ̄(p))`. -/
theorem chargeDiscountedMeanMatrix_output_mulVec_solvedCharge (P : G.PricedGrammar) (θ : ℝ)
    (R : V) :
    (G.chargeDiscountedMeanMatrix P.output P.charge θ *ᵥ P.solvedCharge) R =
      P.solvedCharge R * ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        Real.exp (θ * P.charge R p) * (1 - P.charge R p / P.prodSolvedCharge R p) := by
  rw [chargeDiscountedMeanMatrix_mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have hsum : ∑ S, (G.mult R p S : ℝ) * P.solvedCharge S =
      P.prodSolvedCharge R p - P.charge R p := by
    rw [prodSolvedCharge_eq, prodChargeFun_apply]
    ring
  rw [hsum, output_eq_div]
  field_simp

/-- **The tail of the dearest chain of calls, read off the pricing.** At every priced grammar
(positive charge `γ`, share vector `m`, solved charges `Γ̄`) and every `θ ≥ 0` satisfying the row
inequality `Σ_p (m_p/n_R)·e^{θγ(p)}·(1 − γ(p)/Γ̄(p)) ≤ 1` at every rule, a derivation from `R` has a
node with at least `x` of charge above it with probability at most `e^{−θx}·Γ̄(R)/γ_min`, where
`γ_min` is the least charge. -/
theorem derivationMeasure_hasChargeDepth_le [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) {θ : ℝ} (hθ : 0 ≤ θ)
    (hrow : ∀ R, ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) * Real.exp (θ * P.charge R p)
        * (1 - P.charge R p / P.prodSolvedCharge R p) ≤ 1) (R : V) (x : ℝ) :
    (P.derivationMeasure R {τ | τ.HasChargeDepth P.charge x}).toReal
      ≤ Real.exp (-(θ * x)) * P.solvedCharge R / G.leastCharge P.charge :=
  derivationMeasure_hasChargeDepth_le_div P.output_isProperLaw P.isSubcriticalLaw_output hθ
    P.solvedCharge_nonneg ((leastCharge_pos_iff P.charge).2 P.charge_pos)
    (fun _ => P.leastCharge_le_solvedCharge)
    (fun S => by
      rw [chargeDiscountedMeanMatrix_output_mulVec_solvedCharge]
      exact mul_le_of_le_one_right (P.solvedCharge_nonneg S) (hrow S)) R x

omit [DecidableEq V] in
/-- **A positive rate always exists**: at every priced grammar some `θ > 0` satisfies the row
inequality at every rule (at `θ = 0` the row is `1 − d(R)/Γ̄(R) < 1`, with `d(R)` the charge per
node and `Γ̄(R)` the solved charge at `R`). -/
theorem exists_pos_chargeDepthRow (P : G.PricedGrammar) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ R, ∑ p : G.Production R, P.shares R p / (G.n R : ℝ)
        * Real.exp (θ * P.charge R p) * (1 - P.charge R p / P.prodSolvedCharge R p) ≤ 1 := by
  set f : V → ℝ → ℝ := fun R θ => ∑ p : G.Production R, P.shares R p / (G.n R : ℝ)
        * Real.exp (θ * P.charge R p) * (1 - P.charge R p / P.prodSolvedCharge R p) with hf
  have hcont : ∀ R, Continuous (f R) := fun R => by
    rw [hf]
    fun_prop
  have h0 : ∀ R, f R 0 < 1 := by
    intro R
    have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
    have hone : ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) = 1 := by
      rw [← Finset.sum_div, P.isShareVector.2 R, div_self hn.ne']
    have hpos : 0 < ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p) :=
      Finset.sum_pos (fun p _ => mul_pos (div_pos (P.isShareVector.1 R p) hn)
        (div_pos (P.charge_pos R p) (P.prodCharge_charge_solvedCharge_pos p)))
        Finset.univ_nonempty
    have : f R 0 = 1 - ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p) := by
      rw [hf]
      simp only [zero_mul, Real.exp_zero, mul_one, mul_sub, Finset.sum_sub_distrib, hone]
    linarith
  have hopen : IsOpen (⋂ R, {θ : ℝ | f R θ < 1}) :=
    isOpen_iInter_of_finite fun R => isOpen_lt (hcont R) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (Set.mem_iInter.2 h0)
  refine ⟨ε / 2, half_pos hε, fun R => ?_⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact (Set.mem_iInter.1 (hball hmem) R).le

/-- **The reduction at the unit charge**: at a priced grammar whose charge is the unit charge, the
charge-depth bound at the rate `−log(1 − min_{R′} d(R′)/Γ̄(R′))` (every `θ ≥ 0` when
`1 − min_{R′} d(R′)/Γ̄(R′)` is zero) is the geometric depth tail
`P(n < height) ≤ (Γ̄(R)/γ_min)·(1 − min_{R′} d(R′)/Γ̄(R′))^n`, constant included, with `Γ̄` the
solved charges, `d` the charge per node and `γ_min` the least charge. -/
theorem derivationMeasure_lt_height_le_of_unitCharge [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) (hunit : P.charge = G.unitCharge) (R : V) (n : ℕ) :
    (P.derivationMeasure R {τ | n < DerivationLaw.height τ}).toReal
      ≤ P.solvedCharge R / G.leastCharge P.charge
        * (1 - ⨅ R', P.chargePerNode R' / P.solvedCharge R') ^ n := by
  set a := ⨅ R', P.chargePerNode R' / P.solvedCharge R' with ha
  have hV : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hbdd : BddBelow (Set.range fun R' => P.chargePerNode R' / P.solvedCharge R') :=
    (Set.finite_range _).bddBelow
  have hq0 : ∀ R', 0 ≤ P.chargePerNode R' / P.solvedCharge R' := fun R' =>
    div_nonneg (Finset.sum_nonneg fun p _ =>
      mul_nonneg (P.output_isProperLaw.1 R' p) (P.charge_pos R' p).le) (P.solvedCharge_nonneg R')
  have hq1 : ∀ R', P.chargePerNode R' / P.solvedCharge R' ≤ 1 := by
    intro R'
    have hn : (0 : ℝ) < G.n R' := Nat.cast_pos.2 (G.n_pos R')
    rw [chargePerNode_div_solvedCharge_eq P]
    calc _ ≤ ∑ p : G.Production R', P.shares R' p / (G.n R' : ℝ) :=
          Finset.sum_le_sum fun p _ => mul_le_of_le_one_right
            (div_nonneg (P.isShareVector.1 R' p).le hn.le)
            (div_le_one_of_le₀ (by
              exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ =>
                mul_nonneg (Nat.cast_nonneg _) (P.solvedCharge_nonneg S)))
              (P.prodCharge_charge_solvedCharge_pos p).le)
      _ = 1 := by rw [← Finset.sum_div, P.isShareVector.2 R', div_self hn.ne']
  have ha0 : 0 ≤ a := le_ciInf hq0
  have ha1 : a ≤ 1 := by
    obtain ⟨⟨R₀, _⟩⟩ := ‹Nonempty ((R : V) × G.Production R)›
    exact (ciInf_le hbdd R₀).trans (hq1 R₀)
  have hrow : ∀ θ : ℝ, Real.exp θ * (1 - a) ≤ 1 → ∀ R', ∑ p : G.Production R',
      P.shares R' p / (G.n R' : ℝ) * Real.exp (θ * P.charge R' p) *
        (1 - P.charge R' p / P.prodSolvedCharge R' p) ≤ 1 := by
    intro θ hθa R'
    have hn : (0 : ℝ) < G.n R' := Nat.cast_pos.2 (G.n_pos R')
    have hone : ∑ p : G.Production R', P.shares R' p / (G.n R' : ℝ) = 1 := by
      rw [← Finset.sum_div, P.isShareVector.2 R', div_self hn.ne']
    have heq : ∑ p : G.Production R', P.shares R' p / (G.n R' : ℝ) *
        Real.exp (θ * P.charge R' p) * (1 - P.charge R' p / P.prodSolvedCharge R' p) =
        Real.exp θ * (1 - P.chargePerNode R' / P.solvedCharge R') := by
      rw [chargePerNode_div_solvedCharge_eq P, hunit]
      simp only [unitCharge, mul_one]
      calc _ = ∑ p : G.Production R', (Real.exp θ * (P.shares R' p / (G.n R' : ℝ)) -
            Real.exp θ * (P.shares R' p / (G.n R' : ℝ) * (1 / P.prodSolvedCharge R' p))) :=
            Finset.sum_congr rfl fun p _ => by ring
        _ = Real.exp θ * ∑ p : G.Production R', P.shares R' p / (G.n R' : ℝ) -
            Real.exp θ * ∑ p : G.Production R', P.shares R' p / (G.n R' : ℝ) *
              (1 / P.prodSolvedCharge R' p) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = _ := by rw [hone]; ring
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (by linarith [ciInf_le hbdd R'])
      (Real.exp_pos θ).le).trans hθa
  have hev : {τ : G.Derivation R | n < DerivationLaw.height τ} =
      {τ | τ.HasChargeDepth P.charge (n : ℝ)} := by
    ext τ
    change n < DerivationLaw.height τ ↔ τ.HasChargeDepth P.charge (n : ℝ)
    rw [hunit, Derivation.hasChargeDepth_unitCharge_iff]
  rw [hev]
  rcases (sub_nonneg.2 ha1).eq_or_lt with h0 | hpos
  · have hall : ∀ θ : ℝ, 0 ≤ θ → (P.derivationMeasure R
        {τ | τ.HasChargeDepth P.charge (n : ℝ)}).toReal ≤
          Real.exp (-(θ * n)) * P.solvedCharge R / G.leastCharge P.charge := fun θ hθ =>
      P.derivationMeasure_hasChargeDepth_le hθ (hrow θ (by rw [← h0, mul_zero]; exact zero_le_one))
        R n
    rcases n with _ | k
    · simpa using hall 0 le_rfl
    · rw [← h0, zero_pow (Nat.succ_ne_zero k), mul_zero]
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
      have ht : Filter.Tendsto (fun θ : ℝ => Real.exp (-(θ * ((k + 1 : ℕ) : ℝ))) *
          P.solvedCharge R / G.leastCharge P.charge) Filter.atTop
          (nhds (0 * P.solvedCharge R / G.leastCharge P.charge)) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.atTop_mul_const hk)).mul_const _).div_const _
      rw [zero_mul, zero_div] at ht
      exact ge_of_tendsto ht ((Filter.eventually_ge_atTop 0).mono fun θ hθ => hall θ hθ)
  · set θ₁ := -Real.log (1 - a) with hθ₁
    have hθ₁0 : 0 ≤ θ₁ := neg_nonneg.2 (Real.log_nonpos hpos.le (by linarith))
    have hexp : Real.exp θ₁ * (1 - a) = 1 := by
      rw [hθ₁, Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    have := P.derivationMeasure_hasChargeDepth_le hθ₁0 (hrow θ₁ hexp.le) R n
    refine this.trans_eq ?_
    rw [show -(θ₁ * n) = n * Real.log (1 - a) by rw [hθ₁]; ring, Real.exp_nat_mul,
      Real.exp_log hpos]
    ring

/-- **The charged-height tail**: at a priced grammar (positive charge `γ`, share vector `m`, solved
charges `Γ̄`), under the row inequality `Σ_p (m_p/n_R)·e^{θγ(p)}·(1 − γ(p)/Γ̄(p)) ≤ 1` at every rule
with `θ ≥ 0`, if every production's charge is at most `b`, then for `x ≥ 0` the charged height of a
derivation from `R` exceeds `x` with probability at most `e^{θb}·e^{−θx}·Γ̄(R)/γ_min`, where `γ_min`
is the least charge. -/
theorem derivationMeasure_lt_chargedHeight_le [Nonempty ((R : V) × G.Production R)]
    (P : G.PricedGrammar) {θ : ℝ} (hθ : 0 ≤ θ)
    (hrow : ∀ R, ∑ p : G.Production R, P.shares R p / (G.n R : ℝ) * Real.exp (θ * P.charge R p)
        * (1 - P.charge R p / P.prodSolvedCharge R p) ≤ 1)
    {b : ℝ} (hb : ∀ R p, P.charge R p ≤ b) (R : V) {x : ℝ} (hx : 0 ≤ x) :
    (P.derivationMeasure R {τ | x < τ.chargedHeight P.charge}).toReal
      ≤ Real.exp (θ * b) * Real.exp (-(θ * x)) * P.solvedCharge R / G.leastCharge P.charge := by
  have hprob : IsProbabilityMeasure (P.derivationMeasure R) :=
    Skeleton.isProbabilityMeasure_derivationMeasure P.output_isProperLaw
      P.isSubcriticalLaw_output R
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun τ hτ =>
    Derivation.hasChargeDepth_sub_of_lt_chargedHeight hb τ x hx hτ)).trans ?_
  refine (P.derivationMeasure_hasChargeDepth_le hθ hrow R (x - b)).trans_eq ?_
  rw [show -(θ * (x - b)) = θ * b + -(θ * x) by ring, Real.exp_add]

end PricedGrammar

end Skeleton

end PricedGrammars
