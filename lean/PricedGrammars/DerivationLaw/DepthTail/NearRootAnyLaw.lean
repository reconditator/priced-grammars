/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.BranchingProcess.OffspringProduct
import PricedGrammars.DerivationLaw.DepthTail.CutDerivationGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The derivation near its root, given that it finishes and reaches depth `n`, at every proper law

Under a proper law `Q` let `q_S` be the probability that a derivation from `S` finishes. At a rule
`R` of positive critical height, condition on the event that the derivation from `R` finishes and
has a node at depth `n`, and let `n → ∞`. The derivation cut at a fixed height `m` then converges in
law. The limit gives a cut derivation `c` with the labels `j` at the cut the probability
`⟨j, κ⟩ / κ_R` times the probability `c.prob Q · Π_S q_S ^ j_S / q_R` that a derivation that
finishes begins with `c`. Generation `m` and the production of the root converge with it.

## Main results

* `PricedGrammars.Skeleton.tendsto_cond_cutAtHeight_of_criticalHeight` — the derivation cut at
  height `m`, at every cut derivation and in total variation.
* `PricedGrammars.Skeleton.tendsto_cond_derivCensus_of_criticalHeight` — generation `m`, likewise.
* `PricedGrammars.Skeleton.tendsto_root_cond_of_criticalHeight` — the production of the root.
* `PricedGrammars.Skeleton.CutDerivation.prob_extinctionDualRows_mul` — the probability of a cut
  derivation under the rows conditioned on finishing.

## Modeling decisions

* Conditioning on a derivation that finishes and has a node at depth `n` is the ratio of two masses
  over the finite derivations, those of height above `n`.
* `κ` is the tail vector of the law of the finite derivations, `finishingSystem`; the hypothesis
  `κ_R > 0` says that `R` has critical height `k + 1`, counted along the critical classes whose
  rules finish with probability one.

## Scope

* Finite skeletons, every proper law, every rule of positive critical height. No bound on the
  spectral radius of the mean matrix, no hypothesis of irreducibility or on periods.
* The convergence is at a fixed height `m`, without a rate.

## Tags

conditioned derivation, local limit, finishing probability, total variation, critical height
-/

@[expose] public section

open Filter PricedGrammars.DepthTail
open scoped Topology Matrix

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The probability that a derivation that finishes begins with a cut derivation**: the
probability of `c` under the rows conditioned on finishing, times `q_R`, is its probability under
`Q` times the finishing probabilities of its labels at the cut. Here `Q` is a proper law. -/
theorem CutDerivation.prob_extinctionDualRows_mul [DecidableEq V] (hQ : G.IsProperLaw Q) :
    ∀ {m : ℕ} {R : V} (c : G.CutDerivation m R),
      c.prob (G.extinctionDualRows Q) * G.extinctionVector Q R =
        c.prob Q * ∏ S, G.extinctionVector Q S ^ c.bottomCensus S
  | _, R, .pending => by
    rw [Finset.prod_eq_single R (fun S _ hS => ?_) fun h => absurd (Finset.mem_univ R) h]
    · simp [CutDerivation.prob, CutDerivation.bottomCensus, DerivationLaw.single]
    · simp [CutDerivation.bottomCensus, DerivationLaw.single, hS]
  | _, R, .node p ch => by
    have hrow : G.extinctionDualRows Q R p * G.extinctionVector Q R =
        Q R p * ∏ S, G.extinctionVector Q S ^ G.mult R p S := by
      rw [extinctionDualRows_apply]
      by_cases hq : G.extinctionVector Q R = 0
      · rw [hq, mul_zero]
        have h0 : ∀ p : G.Production R, 0 ≤ Q R p * ∏ S, G.extinctionVector Q S ^ G.mult R p S :=
          fun p => mul_nonneg (hQ.1 R p) (Finset.prod_nonneg fun S _ =>
            pow_nonneg (extinctionVector_nonneg_of_isProperLaw hQ S) _)
        have hs := extinctionVector_eq_sum hQ R
        rw [hq] at hs
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => h0 p).1 hs.symm p
          (Finset.mem_univ p)).symm
      · rw [div_mul_cancel₀ _ hq]
    have hbc : ∏ S, G.extinctionVector Q S ^ (CutDerivation.node p ch).bottomCensus S =
        ∏ c : Σ S : V, Fin (G.mult R p S), ∏ S, G.extinctionVector Q S ^
          (ch c.1 c.2).bottomCensus S := by
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun S _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
      simp [CutDerivation.bottomCensus, Finset.sum_apply]
    have hch : ∀ c : Σ S : V, Fin (G.mult R p S),
        (ch c.1 c.2).prob Q * ∏ S, G.extinctionVector Q S ^ (ch c.1 c.2).bottomCensus S =
          (ch c.1 c.2).prob (G.extinctionDualRows Q) * G.extinctionVector Q c.1 := fun c =>
      (CutDerivation.prob_extinctionDualRows_mul hQ (ch c.1 c.2)).symm
    rw [hbc]
    simp only [CutDerivation.prob]
    rw [mul_assoc (Q R p), ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun c _ => hch c,
      Finset.prod_mul_distrib, ← OffspringProduct.prod_pow_mult, mul_right_comm, hrow]
    ring

/-- A conditional probability given a node at depth `n`, under the law of the finite derivations, is
the ratio of the masses under `Q` over the finite derivations of height above `n`. Here `Q` is a
proper law and the root finishes with positive probability. -/
theorem div_tsum_lt_height_finishingLaw (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) (P : G.withStop.Derivation R → Prop) [DecidablePred P]
    [∀ τ : G.Derivation R, Decidable (P τ.withStop)] (n : ℕ) :
    (∑' τ : G.withStop.Derivation R, if P τ then DerivationLaw.derivMass
        (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ else 0).toReal /
      (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ then DerivationLaw.derivMass
        (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ else 0).toReal =
      (∑' τ : G.Derivation R, if P τ.withStop then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal := by
  rw [tsum_ite_finishingLaw hQ hR P, tsum_ite_finishingLaw hQ hR (fun τ =>
    n < DerivationLaw.height τ), ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_ofReal hR.le, div_div_div_cancel_right₀ hR.ne']
  simp only [Derivation.height_withStop]

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

/-- A rule where the tail vector of the law of the finite derivations is positive finishes with
positive probability. Here `Q` is a proper law. -/
theorem extinctionVector_pos_of_isTailVector (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) :
    0 < G.extinctionVector Q R :=
  extinctionVector_pos_of_one_le_criticalHeight hQ
    (by rw [(pos_iff_criticalHeight_of_isTailVector hQ hκ R).1 hR]; omega)

open scoped Classical in
/-- **The derivation near its root, given that it finishes and has a node at depth `n`**, at
every proper law `Q`. Let `κ` be the tail vector at critical height `k + 1` of the law of the
finite derivations and `R` a rule with `κ_R > 0`. The law of the derivation from `R` cut at
height `m` converges, as `n → ∞`, at every cut derivation and in total variation, to `c ↦
(c.prob Q · Π_S q_S ^ j_S / q_R) ⟨j, κ⟩ / κ_R`, with `j` the number of labels of `c` at the cut
by rule and `q` the finishing probabilities; the limit sums to one. -/
theorem tendsto_cond_cutAtHeight_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) (m : ℕ) :
    let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : G.CutDerivation m R → ℝ := fun c =>
      c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
        (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) / κ R)
    HasSum lim 1 ∧
    (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
    (∀ n, Summable fun c => |condMass n c - lim c|) ∧
    Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0) := by
  intro condMass lim
  have hq := extinctionVector_pos_of_isTailVector hQ hκ hR
  obtain ⟨h1, h2, h3, h4, h5⟩ := tendsto_cond_cutAtHeight_tailVector
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) hκ R hR m
  set lim' : G.withStop.CutDerivation m R → ℝ := fun c =>
    ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProb (G.finishingLaw Q) κ c ℓ with hlim'
  set cm' : ℕ → G.withStop.CutDerivation m R → ℝ := fun n c =>
    (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ
          else 0).toReal /
      (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ
          else 0).toReal with hcm'
  have hcm : ∀ n (c : G.CutDerivation m R), cm' n c.withStop = condMass n c := fun n c => by
    refine (div_tsum_lt_height_finishingLaw hQ hq (fun τ => n < DerivationLaw.height τ ∧
      τ.cutAtHeight m = c.withStop) n).trans ?_
    simp only [Derivation.height_withStop, Derivation.cutAtHeight_withStop,
      CutDerivation.withStop_injective.eq_iff, condMass]
  have hcm0 : ∀ n (c : G.withStop.CutDerivation m R), c ∉ Set.range (CutDerivation.withStop
      (G := G)) → cm' n c = 0 := fun n c hc => by
    refine (div_tsum_lt_height_finishingLaw hQ hq (fun τ => n < DerivationLaw.height τ ∧
      τ.cutAtHeight m = c) n).trans ?_
    have : ∀ τ : G.Derivation R, ¬ (n < DerivationLaw.height τ.withStop ∧
        τ.withStop.cutAtHeight m = c) := fun τ h =>
      hc ⟨τ.cutAtHeight m, by rw [← Derivation.cutAtHeight_withStop, h.2]⟩
    simp only [this, if_false, tsum_zero, ENNReal.toReal_zero, zero_div]
  have hl : ∀ c : G.CutDerivation m R, lim' c.withStop = lim c := fun c => by
    rw [h1, CutDerivation.prob_withStop, CutDerivation.bottomCensus_withStop]
    have h := CutDerivation.prob_extinctionDualRows_mul hQ c
    simp only [lim]
    rw [← h, mul_div_cancel_right₀ _ hq.ne']
    ring
  have hl0 : ∀ c : G.withStop.CutDerivation m R, c ∉ Set.range (CutDerivation.withStop
      (G := G)) → lim' c = 0 := fun c hc =>
    tendsto_nhds_unique (h3 c) (tendsto_const_nhds.congr fun n => (hcm0 n c hc).symm)
  have hinj := CutDerivation.withStop_injective (G := G) (k := m) (R := R)
  have hd : ∀ n (c : G.withStop.CutDerivation m R), c ∉ Set.range (CutDerivation.withStop
      (G := G)) → |cm' n c - lim' c| = 0 := fun n c hc => by
    rw [hcm0 n c hc, hl0 c hc, sub_zero, abs_zero]
  have hde : ∀ n, (fun c' => |cm' n c' - lim' c'|) ∘ CutDerivation.withStop =
      fun c : G.CutDerivation m R => |condMass n c - lim c| := fun n =>
    funext fun c => by simp only [Function.comp_apply, hcm, hl]
  refine ⟨?_, fun c => ?_, fun n => ?_, ?_⟩
  · have h := (hinj.hasSum_iff fun c hc => hl0 c hc).2 h2
    exact (funext hl : lim' ∘ CutDerivation.withStop = lim) ▸ h
  · rw [← hl c]
    exact (h3 _).congr fun n => hcm n c
  · rw [← hde n]
    exact (hinj.summable_iff fun c hc => hd n c hc).2 (h4 n)
  · refine h5.congr fun n => ?_
    rw [← hde n]
    exact (hinj.tsum_eq (Function.support_subset_iff'.2 fun c hc => hd n c hc)).symm

open scoped Classical in
/-- **Generation `m`, given that the derivation finishes and has a node at depth `n`**, at every
proper law: at a rule `R` with `κ_R > 0`, `κ` the tail vector at critical height `k + 1` of the
law of the finite derivations, the law of generation `m` converges, as `n → ∞`, at every value
and in total variation, to `j ↦ (Q_R(gen_m = j, height < ∞) / q_R) ⟨j, κ⟩ / κ_R`. -/
theorem tendsto_cond_derivCensus_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) (m : ℕ) :
    let condMass : (V → ℕ) → ℕ → ℝ := fun j n =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ m = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
            else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j =>
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / G.extinctionVector Q R *
          (((fun S => (j S : ℝ)) ⬝ᵥ κ) / κ R)
    (∀ j, Tendsto (condMass j) atTop (𝓝 (lim j))) ∧
    (∀ n, Summable fun j => |condMass j n - lim j|) ∧
    Tendsto (fun n => ∑' j, |condMass j n - lim j|) atTop (𝓝 0) := by
  intro condMass lim
  have hq := extinctionVector_pos_of_isTailVector hQ hκ hR
  have h := tendsto_cond_derivCensus_tailVector (G.finishingLaw Q)
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) hκ R hR m
  have hcm : (fun (j : V → ℕ) (n : ℕ) =>
      (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ m = j then DerivationLaw.derivMass (G.withStop.rowsLaw _
          (isProperLaw_finishingLaw hQ)) τ else 0).toReal /
      (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ
          else 0).toReal) = condMass := funext fun j => funext fun n => by
    refine (div_tsum_lt_height_finishingLaw hQ hq (fun τ => n < DerivationLaw.height τ ∧
      DerivationLaw.derivCensus τ m = j) n).trans ?_
    simp only [Derivation.height_withStop, Derivation.derivCensus_withStop, condMass]
  have hl : (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ κ) *
      (∑' τ : G.withStop.Derivation R, if DerivationLaw.derivCensus τ m = j then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ
          else 0).toReal / κ R) = lim := funext fun j => by
    rw [tsum_ite_finishingLaw hQ hq (fun τ => DerivationLaw.derivCensus τ m = j),
      ENNReal.toReal_div, ENNReal.toReal_ofReal hq.le]
    simp only [Derivation.derivCensus_withStop, lim]
    ring
  simp only [← hcm, ← hl]
  exact h

open scoped Classical in
/-- **The production of the root, given that the derivation finishes and has a node at depth
`n`**, at every proper law: at a rule `R` with `κ_R > 0`, `κ` the tail vector at critical height
`k + 1` of the law of the finite derivations, the probability that the root applies `p` tends,
as `n → ∞`, to `(Q(p|R) Π_S q_S ^ c_p(S) / q_R) Σ_S c_p(S) κ_S / κ_R`. -/
theorem tendsto_root_cond_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : 0 < κ R) (p : G.Production R) :
    Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R *
        ((∑ S, (G.mult R p S : ℝ) * κ S) / κ R))) := by
  have hq := extinctionVector_pos_of_isTailVector hQ hκ hR
  have h := tendsto_root_cond_lt_height_tailVector (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) hκ hR (some p)
  have hroot : ∀ τ : G.Derivation R, (∃ ch, τ.withStop = .node (G := G.withStop) (some p) ch) ↔
      ∃ ch, τ = .node p ch := by
    rintro ⟨p', ch'⟩
    constructor
    · rintro ⟨ch, h⟩
      simp only [Derivation.withStop, Derivation.node.injEq, Option.some.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨ch', rfl⟩
    · rintro ⟨ch, h⟩
      rw [h]
      exact ⟨_, rfl⟩
  refine (h.congr fun n => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · refine (div_tsum_lt_height_finishingLaw hQ hq (fun τ => (∃ ch, τ = .node (G := G.withStop)
      (some p) ch) ∧ n < DerivationLaw.height τ) n).trans ?_
    simp only [Derivation.height_withStop, hroot]
  · change G.extinctionDualRows Q R p * _ / _ = _
    rw [extinctionDualRows_apply, mul_div_assoc]

end

end PricedGrammars.Skeleton
