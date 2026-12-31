/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.CoercivityDichotomy
public import PricedGrammars.Estimation.ShareTuning
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.ShareBox
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Pricing.ClosedFaceLimits
import PricedGrammars.Pricing.SoftmaxBounds

/-!
# Where the shares of a descending run go when the logits run away

A tuning run moves share logits. The logits themselves are only meaningful modulo the per-rule
shift that leaves the shares alone, and a run that leaves every compact set modulo that shift is
running towards the boundary of the closed share simplex. This file shows what such a run does to
the shares, for **any** sequence of logits whose moment-fit objective does not increase.

Three things are separated. First, the two readings of "bounded modulo the gauge" — a uniform
window around some per-rule shift, and a uniform floor under the per-rule recentred logits — agree
in the direction needed: a run bounded in the recentred sense is bounded in the window sense, so a
run unbounded in the window sense has a production whose recentred logit runs off. Second, the
shares of *any* logit sequence live in a fixed box (`Skeleton.shareBox` of
`PricedGrammars.Pricing.ShareBox`), so some subsequence has all of them converging
at once; combining with the first point the limit has a vanishing coordinate. Third, a
non-increasing moment-fit objective caps the from-zero solve at every rule along the run — one line
from the objective's own definition — and that cap is incompatible with the blow-up that a limit
share vector with unproductive support would force. So the limit is a gated point of the closed
share simplex, and then the continuity at a productive face makes the moment image converge
too.

## Main results

* `Skeleton.isBoundedModGauge_of_boundedModGauge` — a uniform floor under the recentred
  logits gives a uniform window around a per-rule shift;
  `Skeleton.isBoundedModGauge_iff_boundedModGauge` — the two conditions are equivalent.
* `Skeleton.not_boundedModGauge_of_not_isBoundedModGauge` — the contrapositive, which is what an
  unbounded run supplies.
* `Skeleton.exists_subseq_tendsto_softmaxShare` — every logit sequence has a subsequence
  along which every share of every rule converges.
* `Skeleton.isClosedShare_of_tendsto_softmaxShare` — such a limit is a closed share vector.
* `Skeleton.chargedLfp_le_of_solvedChargeObjective_le` — a cap on the
  moment-fit objective caps the from-zero solve at every rule.
* `Skeleton.productive_maskSub_supportMask_of_tendsto_softmaxShare` — on a productive skeleton at a
  positive charge, under a capped moment-fit objective the limit's surviving support keeps a
  productive subgraph.
* `Skeleton.exists_subseq_boundary_of_not_isBoundedModGauge` — the boundary picture of a run with a
  capped moment-fit objective that is not bounded modulo the gauge, on a productive skeleton at a
  positive charge: a subsequence whose shares converge to a gated point of the closed share simplex
  with a vanishing coordinate, and whose moment image converges.

## Modeling decisions

* **Pricing coordinates throughout.** The objects are share logits, the shares they induce, the
  from-zero solve and the objective that measures it against a target vector. No
  probability row is formed, reweighted, tilted, floored or smoothed.
* **Any non-increasing run.** The results take a bare logit sequence together with a cap on its
  moment-fit objective, which a run whose objective does not increase has from its first term; no
  step rule, line search or damping enters. Which method produced the sequence is irrelevant here.
* **The target vector is arbitrary.** No positivity is asked of the vector the residual is measured
  against; the cap on the from-zero solve holds for every real vector.
* **The cap is elementary.** `x ≤ x² + 1` for every real `x` turns the objective bound into a
  bound on the from-zero solve with no square roots.

## Scope

Nothing here says the limit share vector is unique, that the whole sequence of shares converges,
or that the limit is stationary for anything. No statement is made about the gradient of the
objective.

## Tags

share simplex, closed face, gauge, subsequence, descent, boundary
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The two readings of boundedness modulo the gauge -/

/-- **A recentred-bounded run is window-bounded.** A uniform floor `−C` under every per-rule
recentred logit exhibits the per-rule shift that puts every logit of every iterate in `[−C, C]`. -/
theorem isBoundedModGauge_of_boundedModGauge {θ : ℕ → G.ProdFun}
    (h : CoercivityDichotomy.BoundedModGauge θ) : G.IsBoundedModGauge θ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun t => ⟨fun R => -CoercivityDichotomy.gaugeMax (θ t) R, fun R p => ?_⟩⟩
  have h1 : -C ≤ CoercivityDichotomy.recenter (θ t) R p := hC t R p
  have h2 : CoercivityDichotomy.recenter (θ t) R p ≤ 0 :=
    CoercivityDichotomy.recenter_nonpos (θ t) R p
  have heq : G.gaugeShift (θ t) (fun R => -CoercivityDichotomy.gaugeMax (θ t) R) R p
      = CoercivityDichotomy.recenter (θ t) R p := by
    rw [gaugeShift_apply, CoercivityDichotomy.recenter, sub_eq_add_neg]
  rw [heq, abs_le]
  exact ⟨h1, by linarith⟩

/-- **The two readings of boundedness modulo the gauge agree**: a logit sequence has, for one
constant, a per-rule shift of every term with entries in `[−C, C]` iff its recentred logits have a
uniform floor. A window of half-width `C` gives the floor `−2C`. -/
theorem isBoundedModGauge_iff_boundedModGauge {θ : ℕ → G.ProdFun} :
    G.IsBoundedModGauge θ ↔ CoercivityDichotomy.BoundedModGauge θ := by
  refine ⟨fun ⟨C, hC⟩ => ⟨2 * C, fun t R p => ?_⟩, isBoundedModGauge_of_boundedModGauge⟩
  obtain ⟨c, hc⟩ := hC t
  have h1 : CoercivityDichotomy.gaugeMax (θ t) R ≤ C - c R := by
    refine Finset.sup'_le _ _ fun q _ => ?_
    have h := (abs_le.1 (hc R q)).2
    rw [gaugeShift_apply] at h
    linarith
  have h2 := (abs_le.1 (hc R p)).1
  rw [gaugeShift_apply] at h2
  rw [CoercivityDichotomy.recenter]
  linarith

/-- **A window-unbounded run is recentred-unbounded**, the contrapositive of
`isBoundedModGauge_of_boundedModGauge`. -/
theorem not_boundedModGauge_of_not_isBoundedModGauge {θ : ℕ
    → G.ProdFun}
    (h : ¬ G.IsBoundedModGauge θ) : ¬ CoercivityDichotomy.BoundedModGauge θ :=
  fun hb => h (isBoundedModGauge_of_boundedModGauge hb)

/-! ### Every logit sequence has a convergent subsequence of shares -/

/-- The shares of a logit vector lie in the share box. -/
theorem softmaxShare_mem_shareBox (θ : G.ProdFun) : G.softmaxShare θ ∈ shareBox G :=
  fun R _ p _ => ⟨(G.softmaxShare_pos θ R p).le, Skeleton.softmaxShare_le_n G θ R p⟩

/-- **Simultaneous extraction on the shares.** Along some subsequence of any logit sequence every
share of every rule converges; the limit lies in the share box. -/
theorem exists_subseq_tendsto_softmaxShare (θ : ℕ → G.ProdFun) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ mbar : G.ProdFun, mbar ∈ shareBox G ∧
      ∀ R (p : G.Production R),
        Tendsto (fun k => G.softmaxShare (θ (φ k)) R p) atTop (𝓝 (mbar R p)) := by
  obtain ⟨mbar, hmem, φ, hφ, htend⟩ := (isCompact_shareBox G).tendsto_subseq
    (x := fun t => G.softmaxShare (θ t)) fun t => softmaxShare_mem_shareBox (θ t)
  exact ⟨φ, hφ, mbar, hmem, fun R p => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend R) p⟩

/-- **The limit of the shares of a logit sequence is a closed share vector**: nonnegativity and the
per-rule normalisation both pass to the limit, the latter because the sum is over a finite index. -/
theorem isClosedShare_of_tendsto_softmaxShare {θ : ℕ → G.ProdFun} {mbar : G.ProdFun}
    (h : ∀ R (p : G.Production R), Tendsto (fun k => G.softmaxShare (θ k) R p) atTop (𝓝 (mbar R p)))
        :
    G.IsClosedShare mbar := by
  refine ⟨fun R p => ge_of_tendsto' (h R p) fun k => (G.softmaxShare_pos (θ k) R p).le,
    fun R => ?_⟩
  have hsum : Tendsto (fun k => ∑ p : G.Production R, G.softmaxShare (θ k) R p) atTop
      (𝓝 (∑ p : G.Production R, mbar R p)) := tendsto_finsetSum _ fun p _ => h R p
  have hconst : ∀ k, ∑ p : G.Production R, G.softmaxShare (θ k) R p = (G.n R : ℝ) := fun k =>
    G.softmaxShare_isShareNormalized (θ k) R
  simp only [hconst] at hsum
  exact (tendsto_nhds_unique tendsto_const_nhds hsum).symm

/-! ### The objective caps the from-zero solve, and the support of the limit is productive -/

/-- **A cap on the objective is a cap on the from-zero solve at every rule.** The objective is half
the sum of the squared residuals, so one residual is squared-bounded by twice the objective; `x ≤ x²
+ 1` turns that into a bound on the from-zero solve itself, with no square root. -/
theorem chargedLfp_le_of_solvedChargeObjective_le {γ : G.ProdFun} (Estar : V → ℝ) {b : ℝ}
    {η : G.ProdFun} (h : G.solvedChargeObjective γ Estar η ≤ b) (R : V) :
    G.momentMap γ η R ≤ Estar R + (2 * b + 1) := by
  have hterm : (G.solvedChargeResidual γ Estar η R) ^ 2
      ≤ ∑ S, (G.solvedChargeResidual γ Estar η S) ^ 2 :=
    Finset.single_le_sum (f := fun S => (G.solvedChargeResidual γ Estar η S) ^ 2)
      (fun S _ => sq_nonneg _) (Finset.mem_univ R)
  have hobj : (1 / 2 : ℝ) * ∑ S, (G.solvedChargeResidual γ Estar η S) ^ 2 ≤ b := by
    rw [← solvedChargeObjective_eq]
    exact h
  have hsq : (G.momentMap γ η R - Estar R) ^ 2 ≤ 2 * b := by
    have := G.solvedChargeResidual_apply γ Estar η R
    rw [this] at hterm
    linarith
  have hlin : G.momentMap γ η R - Estar R ≤ (G.momentMap γ η R - Estar R) ^ 2 + 1 := by
    nlinarith [sq_nonneg (G.momentMap γ η R - Estar R - 1)]
  linarith

/-- **A capped run cannot approach an unproductive face.** If the shares of a run whose moment-fit
objective is capped converge to a closed share vector whose surviving support fails to keep every
rule productive, the largest solved charge would have to diverge, and the cap forbids that. Here `G`
is productive and `γ` is a positive charge. -/
theorem productive_maskSub_supportMask_of_tendsto_softmaxShare
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (Estar : V → ℝ) {b : ℝ}
    {θ : ℕ → G.ProdFun} (hb : ∀ k, G.solvedChargeObjective γ Estar (θ k) ≤ b) {mbar : G.ProdFun}
    (hmbar : G.IsClosedShare mbar)
    (h : ∀ R (p : G.Production R), Tendsto (fun k => G.softmaxShare (θ k) R p) atTop (𝓝 (mbar R p)))
        :
    (G.maskSub hmbar.support).Productive := by
  by_contra hnp
  have hV : Nonempty V := by
    by_contra hem
    exact hnp fun R => absurd (⟨R⟩ : Nonempty V) hem
  have hlim : Tendsto (fun k => G.softmaxShare (θ k)) atTop (𝓝 mbar) :=
    tendsto_pi_nhds.mpr fun R => tendsto_pi_nhds.mpr fun p => h R p
  have hdiv :=
      G.tendsto_iSup_chargedLfp_atTop_of_not_productive_maskSub hG γ hγ mbar hmbar
    (fun k => G.softmaxShare_pos (θ k)) hlim hnp
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max Estar
  have hcap : ∀ k, ⨆ R,
      G.chargedLfp γ (G.softmaxShare (θ k)) R ≤ Estar R₀ + (2 * b + 1) := by
    intro k
    refine ciSup_le fun R => ?_
    have h1 := chargedLfp_le_of_solvedChargeObjective_le Estar (hb k) R
    have h2 := hR₀ R
    rw [momentMap] at h1
    linarith
  obtain ⟨k, hk⟩ := ((hdiv.eventually_ge_atTop (Estar R₀ + (2 * b + 1) + 1)).and
    (eventually_ge_atTop 0)).exists
  have := hcap k
  linarith [hk.1]

/-! ### The boundary picture of a run that is not bounded modulo the gauge -/

/-- **Where an unbounded capped run sends its shares.** On a productive skeleton at a
positive charge, for a logit sequence whose moment-fit objective is capped and which is not
bounded modulo the gauge, some subsequence has every share converging to a gated point of the closed
share simplex with at least one vanishing coordinate, and the moment image converging there too. -/
theorem exists_subseq_boundary_of_not_isBoundedModGauge
    (hG : G.Productive) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) (Estar : V → ℝ) {b : ℝ}
    {θ : ℕ → G.ProdFun} (hb : ∀ t, G.solvedChargeObjective γ Estar (θ t) ≤ b)
    (hnb : ¬ G.IsBoundedModGauge θ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ mbar : G.ProdFun, G.IsGatedClosedShare mbar ∧
      (∀ R (p : G.Production R),
        Tendsto (fun k => G.softmaxShare (θ (φ k)) R p) atTop (𝓝 (mbar R p))) ∧
      (∃ (R : V) (p : G.Production R), mbar R p = 0) ∧
      ∃ Γl : V → ℝ, ∀ R, Tendsto (fun k => G.momentMap γ (θ (φ k)) R) atTop (𝓝 (Γl R)) := by
  have hne : ∀ R, Nonempty (G.Production R) := fun R =>
    Fintype.card_pos_iff.mp (G.n_pos R)
  have hV : Nonempty V := by
    by_contra hem
    exact hnb ⟨0, fun t => ⟨0, fun R => absurd (⟨R⟩ : Nonempty V) hem⟩⟩
  obtain ⟨R₀, p₀, hmask⟩ := CoercivityDichotomy.exists_maskCoord_of_not_boundedModGauge
    (not_boundedModGauge_of_not_isBoundedModGauge hnb)
  obtain ⟨φ₁, hφ₁, -, hzero⟩ :=
    CoercivityDichotomy.exists_subseq_tendsto_softmaxShare_zero hmask
  obtain ⟨φ₂, hφ₂, mbar, -, htend⟩ := exists_subseq_tendsto_softmaxShare fun k => θ (φ₁ k)
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, mbar, ?_, htend, ⟨R₀, p₀, ?_⟩, ?_⟩
  · have hmbar : G.IsClosedShare mbar := isClosedShare_of_tendsto_softmaxShare htend
    exact ⟨hmbar.1, hmbar.2, productive_maskSub_supportMask_of_tendsto_softmaxShare hG hγ
      Estar (fun k => hb (φ₁ (φ₂ k))) hmbar htend⟩
  · exact tendsto_nhds_unique (htend R₀ p₀) (hzero.comp hφ₂.tendsto_atTop)
  · have hmbar : G.IsClosedShare mbar := isClosedShare_of_tendsto_softmaxShare htend
    have hface := productive_maskSub_supportMask_of_tendsto_softmaxShare hG hγ Estar
      (fun k => hb (φ₁ (φ₂ k))) hmbar htend
    exact ⟨_, fun R => tendsto_pi_nhds.mp
        (G.tendsto_chargedLfp_maskChargedLfp_of_productive_maskSub γ hγ
      mbar hmbar (fun k => G.softmaxShare_pos (θ (φ₁ (φ₂ k)))) htend hface) R⟩

end Skeleton

end PricedGrammars
