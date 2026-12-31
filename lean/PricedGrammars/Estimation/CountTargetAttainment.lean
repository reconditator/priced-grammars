/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Estimation.ShareScore
public import PricedGrammars.Pricing.GatedShare
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.Estimation.CountShareDifferentiability
import PricedGrammars.Estimation.PlugInEstimator
import PricedGrammars.Estimation.ShareAtCountsClosed
import PricedGrammars.Pricing.ClosedFacePricing
import PricedGrammars.Pricing.DrawnChartSafety
import PricedGrammars.Pricing.ShareIdentifiability

/-!
# Expected production counts as a target

A target for the expected number of uses of every production in one derivation from the start rule
`s` is met by installing shares, never by editing a row: the shares are read from the target counts
through the share map at counts, the pricing equation is solved again from zero, and the law is
whatever the pricing prints. This file characterises which targets are met and by which shares, at a
general positive charge, on either arm (the priced skeleton is `G` or its cut skeleton).

Under a proper subcritical law `Q` the expected uses are `v(R)·Q(p|R)`, with `v` the expected
visits, the Neumann solve of `v = 𝟙_s + M_Qᵀ·v`. Reading this backwards: a nonnegative count vector
`N` with `N(p) = N(R)·Q(p|R)` is the vector of expected uses iff it conserves flow with root mass
`𝟙_s`. For a target conserving flow and anchored at `s`, the count matrix of `N` has summable powers
(the anchored subinvariance certificate), so the count system of `N` has its Neumann solve `Γ̄_N`,
the shares `m^N = 𝔪_{Γ̄_N}[N]` are a gated closed share vector, the drawn rows of `m^N` are the
relative frequencies `N(p)/N(R)` on the rules `N` visits, and the law at `m^N` attains `N`.

## Main results

The statements about laws and shares are at an admissible grammar, on either arm.

* `Skeleton.conservesFlow_of_shareLaw` — the expected uses of the law at a share vector, when they
  are a nonnegative `N`, conserve flow with root mass `𝟙_s`.
* `Skeleton.isMaskProductive_of_summable`, `Skeleton.maskProductive_of_summable` — the
  support of nonnegative counts is productive when the powers of their count matrix are summable and
  their counted references go to rules of positive mass; the second is on a productive skeleton.
* `Skeleton.countSystemShares_of_anchored`, `Skeleton.lintegral_useCount_countSystemShares` — with a
  share vector as base shares, the shares of an anchored flow are gated, their drawn rows are the
  relative frequencies at the rules of positive mass, and they attain the flow.
* `Skeleton.isAnchored_single_of_pos` — at an admissible grammar a strictly positive count
  vector is anchored at every positive root mass `c·𝟙_s`.
* `Skeleton.eq_countSystemShares_of_lintegral_useCount` — a share vector attaining a positive
  target is its shares.
* `Skeleton.countTarget_closedForm` — the feasibility, uniqueness, closed form and
  anchored-support statements together.
* `Skeleton.countTarget_linearConstraints` — targets under finitely many linear constraints.
* `Skeleton.frequencyTarget_attainment` — frequency targets: attained iff balanced with
  positive root mass, then with size `1/a_f`; at `a_f = 0` never attained, and the size diverges
  along any approach.

## Modeling decisions

* **Targets are outputs in pricing coordinates.** A target is attained by a share vector; the law is
  the derivation measure of the drawn rows of the priced skeleton at the from-zero solve of the
  installed shares. No statement installs a probability row.
* **Flow lives on `G`, the count system on the priced skeleton.** The derivations are those of
  `G` on both arms, so flow conservation is read with the references of `G`; the shares are read
  from the count system of the priced skeleton, whose references are those of `G` or fewer.
* **Base shares.** Rules the target never visits take the base shares; they do not enter the
  expected uses, which vanish there.
* **Three lemmas come from other modules.** Flow conservation of the expected uses of a proper
  subcritical law, and their determination by a flow with the law's row shape, are
  `VisitationNeumann`'s (`Skeleton.conservesFlow_of_lintegral_useCount`,
  `Skeleton.lintegral_useCount_of_conservesFlow`); the summable count matrix of an anchored flow is
  `Skeleton.summable_countMatrix_pow_of_anchored` of `PlugInEstimator`.

## Scope

* The characterisation needs every rule reachable from `s` only through the anchoring of the target,
  which a strictly positive target on a preconditioned skeleton has automatically
  (`Skeleton.isAnchored_single_of_pos`, at an admissible grammar); for a target with zeros anchoring
  is a hypothesis.
* The frequency-target divergence clause concerns share vectors only (interior of the simplex);
  expected sizes are lower integrals and may be read as `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### Expected uses of a proper subcritical law -/

/-! ### Flow, anchoring and the count matrix -/

/-! ### Productivity of the counted support -/

section Productivity

omit [DecidableEq V] in
/-- **Summable counts are productive.** On any skeleton, if `N ≥ 0` sends its counted references
only to rules of positive mass and the powers of its count matrix are summable, then every rule of
positive mass derives through the productions of any family `F` keeping the productions of positive
count (the masked productivity test of `F`, read on the plain family). -/
theorem isMaskProductive_of_summable [DecidableEq V] (H : Skeleton V) {N : H.ProdFun}
    (hN0 : ∀ R (p : H.Production R), 0 ≤ N R p)
    (hprop : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    (hsum : ∀ i j, Summable fun k => (H.countMatrix N ^ k) i j)
    {F : ∀ R, Finset (H.Production R)} (hF : ∀ R (p : H.Production R), 0 < N R p → p ∈ F R)
    {R : V} (hR : 0 < H.ruleMass N R) : H.IsMaskProductive F R := by
  classical
  by_contra hnot
  set M := H.countMatrix N with hMdef
  have hM : ∀ i j, 0 ≤ M i j := countMatrix_nonneg H hN0
  let bad : V → Prop := fun S => 0 < H.ruleMass N S ∧ ¬ H.IsMaskProductive F S
  let u : V → ℝ := fun S => if bad S then 1 else 0
  have hu0 : ∀ S, 0 ≤ u S := fun S => by
    simp only [u]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  have hmono : ∀ {a b : V → ℝ}, (∀ S, a S ≤ b S) → ∀ S, M.mulVec a S ≤ M.mulVec b S :=
    fun hab S => Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hab T) (hM S T)
  have hstep : ∀ S, u S ≤ M.mulVec u S := by
    intro S
    by_cases hS : bad S
    · have hS1 : u S = 1 := if_pos hS
      rw [hS1]
      have hmass := hS.1
      have hrow : ∀ p : H.Production S,
          N S p ≤ N S p * ∑ T, (H.mult S p T : ℝ) * u T := by
        intro p
        rcases (hN0 S p).lt_or_eq with hp | hp
        · refine le_mul_of_one_le_right hp.le ?_
          have : ∃ T, H.mult S p T ≠ 0 ∧ ¬ H.IsMaskProductive F T := by
            by_contra hall
            push Not at hall
            exact hS.2 (IsMaskProductive.step p (hF S p hp) hall)
          obtain ⟨T, hT, hTbad⟩ := this
          have huT : u T = 1 := if_pos ⟨hprop S p T hp hT, hTbad⟩
          calc (1 : ℝ) ≤ (H.mult S p T : ℝ) * u T := by
                rw [huT, mul_one]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hT
            _ ≤ ∑ T, (H.mult S p T : ℝ) * u T :=
                Finset.single_le_sum (fun T _ => mul_nonneg (Nat.cast_nonneg _) (hu0 T))
                  (Finset.mem_univ T)
        · rw [← hp, zero_mul]
      have hsum_eq : M.mulVec u S =
          (∑ p : H.Production S, N S p * ∑ T, (H.mult S p T : ℝ) * u T) / H.ruleMass N S := by
        simp only [hMdef, Matrix.mulVec, dotProduct, countMatrix_apply, Finset.mul_sum,
          Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun T _ => ?_
        ring
      rw [hsum_eq, le_div_iff₀ hmass, one_mul, ruleMass_apply]
      exact Finset.sum_le_sum fun p _ => hrow p
    · have hS0 : u S = 0 := if_neg hS
      rw [hS0]
      exact Finset.sum_nonneg fun T _ => mul_nonneg (hM S T) (hu0 T)
  have hpow : ∀ k S, u S ≤ (M ^ k).mulVec u S := by
    intro k
    induction k with
    | zero => intro S; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro S
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hstep S).trans (hmono ih S)
  have hRbad : u R = 1 := if_pos ⟨hR, hnot⟩
  have hlim : Tendsto (fun k => (M ^ k).mulVec u R) atTop (𝓝 0) := by
    have h : Tendsto (fun k => ∑ T, (M ^ k) R T * u T) atTop (𝓝 (∑ T : V, (0 : ℝ) * u T)) :=
      tendsto_finsetSum _ fun T _ => ((hsum R T).tendsto_atTop_zero).mul_const _
    simp only [zero_mul, Finset.sum_const_zero] at h
    exact h
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hlim fun k => hRbad ▸ hpow k R
  exact absurd h1 (by norm_num)

omit [DecidableEq V] in
/-- **The counted support is productive.** On a productive skeleton, let `N ≥ 0` send its counted
references only to rules of positive mass, and let the powers of its count matrix be summable. Then
every mask that keeps the productions of positive count, and every production at the rules without
positive mass, passes the masked productivity test: every rule derives through the productions of
the family (read on the plain family). -/
theorem maskProductive_of_summable [DecidableEq V] (H : Skeleton V)
    (hprod : H.Productive) {N : H.ProdFun} (hN0 : ∀ R (p : H.Production R), 0 ≤ N R p)
    (hprop : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S)
    (hsum : ∀ i j, Summable fun k => (H.countMatrix N ^ k) i j)
    {F : ∀ R, Finset (H.Production R)} (hF : ∀ R (p : H.Production R), 0 < N R p → p ∈ F R)
    (hF' : ∀ R, ¬ 0 < H.ruleMass N R → ∀ p : H.Production R, p ∈ F R) :
    H.MaskProductive F := by
  intro R
  induction hprod R with
  | @step R p _ ih =>
    by_cases hR : 0 < H.ruleMass N R
    · exact isMaskProductive_of_summable H hN0 hprop hsum hF hR
    · exact IsMaskProductive.step p (hF' R hR p) fun S hS => ih S hS

end Productivity

/-! ### Attaining an expected-count target -/

section Attainment

variable {s : V} {γ : G.ProdFun}

omit [DecidableEq V] in
/-- A mass-zero rule of a nonnegative count vector carries zero count on every production, so
`N(p) = N(R)·Q(p|R)` there for any `Q`. -/
theorem eq_ruleMass_mul_of_not_pos {N : G.ProdFun} (hN0 : ∀ R (p : G.Production R), 0 ≤ N R p)
    {R : V} (hR : ¬ 0 < G.ruleMass N R) (Q : G.ProdFun) (p : G.Production R) :
    N R p = G.ruleMass N R * Q R p := by
  have h0 : G.ruleMass N R = 0 :=
    le_antisymm (not_lt.mp hR) (Finset.sum_nonneg fun q _ => hN0 R q)
  rw [h0, zero_mul]
  rw [ruleMass_apply] at h0
  exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hN0 R q).mp h0 p (Finset.mem_univ p)

/-- **The shares of an anchored flow.** At an admissible charge, base shares `m⁰` a share vector,
and `N ≥ 0` conserving flow from the start `s` with root mass `𝟙_s` and anchored at it, on either
arm, with `x` the Neumann solve of the count system of `N` on the priced skeleton and `m = 𝔪_x[N]`
its shares: `x` solves the count system, `m` is a gated closed share vector, the drawn rows of `m`
are the relative frequencies `N(p)/N(R)` at every rule of positive mass, and the solve at `m` is `x`
there. -/
theorem countSystemShares_of_anchored (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hanc : G.IsAnchored N (Pi.single s 1)) :
    (G.cutIf cut).IsCountSystemSolution γ N
        ((G.cutIf cut).countSystemSolution γ N) ∧
      (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0 N) ∧
      (∀ R, 0 < G.ruleMass N R → ∀ p : G.Production R,
        G.drawnChart cut γ ((G.cutIf cut).countSystemShares γ m0 N) R p =
          N R p / G.ruleMass N R) ∧
      ∀ R, 0 < G.ruleMass N R →
        (G.cutIf cut).chargedLfp γ ((G.cutIf
            cut).countSystemShares γ m0 N) R =
          (G.cutIf cut).countSystemSolution γ N R := by
  set H := G.cutIf cut with hH
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hHprod : H.Productive := G.cutIf_productive cut hadm.productive
  have hm0H : H.IsShareVector m0 := hm0
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := hflow.count_nonneg
  have hprop : ∀ R (p : H.Production R) S, 0 < N R p → H.mult R p S ≠ 0 → 0 < H.ruleMass N S :=
    fun R p S hp hm => ruleMass_pos_of_conservesFlow hflow hp fun h0 =>
      hm (Nat.le_zero.mp (h0 ▸ G.cutIf_mult_le cut p S))
  have hsum := summable_countMatrix_pow_of_anchored hflow hanc cut
  have hx := H.isCountSystemSolution_countSystemSolution (γ := γ) hsum
  have hx0 := H.countSystemSolution_nonneg hN0 (γ := γ) fun R p => (hγ R p).le
  have hpos := H.shareAtCounts_pos_iff hγ hm0H hx0 hN0
  have hprodM : H.MaskProductive (H.supportMask (H.shareAtCounts γ m0
      (H.countSystemSolution γ N) N)) :=
    maskProductive_of_summable H hHprod hN0 hprop hsum
      (fun R p hp => (H.mem_supportMask _ p).2 ((hpos R p).2 fun _ => hp))
      (fun R hR p => (H.mem_supportMask _ p).2 ((hpos R p).2 fun h => absurd h hR))
  have hclosed := H.shareAtCounts_isClosedShare hγ (IsShareVector.isClosedShare H hm0H) hx0 hN0
  have hface := (H.maskProductive_iff_maskSub_productive hclosed.support).1 hprodM
  refine ⟨hx, ⟨hclosed.1, hclosed.2,
    (H.maskProductive_iff_maskSub_productive _).1 hprodM⟩, fun R hR p => ?_, fun R hR => ?_⟩
  · exact H.chart_shareAtCounts_eq hγ hm0H hN0 hprop hx0 hx hface R hR p
  · exact H.chargedLfp_shareAtCounts_eq hγ hm0H hN0 hprop hx0 hx hface R hR

/-- **An anchored flow is attained by its shares.** Under the hypotheses of
`countSystemShares_of_anchored`, the expected production uses from `s` under the law at the shares
of `N` are `N`. -/
theorem lintegral_useCount_countSystemShares (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun}
    (hflow : G.ConservesFlow N (Pi.single s 1)) (hanc : G.IsAnchored N (Pi.single s 1))
    (R : V) (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
        ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
      ENNReal.ofReal (N R p) := by
  obtain ⟨-, hgated, hchart, -⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanc
  obtain ⟨hQ, -, hsub, -⟩ := drawnChart_gated_safe hadm cut hgated
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ]
  refine lintegral_useCount_of_conservesFlow hQ hsub s hflow (fun T q => ?_) R p
  by_cases hT : 0 < G.ruleMass N T
  · rw [hchart T hT q, mul_div_cancel₀ _ hT.ne']
  · exact eq_ruleMass_mul_of_not_pos hflow.count_nonneg hT _ q

/-- At an admissible grammar with start `s`, an expected-count target is anchored at `𝟙_s`: every
rule is reached from `s`, and every production has positive count. -/
theorem isAnchored_of_isCountTarget (hadm : G.IsAdmissibleGrammar s γ) {N : G.ProdFun}
    (hN : G.IsCountTarget N) : G.IsAnchored N (Pi.single s 1) :=
  fun R _ => ⟨s, by rw [Pi.single_eq_same]; exact one_pos,
    CountFlow.UsedReaches.mono (fun T q _ => hN T q) (hadm.preconditioned R)⟩

/-- At an admissible grammar with start `s`, a strictly positive count vector is anchored at the
root mass `c·𝟙_s` for every `c > 0`. -/
theorem isAnchored_single_of_pos (hadm : G.IsAdmissibleGrammar s γ) {N : G.ProdFun}
    (hN : ∀ R (p : G.Production R), 0 < N R p) {c : ℝ} (hc : 0 < c) :
    G.IsAnchored N (Pi.single s c) := by
  intro R hR
  obtain ⟨T, hT, hreach⟩ := isAnchored_of_isCountTarget hadm (N := N) hN R hR
  refine ⟨T, ?_, hreach⟩
  by_cases h : T = s
  · subst h; simpa using hc
  · simp [h] at hT

omit [DecidableEq V] in
/-- An expected-count target has positive mass at every rule of a skeleton. -/
theorem ruleMass_pos_of_isCountTarget {N : G.ProdFun} (hN : G.IsCountTarget N)
    (R : V) : 0 < G.ruleMass N R := by
  have : Nonempty (G.Production R) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (G.n_ne_zero R))
  exact Finset.sum_pos (fun p _ => hN R p) Finset.univ_nonempty

/-- **The shares of an expected-count target are a share vector.** At an admissible charge, on
either arm, with base shares a share vector, the shares of an expected-count target on the priced
skeleton are strictly positive and normalised. -/
theorem isShareVector_countSystemShares (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m0 : G.ProdFun} (hm0 : G.IsShareVector m0) {N : G.ProdFun} (hN : G.IsCountTarget N) :
    G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 N) := by
  set H := G.cutIf cut with hH
  have hγ : H.IsPositiveCharge γ := hadm.charge_pos
  have hm0H : H.IsShareVector m0 := hm0
  have hN0 : ∀ R (p : H.Production R), 0 ≤ N R p := fun R p => (hN R p).le
  have hx0 := H.countSystemSolution_nonneg hN0 (γ := γ) fun R p => (hγ R p).le
  have hclosed := H.shareAtCounts_isClosedShare hγ (IsShareVector.isClosedShare H hm0H) hx0 hN0
  exact ⟨fun R p => (H.shareAtCounts_pos_iff hγ hm0H hx0 hN0 R p).2 fun _ => hN R p, hclosed.2⟩

/-- **Uniqueness of the shares attaining a target.** At an admissible charge, on either arm, a share
vector whose expected production uses from `s` are an expected-count target `N` is the shares of
`N` on the priced skeleton, for any base shares. -/
theorem eq_countSystemShares_of_lintegral_useCount (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) {N : G.ProdFun} (hN : G.IsCountTarget N) {m : G.ProdFun}
    (hm : G.IsShareVector m)
    (huses : ∀ R (p : G.Production R),
      ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) :
    m = (G.cutIf cut).countSystemShares γ m0 N := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ] at huses
  have hmean := (conservesFlow_of_lintegral_useCount hQ hsub s
    (fun R p => (hN R p).le) huses).2
  exact ((countSystemShares_eq_of_mean (H := G.cutIf cut)
    (G.cutIf_productive cut hadm.productive) hadm.charge_pos hm m0
    (N := fun a => N a.1 a.2) (fun R => ruleMass_pos_of_isCountTarget hN R)
    fun R p => hmean R p).1).symm

/-- **Expected uses conserve flow.** At an admissible charge, on either arm, the expected production
uses from `s` of the law at a share vector, when they are a nonnegative `N`, conserve flow with
root mass `𝟙_s`. -/
theorem conservesFlow_of_shareLaw (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) {N : G.ProdFun} (hN0 : ∀ R (p : G.Production R), 0 ≤ N R p)
    (huses : ∀ R (p : G.Production R),
      ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) :
    G.ConservesFlow N (Pi.single s 1) := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ] at huses
  exact (conservesFlow_of_lintegral_useCount hQ hsub s hN0 huses).1

/-- **Expected counts in closed form.** At an admissible charge `γ`, on either arm, with base shares
`m⁰` a share vector:
* an expected-count target `N > 0` is the vector of expected production uses from `s` of the law
  at some share vector iff it conserves flow with root mass `𝟙_s`;
* then that share vector is unique, it is the shares `m^N = 𝔪_{Γ̄_N}[N]` of `N` at the Neumann solve
  `Γ̄_N` of the count system of `N` on the priced skeleton,
  `m^N_p = n_R·N(p)·Γ̄_N(p)/(N(R)·Γ̄_N(R))`, and the solve at `m^N` is `Γ̄_N`;
* a nonnegative `N` conserving flow with root mass `𝟙_s` and anchored at it is attained by its
  shares, which are a gated closed share vector priced by the repricing of its support mask, and
  take the base shares at the rules of mass zero. -/
theorem countTarget_closedForm (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) :
    (∀ N : G.ProdFun, G.IsCountTarget N →
      ((∃ m : G.ProdFun, G.IsShareVector m ∧ ∀ R (p : G.Production R),
          ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) ↔
        G.ConservesFlow N (Pi.single s 1))) ∧
    (∀ N : G.ProdFun, G.IsCountTarget N → G.ConservesFlow N (Pi.single s 1) →
      (∀ m : G.ProdFun, G.IsShareVector m → (∀ R (p : G.Production R),
          ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s = ENNReal.ofReal (N R p)) →
        m = (G.cutIf cut).countSystemShares γ m0 N) ∧
      G.IsShareVector ((G.cutIf cut).countSystemShares γ m0 N) ∧
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
          ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
        ENNReal.ofReal (N R p)) ∧
      (∀ R (p : G.Production R), (G.cutIf cut).countSystemShares γ m0 N R p =
        G.n R * N R p * (G.cutIf cut).prodChargeFun γ
            ((G.cutIf cut).countSystemSolution γ N) R p /
          (G.ruleMass N R * (G.cutIf cut).countSystemSolution γ N R)) ∧
      (G.cutIf cut).chargedLfp γ ((G.cutIf cut).countSystemShares γ m0 N) =
        (G.cutIf cut).countSystemSolution γ N) ∧
    (∀ (N : G.ProdFun) (hflow : G.ConservesFlow N (Pi.single s 1))
        (hanc : G.IsAnchored N (Pi.single s 1)),
      (G.cutIf cut).IsGatedClosedShare ((G.cutIf cut).countSystemShares γ m0 N) ∧
      (((G.cutIf cut).maskSub ((G.cutIf cut).supportOf ((G.cutIf cut).countSystemShares γ m0 N)
          (countSystemShares_of_anchored hadm cut hm0 hflow
            hanc).2.1.share.isKeptSet_supportMask)).Productive ∧
        ((G.cutIf cut).maskSub ((G.cutIf cut).supportOf ((G.cutIf cut).countSystemShares γ m0 N)
            (countSystemShares_of_anchored hadm cut hm0 hflow
              hanc).2.1.share.isKeptSet_supportMask)).IsNonnegFixedPoint
          ((G.cutIf cut).maskCharge γ ((G.cutIf cut).supportOf
            ((G.cutIf cut).countSystemShares γ m0 N)
            (countSystemShares_of_anchored hadm cut hm0 hflow
              hanc).2.1.share.isKeptSet_supportMask))
          ((G.cutIf cut).maskSubShares ((G.cutIf cut).supportOf
              ((G.cutIf cut).countSystemShares γ m0 N)
              (countSystemShares_of_anchored hadm cut hm0 hflow
                hanc).2.1.share.isKeptSet_supportMask)
            ((G.cutIf cut).faceShares ((G.cutIf cut).countSystemShares γ m0 N)
              (countSystemShares_of_anchored hadm cut hm0 hflow
                hanc).2.1.share.isKeptSet_supportMask))
          ((G.cutIf cut).repricedChargedLfp γ
            ((G.cutIf cut).countSystemShares γ m0 N)) ∧
        G.IsProperLaw ((G.cutIf cut).repricedOutput γ
          ((G.cutIf cut).countSystemShares γ m0 N)) ∧
        (∀ R (p : G.Production R), 0 < (G.cutIf cut).countSystemShares γ m0 N R p →
          0 < (G.cutIf cut).repricedOutput γ
            ((G.cutIf cut).countSystemShares γ m0 N) R p) ∧
        G.IsSubcriticalLaw ((G.cutIf cut).repricedOutput γ
          ((G.cutIf cut).countSystemShares γ m0 N))) ∧
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞)
          ∂G.shareLaw cut γ ((G.cutIf cut).countSystemShares γ m0 N) s =
        ENNReal.ofReal (N R p)) ∧
      (∀ R, G.ruleMass N R = 0 → ∀ p : G.Production R,
        (G.cutIf cut).countSystemShares γ m0 N R p = m0 R p)) := by
  refine ⟨fun N hN => ⟨fun ⟨m, hm, huses⟩ => ?_, fun hflow => ?_⟩, fun N hN hflow => ?_,
    fun N hflow hanc => ?_⟩
  · exact conservesFlow_of_shareLaw hadm cut hm (fun R p => (hN R p).le) huses
  · exact ⟨_, isShareVector_countSystemShares hadm cut hm0 hN,
      lintegral_useCount_countSystemShares hadm cut hm0 hflow (isAnchored_of_isCountTarget hadm hN)⟩
  · have hanc := isAnchored_of_isCountTarget hadm hN
    obtain ⟨hx, -, -, hW⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanc
    refine ⟨fun m hm huses => eq_countSystemShares_of_lintegral_useCount hadm cut m0 hN hm huses,
      isShareVector_countSystemShares hadm cut hm0 hN,
      lintegral_useCount_countSystemShares hadm cut hm0 hflow hanc, fun R p => ?_,
      funext fun R => hW R (ruleMass_pos_of_isCountTarget hN R)⟩
    have hR := ruleMass_pos_of_isCountTarget hN R
    exact ((G.cutIf cut).shareAtCounts_of_pos γ m0 _ N hR p).trans
      (((G.cutIf cut).rowShareAt_apply γ _ R (N R) p).trans
        (congrArg (HDiv.hDiv _) (hx R hR).symm))
  · obtain ⟨-, hg, -, -⟩ := countSystemShares_of_anchored hadm cut hm0 hflow hanc
    refine ⟨hg, cutIf_repricedOutput_pricing G cut hadm.charge_pos
      ⟨hg.nonneg, hg.share⟩ hg.productive,
      lintegral_useCount_countSystemShares hadm cut hm0 hflow hanc, fun R hR0 p => ?_⟩
    exact (G.cutIf cut).shareAtCounts_of_not_pos γ m0 _ N
      (by rw [show (G.cutIf cut).ruleMass N R = 0 from hR0]; exact lt_irrefl 0) p

/-- **Every production is used in expectation.** At an admissible charge, on either arm, the
expected number of uses of every production from `s` under the law at a share vector is positive. -/
theorem lintegral_useCount_shareLaw_pos (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    0 < ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s := by
  obtain ⟨hQ, hpos, hsub⟩ := drawnChart_safe hadm cut hm
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ,
    VisitationNeumann.lintegral_useCount_eq_ofReal G hQ hsub s p]
  refine ENNReal.ofReal_pos.2 (mul_pos ?_ (hpos R p))
  have hM := G.meanMatrix_nonneg hQ.1
  have hreach := CountFlow.UsedReaches.reachesPos_meanMatrix G hQ.1
    (used := fun _ _ => True) (fun T q _ => hpos T q) (hadm.preconditioned R)
  obtain ⟨k, hk⟩ := Matrix.exists_pow_pos_of_reachesPos hM hreach
  rw [Matrix.neumannSolve_transpose_single_apply]
  exact hk.trans_le ((Matrix.summable_pow_apply_of_spectralRadius_lt_one hsub s R).le_tsum k
    fun j _ => Matrix.pow_apply_nonneg hM j s R)

/-- **Partial targets.** At an admissible charge, on either arm, with base shares a share vector:
the share vectors whose expected production uses from `s` satisfy a finite family of linear
constraints `Σ a_i·N ≤ b_i` are exactly the shares of the expected-count targets conserving flow
with root mass `𝟙_s` and satisfying the constraints. -/
theorem countTarget_linearConstraints (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (m0 : G.ProdFun) (hm0 : G.IsShareVector m0) (k : ℕ) (a : Fin k → G.ProdFun)
    (b : Fin k → ℝ) :
    {m : G.ProdFun | G.IsShareVector m ∧ ∃ N : G.ProdFun,
        (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (N R p)) ∧
        ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ b i} =
      (fun N => (G.cutIf cut).countSystemShares γ m0 N) ''
        {N : G.ProdFun | G.IsCountTarget N ∧ G.ConservesFlow N (Pi.single s 1) ∧
          ∀ i, ∑ R, ∑ p : G.Production R, a i R p * N R p ≤ b i} := by
  ext m
  constructor
  · rintro ⟨hm, N, huses, hcon⟩
    have hN : G.IsCountTarget N := fun R p =>
      ENNReal.ofReal_pos.1 ((huses R p) ▸ lintegral_useCount_shareLaw_pos hadm cut hm R p)
    exact ⟨N, ⟨hN, conservesFlow_of_shareLaw hadm cut hm (fun R p => (hN R p).le) huses, hcon⟩,
      (eq_countSystemShares_of_lintegral_useCount hadm cut m0 hN hm huses).symm⟩
  · rintro ⟨N, ⟨hN, hflow, hcon⟩, rfl⟩
    exact ⟨isShareVector_countSystemShares hadm cut hm0 hN, N,
      lintegral_useCount_countSystemShares hadm cut hm0 hflow
        (isAnchored_of_isCountTarget hadm hN), hcon⟩

end Attainment

/-! ### Frequency targets -/

section Frequency

variable {s : V} {γ : G.ProdFun}

omit [DecidableEq V] in
/-- **The size is the sum of the uses.** For any measure on the derivations from `R`, the expected
size is the sum over productions of the expected uses. -/
theorem lintegral_nodeCount_eq_sum_lintegral_useCount {R : V} (μ : Measure (G.Derivation R)) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂μ =
      ∑ a : Σ T : V, G.Production T, ∫⁻ τ, (τ.useCount a : ℝ≥0∞) ∂μ := by
  have hnat : ∀ τ : G.Derivation R,
      ∑ a : Σ T : V, G.Production T, τ.useCount a = DerivationLaw.nodeCount τ := fun τ => by
    have h := sum_useCount_eq_nodeCount τ
    exact_mod_cast h
  have hcast : ∀ τ : G.Derivation R, (DerivationLaw.nodeCount τ : ℝ≥0∞) =
      ∑ a : Σ T : V, G.Production T, (τ.useCount a : ℝ≥0∞) := fun τ => by
    rw [← hnat τ, Nat.cast_sum]
  simp_rw [hcast]
  exact lintegral_finsetSum _ fun a _ => Measurable.of_discrete

/-- At an admissible charge, on either arm, the expected uses of a production from `s` under the law
at a share vector are finite. -/
theorem lintegral_useCount_shareLaw_ne_top (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V) (p : G.Production R) :
    ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s ≠ ⊤ := by
  obtain ⟨hQ, -, hsub⟩ := drawnChart_safe hadm cut hm
  rw [shareLaw_of_isProperLaw _ _ _ _ _ hQ]
  exact VisitationNeumann.lintegral_useCount_ne_top G hQ hsub s p

/-- At an admissible charge, on either arm, the expected size from `s` under the law at a share
vector is finite. -/
theorem lintegral_nodeCount_shareLaw_ne_top (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s ≠ ⊤ := by
  rw [lintegral_nodeCount_eq_sum_lintegral_useCount]
  exact ENNReal.sum_ne_top.2 fun a _ => lintegral_useCount_shareLaw_ne_top hadm cut hm a.1 a.2

/-- **Expected uses proportional to the size.** At an admissible charge, on either arm, if the
expected production uses from `s` of the law at a share vector are `f·𝔼|τ|` for a nonnegative
`f`, then the expected size `𝔼|τ|` is finite, `f` balances at every rule other than `s`, and its
root mass times the expected size is one. -/
theorem frequency_of_shareLaw (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun}
    (hm : G.IsShareVector m) {f : G.ProdFun} (hf0 : ∀ R (p : G.Production R), 0 ≤ f R p)
    (huses : ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
      ENNReal.ofReal (f R p) *
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s ≠ ⊤ ∧
      (∀ R, R ≠ s → G.ruleMass f R = G.countInflow f R) ∧
      G.frequencyRootMass f s *
        (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s).toReal = 1 := by
  set S := ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s with hS
  have hfin : S ≠ ⊤ := lintegral_nodeCount_shareLaw_ne_top hadm cut hm
  set t := S.toReal with ht
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have huses' : ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
      ENNReal.ofReal (t * f R p) := fun R p => by
    rw [huses, ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (hf0 R p), mul_comm]
  have hflow := conservesFlow_of_shareLaw hadm cut hm (fun R p => mul_nonneg ht0 (hf0 R p))
    huses'
  have hbal : ∀ R,
      t * G.ruleMass f R = (Pi.single s (1 : ℝ) : V → ℝ) R + t * G.countInflow f R := fun R => by
    have h := hflow.balance R
    rw [(ruleMass_countInflow_const_mul f t R).1, (ruleMass_countInflow_const_mul f t R).2] at h
    exact h
  have hroot : G.frequencyRootMass f s * t = 1 := by
    have h := hbal s
    rw [Pi.single_eq_same] at h
    rw [frequencyRootMass_eq]
    linarith
  have htne : t ≠ 0 := fun h => by rw [h, mul_zero] at hroot; exact zero_ne_one hroot
  refine ⟨hfin, fun R hR => ?_, hroot⟩
  have h := hbal R
  rw [Pi.single_eq_of_ne hR, zero_add] at h
  exact mul_left_cancel₀ htne h

/-- **Frequency targets.** At an admissible charge, on either arm, a frequency target `f` is
attained (finite expected size and expected uses `f·𝔼|τ|`) by some share vector iff `f` balances at
every rule other than `s` and its root mass `a_f` is positive; then the expected size is `1/a_f` and
the expected uses are `f/a_f`; and when `a_f = 0`, no share vector attains `f`, and
along any sequence of share vectors whose use-to-size ratios converge to `f` the expected size
diverges. -/
theorem frequencyTarget_attainment (s : V) (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ)
    (cut : Bool) (f : G.ProdFun) (hf : G.IsFrequencyTarget f) :
    ((∃ m : G.ProdFun, G.IsShareVector m ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s < ⊤ ∧
        ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂G.shareLaw cut γ m s) ↔
      (∀ R, R ≠ s → G.ruleMass f R = G.countInflow f R) ∧ 0 < G.frequencyRootMass f s) ∧
    (∀ m : G.ProdFun, G.IsShareVector m →
        (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
            ∂G.shareLaw cut γ m s) →
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (1 / G.frequencyRootMass f s) ∧
          ∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (G.frequencyTargetCounts f s R p)) ∧
    (G.frequencyRootMass f s = 0 →
      (∀ m : G.ProdFun, G.IsShareVector m →
        ¬ (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
            ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
              ∂G.shareLaw cut γ m s)) ∧
      ∀ mseq : ℕ → G.ProdFun, (∀ k, G.IsShareVector (mseq k)) →
        (∀ R (p : G.Production R), Tendsto (fun k =>
            (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal /
              (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal)
            atTop (𝓝 (f R p))) →
        Tendsto (fun k => ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂G.shareLaw cut γ (mseq k) s) atTop (𝓝 ⊤)) := by
  have hf0 : ∀ R (p : G.Production R), 0 ≤ f R p := fun R p => (hf.1 R p).le
  -- the expected size of a share vector attaining `f` is `1/a_f`
  have hsize : ∀ m : G.ProdFun, G.IsShareVector m →
      (∀ R (p : G.Production R), ∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
        ENNReal.ofReal (f R p) * ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
          ∂G.shareLaw cut γ m s) →
      0 < G.frequencyRootMass f s ∧
        ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ m s =
          ENNReal.ofReal (1 / G.frequencyRootMass f s) := by
    intro m hm huses
    obtain ⟨hfin, -, hroot⟩ := frequency_of_shareLaw hadm cut hm hf0 huses
    have ht0 := ENNReal.toReal_nonneg (a := ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
      ∂G.shareLaw cut γ m s)
    have hapos : 0 < G.frequencyRootMass f s := by
      rcases ht0.lt_or_eq with h | h
      · exact pos_of_mul_pos_left (hroot ▸ one_pos) h.le
      · rw [← h, mul_zero] at hroot; exact absurd hroot zero_ne_one
    refine ⟨hapos, ?_⟩
    rw [← ENNReal.ofReal_toReal hfin, eq_one_div_of_mul_eq_one_right hroot]
  refine ⟨⟨fun ⟨m, hm, hfin, huses⟩ => ?_, fun ⟨hbal, hpos⟩ => ?_⟩, fun m hm huses => ?_,
    fun hzero => ⟨fun m hm huses => ?_, fun mseq hmseq hlim => ?_⟩⟩
  · obtain ⟨-, hbal, -⟩ := frequency_of_shareLaw hadm cut hm hf0 huses
    exact ⟨hbal, (hsize m hm huses).1⟩
  · -- the counts `N = f/a_f` conserve flow; attain them
    set a := G.frequencyRootMass f s with ha
    set N : G.ProdFun := fun R p => a⁻¹ * f R p with hN
    have hNt : G.IsCountTarget N := fun R p => mul_pos (inv_pos.2 hpos) (hf.1 R p)
    have hflow : G.ConservesFlow N (Pi.single s 1) := by
      refine ⟨fun R p => (hNt R p).le, fun R => ?_, fun R => ?_⟩
      · rw [Pi.single_apply]
        split_ifs
        · exact zero_le_one
        · exact le_rfl
      · rw [(ruleMass_countInflow_const_mul f a⁻¹ R).1, (ruleMass_countInflow_const_mul f a⁻¹ R).2]
        by_cases hR : R = s
        · subst hR
          have h1 : a⁻¹ * (G.ruleMass f R - G.countInflow f R) = 1 := by
            rw [← frequencyRootMass_eq, ← ha]
            exact inv_mul_cancel₀ hpos.ne'
          rw [Pi.single_eq_same]
          linarith [mul_sub a⁻¹ (G.ruleMass f R) (G.countInflow f R)]
        · rw [Pi.single_eq_of_ne hR, zero_add, hbal R hR]
    have hm := isShareVector_countSystemShares hadm cut (G.isShareVector_equalShares) hNt
    have huses := lintegral_useCount_countSystemShares hadm cut (G.isShareVector_equalShares)
      hflow (isAnchored_of_isCountTarget hadm hNt)
    have hS : ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ
        ((G.cutIf cut).countSystemShares γ G.equalShares N) s = ENNReal.ofReal a⁻¹ := by
      rw [lintegral_nodeCount_eq_sum_lintegral_useCount,
        Finset.sum_congr rfl fun x _ => huses x.1 x.2,
        ← ENNReal.ofReal_sum_of_nonneg fun x _ => (hNt x.1 x.2).le, Fintype.sum_sigma]
      simp only [hN, ← Finset.mul_sum]
      rw [show ∑ T : V, ∑ p : G.Production T, f T p = 1 from hf.2, mul_one]
    refine ⟨_, hm, hS ▸ ENNReal.ofReal_lt_top, fun R p => ?_⟩
    rw [huses, hS, ← ENNReal.ofReal_mul (hf0 R p), hN, mul_comm]
  · obtain ⟨-, hS⟩ := hsize m hm huses
    refine ⟨hS, fun R p => ?_⟩
    rw [huses, hS, ← ENNReal.ofReal_mul (hf0 R p), frequencyTargetCounts_apply, mul_one_div]
  · exact (hsize m hm huses).1.ne' hzero
  · set U : ℕ → G.ProdFun := fun k R p =>
      (∫⁻ τ, (τ.useCount ⟨R, p⟩ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal with hU
    set T : ℕ → ℝ := fun k =>
      (∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂G.shareLaw cut γ (mseq k) s).toReal
      with hT
    have hU0 : ∀ k R (p : G.Production R), 0 ≤ U k R p := fun k R p => ENNReal.toReal_nonneg
    have hflowk : ∀ k, G.ConservesFlow (U k) (Pi.single s 1) := fun k =>
      conservesFlow_of_shareLaw hadm cut (hmseq k) (hU0 k) fun R p =>
        (ENNReal.ofReal_toReal (lintegral_useCount_shareLaw_ne_top hadm cut (hmseq k) R p)).symm
    have hTsum : ∀ k, T k = ∑ R, G.ruleMass (U k) R := fun k => by
      simp only [hT, hU, ruleMass_apply]
      rw [lintegral_nodeCount_eq_sum_lintegral_useCount, ENNReal.toReal_sum fun a _ =>
        lintegral_useCount_shareLaw_ne_top hadm cut (hmseq k) a.1 a.2, Fintype.sum_sigma]
    have hroot : ∀ k, G.ruleMass (U k) s - G.countInflow (U k) s = 1 := fun k => by
      have h := (hflowk k).balance s
      rw [Pi.single_eq_same] at h
      linarith
    have hT1 : ∀ k, 1 ≤ T k := fun k => by
      have hin : 0 ≤ G.countInflow (U k) s := Finset.sum_nonneg fun T _ =>
        Finset.sum_nonneg fun q _ => mul_nonneg (hU0 k T q) (Nat.cast_nonneg _)
      have hle : G.ruleMass (U k) s ≤ T k := by
        rw [hTsum k]
        exact Finset.single_le_sum (f := fun R => G.ruleMass (U k) R)
          (fun R _ => Finset.sum_nonneg fun p _ => hU0 k R p) (Finset.mem_univ s)
      linarith [hroot k]
    have hkey : ∀ k, (T k)⁻¹ = G.ruleMass (fun R p => (T k)⁻¹ * U k R p) s -
        G.countInflow (fun R p => (T k)⁻¹ * U k R p) s := fun k => by
      rw [(ruleMass_countInflow_const_mul (U k) (T k)⁻¹ s).1,
        (ruleMass_countInflow_const_mul (U k) (T k)⁻¹ s).2, ← mul_sub, hroot k, mul_one]
    have hr : ∀ R (p : G.Production R), Tendsto (fun k => (T k)⁻¹ * U k R p) atTop (𝓝 (f R p)) :=
      fun R p => by simpa only [div_eq_inv_mul] using hlim R p
    have hlim' : Tendsto (fun k => G.ruleMass (fun R p => (T k)⁻¹ * U k R p) s -
        G.countInflow (fun R p => (T k)⁻¹ * U k R p) s) atTop
        (𝓝 (G.ruleMass f s - G.countInflow f s)) := by
      simp only [ruleMass_apply, countInflow_apply]
      exact (tendsto_finsetSum _ fun p _ => hr s p).sub
        (tendsto_finsetSum _ fun T _ => tendsto_finsetSum _ fun q _ => (hr T q).mul_const _)
    have hinv : Tendsto (fun k => (T k)⁻¹) atTop (𝓝 0) := by
      have h0 : G.ruleMass f s - G.countInflow f s = 0 := by rw [← frequencyRootMass_eq, hzero]
      rw [h0] at hlim'
      exact hlim'.congr fun k => (hkey k).symm
    have hTtop : Tendsto T atTop atTop := by
      have h := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2
        ⟨hinv, Eventually.of_forall fun k => inv_pos.2 (lt_of_lt_of_le one_pos (hT1 k))⟩)
      exact h.congr fun k => show ((T k)⁻¹)⁻¹ = T k from inv_inv (T k)
    have hSk : (fun k => ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞)
        ∂G.shareLaw cut γ (mseq k) s) = fun k => ENNReal.ofReal (T k) := funext fun k =>
      (ENNReal.ofReal_toReal (lintegral_nodeCount_shareLaw_ne_top hadm cut (hmseq k))).symm
    rw [hSk]
    exact ENNReal.tendsto_ofReal_atTop.comp hTtop

end Frequency

end Skeleton

end PricedGrammars
