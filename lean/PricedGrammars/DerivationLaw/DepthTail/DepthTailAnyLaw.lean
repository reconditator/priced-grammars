/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ShiftedDepthTail
import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
import PricedGrammars.DerivationLaw.SizeLaw.SizeConstantOnLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe
import PricedGrammars.Pricing.ConditionedSupportRestriction

/-!
# The depth tail at every proper law

Let `Q` be a proper law on a finite skeleton, under which a derivation from `R` finishes with
probability `q_R`, possibly less than one. The mass `Q_R(n < height < ∞)` of the finite derivations
from `R` with a node at depth `n` is governed by the critical classes of `M_Q` whose rules finish
with probability one. Where none of them is reached by a derivation of positive probability it is
geometrically small; where the longest chain of them below `R` has `k + 1` classes, `n ^ (2 ^ (-k))`
times it tends to `q_R κ_R`, and the vector `κ` is given by a recursion on the critical height, read
on `Q`.

## Main results

* `depthMass_of_recursion` — the depth tail with its constants in one statement: geometric
  at critical height zero, the limit `q_R κ_R > 0` elsewhere, `κ` the one solution of the recursion.
* `depthMass_of_criticalHeight` — the two cases at every rule.
* `tendsto_rpow_mul_depthMass` — the limit is `q_R κ_R`, with `κ` the tail vector of the law of
  the finite derivations.
* `tendsto_depthMass_ratio_of_criticalHeight` — at a rule of critical height `k + 1`, along depths
  `n + m n` with `m n / n → c`, the ratio of the mass to that at depth `n` tends to
  `(1 + c) ^ (-(2 ^ (-k)))`.
* `isTailVector_finishingSystem_iff_recursion`,
  `existsUnique_recursion_finishingSystem` — the vectors `κ` are the one solution of a
  recursion on the critical height: `v^C / B_C` at a class of height one,
  `√(⟨u^C, M_Q κ⟩ / B_C) v^C` at a class of greater height, and `κ = M_{Q_fin} κ` elsewhere.
* `isTailVector_conditionedSystem_iff` — `κ` is the tail vector of the system conditioned on
  finishing.
* `isTailVector_finishingSystem_iff_of_eq_one` — where every rule finishes with probability one, `κ`
  is the tail vector of `Q`.
* `jacobian_mulVec_eq_of_isTailVector` — off the critical classes the constants `q_R κ_R` of
  the mass are fixed by the derivative of the offspring map at the finishing probabilities.

## Modeling decisions

* The mass is that of finite derivations: `Σ_τ Q(τ)` over the derivations `τ` of height above `n`. A
  run that does not finish is not counted.
* The critical height of a rule is `Skeleton.criticalHeight`: the greatest height of a critical
  class of `M_Q` whose rules finish with probability one and through which a finite derivation of
  positive probability passes.
* `M_{Q_fin}` is the mean matrix of the rows conditioned on finishing,
  `Skeleton.extinctionDualRows`. The Perron vectors `u^C`, `v^C` and the constant `B_C` are those of
  the class under `Q`.

## Scope

* Finite skeletons, every proper law, every rule; a rule that never finishes has critical height
  zero and mass zero. The spectral radius of `M_Q` is not bounded.
* At critical height zero this module gives a geometric bound, not the exact order.

## Tags

depth tail, finishing probability, critical class, critical height, Perron vector
-/

@[expose] public section

open Filter PricedGrammars.DepthTail
open scoped Topology Matrix

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- The mass of the finite derivations of height above `n` under `Q` is the finishing probability
times the probability of that event under the law of the finite derivations. Here `Q` is a proper
law. -/
theorem toReal_tsum_lt_height_eq_mul (hQ : G.IsProperLaw Q) (R : V) (n : ℕ) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      G.extinctionVector Q R * (∑' τ : G.withStop.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.withStop.rowsLaw _ (isProperLaw_finishingLaw hQ)) τ
          else 0).toReal := by
  rcases (extinctionVector_nonneg_of_isProperLaw hQ R).eq_or_lt with hR | hR
  · rw [← hR, zero_mul]
    have h : (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0) ≤ 0 := by
      refine (ENNReal.tsum_le_tsum (g := fun τ : G.Derivation R =>
        ENNReal.ofReal (τ.prob Q)) fun τ => ?_).trans ?_
      · rw [← weight_rowsLaw Q hQ]
        split_ifs
        exacts [le_rfl, zero_le]
      · rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ R, ← hR, ENNReal.ofReal_zero]
    rw [le_antisymm h (zero_le), ENNReal.toReal_zero]
  · rw [tsum_ite_finishingLaw hQ hR (fun τ => n < DerivationLaw.height τ), ENNReal.toReal_div,
      ENNReal.toReal_ofReal hR.le, mul_div_cancel₀ _ hR.ne']
    simp only [Derivation.height_withStop]

end

section

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V]

/-- **The depth tail at every rule of every proper law.** If no critical class of `M_Q` whose rules
finish with probability one is reached from `R` by a finite derivation of positive probability, the
mass of the finite derivations from `R` with a node at depth `n` is geometrically small. If the
longest chain of such classes below `R` has `k + 1` of them, `n ^ (2 ^ (-k))` times that mass has a
positive limit. -/
theorem depthMass_of_criticalHeight (hQ : G.IsProperLaw Q) (R : V) :
    (G.criticalHeight Q R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ n,
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal ≤ K * r ^ n) ∧
    (∀ k, G.criticalHeight Q R = k + 1 → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop (𝓝 c)) := by
  have h := depthMass_of_ruleHeight (G.finishingLaw Q) (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) R
  rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ] at h
  have hq := extinctionVector_nonneg_of_isProperLaw hQ R
  refine ⟨fun h0 => ?_, fun k hk => ?_⟩
  · obtain ⟨K, r, hK, hr0, hr1, hb⟩ := h.1 h0
    refine ⟨G.extinctionVector Q R * K, r, mul_nonneg hq hK, hr0, hr1, fun n => ?_⟩
    rw [toReal_tsum_lt_height_eq_mul hQ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n) hq
  · obtain ⟨c, hc, hlim⟩ := h.2 k hk
    refine ⟨G.extinctionVector Q R * c,
      mul_pos (extinctionVector_pos_of_one_le_criticalHeight hQ (by omega)) hc,
      (hlim.const_mul _).congr fun n => ?_⟩
    rw [toReal_tsum_lt_height_eq_mul hQ, mul_left_comm]

/-! ### The constants -/

/-- The tail vector at critical height `k + 1` of the law of the finite derivations is positive
exactly at the rules of critical height `k + 1`. Here `Q` is a proper law. -/
theorem pos_iff_criticalHeight_of_isTailVector (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) (R : V) :
    0 < κ R ↔ G.criticalHeight Q R = k + 1 := by
  rw [hκ.pos_iff_ruleHeight_eq R, ← ruleHeight_extinctionDualRows hQ, ← meanMatrix_finishingLaw]
  rfl

/-- **The limit of the depth tail**: at a rule of critical height at most `k + 1`, `n ^ (2 ^ (-k))`
times the mass of the finite derivations with a node at depth `n` tends to `q_R κ_R`, with `κ` the
tail vector at critical height `k + 1` of the law of the finite derivations. Here `Q` is a proper
law and `q_R` is the finishing probability of `R`. -/
theorem tendsto_rpow_mul_depthMass (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : G.criticalHeight Q R ≤ k + 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (G.extinctionVector Q R * κ R)) := by
  have hR' : ruleHeight (G.finishingSystem Q hQ).meanMatrix R ≤ k + 1 := by
    rw [← ruleHeight_extinctionDualRows hQ, ← meanMatrix_finishingLaw] at hR
    exact hR
  refine ((hκ.tendsto_rpow_mul hR').const_mul (G.extinctionVector Q R)).congr fun n => ?_
  rw [toReal_tsum_lt_height_eq_mul hQ, toReal_tsum_lt_height_rowsLaw_of_mass_eq_one
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) n R, mul_left_comm]

/-- **The depth tail along a shifted depth, at every proper law.** At a rule `R` of critical height
`k + 1`, when `m n / n → c ≥ 0`: the mass of the finite derivations with a node at depth `n + m n`
over that of those with a node at depth `n` tends to `(1 + c) ^ (-(2 ^ (-k)))`. This is the
probability of a node at depth `n + m n`, given that the derivation finishes and has a node at depth
`n`. -/
theorem tendsto_depthMass_ratio_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ} {R : V}
    (hR : G.criticalHeight Q R = k + 1) {c : ℝ} (hc : 0 ≤ c) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ =>
      (∑' τ : G.Derivation R, if n + m n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 ((1 + c) ^ (-(1 / 2 : ℝ) ^ k))) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  refine (tendsto_depthMass_shift_ratio _ (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
    (R := R) (k := k) (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) hc
    hm).congr fun n => ?_
  rw [toReal_tsum_lt_height_eq_mul hQ, toReal_tsum_lt_height_eq_mul hQ,
    mul_div_mul_left _ _ hq.ne']

/-- **The system conditioned on finishing** has, on its rules, the tail vectors of the system of the
law of the finite derivations. Here `Q` is a proper law. -/
theorem isTailVector_conditionedSystem_iff (hQ : G.IsProperLaw Q) (k : ℕ) (κ : V → ℝ) :
    IsTailVector (G.conditionedSystem Q hQ) k (fun x => κ x.1) ↔
      IsTailVector (G.finishingSystem Q hQ) k κ := by
  have hit : ∀ n (R : V) (j : ZMod 1), (G.conditionedSystem Q hQ).evalReal^[n] 0 (R, j) =
      (G.finishingSystem Q hQ).evalReal^[n] 0 R := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro R j
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', evalReal_conditionedSystem hQ]
      exact congrArg (fun y => (G.finishingSystem Q hQ).evalReal y R) (funext fun S => ih S 0)
  have hht : ∀ (R : V) (j : ZMod 1), ruleHeight (G.conditionedSystem Q hQ).meanMatrix (R, j) =
      ruleHeight (G.finishingSystem Q hQ).meanMatrix R := fun R j => by
    rw [ruleHeight_conditionedSystem hQ, ← ruleHeight_extinctionDualRows hQ, ←
        meanMatrix_finishingLaw]
    rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun R => h1 (R, 0), fun R hR => ?_, fun R => ?_⟩
    · simpa only [hit] using h2 (R, 0) ((hht R 0).trans_le hR)
    · simpa only [hht] using h3 (R, 0)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x => h1 x.1, fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨R, j⟩ := x
      simpa only [hit] using h2 R ((hht R j).symm.trans_le hx)
    · obtain ⟨R, j⟩ := x
      simpa only [hht] using h3 R

omit [DecidableEq V] in
/-- Where every rule finishes with probability one the law of the finite derivations has the
offspring map of `Q`. Here `Q` is a proper law. -/
theorem evalReal_finishingSystem_of_eq_one (hQ : G.IsProperLaw Q)
    (hq : ∀ R, G.extinctionVector Q R = 1) :
    (G.finishingSystem Q hQ).evalReal = (G.offspringSystem Q hQ.1).evalReal := by
  funext y R
  refine (Fintype.sum_option (α := G.Production R) _).trans ?_
  have h0 : (G.finishingLaw Q R none : ℝ) = 0 := by
    simp only [finishingLaw, hq, one_ne_zero, if_false]
  refine (congrArg₂ (· + ·) (mul_eq_zero_of_left h0 _) (Finset.sum_congr rfl fun p _ => ?_)).trans
    (zero_add _)
  exact congrArg (· * _) (extinctionDualRows_eq_of_extinctionVector_eq_one hQ (hq R) p)

/-- **Where every rule finishes with probability one** the tail vectors of the law of the finite
derivations are those of `Q`. Here `Q` is a proper law. -/
theorem isTailVector_finishingSystem_iff_of_eq_one (hQ : G.IsProperLaw Q)
    (hq : ∀ R, G.extinctionVector Q R = 1) (k : ℕ) (κ : V → ℝ) :
    IsTailVector (G.finishingSystem Q hQ) k κ ↔ IsTailVector (G.offspringSystem Q hQ.1) k κ := by
  have hM : (G.finishingSystem Q hQ).meanMatrix = (G.offspringSystem Q hQ.1).meanMatrix := by
    refine (meanMatrix_finishingLaw Q).trans (Matrix.ext fun R S => ?_)
    exact meanMatrix_extinctionDualRows_of_eq_one hQ (hq R) S
  have he := evalReal_finishingSystem_of_eq_one hQ hq
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by simpa only [he, hM] using h2, by simpa only [hM] using h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, by simpa only [he, hM] using h2, by simpa only [hM] using h3⟩⟩

/-- A Perron pair of a critical class whose rules finish with probability one is one of the class
for the rows conditioned on finishing. Here `Q` is a proper law. -/
theorem isClassPerronPair_extinctionDualRows (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C
        u v) :
    IsClassPerronPair (G.meanMatrix (G.extinctionDualRows Q)) C u v := by
  have hb : Matrix.blockOn (G.meanMatrix (G.extinctionDualRows Q)) C =
      Matrix.blockOn (G.meanMatrix Q) C := by
    ext R S
    by_cases hR : R ∈ C
    · by_cases hS : S ∈ C
      · rw [Matrix.blockOn_of_mem hR hS, Matrix.blockOn_of_mem hR hS,
          meanMatrix_extinctionDualRows_of_eq_one hQ (hC.2 R hR)]
      · rw [Matrix.blockOn_of_notMem_right hS, Matrix.blockOn_of_notMem_right hS]
    · rw [Matrix.blockOn_of_notMem_left hR, Matrix.blockOn_of_notMem_left hR]
  obtain ⟨h1, h2, h3, h4, h5⟩ := huv
  exact ⟨h1, h2, by rw [hb]; exact h3, by rw [hb]; exact h4, h5⟩

/-- The constant of a critical class whose rules finish with probability one is unchanged by
conditioning on finishing. Here `Q` is a proper law and the constant is read at a Perron pair of the
class under `Q`. -/
theorem classConstant_finishingSystem (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C
        u v) :
    classConstant (G.finishingSystem Q hQ) u v = classConstant (G.offspringSystem Q hQ.1) u v := by
  rw [classConstant, classConstant, dotProduct, dotProduct]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun R _ => ?_)
  by_cases hR : R ∈ C
  · refine congrArg (u R * ·) ?_
    have hq := hC.2 R hR
    refine (Fintype.sum_option (α := G.Production R) _).trans ?_
    have h0 : (G.finishingLaw Q R none : ℝ) = 0 := by
      simp only [finishingLaw, hq, one_ne_zero, if_false]
    refine (congrArg₂ (· + ·) (mul_eq_zero_of_left h0 _) (Finset.sum_congr rfl fun p _ => ?_)).trans
      (zero_add _)
    exact congrArg (· * _) (extinctionDualRows_eq_of_extinctionVector_eq_one hQ hq p)
  · rw [(huv.2.1 R hR).1, zero_mul, zero_mul]

/-- The pairing of a left Perron vector of a critical class whose rules finish with probability one
with an image of the mean matrix is unchanged by conditioning on finishing. Here `Q` is a proper
law. -/
theorem dotProduct_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) {u v : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C
        u v)
    (w : V → ℝ) : u ⬝ᵥ (G.meanMatrix (G.extinctionDualRows Q) *ᵥ w) =
      u ⬝ᵥ (G.meanMatrix Q *ᵥ w) := by
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hR : R ∈ C
  · refine congrArg (u R * ·) (Finset.sum_congr rfl fun S _ => ?_)
    exact congrArg (· * w S) (meanMatrix_extinctionDualRows_of_eq_one hQ (hC.2 R hR) S)
  · rw [(huv.2.1 R hR).1, zero_mul, zero_mul]

/-- **The constants of the depth tail at every proper law, by recursion on the critical height.**
`u C`, `v C` are the Perron vectors under `Q` of the critical classes whose rules finish with
probability one, and `B_C` their constants. A family of vectors `κ^(k)` is the family of the tail
vectors of the law of the finite derivations exactly when `κ^(k)` vanishes at every rule whose
critical height is not `k + 1`; `κ^(0) = v^C / B_C` on every such class `C` of height one;
`κ^(k+1) = √(⟨u^C, M_Q κ^(k)⟩ / B_C) v^C` on every such class `C` of height `k + 2`; and
`κ^(k) = M_{Q_fin} κ^(k)` at every rule of critical height `k + 1` in none of these classes,
`M_{Q_fin}` the mean matrix of the rows conditioned on finishing. -/
theorem isTailVector_finishingSystem_iff_recursion (hQ : G.IsProperLaw Q) {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : ℕ → V → ℝ) :
    (∀ k, IsTailVector (G.finishingSystem Q hQ) k (κ k)) ↔
      (∀ k R, G.criticalHeight Q R ≠ k + 1 → κ k R = 0) ∧
      (∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
        ∀ R ∈ C, κ 0 R = v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) ∧
      (∀ k C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = k + 2 →
        ∀ R ∈ C, κ (k + 1) R = Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ κ k) /
          classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
      (∀ k R, G.criticalHeight Q R = k + 1 → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
        (G.meanMatrix (G.extinctionDualRows Q) *ᵥ κ k) R = κ k R) := by
  have hcl := fun C => isCriticalClass_extinctionDualRows_iff hQ (C := C)
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hht : ∀ {C : Set V}, G.IsFinishingCriticalClass Q C → ∀ m,
      (∀ c ∈ C, G.criticalHeight Q c = m) ↔ classHeight (G.meanMatrix Q) C = m := by
    intro C hC m
    have h1 : ∀ c ∈ C, G.criticalHeight Q c = classHeight (G.meanMatrix Q) C := fun c hc => by
      rw [← ruleHeight_extinctionDualRows hQ, ruleHeight_eq_classHeight hM0 ((hcl C).2 hC) hc,
        classHeight_extinctionDualRows hQ hC]
    obtain ⟨c, hc⟩ := hC.1.1.nonempty
    exact ⟨fun h => (h1 c hc).symm.trans (h c hc), fun h c hc => (h1 c hc).trans h⟩
  have h := forall_isTailVector_iff_recursion (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
    (u := u) (v := v) (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC ⊢
      exact isClassPerronPair_extinctionDualRows hQ ((hcl C).1 hC) (huv C ((hcl C).1 hC))) κ
  simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hcl] at h
  refine h.trans (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · refine forall_congr' fun C => forall_congr' fun hC => ?_
    rw [hht hC, classConstant_finishingSystem hQ hC (huv C hC)]
  · refine forall_congr' fun k => forall_congr' fun C => forall_congr' fun hC => ?_
    rw [hht hC, classConstant_finishingSystem hQ hC (huv C hC),
      dotProduct_meanMatrix_extinctionDualRows hQ hC (huv C hC)]

/-- **The recursion has exactly one solution** at every proper law. Here the recursion is that of
`isTailVector_finishingSystem_iff_recursion`, at Perron vectors under `Q` of the critical classes
whose rules finish with probability one. -/
theorem existsUnique_recursion_finishingSystem (hQ : G.IsProperLaw Q) {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    ∃! κ : ℕ → V → ℝ,
      (∀ k R, G.criticalHeight Q R ≠ k + 1 → κ k R = 0) ∧
      (∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
        ∀ R ∈ C, κ 0 R = v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) ∧
      (∀ k C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = k + 2 →
        ∀ R ∈ C, κ (k + 1) R = Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ κ k) /
          classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
      (∀ k R, G.criticalHeight Q R = k + 1 → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
        (G.meanMatrix (G.extinctionDualRows Q) *ᵥ κ k) R = κ k R) := by
  choose κ hκ _ _ using exists_isTailVector_of_finish _ (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ)
  exact ⟨κ, (isTailVector_finishingSystem_iff_recursion hQ huv κ).1 hκ, fun κ' h' =>
    funext fun k => ((isTailVector_finishingSystem_iff_recursion hQ huv κ').2 h' k).unique (hκ k)⟩

/-- **The depth tail at every proper law, with its constants.** `u C`, `v C` are the Perron vectors
under `Q` of the critical classes whose rules finish with probability one, `B_C` their constants,
and the mass is that of the finite derivations from `R` with a node at depth `n`.
* At critical height zero the mass is geometrically small.
* The recursion on the critical height of `isTailVector_finishingSystem_iff_recursion` has
  exactly one solution `κ^(0), κ^(1), …`.
* At critical height `k + 1`, `n ^ (2 ^ (-k))` times the mass tends to `q_R κ^(k)_R > 0`, `κ` the
  solution of the recursion. -/
theorem depthMass_of_recursion (hQ : G.IsProperLaw Q) {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    (∀ R, G.criticalHeight Q R = 0 → ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ r < 1 ∧ ∀ n,
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal ≤ K * r ^ n) ∧
    ∃ κ : ℕ → V → ℝ,
      (∀ κ' : ℕ → V → ℝ, κ' = κ ↔
        (∀ k R, G.criticalHeight Q R ≠ k + 1 → κ' k R = 0) ∧
        (∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
          ∀ R ∈ C, κ' 0 R = v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) ∧
        (∀ k C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = k + 2 →
          ∀ R ∈ C, κ' (k + 1) R = Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ κ' k) /
            classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
        (∀ k R, G.criticalHeight Q R = k + 1 → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
          (G.meanMatrix (G.extinctionDualRows Q) *ᵥ κ' k) R = κ' k R)) ∧
      ∀ k R, G.criticalHeight Q R = k + 1 → 0 < G.extinctionVector Q R * κ k R ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 / 2 : ℝ) ^ k) *
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
            DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
          (𝓝 (G.extinctionVector Q R * κ k R)) := by
  refine ⟨fun R => (depthMass_of_criticalHeight hQ R).1, ?_⟩
  obtain ⟨κ, hκ, huniq⟩ := existsUnique_recursion_finishingSystem hQ huv
  have hlt := (isTailVector_finishingSystem_iff_recursion hQ huv κ).2 hκ
  refine ⟨κ, fun κ' => ⟨fun h => h ▸ hκ, huniq κ'⟩, fun k R hR => ⟨mul_pos ?_ ?_, ?_⟩⟩
  · exact extinctionVector_pos_of_one_le_criticalHeight hQ (by omega)
  · exact (pos_iff_criticalHeight_of_isTailVector hQ (hlt k) R).2 hR
  · exact tendsto_rpow_mul_depthMass hQ (hlt k) hR.le

/-- **The constants of the mass off the critical classes.** At a rule of critical height `k + 1` in
no critical class whose rules finish with probability one, the constants `K = q κ` of the mass of
the finite derivations satisfy `K = J K`, with `J` the derivative of the offspring map at the
finishing probabilities. Here `Q` is a proper law and `κ` is the tail vector at critical height
`k + 1` of the law of the finite derivations. -/
theorem jacobian_mulVec_eq_of_isTailVector (hQ : G.IsProperLaw Q) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V} (hR : G.criticalHeight Q R = k + 1)
    (hRC : ∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) :
    ((G.offspringSystem Q hQ.1).jacobian (G.extinctionVector Q) *ᵥ
      fun S => G.extinctionVector Q S * κ S) R = G.extinctionVector Q R * κ R := by
  classical
  choose u v huv using fun C : {C : Set V // G.IsFinishingCriticalClass Q C} =>
    exists_isClassPerronPair (meanMatrix_nonneg_of_isProperLaw hQ) C.2.1
  have huv' : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C
      (if h : G.IsFinishingCriticalClass Q C then u ⟨C, h⟩ else 0)
      (if h : G.IsFinishingCriticalClass Q C then v ⟨C, h⟩ else 0) := fun C hC => by
    rw [dif_pos hC, dif_pos hC]
    exact huv ⟨C, hC⟩
  choose κ' hκ' _ _ using exists_isTailVector_of_finish _ (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ)
  have hfix := ((isTailVector_finishingSystem_iff_recursion hQ huv' κ').1 hκ').2.2.2 k R hR hRC
  rw [(hκ' k).unique hκ] at hfix
  rw [← hfix, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h := extinctionVector_mul_meanMatrix_conditionedSystem hQ R S 0 0
  rw [meanMatrix_conditionedSystem hQ, Matrix.submatrix_apply] at h
  rw [← mul_assoc, ← mul_assoc, h]
  ring

end

end PricedGrammars.Skeleton
