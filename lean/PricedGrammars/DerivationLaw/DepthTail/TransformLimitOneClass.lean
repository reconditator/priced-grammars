/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ReachedCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion

/-!
# The exponential start above one critical class of height one

A probabilistic polynomial system of spectral radius at most one, with a production with two
references into the class on every critical class, is iterated from the start `exp(-t w / n)`. This
module computes the limit of the scaled iterates at a rule `R` that reaches exactly one critical
class `C` of height one: the weighting `w` enters through one number, the mean `λ = B_C ⟨ũ^C, w⟩` of
the class, `ũ^C` its left entrance vector, and at critical height `k + 1`
`(n + 1) ^ (2 ^ (-k)) (1 - 𝔉^n(exp(-t w / n))_R) → (t λ / (1 + t λ)) ^ (2 ^ (-k)) κ_R`, `κ` the tail
vector at critical height `k + 1`.

## Main results

* `exists_isEntranceLeft_of_ruleHeight_le_one` — the left entrance vector of a critical
  class of height one exists, whatever critical classes lie above.
* `IsEntranceLeft.pos_iff` — it is positive exactly at the rules the class reaches.
* `classConstant_mul_dotProduct_tailVector_eq_one` — `B_C ⟨ũ^C, κ⟩ = 1`, `κ` the tail vector at
  critical height one.
* `IsTransformLimit.eq_rpow_mul_of_unique` — with one critical class of height one in the
  system, the transform limit of the exponential start is a power of one number times the tail
  vectors.
* `tendsto_iterate_expStart_of_unique` — the limit at a rule that reaches one critical class
  of height one.

## Modeling decisions

* The left entrance vector is `IsEntranceLeft`: fixed on the left by the mean matrix, equal to the
  left Perron vector on the class, zero at the rules the class does not reach.
* The means of the weighting are asked to converge on the class `C` only.

## Scope

* Finite systems. The rule `R` may reach further critical classes of greater height; only the
  critical classes of height one below it are restricted to one.

## Tags

critical branching, exponential start, entrance vector, critical height
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Topology Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- Cutting a system to a set of rules that holds the support of `u` keeps the constant
`½ ⟨u, 𝔉″(𝟙)[v, v]⟩`. -/
theorem classConstant_stopOutside {L : Set V} {u : V → ℝ} (hu : ∀ S, S ∉ L → u S = 0) (v : V → ℝ) :
    classConstant (stopOutside F L) u v = classConstant F u v := by
  unfold classConstant
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ∈ L
  · congr 1
    have e : ∀ (k : F.Monomial S) T, (stopOutside F L).exponent S k T = F.exponent S k T :=
      fun k T => if_pos hS
    change ∑ k : F.Monomial S, F.coeff S k *
      ((∑ T, ((stopOutside F L).exponent S k T : ℝ) * v T) ^ 2 -
        ∑ T, ((stopOutside F L).exponent S k T : ℝ) * v T ^ 2) = _
    simp only [e]
    rfl
  · rw [hu S hS, zero_mul, zero_mul]

omit [DecidableEq V] in
/-- The Perron vectors of a class are those of the class in the system cut to a set of rules that
holds it. -/
theorem isClassPerronPair_stopOutside_iff {L C : Set V} (hsub : C ⊆ L) {u v : V → ℝ} :
    IsClassPerronPair (stopOutside F L).meanMatrix C u v ↔ IsClassPerronPair F.meanMatrix C u v :=
      by
  unfold IsClassPerronPair
  rw [blockOn_meanMatrix_stopOutside F hsub]

/-- **The left entrance vector of a class reads the rules below it only**: cutting the system to a
set of rules closed under references that holds the class keeps it. -/
theorem isEntranceLeft_stopOutside_iff {L C : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) (hsub : C ⊆ L) {u ut : V → ℝ} :
    IsEntranceLeft (stopOutside F L) C u ut ↔ IsEntranceLeft F C u ut := by
  have hreach : ∀ c ∈ C, ∀ S, (stopOutside F L).meanMatrix.Reachable c S ↔
      F.meanMatrix.Reachable c S := fun c hc S =>
    (reachable_stopOutside_iff F hL).trans (and_iff_right (hsub hc))
  have hzero : (∀ R, (∀ c ∈ C, ¬ F.meanMatrix.Reachable c R) → ut R = 0) →
      ut ᵥ* (stopOutside F L).meanMatrix = ut ᵥ* F.meanMatrix := fun hz => by
    funext S
    refine Finset.sum_congr rfl fun R _ => ?_
    change ut R * (stopOutside F L).meanMatrix R S = ut R * F.meanMatrix R S
    by_cases hR : R ∈ L
    · rw [meanMatrix_stopOutside_apply, if_pos hR]
    · rw [hz R fun c hc hr => hR ?_, zero_mul, zero_mul]
      obtain ⟨m, -, hm⟩ := hr
      exact mem_of_meanMatrix_pow_pos_of_closed F hL m c (hsub hc) R hm
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have h3' : ∀ R, (∀ c ∈ C, ¬ F.meanMatrix.Reachable c R) → ut R = 0 := fun R hR =>
      h3 R fun c hc hr => hR c hc ((hreach c hc R).1 hr)
    exact ⟨h0, (hzero h3').symm.trans h1, h2, h3'⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, (hzero h3).trans h1, h2,
      fun R hR => h3 R fun c hc hr => hR c hc ((hreach c hc R).2 hr)⟩

open scoped Classical in
/-- **The left entrance vector of a critical class of height one exists**, whatever critical classes
reach the class. Here the system is probabilistic, of spectral radius at most one, with a production
with two references into the class on every critical class, and `u`, `v` are the Perron vectors of
the class. -/
theorem exists_isEntranceLeft_of_ruleHeight_le_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hC1 : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) {u v : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) : ∃ ut, IsEntranceLeft F C u ut := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hsub : C ⊆ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun c hc => hC1 c hc
  obtain ⟨ut, hut⟩ := exists_isEntranceLeft (reducibleCritical_heightOneSystem F hF hrad hBR hC hC1)
    ((isCriticalClass_stopOutside_iff F hL).2 ⟨hC, hsub⟩)
      ((isClassPerronPair_stopOutside_iff hsub).2 huv)
  exact ⟨ut, (isEntranceLeft_stopOutside_iff hL hsub).1 hut⟩

/-- **Where the left entrance vector is positive**: exactly at the rules the class reaches, its own
rules among them. -/
theorem IsEntranceLeft.pos_iff {C : Set V} {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut) (S : V) :
    0 < ut S ↔ ∃ c ∈ C, F.meanMatrix.Reachable c S := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    exact h.ne' (hut.2.2.2 S hcon)
  · rintro ⟨c, hc, m, -, hm⟩
    rw [← congrFun (Matrix.vecMul_pow_eq_of_vecMul_eq hut.2.1 m) S]
    refine Finset.sum_pos' (fun R _ => mul_nonneg (hut.1 R)
      (Matrix.pow_apply_nonneg F.meanMatrix_nonneg m R S)) ⟨c, Finset.mem_univ c, mul_pos ?_ hm⟩
    rw [hut.2.2.1 c hc]
    exact (huv.1 c hc).1

open scoped Classical in
/-- **The left entrance vector and the tail vector at critical height one are dual**: on a critical
class `C` of height one, `B_C ⟨ũ^C, κ⟩ = 1`. Here the system is probabilistic, of spectral radius at
most one, with a production with two references into the class on every critical class, `B_C` is the
constant of the class `C` at its Perron pair `u`, `v`, `ũ^C` its left entrance vector and `κ` the
tail vector. -/
theorem classConstant_mul_dotProduct_tailVector_eq_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hC1 : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector F 0 κ₀) : classConstant F u v * (ut ⬝ᵥ κ₀) = 1 := by
  have hCC := IsClassPerronPair.isBranchingPerronPair hC (hBR C hC) huv
  have hB : 0 < classConstant F u v := hCC.restrictSystem.2.2.2.2
  have e : ut ⬝ᵥ κ₀ = (classConstant F u v)⁻¹ * (u ⬝ᵥ v) := by
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hut.2.2.1 S hS, IsTailVector.zero_eq_div_classConstant hF hrad hκ₀ hC hCC hC1 hS]
      ring
    · rw [(huv.2.1 S hS).1, zero_mul, mul_zero]
      by_cases hr : ∃ c ∈ C, F.meanMatrix.Reachable c S
      · obtain ⟨c, hc, hcS⟩ := hr
        have h1 := ruleHeight_lt_of_exit F.meanMatrix_nonneg hC hc hS hcS
        have h2 := hC1 c hc
        rw [le_antisymm (not_lt.1 fun h => absurd ((hκ₀.pos_iff_ruleHeight_eq S).1 h) (by omega))
          (hκ₀.nonneg S), mul_zero]
      · push Not at hr
        rw [hut.2.2.2 S hr, zero_mul]
  rw [e, huv.2.2.2.2, mul_one, mul_inv_cancel₀ hB.ne']

open scoped Classical in
/-- **The transform limit of the exponential start with one critical class of height one.** Let the
system be probabilistic, of spectral radius at most one, with a production with two references into
the class on every critical class, and let `C` be its only critical class of height one. For the
weighting `w ≥ 0` and `t ≥ 0` write `λ = B_C ⟨ũ^C, w⟩`, `B_C` the constant of the class and `ũ^C`
its left entrance vector. Then the transform limit of `exp(-t w / n)` is
`K j = (t λ / (1 + t λ)) ^ (2 ^ (-j)) T j`, `T` a family of tail vectors. -/
theorem IsTransformLimit.eq_rpow_mul_of_unique (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hC1 : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1)
    (huniq : ∀ C', IsCriticalClass F.meanMatrix C' → (∀ c ∈ C', ruleHeight F.meanMatrix c ≤ 1) →
      C' = C) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {K T : ℕ → V → ℝ}
    (hK : IsTransformLimit F t w K) (hT : IsTailVectorFamily F T) (j : ℕ) (S : V) :
    K j S = (t * (classConstant F u v * (ut ⬝ᵥ w)) /
      (1 + t * (classConstant F u v * (ut ⬝ᵥ w)))) ^ ((1 / 2 : ℝ) ^ j) * T j S := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hsub : C ⊆ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun c hc => hC1 c hc
  have hb := reducibleCritical_heightOneSystem F hF hrad hBR hC hC1
  have hCb : IsCriticalClass (heightOneSystem F).meanMatrix C :=
    (isCriticalClass_stopOutside_iff F hL).2 ⟨hC, hsub⟩
  have huvb : IsClassPerronPair (heightOneSystem F).meanMatrix C u v :=
    (isClassPerronPair_stopOutside_iff hsub).2 huv
  have hutb : IsEntranceLeft (heightOneSystem F) C u ut :=
    (isEntranceLeft_stopOutside_iff hL hsub).2 hut
  have hB : classConstant (heightOneSystem F) u v = classConstant F u v :=
    classConstant_stopOutside (fun S hS => (huv.2.1 S fun h => hS (hsub h)).1) v
  have huC : ∀ C', IsCriticalClass (heightOneSystem F).meanMatrix C' → C' = C := fun C' hC' =>
    have h := (isCriticalClass_stopOutside_iff F hL).1 hC'
    huniq C' h.1 fun c hc => h.2 hc
  have hcl : criticalClasses (heightOneSystem F) = {C} := by
    ext C'
    simp only [criticalClasses, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨huC C', fun h => h ▸ hCb⟩
  obtain ⟨vt, hvt⟩ := exists_isEntranceRight hb hCb huvb
  -- constant families serve, there being one class
  have huv' : ∀ C', IsCriticalClass (heightOneSystem F).meanMatrix C' →
      IsClassPerronPair (heightOneSystem F).meanMatrix C' u v := fun C' hC' => by
    rw [huC C' hC']; exact huvb
  have hvt' : ∀ C', IsCriticalClass (heightOneSystem F).meanMatrix C' →
      IsEntranceRight (heightOneSystem F) C' v vt := fun C' hC' => by rw [huC C' hC']; exact hvt
  have hut' : ∀ C', IsCriticalClass (heightOneSystem F).meanMatrix C' →
      IsEntranceLeft (heightOneSystem F) C' u ut := fun C' hC' => by rw [huC C' hC']; exact hutb
  obtain ⟨-, κ, hκ, -⟩ := exists_isDepthTailVector (u := fun _ => u) (v := fun _ => v) hb huv'
  have hκe : κ = (classConstant F u v)⁻¹ • vt := by
    have h := IsDepthTailVector.eq_sum_entranceRight (vt := fun _ => vt) hb hκ hvt'
    rwa [hcl, Finset.sum_singleton, hB] at h
  have hT0 : ∀ S, ruleHeight F.meanMatrix S ≤ 1 → T 0 S = (classConstant F u v)⁻¹ * vt S := by
    intro S hS
    have h1 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hb huv' hκ) S
    have h2 := (hT.isTailVector 0).tendsto_rpow_mul (R := S) hS
    simp only [pow_zero, Real.rpow_one] at h2
    refine (tendsto_nhds_unique h2 (h1.congr fun n => ?_)).trans (congrFun hκe S)
    change (n : ℝ) * (1 - (heightOneSystem F).evalReal^[n] 0 S) = _
    rw [iterate_evalReal_stopOutside F hL 0 n S hS]
  obtain ⟨x, hx⟩ : ∃ x, x = t * (classConstant F u v * (ut ⬝ᵥ w)) /
    (1 + t * (classConstant F u v * (ut ⬝ᵥ w))) := ⟨_, rfl⟩
  have hBpos : 0 < classConstant F u v :=
    (IsClassPerronPair.isBranchingPerronPair hC (hBR C hC) huv).restrictSystem.2.2.2.2
  have hl : 0 ≤ t * (classConstant F u v * (ut ⬝ᵥ w)) := mul_nonneg ht (mul_nonneg hBpos.le
    (Finset.sum_nonneg fun S _ => mul_nonneg (hut.1 S) (hw S)))
  have hx0 : 0 ≤ x := hx ▸ div_nonneg hl (by linarith)
  rw [← hx]
  have hroot : ∀ j : ℕ, x ^ ((1 / 2 : ℝ) ^ (j + 1)) = Real.sqrt (x ^ ((1 / 2 : ℝ) ^ j)) :=
    fun j => by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0, pow_succ]
  revert S
  induction j with
  | zero =>
    intro S
    rw [pow_zero, Real.rpow_one]
    by_cases hS : ruleHeight F.meanMatrix S ≤ 1
    · rw [hK.bottom (fun _ => u) (fun _ => v) κ (fun _ => vt) (fun _ => ut) huv' hκ hvt' hut' S hS,
        hcl, Finset.sum_singleton, hT0 S hS]
      simp only [classMixMean, hB, Pi.smul_apply, smul_eq_mul]
      rw [← hx]
      ring
    · rw [hK.zero_above 0 S (by omega), (hT.isTailVector 0).eq_zero_of_lt_ruleHeight (by omega),
        mul_zero]
  | succ j ih =>
    intro S
    have hs0 : 0 ≤ x ^ ((1 / 2 : ℝ) ^ j) := Real.rpow_nonneg hx0 _
    have hup := le_sqrt_mul_of_ruleHeight_succ hrad hBR hs0 (fun S => (ih S).le) (hK.zero_below j)
      (hK.zero_above (j + 1)) (fun S => (hT.isTailVector (j + 1)).nonneg S) (hK.crit j) (hT.crit j)
      (hK.harmonic j) (hT.harmonic j) S
    rw [hroot]
    refine le_antisymm hup ?_
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact hK.nonneg _ _
    · have hdn := le_sqrt_mul_of_ruleHeight_succ hrad hBR (inv_nonneg.2 hs0) (a := T j) (a' := K j)
        (fun S => by rw [ih S, inv_mul_cancel_left₀ hpos.ne']) (hT.zero_below j)
        (fun S hS => (hT.isTailVector (j + 1)).eq_zero_of_lt_ruleHeight hS)
          (fun S => hK.nonneg (j + 1) S)
        (hT.crit j) (hK.crit j) (hT.harmonic j) (hK.harmonic j) S
      rw [Real.sqrt_inv] at hdn
      have hsq := Real.sqrt_pos.2 hpos
      calc Real.sqrt (x ^ ((1 / 2 : ℝ) ^ j)) * T (j + 1) S
          ≤ Real.sqrt (x ^ ((1 / 2 : ℝ) ^ j)) *
              ((Real.sqrt (x ^ ((1 / 2 : ℝ) ^ j)))⁻¹ * K (j + 1) S) :=
            mul_le_mul_of_nonneg_left hdn hsq.le
        _ = K (j + 1) S := by rw [mul_inv_cancel_left₀ hsq.ne']

open scoped Classical in
/-- **The exponential start above one critical class of height one.** Let the system be
probabilistic, of spectral radius at most one, with a production with two references into the
class on every critical class; let `R` be a rule of critical height at most `k + 1` that reaches
exactly one critical class `C` of height one, `κ` the tail vector at critical height `k + 1`,
and `w ≥ 0` a weighting whose means converge on `C`. With `λ = B_C ⟨ũ^C, w⟩`, for every `t ≥ 0`
`(n + 1) ^ (2 ^ (-k)) (1 - 𝔉^n(exp(-t w / n))_R) → (t λ / (1 + t λ)) ^ (2 ^ (-k)) κ_R`. -/
theorem tendsto_iterate_expStart_of_unique (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {R : V} {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hC1 : ∀ c ∈ C, ruleHeight F.meanMatrix c = 1) (hRC : ∃ c ∈ C, F.meanMatrix.Reachable R c)
    (huniq : ∀ C', IsCriticalClass F.meanMatrix C' → (∀ c ∈ C', ruleHeight F.meanMatrix c = 1) →
      (∃ c ∈ C', F.meanMatrix.Reachable R c) → C' = C) {u v ut : V → ℝ}
    (huv : IsClassPerronPair F.meanMatrix C u v) (hut : IsEntranceLeft F C u ut)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∃ Lim : V → ℝ, ∀ S ∈ C,
      Tendsto (fun m : ℕ => (F.meanMatrix ^ m *ᵥ w) S) atTop (𝓝 (Lim S)))
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ)
    (hR : ruleHeight F.meanMatrix R ≤ k + 1) :
    Tendsto (fun n : ℕ =>
      (1 - F.evalReal^[n] (expStart t w n) R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n) atTop
      (𝓝 ((t * (classConstant F u v * (ut ⬝ᵥ w)) /
        (1 + t * (classConstant F u v * (ut ⬝ᵥ w)))) ^ ((1 / 2 : ℝ) ^ k) * κ R)) := by
  have hL := mem_reachFinset_of_meanMatrix_ne_zero F R
  have hsub : C ⊆ (F.meanMatrix.reachFinset R : Set V) := (subset_reachFinset_iff hC R).2 hRC
  have hF' := isProbabilistic_stopOutside F (F.meanMatrix.reachFinset R : Set V) hF
  have hrad' := spectralRadius_reachedSystem_le hrad R
  have hBR' := branching_reachedSystem hBR R
  have hRR : ruleHeight (reachedSystem F R).meanMatrix R ≤ k + 1 := by
    rwa [ruleHeight_reachedSystem (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]
  have huniq' : ∀ C', IsCriticalClass (reachedSystem F R).meanMatrix C' →
      (∀ c ∈ C', ruleHeight (reachedSystem F R).meanMatrix c ≤ 1) → C' = C := fun C' hC' h1 => by
    obtain ⟨hCM, hr⟩ := isCriticalClass_reachedSystem_iff.1 hC'
    refine huniq C' hCM (fun c hc => le_antisymm ?_ ?_) hr
    · rw [← ruleHeight_reachedSystem ((subset_reachFinset_iff hCM R).2 hr hc)]
      exact h1 c hc
    · exact (one_le_ruleHeight_iff F.meanMatrix_nonneg).2
        ⟨C', hCM, c, hc, hCM.1.connected c hc c hc⟩
  have hC' : IsCriticalClass (reachedSystem F R).meanMatrix C :=
    isCriticalClass_reachedSystem_iff.2 ⟨hC, hRC⟩
  obtain ⟨K, hK⟩ := exists_isTransformLimit hF' hrad' hBR' hC' hw (fun C' hC'' h1 => by
    obtain ⟨Lim, hLim⟩ := hconv
    refine ⟨Lim, fun S hS => ?_⟩
    rw [huniq' C' hC'' h1] at hS
    refine (hLim S hS).congr fun m => Finset.sum_congr rfl fun T _ => ?_
    change (F.meanMatrix ^ m) S T * w T = ((reachedSystem F R).meanMatrix ^ m) S T * w T
    rw [meanMatrix_stopOutside_pow_apply F hL m S (hsub hS) T]) ht
  obtain ⟨T, hT⟩ := exists_isTailVectorFamily hF' hrad' hBR'
  have h := hK.tendsto k R hRR
  rw [IsTransformLimit.eq_rpow_mul_of_unique hF' hrad' hBR' hC'
    (fun c hc => (ruleHeight_reachedSystem (hsub hc)).trans_le (hC1 c hc).le) huniq'
    ((isClassPerronPair_stopOutside_iff hsub).2 huv)
      ((isEntranceLeft_stopOutside_iff hL hsub).2 hut)
    hw ht hK hT k R, IsTailVector.eq_reachedSystem hκ hR (hT.isTailVector k),
    classConstant_stopOutside (fun S hS => (huv.2.1 S fun h => hS (hsub h)).1) v] at h
  exact h.congr fun n => by rw [iterate_evalReal_reachedSystem]

end PricedGrammars.DepthTail
