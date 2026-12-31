/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.TransformRecursion
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitOneClass
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The transform of a conditioned generation at every proper law, by recursion

Under a proper law `Q`, given that a derivation from `R` finishes and has a node at depth `n`, the
law of `gen_n / n` has a limit along each residue class of `n` modulo a common period when `R` has
positive critical height. This module computes the transform of the limit from the grammar: at
critical height `k + 1` it is `1 - K_k(R) / κ_R`, where `K_0, K_1, …` is the one solution of a
recursion on the critical height. The recursion speaks of no limit. On a critical class whose rules
finish with probability one it reads `Q` itself; at a rule in none of these classes it reads the
rows of `Q` conditioned on finishing.

## Main results

* `exists_tendsto_law_transformRecursion_residue_criticalHeight` — the limit law along each residue
  class of `n`, with its transform.
* `exists_tendsto_law_transformRecursion_of_criticalHeight` — the limit law along all `n`, at
  aperiodic classes, with its transform.
* `solvesTransformRecursion_finishingSystem_iff` — the recursion written on `Q`.
* `transformRecursion_finishingSystem_zero_eq_sum` — its first vector in closed form, a sum over the
  critical classes of height one whose rules finish with probability one;
  `transformRecursion_zero_eq_sum` where every derivation finishes,
  `SolvesTransformRecursion.zero_eq_sum_heightOneSystem` for a probabilistic system of spectral
  radius at most one with branching critical classes.
* `transformRecursion_depthUnrolledMod_zero_eq_sum`,
  `transformRecursion_depthUnrolledMod_finishing_zero_eq_sum` — the same on the unrolled system,
  where every derivation finishes and at every proper law.
* `existsUnique_solvesTransformRecursion_finishingSystem`,
  `existsUnique_transformRecursion_depthUnrolledMod_finishing` — it has exactly one solution.
* `exists_transformRecursion_data_finishingSystem`,
  `exists_transformRecursion_data_depthUnrolledMod_finishing` — the Perron and entrance vectors it
  reads exist.
* `exists_perron_entrance_vectors_heightOneSystem` — both kinds of vectors at once, for a
  probabilistic system of spectral radius at most one with branching critical classes.
* `exists_isEntranceRight_heightOneSystem`, `exists_isEntranceRight_heightOne_finishingSystem`,
  `exists_isEntranceRight_heightOne_depthUnrolledMod_finishing` — the right entrance vectors that
  the closed form reads exist.
* `isCriticalClass_depthUnrolledMod_finishingSystem_iff` — the critical classes of the unrolled
  system given finishing are those of the unrolled system of `Q` whose rules finish with probability
  one.
* `isEntranceLeft_finishingSystem_iff` — the left entrance vector of a class whose rules finish with
  probability one is unchanged by conditioning on finishing.

## Modeling decisions

* The laws are conditional laws of `finiteDerivationMeasure`: given `n < height`, the derivation
  finishes and has a node at depth `n`.
* The Perron vectors `u`, `v` and the left entrance vectors `ut` are families indexed by sets of
  rules. They are asked for at the critical classes of `Q` whose rules finish with probability one,
  and are those of `Q`, not of the conditioned rows: a class whose rules finish with probability one
  reaches only such rules.
* The transform is stated for every solution `K` of the recursion, and that there is exactly one is
  stated apart.

## Scope

* Finite skeletons, every proper law, every rule of positive critical height. The spectral radius of
  `M_Q` is not bounded.
* Weak convergence, with the transform of the limit on the nonnegative weightings; no rate.

## Tags

conditioned derivation, finishing probability, critical height, Laplace transform, recursion,
Perron vectors, period
-/

@[expose] public section

open Filter MonotonePolySystem MeasureTheory PricedGrammars.DepthTail
open scoped Topology ProbabilityTheory Matrix NNReal

namespace PricedGrammars.DepthTail

variable {W : Type*} [Fintype W] [DecidableEq W] {F F' : MonotonePolySystem W} {L C : Set W}

/-- **Critical classes read the rules below them**: let the mean matrices of two systems have
the same rows on a set `L` of rules closed under references. The critical classes inside `L` are
the same. -/
theorem isCriticalClass_iff_of_rows (h : ∀ R ∈ L, ∀ S, F.meanMatrix R S = F'.meanMatrix R S)
    (hL : ∀ R ∈ L, ∀ S, F'.meanMatrix R S ≠ 0 → S ∈ L) (hC : C ⊆ L) :
    IsCriticalClass F.meanMatrix C ↔ IsCriticalClass F'.meanMatrix C := by
  have h1 := isCriticalClass_stopOutside_iff F (fun R hR S hS => hL R hR S (h R hR S ▸ hS)) (C := C)
  have h2 := isCriticalClass_stopOutside_iff F' hL (C := C)
  rw [meanMatrix_stopOutside_eq_of_rows h] at h1
  exact (and_iff_left hC).symm.trans (h1.symm.trans (h2.trans (and_iff_left hC)))

omit [DecidableEq W] in
/-- Two systems whose mean matrices have the same rows on a class have the same Perron pairs
there. -/
theorem isClassPerronPair_iff_of_rows (h : ∀ R ∈ L, ∀ S, F.meanMatrix R S = F'.meanMatrix R S)
    (hC : C ⊆ L) {u v : W → ℝ} :
    IsClassPerronPair F.meanMatrix C u v ↔ IsClassPerronPair F'.meanMatrix C u v := by
  rw [← isClassPerronPair_stopOutside_iff hC, ← isClassPerronPair_stopOutside_iff (F := F') hC,
    meanMatrix_stopOutside_eq_of_rows h]

/-- Two systems whose mean matrices have the same rows on a set `L` of rules closed under
references have the same left entrance vectors at a class inside `L`. -/
theorem isEntranceLeft_iff_of_rows (h : ∀ R ∈ L, ∀ S, F.meanMatrix R S = F'.meanMatrix R S)
    (hL : ∀ R ∈ L, ∀ S, F'.meanMatrix R S ≠ 0 → S ∈ L) (hC : C ⊆ L) {u ut : W → ℝ} :
    IsEntranceLeft F C u ut ↔ IsEntranceLeft F' C u ut := by
  rw [← isEntranceLeft_stopOutside_iff (fun R hR S hS => hL R hR S (h R hR S ▸ hS)) hC,
    ← isEntranceLeft_stopOutside_iff hL hC]
  unfold IsEntranceLeft
  rw [meanMatrix_stopOutside_eq_of_rows h]

/-- The recursion of a conditioned generation with the mean matrix named, its clauses as a
conjunction. -/
theorem solvesTransformRecursion_iff {M : Matrix W W ℝ} (hM : F.meanMatrix = M)
    {u v ut : Set W → W → ℝ} {t : ℝ} {w : W → ℝ} {K : ℕ → W → ℝ} :
    SolvesTransformRecursion F u v ut t w K ↔
      (∀ k R, ruleHeight M R ≠ k + 1 → K k R = 0) ∧
      (∀ C, IsCriticalClass M C → (∀ c ∈ C, ruleHeight M c = 1) → ∀ R ∈ C,
        K 0 R = t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))) *
            (v C R / classConstant F (u C) (v C))) ∧
      (∀ k C, IsCriticalClass M C → (∀ c ∈ C, ruleHeight M c = k + 2) → ∀ R ∈ C,
        K (k + 1) R =
          Real.sqrt (u C ⬝ᵥ (M *ᵥ K k) / classConstant F (u C) (v C)) * v C R) ∧
      (∀ k R, ruleHeight M R = k + 1 → (∀ C, IsCriticalClass M C → R ∉ C) →
        (M *ᵥ K k) R = K k R) := by
  subst hM
  exact ⟨fun h => ⟨h.zero, h.base, h.step, h.harmonic⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

open scoped Classical in
/-- **The first vector of the recursion, solved.** At a probabilistic system of spectral radius at
most one, with a production with two references into the class on every critical class,
`K 0 = Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C`. The sum runs over the critical classes of height one;
`ṽ^C` is the right entrance vector of `C` in the system of the rules of critical height at most one
and `λ_C = B_C ⟨ut C, w⟩`. Critical classes may reach one another. Here `K` solves the recursion
with the families `u`, `v`, `ut`, `B_C` is the class constant of `u C` and `v C`, `w` is the
weighting and `t` the parameter. -/
theorem SolvesTransformRecursion.zero_eq_sum_heightOneSystem (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {u v vt ut : Set W → W → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      IsEntranceRight (heightOneSystem F) C (v C) (vt C)) {t : ℝ} {w : W → ℝ} {K : ℕ → W → ℝ}
    (hK : SolvesTransformRecursion F u v ut t w K) :
    K 0 = ∑ C with IsCriticalClass F.meanMatrix C ∧ ∀ c ∈ C, ruleHeight F.meanMatrix c = 1,
      ((classConstant F (u C) (v C))⁻¹ *
        (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))))) • vt C := by
  have hM := F.meanMatrix_nonneg
  have hL : ∀ R ∈ {S : W | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : W | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hiff : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C ↔
      IsCriticalClass F.meanMatrix C ∧ ∀ c ∈ C, ruleHeight F.meanMatrix c = 1 := fun C =>
    (isCriticalClass_stopOutside_iff F hL).trans (and_congr_right fun hC => ⟨fun h c hc =>
      le_antisymm (h hc) ((one_le_ruleHeight_iff hM).2 ⟨C, hC, c, hc, hC.1.connected c hc c hc⟩),
      fun h c hc => (h c hc).le⟩)
  have hset : (Finset.univ.filter fun C => IsCriticalClass F.meanMatrix C ∧
      ∀ c ∈ C, ruleHeight F.meanMatrix c = 1) = criticalClasses (heightOneSystem F) :=
    Finset.filter_congr fun C _ => (hiff C).symm
  rw [hset]
  by_cases hne : ∃ R, 1 ≤ ruleHeight F.meanMatrix R
  · obtain ⟨R, hR⟩ := hne
    obtain ⟨C, hC, -⟩ := (one_le_ruleHeight_iff hM).1 hR
    obtain ⟨C₀, hC₀, hC₀L⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one F hC
    have h := sum_smul_entranceRight (reducibleCritical_heightOneSystem F hF hrad hBR hC₀ hC₀L)
      (v := v) (vt := vt) (fun C hC => hvt C ((hiff C).1 hC).1 ((hiff C).1 hC).2)
      fun C => (classConstant F (u C) (v C))⁻¹ *
        (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))))
    refine eq_of_eq_on_classes hrad (hK.zero 0) h.1 (hK.harmonic 0)
      (fun R hR _ => h.2.2 R hR) fun C hC h1 R hR => ?_
    rw [hK.base C hC h1 R hR, h.2.1 C hC h1 R hR]
    ring
  · push Not at hne
    rw [Finset.sum_eq_zero fun C hC => ?_]
    · exact funext fun R => hK.zero 0 R (by have := hne R; omega)
    · have h := (hiff C).1 (by simpa [criticalClasses] using hC)
      obtain ⟨c, hc⟩ := h.1.1.nonempty
      have h1 := hne c
      have h2 := h.2 c hc
      omega

open scoped Classical in
/-- **The right entrance vectors that the first vector of the recursion reads exist**: on a
probabilistic system of spectral radius at most one, with a production with two references into the
class on every critical class, and with a Perron pair `u C`, `v C` given on every critical class,
every critical class of height one has a right entrance vector in the system of the rules of
critical height at most one, equal to `v C` on the class. -/
theorem exists_isEntranceRight_heightOneSystem (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {u v : Set W → W → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) :
    ∃ vt : Set W → W → ℝ, ∀ C, IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        IsEntranceRight (heightOneSystem F) C (v C) (vt C) := by
  have hcl : ∀ R ∈ {S : W | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : W | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have h : ∀ C : Set W, ∃ x : W → ℝ, IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        IsEntranceRight (heightOneSystem F) C (v C) x := fun C => by
    by_cases hC : IsCriticalClass F.meanMatrix C ∧ ∀ c ∈ C, ruleHeight F.meanMatrix c = 1
    · have hL : C ⊆ {S | ruleHeight F.meanMatrix S ≤ 1} := fun c hc => (hC.2 c hc).le
      have hC' : IsCriticalClass (heightOneSystem F).meanMatrix C :=
        (isCriticalClass_stopOutside_iff F hcl).2 ⟨hC.1, hL⟩
      obtain ⟨x, hx⟩ := exists_isEntranceRight
        (reducibleCritical_heightOneSystem F hF hrad hBR hC.1 hL) hC'
        ((isClassPerronPair_stopOutside_iff hL).2 (huv C hC.1))
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hC⟩
  choose vt hvt using h
  exact ⟨vt, hvt⟩

open scoped Classical in
/-- **The vectors of the recursion and of its first vector exist together** on a probabilistic
system of spectral radius at most one, with a production with two references into the class on every
critical class: the Perron pairs of the critical classes and, at those of height one, a right
entrance vector in the system of the rules of critical height at most one and a left entrance
vector. -/
theorem exists_perron_entrance_vectors_heightOneSystem (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∃ u v vt ut : Set W → W → ℝ,
      (∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        IsEntranceRight (heightOneSystem F) C (v C) (vt C)) ∧
      ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        IsEntranceLeft F C (u C) (ut C) := by
  obtain ⟨u, v, ut, huv, hut⟩ := exists_perron_entranceLeft_vectors hF hrad hBR
  obtain ⟨vt, hvt⟩ := exists_isEntranceRight_heightOneSystem hF hrad hBR huv
  exact ⟨u, v, vt, ut, huv, hvt, hut⟩

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

omit [DecidableEq V] in
/-- The rules that finish with probability one are closed under references. Here `Q` is a proper
law. -/
theorem extinctionVector_eq_one_of_meanMatrix_ne_zero (hQ : G.IsProperLaw Q) {R S : V}
    (hR : G.extinctionVector Q R = 1) (h : G.meanMatrix Q R S ≠ 0) :
    G.extinctionVector Q S = 1 := by
  classical
  exact extinctionVector_eq_one_of_reachable hQ hR (Matrix.reachable_of_apply_pos
    (((G.offspringSystem Q hQ.1).meanMatrix_nonneg R S).lt_of_ne h.symm))

/-- The rules reached, under `Q`, from a rule that finishes with probability one are those reached
given finishing. Here `Q` is a proper law. -/
theorem reachable_extinctionDualRows_iff_of_eq_one (hQ : G.IsProperLaw Q) {R S : V}
    (hR : G.extinctionVector Q R = 1) :
    (G.meanMatrix (G.extinctionDualRows Q)).Reachable R S ↔ (G.meanMatrix Q).Reachable R S := by
  have hrow : ∀ T ∈ {T | G.extinctionVector Q T = 1}, ∀ U,
      (G.finishingSystem Q hQ).meanMatrix T U = (G.offspringSystem Q hQ.1).meanMatrix T U :=
    fun T hT U => (congrFun (congrFun (meanMatrix_finishingLaw Q) T) U).trans
      (meanMatrix_extinctionDualRows_of_eq_one hQ hT U)
  have hL : ∀ T ∈ {T | G.extinctionVector Q T = 1}, ∀ U,
      (G.offspringSystem Q hQ.1).meanMatrix T U ≠ 0 → U ∈ {T | G.extinctionVector Q T = 1} :=
    fun T hT U hU => extinctionVector_eq_one_of_meanMatrix_ne_zero hQ hT hU
  have h1 := reachable_stopOutside_iff (G.finishingSystem Q hQ)
    (fun T hT U hU => hL T hT U (hrow T hT U ▸ hU)) (R := R) (S := S)
  have h2 := reachable_stopOutside_iff (G.offspringSystem Q hQ.1) hL (R := R) (S := S)
  rw [meanMatrix_stopOutside_eq_of_rows hrow] at h1
  have h3 := (and_iff_right (show R ∈ {T | G.extinctionVector Q T = 1} from hR)).symm.trans
    (h1.symm.trans (h2.trans (and_iff_right hR)))
  rwa [show (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) from
    meanMatrix_finishingLaw Q] at h3

/-- **The left entrance vector of a class whose rules finish with probability one** is unchanged by
conditioning on finishing. Here `Q` is a proper law. -/
theorem isEntranceLeft_finishingSystem_iff (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : ∀ R ∈ C, G.extinctionVector Q R = 1) {u ut : V → ℝ} :
    IsEntranceLeft (G.finishingSystem Q hQ) C u ut ↔
      IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut :=
  isEntranceLeft_iff_of_rows (F := G.finishingSystem Q hQ) (F' := G.offspringSystem Q hQ.1)
    (L := {R | G.extinctionVector Q R = 1})
    (fun R hR S => (congrFun (congrFun (meanMatrix_finishingLaw Q) R) S).trans
      (meanMatrix_extinctionDualRows_of_eq_one hQ hR S))
    (fun _ hR _ hS => extinctionVector_eq_one_of_meanMatrix_ne_zero hQ hR hS) hC

/-- A critical class of `Q` whose rules finish with probability one has height `m` exactly when its
rules have critical height `m`. Here `Q` is a proper law. -/
theorem forall_criticalHeight_eq_iff (hQ : G.IsProperLaw Q) {C : Set V} (hC :
    G.IsFinishingCriticalClass Q C)
    (m : ℕ) : (∀ c ∈ C, G.criticalHeight Q c = m) ↔ classHeight (G.meanMatrix Q) C = m := by
  have h1 : ∀ c ∈ C, G.criticalHeight Q c = classHeight (G.meanMatrix Q) C := fun c hc => by
    rw [← ruleHeight_extinctionDualRows hQ, ruleHeight_eq_classHeight
      (meanMatrix_extinctionDualRows_nonneg hQ)
      ((isCriticalClass_extinctionDualRows_iff hQ).2 hC) hc, classHeight_extinctionDualRows hQ hC]
  obtain ⟨c, hc⟩ := hC.1.1.nonempty
  exact ⟨fun h => (h1 c hc).symm.trans (h c hc), fun h c hc => (h1 c hc).trans h⟩

/-- **The recursion of a conditioned generation, written on `Q`.** `Q` is a proper law, `ut` any
family of vectors, `t` a number and `w` a vector; `u C`, `v C` are the Perron vectors under `Q` of
the critical classes whose rules finish with probability one, `B_C` their constants. The vectors
`K_0, K_1, …` solve the recursion of the law of the finite derivations exactly when the following
hold.

* `K_k` vanishes at every rule whose critical height is not `k + 1`.
* `K_0 = (t λ_C / (1 + t λ_C)) v^C / B_C`, `λ_C = B_C ⟨ut C, w⟩`, on every such class `C` of height
  one.
* `K_(k+1) = √(⟨u^C, M_Q K_k⟩ / B_C) v^C` on every such class `C` of height `k + 2`.
* `K_k = M_{Q_fin} K_k` at every rule of critical height `k + 1` in none of these classes,
  `M_{Q_fin}` the mean matrix of the rows conditioned on finishing. -/
theorem solvesTransformRecursion_finishingSystem_iff (hQ : G.IsProperLaw Q) {u v ut : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
        (t : ℝ)
    (w : V → ℝ) (K : ℕ → V → ℝ) :
    SolvesTransformRecursion (G.finishingSystem Q hQ) u v ut t w K ↔
      (∀ k R, G.criticalHeight Q R ≠ k + 1 → K k R = 0) ∧
      (∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 → ∀ R ∈ C,
        K 0 R = t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w))) *
            (v C R / classConstant (G.offspringSystem Q hQ.1) (u C) (v C))) ∧
      (∀ k C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = k + 2 →
        ∀ R ∈ C, K (k + 1) R = Real.sqrt (u C ⬝ᵥ (G.meanMatrix Q *ᵥ K k) /
          classConstant (G.offspringSystem Q hQ.1) (u C) (v C)) * v C R) ∧
      (∀ k R, G.criticalHeight Q R = k + 1 → (∀ C, G.IsFinishingCriticalClass Q C → R ∉ C) →
        (G.meanMatrix (G.extinctionDualRows Q) *ᵥ K k) R = K k R) := by
  have hcl := fun C => isCriticalClass_extinctionDualRows_iff hQ (C := C)
  have h := solvesTransformRecursion_iff (F := G.finishingSystem Q hQ) (meanMatrix_finishingLaw Q)
    (u := u) (v := v) (ut := ut) (t := t) (w := w) (K := K)
  simp only [ruleHeight_extinctionDualRows hQ, hcl] at h
  refine h.trans (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl)))
  · refine forall_congr' fun C => forall_congr' fun hC => ?_
    rw [forall_criticalHeight_eq_iff hQ hC, classConstant_finishingSystem hQ hC (huv C hC)]
  · refine forall_congr' fun k => forall_congr' fun C => forall_congr' fun hC => ?_
    rw [forall_criticalHeight_eq_iff hQ hC, classConstant_finishingSystem hQ hC (huv C hC),
      dotProduct_meanMatrix_extinctionDualRows hQ hC (huv C hC)]

open scoped Classical in
/-- **The first vector of the recursion at a proper law whose derivations all finish**:
`K_0 = Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C` over the critical classes of height one, `ṽ^C` the right
entrance vector of `C` in the system of the rules of critical height at most one,
`λ_C = B_C ⟨ut C, w⟩`. Critical classes may reach one another. Here `B_C` is the constant of the
class `C`, read from `u C` and `v C`, `w` is the weighting and `t` the parameter of the recursion.
-/
theorem transformRecursion_zero_eq_sum (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {u v vt ut : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C → (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      IsEntranceRight (heightOneSystem (G.offspringSystem Q hQ.1)) C (v C) (vt C)) {t : ℝ}
    {w : V → ℝ} {K : ℕ → V → ℝ}
    (hK : SolvesTransformRecursion (G.offspringSystem Q hQ.1) u v ut t w K) :
    K 0 = ∑ C with IsCriticalClass (G.meanMatrix Q) C ∧ ∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1,
      ((classConstant (G.offspringSystem Q hQ.1) (u C) (v C))⁻¹ *
        (t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w))))) • vt C :=
  hK.zero_eq_sum_heightOneSystem (isProbabilistic_offspringSystem hQ)
    (radius_le_one_and_branching_of_finish Q hQ hcons).1
    (radius_le_one_and_branching_of_finish Q hQ hcons).2 hvt

open scoped Classical in
/-- **The first vector of the recursion on the unrolled system**, at a proper law whose derivations
all finish, for every modulus `H ≥ 1`: `K_0 = Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C` over the critical
classes of height one of the unrolled system, `ṽ^C` the right entrance vector of `C` among its rules
of critical height at most one, `λ_C = B_C ⟨ut C, w⟩`. Here `B_C` is the constant of the class `C`,
read from `u C` and `v C`, `w` is the weighting and `t` the parameter of the recursion. -/
theorem transformRecursion_depthUnrolledMod_zero_eq_sum (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (H : ℕ) [NeZero H]
    {u v vt ut : Set (V × ZMod H) → V × ZMod H → ℝ} {t : ℝ} {w : V × ZMod H → ℝ}
    {K : ℕ → V × ZMod H → ℝ} :
    let F := depthUnrolledMod (G.offspringSystem Q hQ.1) H
    (∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      IsEntranceRight (heightOneSystem F) C (v C) (vt C)) →
    SolvesTransformRecursion F u v ut t w K →
    K 0 = ∑ C with IsCriticalClass F.meanMatrix C ∧ ∀ c ∈ C, ruleHeight F.meanMatrix c = 1,
      ((classConstant F (u C) (v C))⁻¹ *
        (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))))) • vt C := by
  intro F hvt hK
  exact hK.zero_eq_sum_heightOneSystem
    (isProbabilistic_depthUnrolledMod H (isProbabilistic_offspringSystem hQ))
    (spectralRadius_depthUnrolledMod_le H (radius_le_one_and_branching_of_finish Q hQ hcons).1)
    (branching_depthUnrolledMod H (radius_le_one_and_branching_of_finish Q hQ hcons).2) hvt

open scoped Classical in
/-- **The first vector of the recursion at every proper law**:
`K_0 = Σ_C B_C⁻¹ (t λ_C / (1 + t λ_C)) ṽ^C` over the critical classes of height one whose rules
finish with probability one. The Perron vectors, the constant `B_C` and `λ_C = B_C ⟨ut C, w⟩` are
read on `Q`; `ṽ^C` is the right entrance vector of `C` in the system of the finite derivations
stopped outside the rules of critical height at most one. Here `w` is the weighting and `t` the
parameter of the recursion. -/
theorem transformRecursion_finishingSystem_zero_eq_sum (hQ : G.IsProperLaw Q)
    {u v vt ut : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hvt : ∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      IsEntranceRight (heightOneSystem (G.finishingSystem Q hQ)) C (v C) (vt C)) {t : ℝ}
    {w : V → ℝ} {K : ℕ → V → ℝ}
    (hK : SolvesTransformRecursion (G.finishingSystem Q hQ) u v ut t w K) :
    K 0 = ∑ C with G.IsFinishingCriticalClass Q C ∧ classHeight (G.meanMatrix Q) C = 1,
      ((classConstant (G.offspringSystem Q hQ.1) (u C) (v C))⁻¹ *
        (t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant (G.offspringSystem Q hQ.1) (u C) (v C) * (ut C ⬝ᵥ w))))) •
            vt C := by
  have hiff : ∀ C, (IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C ∧
      ∀ c ∈ C, ruleHeight (G.withStop.meanMatrix (G.finishingLaw Q)) c = 1) ↔
        G.IsFinishingCriticalClass Q C ∧ classHeight (G.meanMatrix Q) C = 1 := fun C => by
    simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ,
      isCriticalClass_extinctionDualRows_iff hQ]
    exact and_congr_right fun hC => forall_criticalHeight_eq_iff hQ hC 1
  refine (transformRecursion_zero_eq_sum (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
    (fun C hC h1 => hvt C ((hiff C).1 ⟨hC, h1⟩).1 ((hiff C).1 ⟨hC, h1⟩).2) hK).trans ?_
  refine Finset.sum_congr (Finset.filter_congr fun C _ => hiff C) fun C hC => ?_
  have hC' := (Finset.mem_filter.1 hC).2.1
  rw [show classConstant (G.withStop.offspringSystem (G.finishingLaw Q)
    (isProperLaw_finishingLaw hQ).1) (u C) (v C) =
      classConstant (G.offspringSystem Q hQ.1) (u C) (v C) from
        classConstant_finishingSystem hQ hC' (huv C hC')]

/-- **The recursion has exactly one solution at every proper law.** -/
theorem existsUnique_solvesTransformRecursion_finishingSystem (hQ : G.IsProperLaw Q)
    (u v ut : Set V → V → ℝ) (t : ℝ) (w : V → ℝ) :
    ∃! K : ℕ → V → ℝ, SolvesTransformRecursion (G.finishingSystem Q hQ) u v ut t w K :=
  existsUnique_solvesTransformRecursion (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) u v ut
    t w

/-- **The recursion has exactly one solution on the unrolled system at every proper law**, for
every modulus `H ≥ 1`, a multiple of the periods or not. -/
theorem existsUnique_transformRecursion_depthUnrolledMod_finishing (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] (u v ut : Set (V × ZMod H) → V × ZMod H → ℝ) (t : ℝ) (w : V × ZMod H → ℝ) :
    ∃! K : ℕ → V × ZMod H → ℝ,
      SolvesTransformRecursion (depthUnrolledMod (G.finishingSystem Q hQ) H) u v ut t w K :=
  existsUnique_solvesTransformRecursion_depthUnrolledMod (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) H
    u v ut t w

/-- **The vectors that the recursion reads exist at every proper law**: Perron vectors under `Q` of
every critical class whose rules finish with probability one, and a left entrance vector of every
such class of height one. -/
theorem exists_transformRecursion_data_finishingSystem (hQ : G.IsProperLaw Q) :
    ∃ u v ut : Set V → V → ℝ,
      (∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) ∧
      ∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
        IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C) := by
  obtain ⟨hrad, hBR⟩ :=
    radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
  obtain ⟨u, v, ut, huv, hut⟩ := exists_perron_entranceLeft_vectors
    (isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)) hrad hBR
  have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  have hcl : ∀ C, G.IsFinishingCriticalClass Q C → IsCriticalClass (G.finishingSystem Q
      hQ).meanMatrix C :=
    fun C hC => hM ▸ (isCriticalClass_extinctionDualRows_iff hQ).2 hC
  refine ⟨u, v, ut, fun C hC => ?_, fun C hC h1 => ?_⟩
  · exact (isClassPerronPair_iff_of_rows (F := G.finishingSystem Q hQ)
      (F' := G.offspringSystem Q hQ.1) (L := C)
      (fun R hR S => (congrFun (congrFun hM R) S).trans
        (meanMatrix_extinctionDualRows_of_eq_one hQ (hC.2 R hR) S)) subset_rfl).1
      (huv C (hcl C hC))
  · refine (isEntranceLeft_finishingSystem_iff hQ hC.2).1 (hut C (hcl C hC) fun c hc => ?_)
    rw [show (G.withStop.offspringSystem (G.finishingLaw Q)
      (isProperLaw_finishingLaw hQ).1).meanMatrix = _ from hM, ruleHeight_extinctionDualRows hQ]
    exact (forall_criticalHeight_eq_iff hQ hC 1).2 h1 c hc

open scoped Classical in
/-- **The limit law of a conditioned generation along all `n`, at every proper law, its transform by
recursion.** `R` is a rule of critical height `k + 1`, `κ` the tail vector at that height of the law
of the finite derivations, and the critical classes of height one whose rules finish with
probability one and through which a finite derivation of positive probability from `R` passes are
aperiodic under `Q`. The law of `gen_n / n`, given that the derivation finishes and has a node at
depth `n`, converges weakly, along all `n`, to a probability law on the orthant. Its transform at
`t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k R / κ_R`, `K` the solution of the recursion
(`solvesTransformRecursion_finishingSystem_iff`,
`existsUnique_solvesTransformRecursion_finishingSystem`). Here `u C`, `v C` are Perron vectors under
`Q` of the critical classes whose rules finish with probability one and `ut C` left entrance vectors
of those of height one. -/
theorem exists_tendsto_law_transformRecursion_of_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V}
    (hR : G.criticalHeight Q R = k + 1)
    (hper : ∀ C : Set V, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      (G.sizesThrough Q R C).Nonempty → ∃ c₀ : C,
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {u v ut : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0), Tendsto ν atTop (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∀ K : ℕ → V → ℝ,
          SolvesTransformRecursion (G.finishingSystem Q hQ) u v ut t w K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k R / κ R := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_transformRecursion (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) hκ (R := R)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR])
    (fun C hC h1 hRC => by
      obtain ⟨c₀, h, hp, rfl⟩ := exists_isPeriod_finishingLaw hQ (P := (· = 1))
        (fun C hC h1 hRC => (hper C hC h1 hRC).imp fun c₀ hc => ⟨1, hc, rfl⟩) C hC h1 hRC
      exact ⟨c₀, hp⟩)
    (u := u) (v := v) (ut := ut)
    (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC ⊢
      have hC' := (isCriticalClass_extinctionDualRows_iff hQ).1 hC
      exact isClassPerronPair_extinctionDualRows hQ hC' (huv C hC'))
    (fun C hC h1 => by
      simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ] at hC h1
      have hC' := (isCriticalClass_extinctionDualRows_iff hQ).1 hC
      exact (isEntranceLeft_finishingSystem_iff hQ hC'.2).2
        (hut C hC' ((forall_criticalHeight_eq_iff hQ hC' 1).1 h1)))
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), h⟩
  simp only [Derivation.derivCensus_withStop]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (H : ℕ)

omit [DecidableEq V] in
/-- At a rule that finishes with probability one the unrolled system given finishing has the mean
row of the unrolled system of `Q`. Here `Q` is a proper law. -/
theorem meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one (hQ : G.IsProperLaw Q)
    {p : V × ZMod H}
    (hp : G.extinctionVector Q p.1 = 1) (r : V × ZMod H) :
    (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix p r =
      (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix p r := by
  rw [meanMatrix_depthUnrolledMod_apply, meanMatrix_depthUnrolledMod_apply]
  exact if_congr Iff.rfl ((congrFun (congrFun (meanMatrix_finishingLaw Q) p.1) r.1).trans
    (meanMatrix_extinctionDualRows_of_eq_one hQ hp r.1)) rfl

omit [DecidableEq V] in
/-- In the unrolled system of `Q` the rules that finish with probability one are closed under
references. Here `Q` is a proper law. -/
theorem extinctionVector_eq_one_of_depthUnrolledMod_ne_zero (hQ : G.IsProperLaw Q)
    {p r : V × ZMod H} (hp : G.extinctionVector Q p.1 = 1)
    (h : (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix p r ≠ 0) :
    G.extinctionVector Q r.1 = 1 := by
  rw [meanMatrix_depthUnrolledMod_apply] at h
  exact extinctionVector_eq_one_of_meanMatrix_ne_zero hQ hp (ite_ne_right_iff.1 h).2

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (H : ℕ) [NeZero H]

/-- **The critical classes of the unrolled system given finishing** are the critical classes of the
unrolled system of `Q` whose rules finish with probability one. Here `Q` is a proper law. -/
theorem isCriticalClass_depthUnrolledMod_finishingSystem_iff (hQ : G.IsProperLaw Q)
    {C : Set (V × ZMod H)} :
    IsCriticalClass (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix C ↔
      IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C ∧
        ∀ p ∈ C, G.extinctionVector Q p.1 = 1 := by
  have key : (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
      (IsCriticalClass (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix C ↔
        IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C) :=
    isCriticalClass_iff_of_rows (L := {p : V × ZMod H | G.extinctionVector Q p.1 = 1})
      (fun p hp r => meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hp r)
      fun p hp r hr => extinctionVector_eq_one_of_depthUnrolledMod_ne_zero H hQ hp hr
  refine ⟨fun h => ?_, fun h => (key h.2).2 h.1⟩
  obtain ⟨C', hC', hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H h
  have hC'' := (isCriticalClass_extinctionDualRows_iff hQ).1
    ((congrArg (IsCriticalClass · C') (meanMatrix_finishingLaw Q)).mp hC')
  have hq : ∀ p ∈ C, G.extinctionVector Q p.1 = 1 := fun p hp => hC''.2 _ (hsub p hp)
  exact ⟨(key hq).1 h, hq⟩

/-- The critical height of a rule of the unrolled system given finishing is its critical height
given finishing, at every residue. Here `Q` is a proper law. -/
theorem ruleHeight_depthUnrolledMod_finishingSystem (hQ : G.IsProperLaw Q) (p : V × ZMod H) :
    ruleHeight (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix p = G.criticalHeight Q p.1
        := by
  have hrad := (radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ)).1
  have h : ruleHeight (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix p =
      ruleHeight (G.finishingSystem Q hQ).meanMatrix p.1 :=
    ruleHeight_depthUnrolledMod p
  rw [h, ← ruleHeight_extinctionDualRows hQ]
  exact congrArg (ruleHeight · p.1) (meanMatrix_finishingLaw Q)

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun} (H : ℕ) [NeZero H]
variable {H}

/-- The Perron vectors of the critical classes of the unrolled system of `Q` whose rules finish with
probability one serve the unrolled system given finishing. Here `Q` is a proper law. -/
theorem isClassPerronPair_depthUnrolledMod_finishingSystem (hQ : G.IsProperLaw Q)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    (C : Set (V × ZMod H))
      (hC : IsCriticalClass (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix C) :
    IsClassPerronPair (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix C (u C) (v C) := by
  obtain ⟨h1, h2⟩ := (isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).1 hC
  exact (isClassPerronPair_iff_of_rows (L := {p : V × ZMod H | G.extinctionVector Q p.1 = 1})
    (fun p hp r => meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hp r) h2).2
      (huv C h1 h2)

/-- On the unrolled system the left entrance vectors of a class whose rules finish with probability
one are unchanged by conditioning on finishing. Here `Q` is a proper law. -/
theorem isEntranceLeft_depthUnrolledMod_finishingSystem_iff (hQ : G.IsProperLaw Q)
    {C : Set (V × ZMod H)}
    (hC : ∀ p ∈ C, G.extinctionVector Q p.1 = 1) {u ut : V × ZMod H → ℝ} :
    IsEntranceLeft (depthUnrolledMod (G.finishingSystem Q hQ) H) C u ut ↔
      IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C u ut :=
  isEntranceLeft_iff_of_rows (L := {p : V × ZMod H | G.extinctionVector Q p.1 = 1})
    (fun _ hp r => meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hp r)
    (fun _ hp _ hr => extinctionVector_eq_one_of_depthUnrolledMod_ne_zero H hQ hp hr) hC

omit [DecidableEq V] in
/-- On the unrolled system the constant of a class whose rules finish with probability one is
unchanged by conditioning on finishing, when the left vector is carried by the class. Here `Q` is a
proper law. -/
theorem classConstant_depthUnrolledMod_finishingSystem (hQ : G.IsProperLaw Q)
    {C : Set (V × ZMod H)} (hC : ∀ p ∈ C, G.extinctionVector Q p.1 = 1) {u : V × ZMod H → ℝ}
    (hu : ∀ p, p ∉ C → u p = 0) (v : V × ZMod H → ℝ) :
    classConstant (depthUnrolledMod (G.finishingSystem Q hQ) H) u v =
      classConstant (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v := by
  rw [classConstant, classConstant, dotProduct, dotProduct]
  refine congrArg (· / 2) (Finset.sum_congr rfl fun r _ => ?_)
  by_cases hr : r ∈ C
  · refine congrArg (u r * ·) ?_
    have hq := hC r hr
    refine (Fintype.sum_option (α := G.Production r.1) _).trans ?_
    have h0 : (G.finishingLaw Q r.1 none : ℝ) = 0 := by
      simp only [finishingLaw, hq, one_ne_zero, if_false]
    refine (congrArg₂ (· + ·) (mul_eq_zero_of_left h0 _) (Finset.sum_congr rfl fun p _ => ?_)).trans
      (zero_add _)
    exact congrArg (· * _) (extinctionDualRows_eq_of_extinctionVector_eq_one hQ hq p)
  · rw [hu r hr, zero_mul, zero_mul]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- The critical classes of height one of the unrolled system given finishing are the critical
classes of the unrolled system of `Q` whose rules finish with probability one and have critical
height one. Here `Q` is a proper law and `H ≥ 1`. -/
theorem isCriticalClass_height_one_depthUnrolledMod_finishing_iff (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] (C : Set (V × ZMod H)) :
    (IsCriticalClass (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix C ∧
      ∀ p ∈ C, ruleHeight (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix p = 1) ↔
    IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C ∧
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) ∧ ∀ p ∈ C, G.criticalHeight Q p.1 = 1 := by
  simp only [isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ,
    ruleHeight_depthUnrolledMod_finishingSystem H hQ, and_assoc]

open scoped Classical in
/-- **The first vector of the recursion on the unrolled system at every proper law**, for every
modulus `H ≥ 1`: the sum runs over the critical classes of the unrolled system of `Q` whose rules
finish with probability one and have critical height one. The Perron vectors, the constant `B_C` and
`λ_C = B_C ⟨ut C, w⟩` are read on the unrolled system of `Q`; `ṽ^C` is the right entrance vector of
`C` among the rules of critical height at most one of the unrolled system of the finite derivations.
Here `w` is the weighting and `t` the parameter of the recursion.
-/
theorem transformRecursion_depthUnrolledMod_finishing_zero_eq_sum (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] {u v vt ut : Set (V × ZMod H) → V × ZMod H → ℝ} {t : ℝ} {w : V × ZMod H → ℝ}
    {K : ℕ → V × ZMod H → ℝ} :
    let F := depthUnrolledMod (G.offspringSystem Q hQ.1) H
    let F' := depthUnrolledMod (G.finishingSystem Q hQ) H
    (∀ C, IsCriticalClass F.meanMatrix C → (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
      IsClassPerronPair F.meanMatrix C (u C) (v C)) →
    (∀ C, IsCriticalClass F.meanMatrix C → (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
      (∀ p ∈ C, G.criticalHeight Q p.1 = 1) → IsEntranceRight (heightOneSystem F') C (v C) (vt C)) →
    SolvesTransformRecursion F' u v ut t w K →
    K 0 = ∑ C with IsCriticalClass F.meanMatrix C ∧ (∀ p ∈ C, G.extinctionVector Q p.1 = 1) ∧
        ∀ p ∈ C, G.criticalHeight Q p.1 = 1,
      ((classConstant F (u C) (v C))⁻¹ *
        (t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
          (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))))) • vt C := by
  intro F F' huv hvt hK
  have hiff := isCriticalClass_height_one_depthUnrolledMod_finishing_iff hQ H
  have hsum := transformRecursion_depthUnrolledMod_zero_eq_sum (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) H (fun C hC h1 => hvt C ((hiff C).1 ⟨hC, h1⟩).1
      ((hiff C).1 ⟨hC, h1⟩).2.1 ((hiff C).1 ⟨hC, h1⟩).2.2) hK
  refine hsum.trans ?_
  refine Finset.sum_congr (Finset.filter_congr fun C _ => hiff C) fun C hC => ?_
  obtain ⟨h, hq, -⟩ := (Finset.mem_filter.1 hC).2
  rw [show classConstant (depthUnrolledMod (G.withStop.offspringSystem (G.finishingLaw Q)
    (isProperLaw_finishingLaw hQ).1) H) (u C) (v C) = classConstant F (u C) (v C) from
      classConstant_depthUnrolledMod_finishingSystem hQ hq (fun p hp => ((huv C h hq).2.1 p hp).1)
        (v C)]

/-- **The right entrance vectors that the first vector of the recursion reads exist at every proper
law**, on the finite derivations, for the Perron vectors of `Q`. -/
theorem exists_isEntranceRight_heightOne_finishingSystem (hQ : G.IsProperLaw Q)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C)) :
    ∃ vt : Set V → V → ℝ, ∀ C, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      IsEntranceRight (heightOneSystem (G.finishingSystem Q hQ)) C (v C) (vt C) := by
  obtain ⟨hrad, hBR⟩ :=
    radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
  have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  have hcl : ∀ C, IsCriticalClass (G.finishingSystem Q hQ).meanMatrix C ↔ G.IsFinishingCriticalClass
      Q C :=
    fun C => by rw [hM, isCriticalClass_extinctionDualRows_iff hQ]
  obtain ⟨vt, hvt⟩ := exists_isEntranceRight_heightOneSystem (F := G.finishingSystem Q hQ) (u := u)
    (v := v) (isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)) hrad hBR
    fun C hC => by
      rw [hM]
      exact isClassPerronPair_extinctionDualRows hQ ((hcl C).1 hC) (huv C ((hcl C).1 hC))
  refine ⟨vt, fun C hC h1 => hvt C ((hcl C).2 hC) fun c hc => ?_⟩
  rw [hM, ruleHeight_extinctionDualRows hQ]
  exact (forall_criticalHeight_eq_iff hQ hC 1).2 h1 c hc

/-- **The right entrance vectors that the first vector of the recursion reads exist on the unrolled
system at every proper law** `Q`, for every modulus `H ≥ 1`: they are taken on the unrolled system
of the finite derivations, for the Perron vectors of the unrolled system of `Q`. -/
theorem exists_isEntranceRight_heightOne_depthUnrolledMod_finishing (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C)
          (v C)) :
    ∃ vt : Set (V × ZMod H) → V × ZMod H → ℝ,
      ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
        (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
          IsEntranceRight (heightOneSystem (depthUnrolledMod (G.finishingSystem Q hQ) H)) C (v C)
            (vt C) := by
  obtain ⟨hrad, hBR⟩ :=
    radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
  obtain ⟨vt, hvt⟩ := exists_isEntranceRight_heightOneSystem
    (F := depthUnrolledMod (G.finishingSystem Q hQ) H) (u := u) (v := v)
    (isProbabilistic_depthUnrolledMod H
      (isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)))
    (spectralRadius_depthUnrolledMod_le H hrad) (branching_depthUnrolledMod H hBR)
    (isClassPerronPair_depthUnrolledMod_finishingSystem hQ huv)
  refine ⟨vt, fun C hC hq h1 => ?_⟩
  obtain ⟨h, hh⟩ :=
    (isCriticalClass_height_one_depthUnrolledMod_finishing_iff hQ H C).2 ⟨hC, hq, h1⟩
  exact hvt C h hh

/-- **The vectors that the recursion reads on the unrolled system exist at every proper law**,
for every modulus `H ≥ 1`. -/
theorem exists_transformRecursion_data_depthUnrolledMod_finishing (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] :
    ∃ u v ut : Set (V × ZMod H) → V × ZMod H → ℝ,
      (∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
        (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
          IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C)
            (v C)) ∧
      ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
        (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
          IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C) := by
  obtain ⟨hrad, hBR⟩ :=
    radius_le_one_and_branching_of_finish _ (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
  obtain ⟨u, v, ut, huv, hut⟩ := exists_perron_entranceLeft_vectors
    (isProbabilistic_depthUnrolledMod H
      (isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)))
    (spectralRadius_depthUnrolledMod_le H hrad) (branching_depthUnrolledMod H hBR)
  refine ⟨u, v, ut, fun C hC hq => ?_, fun C hC hq h1 => ?_⟩
  · exact (isClassPerronPair_iff_of_rows (L := {p : V × ZMod H | G.extinctionVector Q p.1 = 1})
      (fun p hp r => meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hp r) hq).1
      (huv C ((isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).2 ⟨hC, hq⟩))
  · exact (isEntranceLeft_depthUnrolledMod_finishingSystem_iff hQ hq).1
      (hut C ((isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).2 ⟨hC, hq⟩) fun p hp =>
        (ruleHeight_depthUnrolledMod_finishingSystem H hQ p).trans (h1 p hp))

open scoped Classical in
/-- **The limit law of a conditioned generation along residue classes, at every proper law, its
transform by recursion.** `R` is a rule of critical height `k + 1` and `κ` the tail vector at that
height of the law of the finite derivations; `H ≥ 1` is a common multiple of the periods, under `Q`,
of the critical classes of height one whose rules finish with probability one and through which a
finite derivation of positive probability from `R` passes. Along `n ≡ r` modulo `H`, the law of
`gen_n / n`, given that the derivation finishes and has a node at depth `n`, converges weakly to a
probability law on the orthant. Its transform at `t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k (R, 0) / κ_R`,
`K` the solution of the recursion of the unrolled system for the vector that reads `w` at `r`
(`existsUnique_transformRecursion_depthUnrolledMod_finishing`). The recursion reads the Perron
vectors, under `Q`, of the critical classes of the unrolled system whose rules finish with
probability one, and the left entrance vectors of those of height one. -/
theorem exists_tendsto_law_transformRecursion_residue_criticalHeight (hQ : G.IsProperLaw Q) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V}
    (hR : G.criticalHeight Q R = k + 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      (G.sizesThrough Q R C).Nonempty → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∀ K : ℕ → V × ZMod H → ℝ,
          SolvesTransformRecursion (depthUnrolledMod (G.finishingSystem Q hQ) H) u v ut t
            (readAtResidue (G.finishingSystem Q hQ) H w r) K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k (R, 0) / κ R := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_transformRecursion_residue
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ) hκ (R := R)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) H
    (exists_isPeriod_finishingLaw hQ hH) (isClassPerronPair_depthUnrolledMod_finishingSystem hQ huv)
    (fun C hC h1 => by
      obtain ⟨hC', hq'⟩ := (isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).1 hC
      exact (isEntranceLeft_depthUnrolledMod_finishingSystem_iff hQ hq').2
        (hut C hC' hq' fun p hp =>
        (ruleHeight_depthUnrolledMod_finishingSystem H hQ p).symm.trans (h1 p hp)))
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), h⟩
  simp only [Derivation.derivCensus_withStop]

end

end PricedGrammars.Skeleton
