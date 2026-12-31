/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.ReachedCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitOneClass
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# The limit law of a conditioned generation, by recursion on the critical height

At a rule `R` of critical height `k + 1`, given a node at depth `n`, the generation vector of depth
`n` over `n` has a limit law along the residue classes of `n`. This module computes its Laplace
transform from the grammar. For a weighting `w ≥ 0` and `t ≥ 0` the transform is
`1 - K_k(R) / κ_R`, `κ` the tail vector at critical height `k + 1`, where the vectors
`K_0, K_1, …` solve the recursion of the tail vectors with one change: on a critical class `C` of
height one the value `v^C / B_C` is multiplied by `t λ_C / (1 + t λ_C)`, `λ_C = B_C ⟨ũ^C, w⟩` the
mean of the class. That is,

* `K_0 = (t λ_C / (1 + t λ_C)) v^C / B_C` on a critical class `C` of height one;
* `K_(k+1) = √(⟨u^C, M K_k⟩ / B_C) v^C` on a critical class `C` of height `k + 2`;
* `K_k = M K_k` at a rule of critical height `k + 1` in no critical class;
* `K_k` vanishes at every rule whose critical height is not `k + 1`.

The recursion speaks of no limit and has exactly one solution. Where the classes have periods it is
read on the system unrolled by depth, with the vector that reads `w` at the residue.

## Main definitions

* `SolvesTransformRecursion` — a family of vectors solves the recursion.

## Main results

* `DepthTail.existsUnique_solvesTransformRecursion` — one solution, at spectral radius at most one;
  no hypothesis on the periods. `existsUnique_solvesTransformRecursion` and
  `existsUnique_solvesTransformRecursion_depthUnrolledMod` — the same at a proper law whose
  derivations all finish, on its offspring system and on the unrolled system.
* `exists_tendsto_law_transformRecursion_residue` — the limit law along each residue class modulo a
  common multiple of the periods of the critical classes of height one that `R` reaches.
* `exists_tendsto_law_transformRecursion` — the limit law along all `n`, these classes aperiodic.
* `IsTransformLimit.solvesTransformRecursion` — the limits of the scaled iterates solve the
  recursion, at a probabilistic system of spectral radius at most one with a critical class and
  branching critical classes, written with its Perron and entrance vectors.
* `SolvesTransformRecursion.stopOutside` — for the system's Perron and entrance vectors, a solution
  restricted to a closed set of rules solves the recursion of the system stopped outside it.
* `exists_perron_entranceLeft_vectors` — the Perron and entrance vectors it reads exist.
* `sum_smul_entranceRight` — a combination of right entrance vectors solves the equations at
  critical height one.

## Modeling decisions

* The Perron vectors `u`, `v` and the left entrance vectors `ut` are families indexed by sets of
  rules. The limit theorems take them with their defining properties: `u`, `v` at every critical
  class, `ut` at the critical classes of height one. They exist for a probabilistic system of radius
  at most one with branching critical classes (`exists_perron_entranceLeft_vectors`). The recursion
  itself has one solution for any families.
* The solution `K` does not enter as an existential: the limit law's transform is stated for every
  solution, and that there is exactly one is stated apart.
* The hypothesis on the periods is asked of the critical classes of height one that `R` reaches.

## Scope

* Finite systems and finite skeletons, proper laws whose derivations all finish, rules of positive
  critical height. The equations at the rules in no critical class are a linear system; its solution
  is not written in closed form here.

## Tags

critical branching, conditioned derivations, Laplace transform, critical height, recursion,
Perron vectors, period
-/

@[expose] public section

open Filter MeasureTheory PricedGrammars.DepthTail MonotonePolySystem
open scoped Topology ProbabilityTheory Matrix NNReal

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-! ### The recursion and its one solution -/

/-- **The recursion of a conditioned generation.** The vectors `K 0, K 1, …` solve the recursion of
the tail vectors in which the value `v^C / B_C` on a critical class `C` of height one is multiplied
by `t λ_C / (1 + t λ_C)`, `λ_C = B_C ⟨ut C, w⟩`, at a number `t` and a vector `w`. Here `M` is the
mean matrix, `u^C` and `v^C` are the vectors `u C` and `v C` given for the class `C`, as `ut C` is,
and `B_C` is the class constant of `u C` and `v C`. The clauses are:

* `zero`: `K k` vanishes at every rule whose critical height is not `k + 1`;
* `base`: the value of `K 0` on a critical class of height one;
* `step`: `K (k + 1) = √(⟨u^C, M K k⟩ / B_C) v^C` on a critical class `C` of height `k + 2`;
* `harmonic`: `K k = M K k` at a rule of critical height `k + 1` in no critical class. -/
structure SolvesTransformRecursion (F : MonotonePolySystem V) (u v ut : Set V → V → ℝ) (t : ℝ)
    (w : V → ℝ) (K : ℕ → V → ℝ) : Prop where
  zero : ∀ k R, ruleHeight F.meanMatrix R ≠ k + 1 → K k R = 0
  base : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
    ∀ R ∈ C, K 0 R = t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
      (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))) *
        (v C R / classConstant F (u C) (v C))
  step : ∀ k C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 2) →
    ∀ R ∈ C, K (k + 1) R =
      Real.sqrt (u C ⬝ᵥ (F.meanMatrix *ᵥ K k) / classConstant F (u C) (v C)) * v C R
  harmonic : ∀ k R, ruleHeight F.meanMatrix R = k + 1 →
    (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ K k) R = K k R

/-- **One critical height, uniqueness**: at spectral radius at most one, two vectors that vanish off
the critical height `k + 1`, are fixed by the mean matrix at its rules in no critical class, and
agree on the critical classes of height `k + 1`, are equal. -/
theorem eq_of_eq_on_classes (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) {k : ℕ}
    {a b : V → ℝ} (ha0 : ∀ R, ruleHeight F.meanMatrix R ≠ k + 1 → a R = 0)
    (hb0 : ∀ R, ruleHeight F.meanMatrix R ≠ k + 1 → b R = 0)
    (ha : ∀ R, ruleHeight F.meanMatrix R = k + 1 →
      (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ a) R = a R)
    (hb : ∀ R, ruleHeight F.meanMatrix R = k + 1 →
      (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ b) R = b R)
    (hab : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 1) →
      ∀ R ∈ C, a R = b R) : a = b := by
  refine eq_of_mulVec_apply_eq hrad (N := {R | ruleHeight F.meanMatrix R = k + 1 ∧
    ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C}) (fun C hC c hc hcN => hcN.2 C hC hc)
    (fun R hR => ha R hR.1 hR.2) (fun R hR => hb R hR.1 hR.2) fun S hS => ?_
  by_cases hS1 : ruleHeight F.meanMatrix S = k + 1
  · obtain ⟨C, hC, hSC⟩ : ∃ C, IsCriticalClass F.meanMatrix C ∧ S ∈ C := by
      by_contra hno
      exact hS ⟨hS1, fun C hC hSC => hno ⟨C, hC, hSC⟩⟩
    exact hab C hC (fun c hc => (ruleHeight_eq_of_mem F.meanMatrix_nonneg hC hc hSC).trans hS1)
      S hSC
  · rw [ha0 S hS1, hb0 S hS1]

/-- **One critical height, existence**: at spectral radius at most one, for prescribed values `g C`
on the critical classes of height `k + 1` there is a vector with these values that vanishes off the
critical height `k + 1` and is fixed by the mean matrix at the rules of that height in no critical
class. -/
theorem exists_eq_on_classes (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) (k : ℕ)
    (g : Set V → V → ℝ) : ∃ a : V → ℝ, (∀ R, ruleHeight F.meanMatrix R ≠ k + 1 → a R = 0) ∧
      (∀ R, ruleHeight F.meanMatrix R = k + 1 →
        (∀ C, IsCriticalClass F.meanMatrix C → R ∉ C) → (F.meanMatrix *ᵥ a) R = a R) ∧
      ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = k + 1) →
        ∀ R ∈ C, a R = g C R := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : Set V, N = {R | ruleHeight F.meanMatrix R = k + 1 ∧
    ∀ C, IsCriticalClass F.meanMatrix C → R ∉ C} := ⟨_, rfl⟩
  have hNC : ∀ C, IsCriticalClass F.meanMatrix C → ∀ c ∈ C, c ∉ N := fun C hC c hc hcN => by
    rw [hN] at hcN
    exact hcN.2 C hC hc
  -- the equations are a linear map of the vector, injective by uniqueness, hence onto
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun a R => if R ∈ N then (F.meanMatrix *ᵥ a) R - a R else a R
      map_add' := fun a b => by
        funext R
        by_cases hR : R ∈ N
        · simp only [if_pos hR, Matrix.mulVec_add, Pi.add_apply]
          ring
        · simp only [if_neg hR, Pi.add_apply]
      map_smul' := fun c a => by
        funext R
        by_cases hR : R ∈ N
        · simp only [if_pos hR, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [if_neg hR, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hT : ∀ a R, T a R = if R ∈ N then (F.meanMatrix *ᵥ a) R - a R else a R := fun _ _ => rfl
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    refine eq_of_mulVec_apply_eq hrad hNC (b' := 0) (fun R hR => ?_) (fun R _ => by simp)
      fun S hS => ?_
    · have h := congrFun ha R
      rw [hT, if_pos hR] at h
      exact sub_eq_zero.1 h
    · have h := congrFun ha S
      rwa [hT, if_neg hS] at h
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hinj fun R =>
    if h : ruleHeight F.meanMatrix R = k + 1 ∧ ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C then
      g h.2.choose R else 0
  refine ⟨a, fun R hR => ?_, fun R hR hoff => ?_, fun C hC h1 R hR => ?_⟩
  · have h := congrFun ha R
    rwa [hT, if_neg (by rw [hN]; exact fun h => hR h.1), dif_neg fun h => hR h.1] at h
  · have h := congrFun ha R
    rw [hT, if_pos (by rw [hN]; exact ⟨hR, hoff⟩),
      dif_neg fun h => hoff _ h.2.choose_spec.1 h.2.choose_spec.2] at h
    exact sub_eq_zero.1 h
  · have hex : ∃ C, IsCriticalClass F.meanMatrix C ∧ R ∈ C := ⟨C, hC, hR⟩
    have h := congrFun ha R
    rw [hT, if_neg (hNC C hC R hR), dif_pos ⟨h1 R hR, hex⟩] at h
    rw [h, IsClass.eq_of_mem hex.choose_spec.1.1 hC.1 hex.choose_spec.2 hR]

/-- Two solutions of the recursion are equal, at spectral radius at most one. -/
theorem SolvesTransformRecursion.unique
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    {u v ut : Set V → V → ℝ} {t : ℝ} {w : V → ℝ} {K K' : ℕ → V → ℝ}
    (h : SolvesTransformRecursion F u v ut t w K) (h' : SolvesTransformRecursion F u v ut t w K') :
    K = K' := by
  funext k
  induction k with
  | zero =>
    exact eq_of_eq_on_classes hrad (h.zero 0) (h'.zero 0) (h.harmonic 0) (h'.harmonic 0)
      fun C hC h1 R hR => by rw [h.base C hC h1 R hR, h'.base C hC h1 R hR]
  | succ k ih =>
    exact eq_of_eq_on_classes hrad (h.zero _) (h'.zero _) (h.harmonic _) (h'.harmonic _)
      fun C hC h1 R hR => by rw [h.step k C hC h1 R hR, h'.step k C hC h1 R hR, ih]

/-- **The recursion has exactly one solution**, at a system of spectral radius at most one, for
any families `u`, `v`, `ut` and any weighting; nothing is asked of the periods. -/
theorem existsUnique_solvesTransformRecursion
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1) (u v ut : Set V → V → ℝ) (t : ℝ)
    (w : V → ℝ) : ∃! K : ℕ → V → ℝ, SolvesTransformRecursion F u v ut t w K := by
  choose A hA0 hAh hAc using fun k g => exists_eq_on_classes (F := F) hrad k g
  let K : ℕ → V → ℝ := fun k => Nat.rec
    (A 0 fun C R => t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w)) /
      (1 + t * (classConstant F (u C) (v C) * (ut C ⬝ᵥ w))) *
        (v C R / classConstant F (u C) (v C)))
    (fun k a => A (k + 1) fun C R =>
      Real.sqrt (u C ⬝ᵥ (F.meanMatrix *ᵥ a) / classConstant F (u C) (v C)) * v C R) k
  have hK : SolvesTransformRecursion F u v ut t w K := by
    refine ⟨fun k => ?_, fun C hC h1 R hR => hAc 0 _ C hC h1 R hR,
      fun k C hC h1 R hR => hAc (k + 1) _ C hC h1 R hR, fun k => ?_⟩
    · cases k with
      | zero => exact hA0 0 _
      | succ k => exact hA0 (k + 1) _
    · cases k with
      | zero => exact hAh 0 _
      | succ k => exact hAh (k + 1) _
  exact ⟨K, hK, fun K' hK' => hK'.unique hrad hK⟩

/-- The recursion reads the families `u`, `v`, `ut` at the critical classes only. -/
theorem SolvesTransformRecursion.congr_perron {u v ut u' v' ut' : Set V → V → ℝ} {t : ℝ} {w : V → ℝ}
    {K : ℕ → V → ℝ} (h : SolvesTransformRecursion F u v ut t w K)
    (he : ∀ C, IsCriticalClass F.meanMatrix C → u' C = u C ∧ v' C = v C ∧ ut' C = ut C) :
    SolvesTransformRecursion F u' v' ut' t w K :=
  ⟨h.zero, fun C hC h1 R hR => by
      rw [(he C hC).1, (he C hC).2.1, (he C hC).2.2]
      exact h.base C hC h1 R hR,
    fun k C hC h1 R hR => by
      rw [(he C hC).1, (he C hC).2.1]
      exact h.step k C hC h1 R hR, h.harmonic⟩

/-! ### The recursion below a rule -/

/-- **The recursion reads downwards**: let `L` be a set of rules closed under references. A solution
of the recursion of the system, set to zero off `L`, solves the recursion of the system stopped
outside `L`, for any weighting that agrees with the first on `L`. Here `u C`, `v C` are Perron
vectors of every critical class `C` and `ut C` is a left entrance vector of every critical class of
height one. -/
theorem SolvesTransformRecursion.stopOutside {L : Set V} [DecidablePred (· ∈ L)]
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) {u v ut : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      IsEntranceLeft F C (u C) (ut C)) {t : ℝ} {w w' : V → ℝ} (hw : ∀ S ∈ L, w' S = w S)
    {K : ℕ → V → ℝ} (hK : SolvesTransformRecursion F u v ut t w K) :
    SolvesTransformRecursion (MonotonePolySystem.stopOutside F L) u v ut t w'
      fun k S => if S ∈ L then K k S else 0 := by
  have hht : ∀ R ∈ L, ruleHeight (MonotonePolySystem.stopOutside F L).meanMatrix R =
    ruleHeight F.meanMatrix R :=
    fun R hR => ruleHeight_stopOutside hL hR
  have hrow : ∀ (k : ℕ), ∀ R ∈ L,
      ((MonotonePolySystem.stopOutside F L).meanMatrix *ᵥ fun S => if S ∈ L then K k S else 0) R =
        (F.meanMatrix *ᵥ K k) R := fun k R hR => by
    refine Finset.sum_congr rfl fun S _ => ?_
    change (MonotonePolySystem.stopOutside F L).meanMatrix R S * (if S ∈ L then K k S else 0) =
      F.meanMatrix R S * K k S
    rw [meanMatrix_stopOutside_apply, if_pos hR]
    by_cases hRS : F.meanMatrix R S = 0
    · rw [hRS, zero_mul, zero_mul]
    · rw [if_pos (hL R hR S hRS)]
  have hB : ∀ C, IsCriticalClass F.meanMatrix C → C ⊆ L →
      classConstant (MonotonePolySystem.stopOutside F L) (u C) (v C) =
        classConstant F (u C) (v C) :=
    fun C hC hsub =>
      classConstant_stopOutside (fun S hS => ((huv C hC).2.1 S fun h => hS (hsub h)).1) (v C)
  refine ⟨fun k R hR => ?_, fun C hC h1 R hR => ?_, fun k C hC h1 R hR => ?_,
    fun k R hR hoff => ?_⟩
  · split_ifs with h
    · exact hK.zero k R (hht R h ▸ hR)
    · rfl
  · obtain ⟨hC', hsub⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC
    have h1' : ∀ c ∈ C, ruleHeight F.meanMatrix c = 1 := fun c hc =>
      (hht c (hsub hc)).symm.trans (h1 c hc)
    have hdot : ut C ⬝ᵥ w' = ut C ⬝ᵥ w := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ L
      · rw [hw S hS]
      · rw [(hut C hC' h1').2.2.2 S fun c hc hr => hS ?_, zero_mul, zero_mul]
        obtain ⟨m, -, hm⟩ := hr
        exact mem_of_meanMatrix_pow_pos_of_closed F hL m c (hsub hc) S hm
    change (if R ∈ L then K 0 R else 0) = _
    rw [if_pos (hsub hR), hB C hC' hsub, hdot]
    exact hK.base C hC' h1' R hR
  · obtain ⟨hC', hsub⟩ := (isCriticalClass_stopOutside_iff F hL).1 hC
    have hdot : u C ⬝ᵥ
      ((MonotonePolySystem.stopOutside F L).meanMatrix *ᵥ fun S => if S ∈ L then K k S else 0) =
        u C ⬝ᵥ (F.meanMatrix *ᵥ K k) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hS : S ∈ C
      · rw [hrow k S (hsub hS)]
      · rw [((huv C hC').2.1 S hS).1, zero_mul, zero_mul]
    change (if R ∈ L then K (k + 1) R else 0) = _
    rw [if_pos (hsub hR), hB C hC' hsub, hdot]
    exact hK.step k C hC' (fun c hc => (hht c (hsub hc)).symm.trans (h1 c hc)) R hR
  · obtain ⟨C, -, c, -, hr⟩ :=
      (one_le_ruleHeight_iff (MonotonePolySystem.stopOutside F L).meanMatrix_nonneg).1
      (hR ▸ Nat.succ_le_succ (Nat.zero_le k) :
        1 ≤ ruleHeight (MonotonePolySystem.stopOutside F L).meanMatrix R)
    have hRL := ((reachable_stopOutside_iff F hL).1 hr).1
    rw [hrow k R hRL, if_pos hRL]
    refine hK.harmonic k R (hht R hRL ▸ hR) fun C hC hRC => hoff C ?_ hRC
    refine (isCriticalClass_stopOutside_iff F hL).2 ⟨hC, fun c hc => ?_⟩
    obtain ⟨m, -, hm⟩ := hC.1.connected R hRC c hc
    exact mem_of_meanMatrix_pow_pos_of_closed F hL m R hRL c hm

/-! ### The transform limit solves the recursion -/

open scoped Classical in
/-- **Combinations of right entrance vectors.** Let the hypotheses of the depth tail
(`ReducibleCritical`: probabilistic, of spectral radius one, no critical class reaching another, on
every critical class a production with two references into the class) hold for the system of the
rules of critical height at most one, `vt C` be the right entrance vector there of each of its
critical classes `C`, equal to `v C` on `C`, and `a C` numbers. The vector `Σ_C a_C ṽ^C` vanishes at
every rule whose critical height is not one, is `a_C v^C` on a critical class `C` of height one, and
is fixed by the mean matrix at every rule of critical height one. -/
theorem sum_smul_entranceRight (hb : ReducibleCritical (heightOneSystem F)) {v vt : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceRight (heightOneSystem F) C (v C) (vt C)) (a : Set V → ℝ) :
    (∀ R, ruleHeight F.meanMatrix R ≠ 1 →
      (∑ C ∈ criticalClasses (heightOneSystem F), a C • vt C) R = 0) ∧
    (∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) → ∀ R ∈ C,
      (∑ C ∈ criticalClasses (heightOneSystem F), a C • vt C) R = a C * v C R) ∧
    ∀ R, ruleHeight F.meanMatrix R = 1 →
      (F.meanMatrix *ᵥ ∑ C ∈ criticalClasses (heightOneSystem F), a C • vt C) R =
        (∑ C ∈ criticalClasses (heightOneSystem F), a C • vt C) R := by
  have hM := F.meanMatrix_nonneg
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hmem : ∀ C, C ∈ criticalClasses (heightOneSystem F) ↔
      IsCriticalClass (heightOneSystem F).meanMatrix C := fun C => by simp [criticalClasses]
  refine ⟨fun R hR => ?_, fun C hC h1 R hR => ?_, fun R hR => ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun C hC => ?_
    rw [Pi.smul_apply, (hvt C ((hmem C).1 hC)).2.2.2 R fun c hc hr => hR ?_, smul_zero]
    obtain ⟨hRL, hr'⟩ := (reachable_stopOutside_iff F hL).1 hr
    exact le_antisymm hRL
      ((one_le_ruleHeight_iff hM).2
        ⟨C, ((isCriticalClass_stopOutside_iff F hL).1 ((hmem C).1 hC)).1, c, hc, hr'⟩)
  · have hCb : IsCriticalClass (heightOneSystem F).meanMatrix C :=
      (isCriticalClass_stopOutside_iff F hL).2 ⟨hC, fun c hc => (h1 c hc).le⟩
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem C ((hmem C).2 hCb) fun C' hC' hne => by
      rw [Pi.smul_apply, (hvt C' ((hmem C').1 hC')).2.2.2 R fun c hc =>
        hb.noCriticalReach C C' hCb ((hmem C').1 hC') hne.symm R hR c hc, smul_zero]]
    rw [Pi.smul_apply, (hvt C hCb).2.2.1 R hR, smul_eq_mul]
  · obtain ⟨b, hbdef⟩ : ∃ b, b = ∑ C ∈ criticalClasses (heightOneSystem F), a C • vt C := ⟨_, rfl⟩
    have hfix : (heightOneSystem F).meanMatrix *ᵥ b = b := by
      rw [hbdef, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [Matrix.mulVec_smul, (hvt C ((hmem C).1 hC)).2.1]
    rw [← hbdef, ← congrFun hfix R]
    refine Finset.sum_congr rfl fun S _ => ?_
    change F.meanMatrix R S * b S = (heightOneSystem F).meanMatrix R S * b S
    rw [meanMatrix_stopOutside_apply,
      if_pos (show R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} from hR.le)]

open scoped Classical in
/-- **The vectors that the recursion reads exist**: at a probabilistic system of spectral radius
at most one, with a production with two references into the class on every critical class, there
are Perron vectors for every critical class and a left entrance vector for every critical class
of height one. -/
theorem exists_perron_entranceLeft_vectors (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) :
    ∃ u v ut : Set V → V → ℝ,
      (∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) ∧
      ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
        IsEntranceLeft F C (u C) (ut C) := by
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  have h : ∀ C : Set V, ∃ x : V → ℝ, IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) → IsEntranceLeft F C (u C) x := fun C => by
    by_cases hC : IsCriticalClass F.meanMatrix C ∧ ∀ c ∈ C, ruleHeight F.meanMatrix c = 1
    · obtain ⟨x, hx⟩ := exists_isEntranceLeft_of_ruleHeight_le_one hF hrad hBR hC.1
        (fun c hc => (hC.2 c hc).le) (huv C hC.1)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hC⟩
  choose ut hut using h
  exact ⟨u, v, ut, huv, hut⟩

open scoped Classical in
/-- **The limits of the scaled iterates solve the recursion.** At a probabilistic system of spectral
radius at most one, with a critical class and a production with two references into the class on
every critical class, the transform limit of the start `exp(-t w / n)` solves the recursion written
with Perron vectors `u C`, `v C` of the critical classes and left entrance vectors `ut C` of those
of height one. -/
theorem IsTransformLimit.solvesTransformRecursion (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀) {u v ut : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      IsEntranceLeft F C (u C) (ut C)) {t : ℝ} {w : V → ℝ} {K : ℕ → V → ℝ}
    (hK : IsTransformLimit F t w K) : SolvesTransformRecursion F u v ut t w K := by
  have hM := F.meanMatrix_nonneg
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  obtain ⟨C₁, hC₁, h₁⟩ := IsCriticalClass.exists_forall_ruleHeight_le_one F hC₀
  have hb := reducibleCritical_heightOneSystem F hF hrad hBR hC₁ h₁
  have hcl : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C ↔
      IsCriticalClass F.meanMatrix C ∧ C ⊆ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun C =>
    isCriticalClass_stopOutside_iff F hL
  have huvb : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsClassPerronPair (heightOneSystem F).meanMatrix C (u C) (v C) := fun C hC =>
    (isClassPerronPair_stopOutside_iff ((hcl C).1 hC).2).2 (huv C ((hcl C).1 hC).1)
  have hutb : ∀ C, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceLeft (heightOneSystem F) C (u C) (ut C) := fun C hC =>
    (isEntranceLeft_stopOutside_iff hL ((hcl C).1 hC).2).2 (hut C ((hcl C).1 hC).1 fun c hc =>
      le_antisymm (((hcl C).1 hC).2 hc) ((one_le_ruleHeight_iff hM).2 ⟨C, ((hcl C).1 hC).1, c, hc,
        ((hcl C).1 hC).1.1.connected c hc c hc⟩))
  obtain ⟨-, κ, hκ, -⟩ := exists_isDepthTailVector hb huvb
  have h1 : ∀ C : Set V, ∃ x : V → ℝ, IsCriticalClass (heightOneSystem F).meanMatrix C →
      IsEntranceRight (heightOneSystem F) C (v C) x := fun C => by
    by_cases hC : IsCriticalClass (heightOneSystem F).meanMatrix C
    · obtain ⟨x, hx⟩ := exists_isEntranceRight hb hC (huvb C hC)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose vt hvt using h1
  obtain ⟨hz, hc, hh⟩ := sum_smul_entranceRight hb hvt fun C =>
    (classConstant (heightOneSystem F) (u C) (v C))⁻¹ *
      (t * classMixMean (heightOneSystem F) u v ut w C /
        (1 + t * classMixMean (heightOneSystem F) u v ut w C))
  -- the first vector is the combination of the entrance vectors
  have hKb : K 0 = ∑ C ∈ criticalClasses (heightOneSystem F),
      ((classConstant (heightOneSystem F) (u C) (v C))⁻¹ *
        (t * classMixMean (heightOneSystem F) u v ut w C /
          (1 + t * classMixMean (heightOneSystem F) u v ut w C))) • vt C := funext fun S => by
    by_cases hS : ruleHeight F.meanMatrix S ≤ 1
    · exact hK.bottom u v κ vt ut huvb hκ hvt hutb S hS
    · rw [hK.zero_above 0 S (by omega), hz S (by omega)]
  refine ⟨fun k R hR => ?_, fun C hC h1 R hR => ?_, fun k C hC h2 R hR => ?_, fun k R hR hoff => ?_⟩
  · rcases k with _ | k
    · rw [hKb]
      exact hz R hR
    · rcases Nat.lt_or_ge (ruleHeight F.meanMatrix R) (k + 2) with h | h
      · exact hK.zero_below k R (by omega)
      · exact hK.zero_above (k + 1) R (by omega)
  · have hB : classConstant (heightOneSystem F) (u C) (v C) = classConstant F (u C) (v C) :=
      classConstant_stopOutside
        (fun S hS => ((huv C hC).2.1 S fun h => hS (h1 S h).le).1) (v C)
    rw [hKb, hc C hC h1 R hR, classMixMean, hB]
    ring
  · exact hK.crit k C (u C) (v C) hC
      (IsClassPerronPair.isBranchingPerronPair hC (hBR C hC) (huv C hC))
      (fun c hc => ⟨(h2 c hc).ge, (h2 c hc).le⟩) R hR
  · rcases k with _ | k
    · rw [hKb]
      exact hh R hR
    · exact hK.harmonic k R hR.le hoff

open scoped Classical in
/-- **The transform limit below a rule is read from the solution on the whole system.** `L` is a set
of rules closed under references that holds a critical class, `K` the solution of the recursion of
the system for `w`, `K'` the transform limit of the system stopped outside `L` for a weighting that
agrees with `w` on `L`. Then `K' = K` at the rules of `L`. Here the system is probabilistic, of
spectral radius at most one, with a production with two references into the class on every critical
class; `u C`, `v C` are Perron vectors of the critical classes and `ut C` left entrance vectors of
those of height one. -/
theorem IsTransformLimit.eq_of_solvesTransformRecursion (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {L : Set V}
    (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀) (hC₀L : C₀ ⊆ L) {u v ut : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      IsEntranceLeft F C (u C) (ut C)) {t : ℝ} {w w' : V → ℝ} (hw : ∀ S ∈ L, w' S = w S)
    {K K' : ℕ → V → ℝ} (hK : SolvesTransformRecursion F u v ut t w K)
    (hK' : IsTransformLimit (stopOutside F L) t w' K') (k : ℕ) {S : V} (hS : S ∈ L) :
    K' k S = K k S := by
  have hcl : ∀ C, IsCriticalClass (stopOutside F L).meanMatrix C ↔
      IsCriticalClass F.meanMatrix C ∧ C ⊆ L := fun C => isCriticalClass_stopOutside_iff F hL
  have hrad' : spectralRadius ℂ ((stopOutside F L).meanMatrix.map Complex.ofReal) ≤ 1 := by
    have : Nonempty V := ⟨S⟩
    rw [meanMatrix_stopOutside_eq_blockOn F hL]
    exact (Matrix.spectralRadius_blockOn_le F.meanMatrix_nonneg L).trans hrad
  have hBR' : ∀ C, IsCriticalClass (stopOutside F L).meanMatrix C → ∃ R ∈ C, ∃ k,
      0 < (stopOutside F L).coeff R k ∧
        2 ≤ ∑ S, if S ∈ C then (stopOutside F L).exponent R k S else 0 := fun C hC => by
    obtain ⟨hC', hsub⟩ := (hcl C).1 hC
    obtain ⟨R, hR, k, hk, h2⟩ := hBR C hC'
    refine ⟨R, hR, k, hk, ?_⟩
    have e : ∀ S, (stopOutside F L).exponent R k S = F.exponent R k S := fun S =>
      if_pos (hsub hR)
    simp only [e]
    exact h2
  have h1 := solvesTransformRecursion (isProbabilistic_stopOutside F L hF) hrad' hBR'
    ((hcl C₀).2 ⟨hC₀, hC₀L⟩)
    (fun C hC => (isClassPerronPair_stopOutside_iff ((hcl C).1 hC).2).2 (huv C ((hcl C).1 hC).1))
    (fun C hC h1 => (isEntranceLeft_stopOutside_iff hL ((hcl C).1 hC).2).2
      (hut C ((hcl C).1 hC).1 fun c hc =>
        (ruleHeight_stopOutside hL (((hcl C).1 hC).2 hc)).symm.trans (h1 c hc))) hK'
  rw [h1.unique hrad' (hK.stopOutside hL huv hut hw)]
  exact if_pos hS

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The recursion has exactly one solution on a grammar**, at a proper law whose derivations
all finish. -/
theorem existsUnique_solvesTransformRecursion {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (u v ut : Set V → V → ℝ) (t : ℝ)
    (w : V → ℝ) :
    ∃! K : ℕ → V → ℝ, SolvesTransformRecursion (G.offspringSystem Q hQ.1) u v ut t w K :=
  DepthTail.existsUnique_solvesTransformRecursion
    (radius_le_one_and_branching_of_finish Q hQ hcons).1 u v ut t w

/-- **The recursion has exactly one solution on the unrolled system of a grammar**, at a proper
law whose derivations all finish, for every modulus `H ≥ 1`, a multiple of the periods or not. -/
theorem existsUnique_solvesTransformRecursion_depthUnrolledMod {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (H : ℕ) [NeZero H]
    (u v ut : Set (V × ZMod H) → V × ZMod H → ℝ) (t : ℝ) (w : V × ZMod H → ℝ) :
    ∃! K : ℕ → V × ZMod H → ℝ,
      SolvesTransformRecursion (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v ut t w K :=
  DepthTail.existsUnique_solvesTransformRecursion
    (spectralRadius_depthUnrolledMod_le H (radius_le_one_and_branching_of_finish Q hQ hcons).1) u v
      ut t w

open scoped Classical in
/-- **The limit law of a conditioned generation along residue classes, its transform by recursion.**
`Q` is a proper law whose derivations all finish; `R` is a rule of critical height `k + 1` and `κ`
the tail vector at that height; `H ≥ 1` is a common multiple of the periods of the critical classes
of height one that `R` reaches. Along `n ≡ r` modulo `H`, the law of `gen_n / n` given a node at
depth `n` converges weakly to a probability law on the orthant. Its transform at `t w`, `w ≥ 0`,
`t ≥ 0`, is `1 - K k (R, 0) / κ_R`, `K` the solution of the recursion of the unrolled system for the
vector that reads `w` at `r` (`existsUnique_solvesTransformRecursion_depthUnrolledMod`). Here `u C`,
`v C` are Perron vectors of the critical classes of the unrolled system and `ut C` left entrance
vectors of those of height one. -/
theorem exists_tendsto_law_transformRecursion_residue {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ c ∈ C, ruleHeight (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix c = 1) →
      IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∀ K : ℕ → V × ZMod H → ℝ,
          SolvesTransformRecursion (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v ut t
            (readAtResidue (G.offspringSystem Q hQ.1) H w r) K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k (R, 0) / κ R := by
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨F, hFdef⟩ : ∃ F, F = G.offspringSystem Q hQ.1 := ⟨_, rfl⟩
  choose ν hν μ₀ hlim hμ₀ using fun r : ZMod H =>
    exists_tendsto_law_derivCensus_div_residue hQ hcons hκ hR H hH r
  have e : ∀ r, ν r = ν 0 := fun r => funext fun n => Subtype.ext ((hν r n).trans (hν 0 n).symm)
  refine ⟨ν 0, hν 0, fun r => ⟨μ₀ r, e r ▸ hlim r, fun w hw t ht K hK => ?_⟩⟩
  obtain ⟨K', hK', hint⟩ := (hμ₀ r w hw t ht).1
  rw [hint]
  have hR1 : 1 ≤ ruleHeight (G.offspringSystem Q hQ.1).meanMatrix R :=
    (Nat.succ_le_succ (Nat.zero_le k)).trans hR.ge
  rw [← hFdef] at hF hrad hBR huv hut hK hK' hR1
  -- the rules reached from the root, unrolled by depth
  have hL := mem_reachFinset_of_meanMatrix_ne_zero F R
  have hLc : ∀ p ∈ {p : V × ZMod H | p.1 ∈ (F.meanMatrix.reachFinset R : Set V)}, ∀ q,
      (depthUnrolledMod F H).meanMatrix p q ≠ 0 →
        q ∈ {p : V × ZMod H | p.1 ∈ (F.meanMatrix.reachFinset R : Set V)} := by
    rintro ⟨S, i⟩ hS ⟨T, j⟩ hST
    rw [meanMatrix_depthUnrolledMod_apply] at hST
    exact hL S hS T (ite_ne_right_iff.1 hST).2
  obtain ⟨C₀, hC₀, c, hc, hRc⟩ := (one_le_ruleHeight_iff F.meanMatrix_nonneg).1 hR1
  obtain ⟨Ct, hCt, -, hCtC⟩ := IsCriticalClass.exists_depthUnrolledMod H hC₀ hc 0
  have hsub := (subset_reachFinset_iff hC₀ R).2 ⟨c, hc, hRc⟩
  have hweight : ∀ p ∈ {p : V × ZMod H | p.1 ∈ (F.meanMatrix.reachFinset R : Set V)},
      readAtResidue (reachedSystem F R) H w r p = readAtResidue F H w r p := fun p hp =>
    Finset.sum_congr rfl fun S _ =>
      congrArg (· * w S) (meanMatrix_stopOutside_pow_apply F hL _ p.1 hp S)
  rw [depthUnrolledMod_stopOutside] at hK'
  rw [IsTransformLimit.eq_of_solvesTransformRecursion (isProbabilistic_depthUnrolledMod H hF)
    (spectralRadius_depthUnrolledMod_le H hrad)
    (branching_depthUnrolledMod H hBR) hLc hCt (fun p hp => hsub (hCtC p hp)) huv hut hweight hK hK'
      k
    (S := (R, 0)) (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]

open scoped Classical in
/-- **The limit law of a conditioned generation along all `n`, its transform by recursion.** `Q` is
a proper law whose derivations all finish; `R` is a rule of critical height `k + 1`, `κ` the tail
vector at that height, and the critical classes of height one that `R` reaches are aperiodic. The
law of `gen_n / n` given a node at depth `n` converges weakly to a probability law on the orthant.
Its transform at `t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k R / κ_R`, `K` the solution of the recursion
(`existsUnique_solvesTransformRecursion`). Here `u C`, `v C` are Perron vectors of the critical
classes and `ut C` left entrance vectors of those of height one. -/
theorem exists_tendsto_law_transformRecursion {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1)
    (hper : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ c₀ : C,
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {u v ut : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0), Tendsto ν atTop (𝓝 μ₀) ∧
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → ∀ K : ℕ → V → ℝ,
          SolvesTransformRecursion (G.offspringSystem Q hQ.1) u v ut t w K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k R / κ R := by
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨ν, hν, μ₀, hlim, hμ₀⟩ := exists_tendsto_law_derivCensus_div hQ hcons hκ hR hper
  refine ⟨ν, hν, μ₀, hlim, fun w hw t ht K hK => ?_⟩
  obtain ⟨K', hK', hint⟩ := (hμ₀ w hw t ht).1
  rw [hint]
  have hL := mem_reachFinset_of_meanMatrix_ne_zero (G.offspringSystem Q hQ.1) R
  obtain ⟨C₀, hC₀, hr⟩ := (one_le_ruleHeight_iff (G.offspringSystem Q hQ.1).meanMatrix_nonneg).1
    ((Nat.succ_le_succ (Nat.zero_le k)).trans hR.ge)
  rw [IsTransformLimit.eq_of_solvesTransformRecursion hF hrad hBR hL hC₀
    ((subset_reachFinset_iff hC₀ R).2 hr) huv hut (fun _ _ => rfl) hK hK' k
    (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]

end PricedGrammars.Skeleton
