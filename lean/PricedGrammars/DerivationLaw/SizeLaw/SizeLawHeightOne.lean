/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CriticalSizeSeries
public import PricedGrammars.DerivationLaw.SizeLaw.CriticalHeights
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.Census.SizeTailReducible
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses -- shake: keep (example)
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawIrreducible -- shake: keep (example)

/-!
# The size constant when no critical class reaches another

At a proper law `Q` with `ρ(M_Q) ≤ 1` and every critical class of `M_Q` branching inside itself,
every rule finishes with probability one. Where no critical class reaches another, every critical
height is at most one; where every rule finishes with probability one as well, the size constant of
a rule of height one has a closed form in the entrance vectors `ũ^C`, `ṽ^C` of the critical classes:
`c_R = Σ_C ṽ^C_R √(Σ_T ũ^C_T / B_C)`.

## Main results

At a proper law `Q`; the last four where no critical class reaches another, the last three of them
where every rule finishes with probability one too.

* `PricedGrammars.Skeleton.extinctionVector_eq_one_of_forall_branching` — `ρ(M_Q) ≤ 1` and every
  critical class branching inside itself make every rule finish with probability one.
* `PricedGrammars.Skeleton.criticalHeight_le_one_of_forall_not_reachable`,
  `PricedGrammars.Skeleton.criticalHeight_eq_one_iff_of_forall_not_reachable` — every critical
  height is at most one, and the rules of height one are those that lie in or reach a critical
  class.
* `PricedGrammars.Skeleton.sizeConstant_eq_sizeAmplitude` — the size constant of a rule of height
  one is `PricedGrammars.DepthTail.sizeAmplitude`.
* `PricedGrammars.Skeleton.sizeConstant_div_Gamma_eq_sizeAmplitude_div_sqrt_pi` — the constant of
  the size tail in the same closed form.

An example derives the statement of `PricedGrammars.Skeleton.reducibleSizeLaw`, one critical class
and two consecutive sizes, from the size law with any number of critical classes.

## Modeling decisions

* The entrance vectors are arguments, one pair for every critical class; where every rule finishes
  with probability one, `ρ(M_Q) = 1` and no critical class reaches another, they exist
  (`PricedGrammars.Skeleton.exists_perronPairs_and_entranceVectors`).
* The closed form is proved for a system that finishes, from the uniqueness of the solution of the
  recursion (`PricedGrammars.DepthTail.IsSizeConstant.eq_sizeAmplitude`), and read at the offspring
  system of `Q`.

## Scope

* At a rule that reaches no critical class the size constant is not `sizeAmplitude`, which is `0`
  there.
* The closed form is stated only where every rule finishes with probability one and no critical
  class reaches another.

## Tags

size law, critical class, entrance vector, size constant, reducible grammar
-/

@[expose] public section

open Asymptotics Filter Matrix PricedGrammars.DepthTail
open scoped Topology

noncomputable section

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {F : MonotonePolySystem V}
  (hnc : ∀ C C', IsCriticalClass F.meanMatrix C → IsCriticalClass F.meanMatrix C' → C ≠ C' →
    ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable F.meanMatrix c c')
  {u v ut vt : Set V → V → ℝ}

/-- With `vt C` the right entrance vector of each critical class `C`, the size amplitude is fixed by
the mean matrix. -/
theorem meanMatrix_mulVec_sizeAmplitude
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) :
    F.meanMatrix *ᵥ sizeAmplitude F u v ut vt = sizeAmplitude F u v ut vt := by
  rw [sizeAmplitude, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  rw [Matrix.mulVec_smul, (hvt C (mem_criticalClasses.1 hC)).2.1]

/-- With `vt C` the right entrance vector of each critical class `C`, the size amplitude vanishes at
the rules of height zero. -/
theorem sizeAmplitude_eq_zero_of_ruleHeight_eq_zero
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {R : V}
    (hR : ruleHeight F.meanMatrix R = 0) : sizeAmplitude F u v ut vt R = 0 := by
  rw [sizeAmplitude, Finset.sum_apply]
  refine Finset.sum_eq_zero fun C hC => ?_
  have hC' := mem_criticalClasses.1 hC
  rw [Pi.smul_apply, smul_eq_mul, (hvt C hC').2.2.2 R fun c hc h => ?_, mul_zero]
  have h1 := one_le_classHeight F.meanMatrix_nonneg hC'
  have h2 := classHeight_le_ruleHeight hC' (Or.inr ⟨c, hc, h⟩)
  omega

include hnc

/-- When no critical class reaches another, the size amplitude on a critical class `C` is
`√(Σ_T ũ^C_T / B_C) v^C`. Here `v^C` is the vector `v C`, `vt C` a right entrance vector of it at
each critical class `C`, `ũ^C` the vector `ut C`, any at all, and `B_C` the class constant at
`(u C, v C)`. -/
theorem sizeAmplitude_of_mem_of_forall_not_reachable
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {R : V} (hR : R ∈ C) :
    sizeAmplitude F u v ut vt R = √((∑ T, ut C T) / classConstant F (u C) (v C)) * v C R := by
  rw [sizeAmplitude, Finset.sum_apply, Finset.sum_eq_single C]
  · rw [Pi.smul_apply, smul_eq_mul, (hvt C hC).2.2.1 R hR]
  · intro C' hC' hne
    have hC'' := mem_criticalClasses.1 hC'
    rw [Pi.smul_apply, smul_eq_mul, (hvt C' hC'').2.2.2 R fun c hc =>
      hnc C C' hC hC'' hne.symm R hR c hc, mul_zero]
  · exact fun h => absurd (mem_criticalClasses.2 hC) h

/-- **The forcing of a class against its left entrance vector**: when no critical class reaches
another and `c` solves the recursion at height zero, `u^C · f = Σ_T ũ^C_T`. Here `u^C` is the left
vector of a Perron pair of the critical class `C`, `ũ^C` the left entrance vector of `u^C` and `f`
the forcing of the class at `c`. -/
theorem dotProduct_classForcing_eq_sum_entranceLeft {C : Set V}
    (hC : IsCriticalClass F.meanMatrix C) {p q pt : V → ℝ}
    (hpq : IsClassPerronPair F.meanMatrix C p q) (hpt : IsEntranceLeft F C p pt) {c : V → ℝ}
    (hc : ∀ R, ruleHeight F.meanMatrix R = 0 →
      c R = 1 + ∑ S, if ruleHeight F.meanMatrix S = 0 then F.meanMatrix R S * c S else 0) :
    p ⬝ᵥ classForcing F C c = ∑ T, pt T := by
  classical
  have hM := F.meanMatrix_nonneg
  set c₀ : V → ℝ := fun S => if ruleHeight F.meanMatrix S = 0 then c S else 0 with hc₀
  have hsum : ∀ T, (F.meanMatrix *ᵥ c₀) T =
      ∑ S, if ruleHeight F.meanMatrix S = 0 then F.meanMatrix T S * c S else 0 := fun T =>
    Finset.sum_congr rfl fun S _ => by simp only [hc₀, mul_ite, mul_zero]
  have hf : ∀ T, classForcing F C c T = 1 + (F.meanMatrix *ᵥ c₀) T := fun T => by
    rw [classForcing, classHeight_eq_one_of_forall_not_reachable hM hnc hC, if_pos rfl, hsum]
    congr 1
    refine Finset.sum_congr rfl fun S _ => if_congr ⟨fun h => by omega, fun h => ⟨?_, by omega⟩⟩
      rfl rfl
    exact notMem_of_ruleHeight_eq_zero hM h hC
  have hpoint : ∀ T, p T * classForcing F C c T =
      pt T + (pt T * (F.meanMatrix *ᵥ c₀) T - pt T * c₀ T) := fun T => by
    rw [hf]
    by_cases hT : T ∈ C
    · have h0 : c₀ T = 0 := if_neg fun h => notMem_of_ruleHeight_eq_zero hM h hC hT
      rw [h0, hpt.2.2.1 T hT]
      ring
    · rw [(hpq.2.1 T hT).1]
      by_cases hr : ∃ x ∈ C, Matrix.Reachable F.meanMatrix x T
      · obtain ⟨x, hx, hr⟩ := hr
        have h0 := ruleHeight_eq_zero_of_reachable_of_notMem hM hnc hC hx hr hT
        have h1 : c₀ T = 1 + (F.meanMatrix *ᵥ c₀) T := by
          rw [hsum, ← hc T h0]
          exact if_pos h0
        rw [h1]
        ring
      · rw [hpt.2.2.2 T fun x hx h => hr ⟨x, hx, h⟩]
        ring
  have hfix : pt ⬝ᵥ (F.meanMatrix *ᵥ c₀) = pt ⬝ᵥ c₀ := by
    rw [Matrix.dotProduct_mulVec, hpt.2.1]
  calc p ⬝ᵥ classForcing F C c
      = ∑ T, (pt T + (pt T * (F.meanMatrix *ᵥ c₀) T - pt T * c₀ T)) :=
        Finset.sum_congr rfl fun T _ => hpoint T
    _ = ∑ T, pt T + (pt ⬝ᵥ (F.meanMatrix *ᵥ c₀) - pt ⬝ᵥ c₀) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rfl
    _ = ∑ T, pt T := by rw [hfix, sub_self, add_zero]

/-- When no critical class reaches another and `c` solves the recursion of the size constant, the
values of `c` at height zero and the size amplitude at the other rules together solve that recursion
too, at the Perron pairs `(u C, v C)` with the entrance vectors `ut C`, `vt C` of the critical
classes. -/
theorem isSizeConstant_ite_sizeAmplitude (huv : IsPerronFamily F.meanMatrix u v)
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {c : V → ℝ}
    (hc : IsSizeConstant F u v c) :
    IsSizeConstant F u v fun R =>
      if ruleHeight F.meanMatrix R = 0 then c R else sizeAmplitude F u v ut vt R := by
  have hM := F.meanMatrix_nonneg
  set x : V → ℝ := fun R =>
    if ruleHeight F.meanMatrix R = 0 then c R else sizeAmplitude F u v ut vt R with hx
  have hx0 : ∀ R, ruleHeight F.meanMatrix R = 0 → x R = c R := fun R h => if_pos h
  have hx1 : ∀ R, ruleHeight F.meanMatrix R ≠ 0 → x R = sizeAmplitude F u v ut vt R :=
    fun R h => if_neg h
  have hz : ∀ R, ruleHeight F.meanMatrix R = 0 →
      x R = 1 + ∑ S, if ruleHeight F.meanMatrix S = 0 then F.meanMatrix R S * x S else 0 := by
    intro R hR
    rw [hx0 R hR, hc.height_zero R hR]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [hx0 S hS]
    · rfl
  refine ⟨hz, fun C hC R hR => ?_, fun R hR _ => ?_⟩
  · rw [hx1 R fun h => notMem_of_ruleHeight_eq_zero hM h hC hR,
      sizeAmplitude_of_mem_of_forall_not_reachable hnc hvt hC hR,
      dotProduct_classForcing_eq_sum_entranceLeft hnc hC (huv C hC) (hut C hC) hz, mul_comm]
  · have h1 := ruleHeight_le_one_of_forall_not_reachable hM hnc
    rw [hx1 R (by omega), ← congrFun (meanMatrix_mulVec_sizeAmplitude hvt) R]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hS1 := h1 S
    have hR1 := h1 R
    split_ifs with hS
    · rw [hx1 S (by omega)]
    · beta_reduce
      rw [sizeAmplitude_eq_zero_of_ruleHeight_eq_zero hvt (by omega), mul_zero]

/-- **The size constant of a system that finishes, when no critical class reaches another**, is the
size amplitude at height one, both taken at the same Perron pairs `(u C, v C)`, with the entrance
vectors `ut C`, `vt C` of the critical classes. -/
theorem IsSizeConstant.eq_sizeAmplitude (hF : F.leastSolution = 1)
    (huv : IsPerronFamily F.meanMatrix u v)
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) {c : V → ℝ}
    (hc : IsSizeConstant F u v c) {R : V} (hR : ruleHeight F.meanMatrix R = 1) :
    c R = sizeAmplitude F u v ut vt R := by
  obtain ⟨c', -, -, huniq⟩ := exists_isSizeConstant hF huv
  have h := congrFun ((huniq c hc).trans
    (huniq _ (isSizeConstant_ite_sizeAmplitude hnc huv hut hvt hc)).symm) R
  rwa [if_neg (by omega)] at h

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}
  (hQ : G.IsProperLaw Q)
include hQ

section Branching

open scoped Classical in
/-- If `ρ(M_Q) ≤ 1` and every critical class branches inside itself, every rule finishes with
probability one. Here `Q` is a proper law. -/
theorem extinctionVector_eq_one_of_forall_branching
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) ≤ 1)
    (hbr : ∀ C, IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0) (R : V) : G.extinctionVector Q R = 1 := by
  rw [extinctionVector_eq_toReal_mass hQ,
    (forall_mass_rowsLaw_eq_one_iff_forall_branching hQ).2 ⟨hrad, hbr⟩, ENNReal.toReal_one]

end Branching

/-- Where no critical class reaches another, every critical height is at most one. Nothing is asked
of the finishing probabilities. Here `Q` is a proper law. -/
theorem criticalHeight_le_one_of_forall_not_reachable
    (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c') (R : V) :
    G.criticalHeight Q R ≤ 1 := by
  refine criticalHeight_le_iff.2 fun C hC _ => ?_
  by_contra h
  obtain ⟨C', hC', ⟨hne, c, hc, c', hc', hr⟩, -⟩ :=
    exists_classAbove_of_two_le (meanMatrix_nonneg_of_isProperLaw hQ) (C := C) (by omega)
  exact hnc C C' hC.1 hC' hne c hc c' hc' hr

variable (hfin : ∀ R, G.extinctionVector Q R = 1)
  (hnc : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
    C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
include hfin hnc

/-- Where every rule finishes with probability one and no critical class reaches another, the rules
of critical height one are those that lie in or reach a critical class. Here `Q` is a proper law. -/
theorem criticalHeight_eq_one_iff_of_forall_not_reachable (R : V) : G.criticalHeight Q R = 1 ↔
    ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧ ReachesClass (G.meanMatrix Q) R C := by
  rw [criticalHeight_eq_ruleHeight hQ hfin]
  exact ruleHeight_eq_one_iff_of_forall_not_reachable (meanMatrix_nonneg_of_isProperLaw hQ) hnc R

/-- **The size constant when no critical class reaches another.** Let every rule finish with
probability one, as it does when `ρ(M_Q) ≤ 1` and every critical class branches inside itself
(`PricedGrammars.Skeleton.extinctionVector_eq_one_of_forall_branching`), and let no critical class
reach another. With `(u C, v C)` a family of Perron pairs, one for every critical class `C`, and
`ut C`, `vt C` the entrance vectors of `C`, a rule `R` of critical height one has
`c_R = Σ_C vt^C_R √(Σ_T ut^C_T / B_C)`. Here `Q` is a proper law and `B_C` the class constant of
`C`. -/
theorem sizeConstant_eq_sizeAmplitude {u v ut vt : Set V → V → ℝ}
    (huv : IsPerronFamily (G.meanMatrix Q) u v)
    (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) {R : V}
    (hR : G.criticalHeight Q R = 1) :
    G.sizeConstant Q hQ R = sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R := by
  rw [criticalHeight_eq_ruleHeight hQ hfin] at hR
  exact (isSizeConstant_sizeConstant hQ hfin huv).eq_sizeAmplitude hnc
    (leastSolution_offspringSystem_eq_one hQ hfin) huv hut hvt hR

/-- **The constant of the size tail when no critical class reaches another.** Let every rule finish
with probability one. At a rule `R` of critical height `k ≥ 1` the constant `c_R / Γ(1 − 2^{−k})` is
`Σ_C vt^C_R √(Σ_T ut^C_T / (π B_C))`, with the family of Perron pairs and the entrance vectors of
`PricedGrammars.Skeleton.sizeConstant_eq_sizeAmplitude`. Here `Q` is a proper law and `c_R` the size
constant of `R`. -/
theorem sizeConstant_div_Gamma_eq_sizeAmplitude_div_sqrt_pi {u v ut vt : Set V → V → ℝ}
    (huv : IsPerronFamily (G.meanMatrix Q) u v)
    (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) {R : V}
    (hk : 1 ≤ G.criticalHeight Q R) :
    G.sizeConstant Q hQ R / Real.Gamma (1 - ((2 : ℝ) ^ G.criticalHeight Q R)⁻¹) =
      sizeAmplitude (G.offspringSystem Q hQ.1) u v ut vt R / √Real.pi := by
  have hR := le_antisymm (criticalHeight_le_one_of_forall_not_reachable hQ hnc R) hk
  rw [sizeConstant_eq_sizeAmplitude hQ hfin hnc huv hut hvt hR, hR,
    show (1 : ℝ) - (2 ^ 1)⁻¹ = 1 / 2 by norm_num, Real.Gamma_one_half_eq]

omit hfin hnc in
open scoped Classical in
/- **One critical class, with two consecutive sizes**: every rule that lies in or reaches `C` has
`Q_R(|τ| = n) ~ ṽ_R √(Σ ũ / (4π B_C)) n^{−3/2}`, and from every other rule the probability of `n`
nodes is at most `K rⁿ`, `r < 1`. The case of one critical class of the size law gives the
statement of `PricedGrammars.Skeleton.reducibleSizeLaw` again. -/
example
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C)
    (hone : ∀ C', IsCriticalClass (G.meanMatrix Q) C' → C' = C)
    (hbr : ∃ R ∈ C, ∃ p : G.Production R, 0 < Q R p ∧
      2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (hap : ∃ R ∈ C, ∃ n, n ∈ G.sizeSupport Q R ∧ n + 1 ∈ G.sizeSupport Q R)
    {u v ut vt : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut)
    (hvt : IsEntranceRight (G.offspringSystem Q hQ.1) C v vt) :
    (∀ R, (R ∈ C ∨ ∃ c ∈ C, Matrix.Reachable (G.meanMatrix Q) R c) →
      IsEquivalent atTop (fun n : ℕ => (G.strataSum Q R n 1).toReal)
        (fun n : ℕ => vt R * √((∑ T, ut T) /
          (4 * Real.pi * classConstant (G.offspringSystem Q hQ.1) u v)) *
            (n : ℝ) ^ (-(3 / 2 : ℝ)))) ∧
    ∀ R, (∀ c ∈ C, ¬ Matrix.Reachable (G.meanMatrix Q) R c) →
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∃ K : ℝ, ∀ n, (G.strataSum Q R n 1).toReal ≤ K * r ^ n := by
  have hfin := extinctionVector_eq_one_of_forall_branching hQ hrad.le fun C' hC' => by
    rw [hone C' hC']
    exact hbr
  have hnc : ∀ C₁ C₂, IsCriticalClass (G.meanMatrix Q) C₁ → IsCriticalClass (G.meanMatrix Q) C₂ →
      C₁ ≠ C₂ → ∀ c ∈ C₁, ∀ c' ∈ C₂, ¬ Matrix.Reachable (G.meanMatrix Q) c c' :=
    fun C₁ C₂ h₁ h₂ hne => absurd ((hone C₁ h₁).trans (hone C₂ h₂).symm) hne
  have hiff := criticalHeight_eq_one_iff_of_forall_not_reachable hQ hfin hnc
  refine ⟨fun R hR => ?_, fun R hR => ?_⟩
  · have hk : G.criticalHeight Q R = 1 := (hiff R).2 ⟨C, hC, hR⟩
    have h := isEquivalent_toReal_strataSum_of_sizePeriod_eq_one hQ hk.ge fun C' hC' _ _ S hS => by
      obtain ⟨d, -, hd⟩ := exists_sizePeriod_eq_of_isFinishingCriticalClass hQ hC'
      obtain ⟨T, hT, n, h1, h2⟩ := hap
      have h3 := (dvd_sizePeriod_iff _ _).1 dvd_rfl (n + 1) h2 n h1
      rw [Nat.cast_succ, add_sub_cancel_left] at h3
      rw [hd S hS, ← hd T (hone C' hC'.1 ▸ hT)]
      exact Nat.cast_eq_one.1 (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) h3)
    have hconst := sizeConstant_eq_sizeAmplitude hQ hfin hnc (u := fun _ => u) (v := fun _ => v)
      (ut := fun _ => ut) (vt := fun _ => vt) (fun C' hC' => hone C' hC' ▸ huv)
      (fun C' hC' => hone C' hC' ▸ hut) (fun C' hC' => hone C' hC' ▸ hvt) hk
    rw [sizeAmplitude_eq_of_forall_eq (F := G.offspringSystem Q hQ.1) hC hone, Pi.smul_apply,
      smul_eq_mul] at hconst
    rw [hk, Real.inv_two_div_Gamma_one_sub, hfin R, hconst] at h
    refine h.congr_right (.of_forall fun n => ?_)
    rw [← Real.sqrt_div_div_two_mul_sqrt_pi,
      show -(1 + ((2 : ℝ) ^ 1)⁻¹) = -(3 / 2 : ℝ) by norm_num]
    ring
  · obtain ⟨r, hr0, hr1, K, hK⟩ := exists_geometric_strataSum_of_criticalHeight_eq_zero hQ
    refine ⟨r, hr0.le, hr1, K, hK R ?_⟩
    have hle := criticalHeight_le_one_of_forall_not_reachable hQ hnc R
    have hne : G.criticalHeight Q R ≠ 1 := fun h => by
      obtain ⟨C', hC', hRC⟩ := (hiff R).1 h
      rw [hone C' hC'] at hRC
      exact hRC.elim (fun h => hR R h (hC.1.connected R h R h)) fun ⟨c, hc, h⟩ => hR c hc h
    omega

end PricedGrammars.Skeleton
