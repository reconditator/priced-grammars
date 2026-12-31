/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.Classical.PolynomialSystem.ReachedSystem
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
import PricedGrammars.Classical.PolynomialSystem.ClosedVariableSets
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitResidues

/-!
# The critical classes and critical heights of the system of the rules reached from a rule

The derivations from a rule `R` use only the rules that `R` reaches. This module shows that in the
system in which `R` and the rules it reaches keep their productions and every other rule stops,
nothing seen from `R` changes: the critical classes reached, the critical heights and the tail
vectors. A hypothesis on the critical classes of a system can then be asked of the classes reached
from `R` alone, which gives the limits at the exponential start at `R`.

## Main results

* `PricedGrammars.DepthTail.isCriticalClass_reachedSystem_iff` — the critical classes of the reached
  system are the critical classes of the system that `R` reaches.
* `PricedGrammars.DepthTail.ruleHeight_stopOutside` — cutting a system to a set of rules closed
  under references keeps the critical heights on the set.
* `PricedGrammars.DepthTail.exists_isTransformLimit_reachedSystem_depthUnrolledMod` — for a
  probabilistic system of spectral radius at most one, with a production with two references into
  the class on every critical class, at a rule `R` of positive critical height, when `H` is a
  multiple of the periods of the critical classes of height one reached from `R`: a transform limit
  of the reached system unrolled by depth modulo `H` exists and gives the limits of
  `(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_R)` along the residue classes of `n`.
* `PricedGrammars.DepthTail.exists_isTransformLimit_reachedSystem` — the same along the whole
  sequence, without unrolling, when these classes are aperiodic.

## Modeling decisions

* The set of the rules reached from `R` is `Matrix.reachFinset` of the mean matrix; it holds `R`.
* A rule outside the set keeps the coefficients of its productions and loses their references, so
  the system stays probabilistic (`stopOutside`).

## Scope

* Systems with finitely many rules. The limits are stated at the rule `R` only.

## Tags

critical branching, reachability, critical class, critical height
-/

@[expose] public section

open Filter MonotonePolySystem
open scoped Topology

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- A critical class lies among the rules reached from `R` exactly when `R` reaches one of its
rules. -/
theorem subset_reachFinset_iff {C : Set V} (hC : IsCriticalClass F.meanMatrix C) (R : V) :
    C ⊆ (F.meanMatrix.reachFinset R : Set V) ↔ ∃ c ∈ C, F.meanMatrix.Reachable R c := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hC.1.nonempty
    refine ⟨c, hc, ?_⟩
    have := h hc
    rw [Finset.mem_coe, Matrix.mem_reachFinset] at this
    exact this.elim (fun h => h ▸ hC.1.connected c hc c hc) id
  · rintro ⟨c, hc, hRc⟩ d hd
    rw [Finset.mem_coe, Matrix.mem_reachFinset]
    exact Or.inr (hRc.trans F.meanMatrix_nonneg (hC.1.connected c hc d hd))

/-- **The critical classes of the reached system** are the critical classes of the system that `R`
reaches. -/
theorem isCriticalClass_reachedSystem_iff {R : V} {C : Set V} :
    IsCriticalClass (reachedSystem F R).meanMatrix C ↔
      IsCriticalClass F.meanMatrix C ∧ ∃ c ∈ C, F.meanMatrix.Reachable R c := by
  rw [isCriticalClass_stopOutside_iff F (mem_reachFinset_of_meanMatrix_ne_zero F R)]
  exact and_congr_right fun hC => subset_reachFinset_iff hC R

/-- **Cutting keeps the critical heights**: on a set of rules closed under references, the critical
height in the system cut to the set is the critical height in the system. -/
theorem ruleHeight_stopOutside {L : Set V} (hL : ∀ R ∈ L, ∀ S, F.meanMatrix R S ≠ 0 → S ∈ L) {R : V}
    (hR : R ∈ L) : ruleHeight (stopOutside F L).meanMatrix R = ruleHeight F.meanMatrix R := by
  have hM := F.meanMatrix_nonneg
  have hM' := (stopOutside F L).meanMatrix_nonneg
  have hreach : ∀ {A B : V}, A ∈ L → F.meanMatrix.Reachable A B → B ∈ L := by
    rintro A B hA ⟨m, -, hm⟩
    exact mem_of_meanMatrix_pow_pos_of_closed F hL m A hA B hm
  have key : ∀ k, ∀ R ∈ L, k ≤ ruleHeight (stopOutside F L).meanMatrix R ↔
      k ≤ ruleHeight F.meanMatrix R := by
    intro k
    induction k with
    | zero => exact fun R _ => by simp
    | succ k ih =>
      intro R hR
      rw [add_one_le_ruleHeight_iff hM', add_one_le_ruleHeight_iff hM]
      constructor
      · rintro ⟨C, hC, c, hc, hRc, h⟩
        refine ⟨C, ((isCriticalClass_stopOutside_iff F hL).1 hC).1, c, hc,
          ((reachable_stopOutside_iff F hL).1 hRc).2, ?_⟩
        refine h.imp id fun ⟨S, hS, hcS, hk⟩ => ?_
        obtain ⟨hcL, hcS⟩ := (reachable_stopOutside_iff F hL).1 hcS
        exact ⟨S, hS, hcS, (ih S (hreach hcL hcS)).1 hk⟩
      · rintro ⟨C, hC, c, hc, hRc, h⟩
        have hcL := hreach hR hRc
        refine ⟨C, (isCriticalClass_stopOutside_iff F hL).2 ⟨hC, fun d hd =>
          hreach hcL (hC.1.connected c hc d hd)⟩, c, hc,
            (reachable_stopOutside_iff F hL).2 ⟨hR, hRc⟩, ?_⟩
        refine h.imp id fun ⟨S, hS, hcS, hk⟩ => ?_
        exact ⟨S, hS, (reachable_stopOutside_iff F hL).2 ⟨hcL, hcS⟩, (ih S (hreach hcL hcS)).2 hk⟩
  exact le_antisymm ((key _ R hR).1 le_rfl) ((key _ R hR).2 le_rfl)

/-- The critical height of a rule reached from `R` is the same in the reached system. -/
theorem ruleHeight_reachedSystem {R S : V} (hS : S ∈ (F.meanMatrix.reachFinset R : Set V)) :
    ruleHeight (reachedSystem F R).meanMatrix S = ruleHeight F.meanMatrix S :=
  ruleHeight_stopOutside (mem_reachFinset_of_meanMatrix_ne_zero F R) hS

open scoped Classical in
/-- Every critical class of the reached system has a production with two references into it, when
every critical class of the system has. -/
theorem branching_reachedSystem (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k,
      0 < F.coeff R k ∧ 2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) (R : V) :
    ∀ C, IsCriticalClass (reachedSystem F R).meanMatrix C → ∃ T ∈ C, ∃ k,
      0 < (reachedSystem F R).coeff T k ∧
        2 ≤ ∑ S, if S ∈ C then (reachedSystem F R).exponent T k S else 0 := by
  intro C hC
  obtain ⟨hCM, hsub⟩ :=
    (isCriticalClass_stopOutside_iff F (mem_reachFinset_of_meanMatrix_ne_zero F R)).1 hC
  obtain ⟨T, hT, k, hk, h2⟩ := hBR C hCM
  refine ⟨T, hT, k, hk, ?_⟩
  have e : ∀ S, (reachedSystem F R).exponent T k S = F.exponent T k S := fun S =>
    if_pos (hsub hT)
  simp only [e]
  exact h2

open scoped Classical in
/-- **Periods of the classes reached from `R`**: if `H` is a multiple of the periods of the
critical classes of height one reached from `R`, it is a multiple of the periods of all the
critical classes of height at most one of the reached system. -/
theorem period_dvd_reachedSystem {R : V} {H : ℕ}
    (hH : ∀ C : Set V, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      (∃ c ∈ C, F.meanMatrix.Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    (C : Set V) (hC : IsCriticalClass (reachedSystem F R).meanMatrix C)
    (hCL : ∀ c ∈ C, ruleHeight (reachedSystem F R).meanMatrix c ≤ 1) :
    ∃ (c₀ : C) (h : ℕ), ((reachedSystem F R).meanMatrix.submatrix (Subtype.val : C → V)
      Subtype.val).IsPeriod c₀ h ∧ h ∣ H := by
  obtain ⟨hCM, hr⟩ := isCriticalClass_reachedSystem_iff.1 hC
  have hsub := (subset_reachFinset_iff hCM R).2 hr
  rw [submatrix_reachedSystem hsub]
  refine hH C hCM (fun c hc => le_antisymm ?_ ?_) hr
  · rw [← ruleHeight_reachedSystem (hsub hc)]
    exact hCL c hc
  · exact (one_le_ruleHeight_iff F.meanMatrix_nonneg).2 ⟨C, hCM, c, hc, hCM.1.connected c hc c hc⟩

/-- At a root `R` of critical height at most `k + 1`, the tail vector of the reached system at
critical height `k + 1` has at `R` the value of that of the system. -/
theorem IsTailVector.eq_reachedSystem {k : ℕ} {κ κ' : V → ℝ} (hκ : IsTailVector F k κ) {R : V}
    (hR : ruleHeight F.meanMatrix R ≤ k + 1) (hκ' : IsTailVector (reachedSystem F R) k κ') :
    κ' R = κ R := by
  have hR' : ruleHeight (reachedSystem F R).meanMatrix R ≤ k + 1 := by
    rwa [ruleHeight_reachedSystem (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]
  exact tendsto_nhds_unique (hκ'.tendsto R hR') ((hκ.tendsto R hR).congr fun n => by
    rw [iterate_evalReal_reachedSystem])

/-- The reached system at a rule of positive critical height has a critical class. -/
theorem exists_isCriticalClass_reachedSystem {R : V} (hR : 1 ≤ ruleHeight F.meanMatrix R) :
    ∃ C, IsCriticalClass (reachedSystem F R).meanMatrix C := by
  obtain ⟨C, hC, c, hc, hRc⟩ := (one_le_ruleHeight_iff F.meanMatrix_nonneg).1 hR
  exact ⟨C, isCriticalClass_reachedSystem_iff.2 ⟨hC, c, hc, hRc⟩⟩

open scoped Classical in
/-- **The limits along residue classes ask the periods of the classes reached from `R` only.**
Let the system be probabilistic, of spectral radius at most one, with a production with two
references into the class on every critical class; let `R` have critical height between one and
`j + 1`, and let `H` be a multiple of the periods of the critical classes of height one that `R`
reaches. For `w ≥ 0`, `t ≥ 0` and a residue `r` modulo `H`, the reached system unrolled by depth
modulo `H` has a transform limit `K` for the reading of `w` at the residue `r`, and along the `n
≡ r` modulo `H`, `(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_R) → K j (R, 0)`. -/
theorem exists_isTransformLimit_reachedSystem_depthUnrolledMod (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {R : V} (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      (∃ c ∈ C, F.meanMatrix.Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    (hR1 : 1 ≤ ruleHeight F.meanMatrix R) {j : ℕ} (hR : ruleHeight F.meanMatrix R ≤ j + 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K, IsTransformLimit (depthUnrolledMod (reachedSystem F R) H) t
      (readAtResidue (reachedSystem F R) H w r) K ∧
      Tendsto (fun n : ℕ => (1 - F.evalReal^[n] (expStart t w n) R) /
        Real.decayScale ((1 / 2 : ℝ) ^ j) n) (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r})
          (𝓝 (K j (R, 0))) := by
  have hrad' := spectralRadius_reachedSystem_le hrad R
  obtain ⟨C₀, hC₀⟩ := exists_isCriticalClass_reachedSystem hR1
  obtain ⟨K, hK⟩ :=
    exists_isTransformLimit_depthUnrolledMod H (isProbabilistic_stopOutside F _ hF) hrad'
    (branching_reachedSystem hBR R) hC₀ (period_dvd_reachedSystem hH) hw r ht
  refine ⟨K, hK, (hK.tendsto_residue H j (R := R) ?_).congr fun n => ?_⟩
  · rwa [ruleHeight_reachedSystem (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]
  · rw [iterate_evalReal_reachedSystem]

open scoped Classical in
/-- **The limits along the whole sequence ask aperiodicity of the classes reached from `R` only.**
Let the system be probabilistic, of spectral radius at most one, with a production with two
references into the class on every critical class; let `R` have critical height between one and
`j + 1`, and let the critical classes of height one that `R` reaches be aperiodic. For `w ≥ 0` and
`t ≥ 0` the reached system has a transform limit `K` of `exp(-t w / n)`, and
`(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_R) → K j R`. -/
theorem exists_isTransformLimit_reachedSystem (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0) {R : V}
    (hper : ∀ C : Set V, IsCriticalClass F.meanMatrix C →
      (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) → (∃ c ∈ C, F.meanMatrix.Reachable R c) →
        ∃ c₀ : C, (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    (hR1 : 1 ≤ ruleHeight F.meanMatrix R) {j : ℕ} (hR : ruleHeight F.meanMatrix R ≤ j + 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K, IsTransformLimit (reachedSystem F R) t w K ∧
      Tendsto (fun n : ℕ => (1 - F.evalReal^[n] (expStart t w n) R) /
        Real.decayScale ((1 / 2 : ℝ) ^ j) n) atTop (𝓝 (K j R)) := by
  have hF' := isProbabilistic_stopOutside F (F.meanMatrix.reachFinset R : Set V) hF
  have hrad' := spectralRadius_reachedSystem_le hrad R
  have hBR' := branching_reachedSystem hBR R
  obtain ⟨C₀, hC₀⟩ := exists_isCriticalClass_reachedSystem hR1
  have hper' : ∀ C : Set V, IsCriticalClass (reachedSystem F R).meanMatrix C →
      (∀ c ∈ C, ruleHeight (reachedSystem F R).meanMatrix c ≤ 1) → ∃ c₀ : C,
        ((reachedSystem F R).meanMatrix.submatrix (Subtype.val : C → V)
          Subtype.val).IsPeriod c₀ 1 := fun C hC hCL => by
    obtain ⟨c₀, h, hh, h1⟩ := period_dvd_reachedSystem (H := 1) (fun C hC hC1 hr =>
      (hper C hC hC1 hr).imp fun c₀ h => ⟨1, h, dvd_rfl⟩) C hC hCL
    obtain rfl := Nat.dvd_one.1 h1
    exact ⟨c₀, hh⟩
  obtain ⟨K, hK⟩ := exists_isTransformLimit hF' hrad' hBR' hC₀ hw
    (exists_tendsto_pow_mulVec_of_aperiodic hF' hrad' hBR' hper' hw) ht
  refine ⟨K, hK, (hK.tendsto j R ?_).congr fun n => ?_⟩
  · rwa [ruleHeight_reachedSystem (Finset.mem_coe.2 (Matrix.self_mem_reachFinset _ R))]
  · rw [iterate_evalReal_reachedSystem]

end PricedGrammars.DepthTail
