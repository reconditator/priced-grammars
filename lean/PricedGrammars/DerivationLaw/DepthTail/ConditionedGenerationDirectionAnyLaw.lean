/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationJointLaw
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationDirection
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationMixture
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.TransformRecursionAnyLaw
import PricedGrammars.DerivationLaw.SizeLaw.SizeLawAnyCriticalClasses

/-!
# The directions of a conditioned generation at every proper law

Under a proper law `Q`, given that a derivation from `R` finishes and has a node at depth `n`, the
law of `gen_n / n` has, along the residue classes of `n` modulo a common multiple of the periods, a
limit when `R` has positive critical height
(`Skeleton.exists_tendsto_law_transformRecursion_residue_criticalHeight`). This module names the
limit in two cases. At critical height one it is a mixture: a critical class is chosen, and the
limit is an exponential variable times a fixed vector of that class. At any positive critical
height, where the finite derivations from `R` pass through one critical class of height one only and
enter it at one residue of its period, the limit along each residue class of `n` is a random
multiple `W • u'` of one vector, and the transform of `W` is `1 - (t / (1 + t)) ^ (2 ^ (-k))` at
critical height `k + 1`.

## Main results

* `exists_tendsto_law_classMixVectorLaw_of_criticalHeight` — the vector mixture at critical height
  one, along each residue class of `n`.
* `exists_tendsto_law_dotProduct_classMixLaw_of_criticalHeight` — its image under a weighting of
  the rules, a mixture of exponential laws.
* `exists_tendsto_law_classMixLaw_of_aperiodic_of_isProperLaw` — that mixture along all `n`, where
  the classes are aperiodic and none reaches another.
* `exists_tendsto_law_smul_entranceLeft_of_criticalHeight` — one direction, one aperiodic class of
  height one.
* `exists_tendsto_law_smul_residue_of_criticalHeight` — one direction per residue of `n`, one class
  of height one of any period, entered at one residue.
* `exists_classMixVectorLaw_data_of_isProperLaw` — the vectors the mixture reads exist.
* `isCriticalClass_unrolledHeightOne_finishing_iff` — the classes of the mixture are the critical
  classes of the unrolled system of `Q` whose rules finish with probability one and have critical
  height one.
* `pow_meanMatrix_extinctionDualRows_of_eq_one` — from a rule that finishes with probability one the
  walks under `Q` and given finishing are the same.

## Modeling decisions

* The laws are conditional laws of `finiteDerivationMeasure`: given `n < height`, the derivation
  finishes and has a node at depth `n`.
* The critical classes are those of `Q` whose rules finish with probability one. Their Perron
  vectors, left entrance vectors, constants and periods are read on `Q`; the right entrance vectors
  and the depth-tail vectors, which read the rules above the classes, are those of the law of the
  finite derivations.
* A walk from the root to a class is a walk of the mean matrix of the rows conditioned on finishing:
  it is one that finite derivations of positive probability hold.

## Scope

* Finite skeletons, every proper law, every rule of positive critical height. The spectral radius of
  `M_Q` is not bounded.
* Weak convergence; no rate.

## Tags

conditioned derivation, finishing probability, critical height, exponential law, mixture,
entrance vector, period
-/

@[expose] public section

open Filter MonotonePolySystem MeasureTheory PricedGrammars.DepthTail
open scoped Topology ProbabilityTheory Matrix NNReal

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **Walks from a rule that finishes with probability one**: the powers of the mean matrix have
there the same rows under `Q` and given finishing. Here `Q` is a proper law. -/
theorem pow_meanMatrix_extinctionDualRows_of_eq_one (hQ : G.IsProperLaw Q) (n : ℕ) {R : V}
    (hR : G.extinctionVector Q R = 1) (S : V) :
    (G.meanMatrix (G.extinctionDualRows Q) ^ n) R S = (G.meanMatrix Q ^ n) R S := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [meanMatrix_extinctionDualRows_of_eq_one hQ hR]
    by_cases hT : G.meanMatrix Q R T = 0
    · rw [hT, zero_mul, zero_mul]
    · rw [ih (extinctionVector_eq_one_of_meanMatrix_ne_zero hQ hR hT)]

omit [DecidableEq V] in
/-- On rules that finish with probability one the block of the mean matrix is the same under `Q` and
given finishing. Here `Q` is a proper law. -/
theorem submatrix_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : ∀ R ∈ C, G.extinctionVector Q R = 1) :
    (G.meanMatrix (G.extinctionDualRows Q)).submatrix (Subtype.val : C → V) (Subtype.val : C → V) =
      (G.meanMatrix Q).submatrix (Subtype.val : C → V) (Subtype.val : C → V) :=
  Matrix.ext fun a b => meanMatrix_extinctionDualRows_of_eq_one hQ (hC a a.2) b

/-- A finite derivation of positive probability from `R` passes through a critical class whose rules
finish with probability one exactly when, given finishing, `R` reaches a rule of the class. Here `Q`
is a proper law. -/
theorem exists_reachable_extinctionDualRows_iff (hQ : G.IsProperLaw Q) {C : Set V}
    (hC : G.IsFinishingCriticalClass Q C) (R : V) :
    (∃ c ∈ C, (G.meanMatrix (G.extinctionDualRows Q)).Reachable R c) ↔
      (G.sizesThrough Q R C).Nonempty := by
  rw [← reachesClass_extinctionDualRows_iff hQ hC R]
  refine ⟨Or.inr, fun h => h.elim (fun hR => ⟨R, hR, ?_⟩) id⟩
  exact ((isCriticalClass_extinctionDualRows_iff hQ).2 hC).1.connected R hR R hR

/-- **The classes of the mixture.** The critical classes of the unrolled system of the rules of
critical height at most one, given finishing, are the critical classes of the unrolled system of `Q`
whose rules finish with probability one and have critical height one. Here `Q` is a proper law. -/
theorem isCriticalClass_unrolledHeightOne_finishing_iff (hQ : G.IsProperLaw Q) (H : ℕ)
    [NeZero H] {C : Set (V × ZMod H)} :
    IsCriticalClass (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix C ↔
      IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C ∧
        (∀ p ∈ C, G.extinctionVector Q p.1 = 1) ∧ ∀ p ∈ C, G.criticalHeight Q p.1 = 1 := by
  have hht : ∀ S, ruleHeight (G.finishingSystem Q hQ).meanMatrix S = G.criticalHeight Q S := fun S
      =>
    (congrArg (ruleHeight · S) (meanMatrix_finishingLaw Q)).trans
      (ruleHeight_extinctionDualRows hQ S)
  have hL : ∀ p ∈ {p : V × ZMod H | p.1 ∈
      {S : V | ruleHeight (G.finishingSystem Q hQ).meanMatrix S ≤ 1}}, ∀ r,
      (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix p r ≠ 0 → r ∈ {p : V × ZMod H | p.1 ∈
        {S : V | ruleHeight (G.finishingSystem Q hQ).meanMatrix S ≤ 1}} := by
    rintro ⟨S, i⟩ hS ⟨T, j⟩ hST
    rw [meanMatrix_depthUnrolledMod_apply] at hST
    exact Nat.le_of_lt_succ
      (ruleHeight_lt_closed (G.finishingSystem Q hQ) 2 S (Nat.lt_succ_of_le hS) T
      (ite_ne_right_iff.1 hST).2)
  rw [heightOneSystem, depthUnrolledMod_stopOutside, isCriticalClass_stopOutside_iff _ hL,
    isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ, and_assoc]
  refine and_congr_right fun hC => and_congr_right fun hq => ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · refine le_antisymm ((hht p.1).symm.trans_le (h hp)) ?_
    rw [← ruleHeight_depthUnrolledMod_finishingSystem H hQ p]
    exact (one_le_ruleHeight_iff (depthUnrolledMod (G.finishingSystem Q hQ) H).meanMatrix_nonneg).2
      ⟨C, (isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).2 ⟨hC, hq⟩, p, hp,
        ((isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).2 ⟨hC, hq⟩).1.connected p hp p
          hp⟩
  · exact (hht p.1).trans_le (h p hp).le

/-- At a rule that finishes with probability one and has critical height at most one, the unrolled
system of the mixture has the mean row of the unrolled system of `Q`. Here `Q` is a proper law. -/
theorem meanMatrix_unrolledHeightOne_finishing (hQ : G.IsProperLaw Q) (H : ℕ)
    {p : V × ZMod H} (hq : G.extinctionVector Q p.1 = 1) (hh : G.criticalHeight Q p.1 ≤ 1)
    (r : V × ZMod H) :
    (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix p r =
      (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix p r := by
  rw [← meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hq r,
    meanMatrix_depthUnrolledMod_apply, meanMatrix_depthUnrolledMod_apply,
    meanMatrix_stopOutside_apply]
  refine if_congr Iff.rfl (if_pos ?_) rfl
  exact (congrArg (ruleHeight · p.1) (meanMatrix_finishingLaw Q)).trans_le
    ((ruleHeight_extinctionDualRows hQ p.1).trans_le hh)

/-- **The Perron vectors of a class of the mixture** are those of the class in the unrolled system
of `Q`. Here `Q` is a proper law and the rules of the class finish with probability one and have
critical height one. -/
theorem isClassPerronPair_unrolledHeightOne_finishing_iff (hQ : G.IsProperLaw Q) {H : ℕ}
    [NeZero H] {C : Set (V × ZMod H)} (hq : ∀ p ∈ C, G.extinctionVector Q p.1 = 1)
    (hh : ∀ p ∈ C, G.criticalHeight Q p.1 = 1) {u v : V × ZMod H → ℝ} :
    IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix C u
      v ↔
      IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C u v :=
  isClassPerronPair_iff_of_rows (L := C)
    (fun p hp r => meanMatrix_unrolledHeightOne_finishing hQ H (hq p hp) (hh p hp).le r)
    subset_rfl

/-- **The left entrance vector of a class of the mixture** is that of the class in the unrolled
system of `Q`. Here `Q` is a proper law and the rules of the class finish with probability one and
have critical height one. -/
theorem isEntranceLeft_unrolledHeightOne_finishing_iff (hQ : G.IsProperLaw Q) {H : ℕ}
    [NeZero H] {C : Set (V × ZMod H)} (hq : ∀ p ∈ C, G.extinctionVector Q p.1 = 1)
    (hh : ∀ p ∈ C, G.criticalHeight Q p.1 = 1) {u ut : V × ZMod H → ℝ} :
    IsEntranceLeft (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C u ut ↔
      IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C u ut := by
  refine isEntranceLeft_iff_of_rows
    (L := {p : V × ZMod H | G.extinctionVector Q p.1 = 1 ∧ G.criticalHeight Q p.1 ≤ 1})
    (fun p hp r => meanMatrix_unrolledHeightOne_finishing hQ H hp.1 hp.2 r) ?_
    fun p hp => ⟨hq p hp, (hh p hp).le⟩
  intro p hp r hr
  refine ⟨extinctionVector_eq_one_of_depthUnrolledMod_ne_zero H hQ hp.1 hr, ?_⟩
  rw [← meanMatrix_depthUnrolledMod_finishingSystem_of_eq_one H hQ hp.1 r] at hr
  rw [← ruleHeight_depthUnrolledMod_finishingSystem H hQ r]
  exact Nat.le_of_lt_succ (ruleHeight_lt_closed (depthUnrolledMod (G.finishingSystem Q hQ) H) 2 p
    (Nat.lt_succ_of_le ((ruleHeight_depthUnrolledMod_finishingSystem H hQ p).trans_le hp.2)) r hr)

/-- **The vectors that the mixture reads exist at every proper law**, as soon as a rule has
positive critical height, for every modulus `H ≥ 1`. -/
theorem exists_classMixVectorLaw_data_of_isProperLaw (hQ : G.IsProperLaw Q) (H : ℕ) [NeZero H]
    {R : V} (hR : 1 ≤ G.criticalHeight Q R) :
    ∃ (u v : Set (V × ZMod H) → V × ZMod H → ℝ) (κ' : V × ZMod H → ℝ)
      (vt ut : Set (V × ZMod H) → V × ZMod H → ℝ),
      IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u v κ' ∧
      ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
        (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
          IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C)
            (v C) ∧
          IsEntranceRight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C (v C)
            (vt C) ∧
          IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C) := by
  obtain ⟨u, v, κ', vt, ut, huv, hκ', -, hvt, hut⟩ := exists_perron_depthTail_entrance_vectors
    (reducibleCritical_depthUnrolledMod_heightOneSystem (isProperLaw_finishingLaw hQ)
      (mass_finishingLaw hQ) H
      (R := R) (by rwa [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ]))
  refine ⟨u, v, κ', vt, ut, hκ', fun C hC hq hh => ?_⟩
  have hC' := (isCriticalClass_unrolledHeightOne_finishing_iff hQ H).2 ⟨hC, hq, hh⟩
  exact ⟨(isClassPerronPair_unrolledHeightOne_finishing_iff hQ hq hh).1 (huv C hC'),
    hvt C hC', (isEntranceLeft_unrolledHeightOne_finishing_iff hQ hq hh).1 (hut C hC')⟩

open scoped Classical in
/-- **The joint limit law of a conditioned generation at critical height one, at every proper law.**
`R` is a rule of critical height one; `H ≥ 1` is a common multiple of the periods, under `Q`, of the
critical classes of height one whose rules finish with probability one and through which a finite
derivation of positive probability from `R` passes. Along `n ≡ r` modulo `H`, the law of
`gen_n / n`, given that the derivation finishes and has a node at depth `n`, converges weakly to the
mixture `classMixVectorLaw` of the law of the finite derivations: a critical class `C` of the
unrolled system whose rules finish with probability one and have critical height one is chosen with
probability `π_C(R, 0)`, and the limit is an exponential variable of mean one times the vector
`S ↦ B_C H ũ^C(S, r)`. Here `π_C` is the weight of `C` in the mixture, `B_C` its constant and `ũ^C`
its left entrance vector, and the mixture reads any Perron, entrance and depth-tail vectors with
their defining properties. -/
theorem exists_tendsto_law_classMixVectorLaw_of_criticalHeight (hQ : G.IsProperLaw Q) {R : V}
    (hR : G.criticalHeight Q R = 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      (G.sizesThrough Q R C).Nonempty → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u v κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceRight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C (v C)
          (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C)) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        (μ₀ : Measure (V → ℝ≥0)) =
          classMixVectorLaw (heightOneSystem (G.finishingSystem Q hQ)) H u v vt ut κ' r R ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) hR.ge
  have hcl := fun C => (isCriticalClass_unrolledHeightOne_finishing_iff hQ H (C := C)).1
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_classMixVectorLaw (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) (R := R)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) H
    (exists_isPeriod_finishingLaw hQ hH)
    (fun C hC => (isClassPerronPair_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (huv C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)) hκ'
    (fun C hC => hvt C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)
    (fun C hC => (isEntranceLeft_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (hut C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2))
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), h⟩
  simp only [Derivation.derivCensus_withStop]

open scoped Classical in
/-- **The limit law of a conditioned generation paired with a weighting, at critical height one, at
every proper law.** Let `Q` be a proper law, `R` a rule of critical height one, `H ≥ 1` a common
multiple of the periods, under `Q`, of the critical classes of height one whose rules finish with
probability one and through which a finite derivation of positive probability from `R` passes, and
`w ≥ 0`. Then, for any Perron, entrance and depth-tail vectors of the classes of the mixture, the
law of `⟨gen_n, w⟩ / n`, given that the derivation finishes and has a node at depth `n`, converges
weakly along `n ≡ r` modulo `H` to a mixture of exponential laws of the unrolled system, the image
of the joint limit law under `x ↦ ⟨x, w⟩`. -/
theorem exists_tendsto_law_dotProduct_classMixLaw_of_criticalHeight (hQ : G.IsProperLaw Q) {R : V}
    (hR : G.criticalHeight Q R = 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, G.IsFinishingCriticalClass Q C → classHeight (G.meanMatrix Q) C = 1 →
      (G.sizesThrough Q R C).Nonempty → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u v κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceRight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C (v C)
          (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) =
          classMixLaw (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u v vt ut
          κ' (readAtResidue (heightOneSystem (G.finishingSystem Q hQ)) H w r) (R, 0) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) hR.ge
  have hcl := fun C => (isCriticalClass_unrolledHeightOne_finishing_iff hQ H (C := C)).1
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_dotProduct_classMixLaw (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) (R := R)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) H
    (exists_isPeriod_finishingLaw hQ hH)
    (fun C hC => (isClassPerronPair_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (huv C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)) hκ'
    (fun C hC => hvt C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)
    (fun C hC => (isEntranceLeft_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (hut C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)) hw
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), h⟩
  simp only [Derivation.derivCensus_withStop]

open scoped Classical in
/-- **The mixture law of a conditioned generation along all `n`, at every proper law.** No critical
class of `Q` whose rules finish with probability one reaches another, and each of them is aperiodic;
a finite derivation of positive probability from `R` passes through one of them; `w ≥ 0`. The law of
`⟨gen_n, w⟩ / n`, given that the derivation finishes and has a node at depth `n`, converges weakly,
along all `n`, to the mixture of exponential laws over these classes; nothing is assumed on the
powers of the mean matrix. The Perron vectors and the left entrance vectors are read on `Q`, the
right entrance vectors and the depth-tail vector on the law of the finite derivations. -/
theorem exists_tendsto_law_classMixLaw_of_aperiodic_of_isProperLaw (hQ : G.IsProperLaw Q)
    (hNC : ∀ C C', G.IsFinishingCriticalClass Q C → G.IsFinishingCriticalClass Q C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    (hper : ∀ C : Set V, G.IsFinishingCriticalClass Q C → ∃ c₀ : C,
      ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector (G.finishingSystem Q hQ) u v κ)
    {vt ut : Set V → V → ℝ}
    (hvt : ∀ C, G.IsFinishingCriticalClass Q C →
      IsEntranceRight (G.finishingSystem Q hQ) C (v C) (vt C))
    (hut : ∀ C, G.IsFinishingCriticalClass Q C →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V}
    (hR : ∃ C, G.IsFinishingCriticalClass Q C ∧ (G.sizesThrough Q R C).Nonempty) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) = classMixLaw (G.finishingSystem Q hQ) u v vt ut κ w R ∧
        Tendsto ν atTop (𝓝 μ₀) := by
  have hcl := fun C => isCriticalClass_extinctionDualRows_iff hQ (C := C)
  have hR' : ∃ C, IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C ∧
      ∃ c ∈ C, (G.withStop.meanMatrix (G.finishingLaw Q)).Reachable R c := by
    obtain ⟨C, hC, hRC⟩ := hR
    rw [meanMatrix_finishingLaw]
    exact ⟨C, (hcl C).2 hC, (exists_reachable_extinctionDualRows_iff hQ hC R).2 hRC⟩
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by
    rw [← ruleHeight_extinctionDualRows hQ, ← meanMatrix_finishingLaw]
    exact (one_le_ruleHeight_iff (G.finishingSystem Q hQ).meanMatrix_nonneg).2 hR')
  obtain ⟨ν, hν, μ₀, h1, h2, -⟩ := exists_tendsto_law_classMixLaw_of_aperiodic
    (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
    (fun C C' hC hC' hne c hc c' hc' => by
      rw [meanMatrix_finishingLaw] at hC hC' ⊢
      rw [reachable_extinctionDualRows_iff_of_eq_one hQ (((hcl C).1 hC).2 c hc)]
      exact hNC C C' ((hcl C).1 hC) ((hcl C').1 hC') hne c hc c' hc')
    (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC ⊢
      rw [submatrix_meanMatrix_extinctionDualRows hQ ((hcl C).1 hC).2]
      exact hper C ((hcl C).1 hC))
    (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC ⊢
      exact isClassPerronPair_extinctionDualRows hQ ((hcl C).1 hC) (huv C ((hcl C).1 hC))) hκ
    (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC
      exact hvt C ((hcl C).1 hC))
    (fun C hC => by
      rw [meanMatrix_finishingLaw] at hC
      exact (isEntranceLeft_finishingSystem_iff hQ ((hcl C).1 hC).2).2 (hut C ((hcl C).1 hC)))
    hw hR'
  refine ⟨ν, fun n => (hν n).trans (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), μ₀, h1,
    h2⟩
  simp only [Derivation.derivCensus_withStop]

/-- One critical class of height one below a rule, stated on `Q` by the finite derivations, is one
such class given finishing. Here `Q` is a proper law. -/
theorem eq_of_forall_isFinishingCriticalClass_eq (hQ : G.IsProperLaw Q) {R : V} {C : Set V}
    (huniq : ∀ C', G.IsFinishingCriticalClass Q C' → classHeight (G.meanMatrix Q) C' = 1 →
      (G.sizesThrough Q R C').Nonempty → C' = C) (C' : Set V)
    (hC' : IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C')
    (h1 : ∀ c ∈ C', ruleHeight (G.withStop.meanMatrix (G.finishingLaw Q)) c = 1)
    (hRC : ∃ c ∈ C', (G.withStop.meanMatrix (G.finishingLaw Q)).Reachable R c) : C' = C := by
  simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ] at hC' h1 hRC
  have h := (isCriticalClass_extinctionDualRows_iff hQ).1 hC'
  exact huniq C' h ((forall_criticalHeight_eq_iff hQ h 1).1 h1)
    ((exists_reachable_extinctionDualRows_iff hQ h R).1 hRC)

open scoped Classical in
/-- **One critical class of height one below the root: a conditioned generation has one direction,
at every proper law.** `R` is a rule of critical height `k + 1`; among the critical classes of
height one whose rules finish with probability one there is exactly one, `C`, through which a finite
derivation of positive probability from `R` passes, and `C` is aperiodic. Under `Q` let `u`, `v` be
the Perron vectors of `C`, `B_C` its constant and `ũ` its left entrance vector, and let `κ₀` be the
tail vector at critical height one of the law of the finite derivations. The vector `u' = B_C ũ` is
positive exactly at the rules that `C` reaches (its own among them), `⟨u', κ₀⟩ = 1`, and the law of
`gen_n / n`, given that the derivation finishes and has a node at depth `n`, converges weakly, along
all `n`, to the law of `W • u'`, where `W ≥ 0` has transform `1 - (t / (1 + t)) ^ (2 ^ (-k))`. -/
theorem exists_tendsto_law_smul_entranceLeft_of_criticalHeight (hQ : G.IsProperLaw Q) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.finishingSystem Q hQ) 0 κ₀) {k : ℕ} {R : V}
    (hR : G.criticalHeight Q R = k + 1) {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    (hC1 : classHeight (G.meanMatrix Q) C = 1) (hRC : (G.sizesThrough Q R C).Nonempty)
    (huniq : ∀ C', G.IsFinishingCriticalClass Q C' → classHeight (G.meanMatrix Q) C' = 1 →
      (G.sizesThrough Q R C').Nonempty → C' = C)
    (hper : ∃ c₀ : C, ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {u v ut : V → ℝ} (huv : IsClassPerronPair (G.meanMatrix Q) C u v)
    (hut : IsEntranceLeft (G.offspringSystem Q hQ.1) C u ut) :
    (∀ S, 0 < classConstant (G.offspringSystem Q hQ.1) u v * ut S ↔
      ∃ c ∈ C, (G.meanMatrix Q).Reachable c S) ∧
    (fun S => classConstant (G.offspringSystem Q hQ.1) u v * ut S) ⬝ᵥ κ₀ = 1 ∧
    ∃ μW : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x) ∧
      (∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μW : Measure ℝ) =
        1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) ∧
      ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
        (∀ n, (ν n : Measure (V → ℝ≥0)) =
          ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
            (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
        ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
          (μ₀ : Measure (V → ℝ≥0)) = (μW : Measure ℝ).map
            (fun x S => (x * (classConstant (G.offspringSystem Q hQ.1) u v * ut S)).toNNReal) ∧
          Tendsto ν atTop (𝓝 μ₀) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  have hMC := (isCriticalClass_extinctionDualRows_iff hQ).2 hC
  have hpair := isClassPerronPair_extinctionDualRows hQ hC huv
  rw [← meanMatrix_finishingLaw] at hMC hpair
  have hmain := exists_tendsto_law_smul_entranceLeft (isProperLaw_finishingLaw hQ)
    (mass_finishingLaw hQ) hκ₀ (R := R) (k := k)
    (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) hMC
    (by
      simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ]
      exact (forall_criticalHeight_eq_iff hQ hC 1).2 hC1)
    (by
      rw [meanMatrix_finishingLaw]
      exact (exists_reachable_extinctionDualRows_iff hQ hC R).2 hRC)
    (eq_of_forall_isFinishingCriticalClass_eq hQ huniq)
    (by
      rw [meanMatrix_finishingLaw, submatrix_meanMatrix_extinctionDualRows hQ hC.2]
      exact hper) hpair ((isEntranceLeft_finishingSystem_iff hQ hC.2).2 hut)
  rw [show classConstant (G.withStop.offspringSystem (G.finishingLaw Q)
    (isProperLaw_finishingLaw hQ).1) u v = classConstant (G.offspringSystem Q hQ.1) u v from
      classConstant_finishingSystem hQ hC huv] at hmain
  obtain ⟨hpos, hone, μW, hW, hWt, ν, hν, μ₀, hμ₀, hlim⟩ := hmain
  refine ⟨fun S => (hpos S).trans ?_, hone, μW, hW, hWt, ν, fun n => (hν n).trans
    (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), μ₀, hμ₀, hlim⟩
  · rw [meanMatrix_finishingLaw]
    exact exists_congr fun c => and_congr_right fun hc =>
      reachable_extinctionDualRows_iff_of_eq_one hQ (hC.2 c hc)
  · simp only [Derivation.derivCensus_withStop]

open scoped Classical in
/-- **One critical class of height one below the root, entered at one residue: one direction per
residue, at every proper law.** `R` is a rule of critical height `k + 1`; among the critical classes
of height one whose rules finish with probability one there is exactly one, `C`, through which a
finite derivation of positive probability from `R` passes; `h` is the period of `C` under `Q`,
`H ≥ 1` a multiple of `h`, and any two walks from `R` to the rule `c₀` of `C` that finite
derivations of positive probability hold (walks of `M_{Q_fin}`, the mean matrix of the rows
conditioned on finishing) have lengths congruent modulo `h`. Then there are vectors `u'_r ≥ 0`, one
for each residue `r` modulo `H`, with the following properties.

* The mean matrix of `Q` turns each into the next: `u'_r ᵥ* M_Q = u'_(r+1)`.
* `⟨u'_r, κ₀⟩ = 1`, `κ₀` the tail vector at critical height one of the law of the finite
  derivations.
* `u'_r` is positive exactly at the rules that `R` reaches through `C` by a walk of length `≡ r`.
* Along `n ≡ r` modulo `H`, the law of `gen_n / n`, given that the derivation finishes and has a
  node at depth `n`, converges weakly to the law of `W • u'_r`, where `W ≥ 0` has transform
  `1 - (t / (1 + t)) ^ (2 ^ (-k))`, the same for every residue. -/
theorem exists_tendsto_law_smul_residue_of_criticalHeight (hQ : G.IsProperLaw Q) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.finishingSystem Q hQ) 0 κ₀) {k : ℕ} {R : V}
    (hR : G.criticalHeight Q R = k + 1) {C : Set V} (hC : G.IsFinishingCriticalClass Q C)
    (hC1 : classHeight (G.meanMatrix Q) C = 1) (hRC : (G.sizesThrough Q R C).Nonempty)
    (huniq : ∀ C', G.IsFinishingCriticalClass Q C' → classHeight (G.meanMatrix Q) C' = 1 →
      (G.sizesThrough Q R C').Nonempty → C' = C) {c₀ : C} {h : ℕ}
    (hper : ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (H : ℕ) [NeZero H] (hdvd : h ∣ H)
    (hphase : ∀ m n : ℕ, 0 < (G.meanMatrix (G.extinctionDualRows Q) ^ m) R c₀ →
      0 < (G.meanMatrix (G.extinctionDualRows Q) ^ n) R c₀ → m ≡ n [MOD h]) :
    ∃ u' : ZMod H → V → ℝ, (∀ r S, 0 ≤ u' r S) ∧
      (∀ r, u' r ᵥ* G.meanMatrix Q = u' (r + 1)) ∧ (∀ r, u' r ⬝ᵥ κ₀ = 1) ∧
      (∀ r S, 0 < u' r S ↔ ∃ c ∈ C, ∃ m n : ℕ,
        0 < (G.meanMatrix (G.extinctionDualRows Q) ^ m) R c ∧ 0 < (G.meanMatrix Q ^ n) c S ∧
          ((m + n : ℕ) : ZMod H) = r) ∧
      ∃ μW : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μW : Measure ℝ) =
          1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) ∧
        ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
          (∀ n, (ν n : Measure (V → ℝ≥0)) =
            ((G.finiteDerivationMeasure Q hQ R)[|{τ | n < DerivationLaw.height τ}]).map
              (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
          ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
            (μ₀ : Measure (V → ℝ≥0)) =
              (μW : Measure ℝ).map (fun x S => (x * u' r S).toNNReal) ∧
            Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hq := extinctionVector_pos_of_one_le_criticalHeight hQ (R := R) (by omega)
  have hMC := (isCriticalClass_extinctionDualRows_iff hQ).2 hC
  rw [← meanMatrix_finishingLaw] at hMC
  obtain ⟨u', h0, hstep, hone, hpos, μW, hW, hWt, ν, hν, hlim⟩ :=
    exists_tendsto_law_smul_residue (isProperLaw_finishingLaw hQ)
      (mass_finishingLaw hQ) hκ₀ (R := R) (k := k)
      (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]) hMC
      (by
        simp only [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ]
        exact (forall_criticalHeight_eq_iff hQ hC 1).2 hC1)
      (by
        rw [meanMatrix_finishingLaw]
        exact (exists_reachable_extinctionDualRows_iff hQ hC R).2 hRC)
      (eq_of_forall_isFinishingCriticalClass_eq hQ huniq) (c₀ := c₀) (h := h)
      (by
        rw [meanMatrix_finishingLaw, submatrix_meanMatrix_extinctionDualRows hQ hC.2]
        exact hper) H hdvd
      (by
        rw [meanMatrix_finishingLaw]
        exact hphase)
  simp only [meanMatrix_finishingLaw] at hstep hpos
  have hpos' : ∀ r S, 0 < u' r S ↔ ∃ c ∈ C, ∃ m n : ℕ,
      0 < (G.meanMatrix (G.extinctionDualRows Q) ^ m) R c ∧ 0 < (G.meanMatrix Q ^ n) c S ∧
        ((m + n : ℕ) : ZMod H) = r := fun r S => (hpos r S).trans <|
    exists_congr fun c => and_congr_right fun hc => exists_congr fun m => exists_congr fun n => by
      rw [pow_meanMatrix_extinctionDualRows_of_eq_one hQ n (hC.2 c hc)]
  refine ⟨u', h0, fun r => ?_, hone, hpos', μW, hW, hWt, ν, fun n => (hν n).trans
    (map_cond_lt_height_finishingLaw hQ hq n fun τ => ?_), hlim⟩
  · rw [← hstep r]
    funext T
    refine Finset.sum_congr rfl fun S _ => ?_
    change u' r S * G.meanMatrix Q S T = u' r S * G.meanMatrix (G.extinctionDualRows Q) S T
    rcases (h0 r S).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · obtain ⟨c, hc, -, n, -, hn, -⟩ := (hpos' r S).1 h
      have hS : G.extinctionVector Q S = 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · rw [pow_zero, Matrix.one_apply] at hn
          split_ifs at hn with hcS
          · exact hcS ▸ hC.2 c hc
          · exact absurd hn (lt_irrefl _)
        · exact extinctionVector_eq_one_of_reachable hQ (hC.2 c hc) ⟨n, hn0, hn⟩
      rw [meanMatrix_extinctionDualRows_of_eq_one hQ hS]
  · simp only [Derivation.derivCensus_withStop]

end PricedGrammars.Skeleton
