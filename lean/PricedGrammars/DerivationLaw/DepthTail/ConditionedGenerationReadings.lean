/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationJointLaw
public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationDirectionAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationMixture
import PricedGrammars.DerivationLaw.DepthTail.DepthTailAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClasses
import PricedGrammars.DerivationLaw.DepthTail.TransformRecursionAnyLaw

/-!
# The limit laws of a deep generation, read on the grammar

At a rule of positive critical height, given a node at depth `n`, the counts of generation `n` over
`n` have a limit law along each residue class of the depth. This module states four readings of
these laws in the terms in which they are used. The limit law of the generation weighted by the tail
vector of critical height one, at a law whose derivations all finish, is the exponential law of mean
one at critical height one, and at a larger critical height a law that has no finite mean and is not
exponential. The recursion of the transform on the grammar unrolled by depth modulo `H` may read the
weights `H w` at the rules `(S, r)` and zero at the others. At critical height one the limit law of
a weighted generation is the image of the joint limit law. A critical class of period `h ∣ H`
becomes `h` critical classes of the unrolled grammar, whose weights in the mixture add up, where no
critical class reaches another, to the weight of the class.

## Main results

* `PricedGrammars.Skeleton.exists_tendsto_law_dotProduct_of_ruleHeight` — the generation weighted by
  the tail vector of critical height one, at a law whose derivations all finish: the limit, its
  transform, and whether it is exponential.
* `PricedGrammars.DepthTail.solvesTransformRecursion_congr_weights` — the recursion reads the
  weights only through their pairings with the left entrance vectors.
* `PricedGrammars.Skeleton.exists_tendsto_law_transformRecursion_weights` and
  `PricedGrammars.Skeleton.exists_tendsto_law_transformRecursion_weights_of_criticalHeight` — the
  limit along a residue class with the weights carried by one residue.
* `PricedGrammars.Skeleton.exists_tendsto_law_image_classMixVectorLaw` and
  `PricedGrammars.Skeleton.exists_tendsto_law_image_classMixVectorLaw_of_criticalHeight` — at a rule
  of critical height one the law of a weighted generation converges to the image of the joint limit
  law, a mixture of exponential laws.
* `PricedGrammars.DepthTail.ncard_isCriticalClass_depthUnrolledMod` — the number of critical classes
  of the unrolled system over one critical class is the period of the class, when the period divides
  the modulus.
* `PricedGrammars.Skeleton.sum_classMixWeight_unrolled_of_noCriticalReach` and
  `PricedGrammars.Skeleton.sum_classMixWeight_unrolled_of_isFinishingCriticalClass` — their weights
  add up to the weight of the class: at a law whose derivations all finish, where no critical class
  reaches another, and at every proper law, where no critical class whose rules finish with
  probability one reaches another.
* `PricedGrammars.Skeleton.heightOneSystem_offspringSystem_eq_self` and
  `PricedGrammars.Skeleton.heightOneSystem_finishingSystem_eq_self` — where no critical class
  reaches another, the system of the rules of critical height at most one is the whole system.

## Modeling decisions

* The weights carried by one residue are `H w S` at `(S, r)` and `0` at `(S, i)`, `i ≠ r`. A left
  entrance vector is fixed on the left by the mean matrix of the unrolled system, and its pairing
  with these weights is its pairing with `readAtResidue`.
* At every proper law the generation is that of a derivation of the law conditioned on finishing,
  and the mixture is read on `finishingSystem`.

## Scope

* Finite skeletons. The mixture is stated at critical height one.

## Tags

conditioned generation, limit law, mixture of exponential laws, period, critical class
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Matrix MonotonePolySystem
open PricedGrammars.DepthTail
open scoped ENNReal NNReal

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The recursion of a deep generation reads the weights only through their pairings with the left
entrance vectors** of the critical classes of height one. -/
theorem solvesTransformRecursion_congr_weights {u v ut : Set V → V → ℝ} {t : ℝ} {w w' : V → ℝ}
    (h : ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c = 1) →
      ut C ⬝ᵥ w = ut C ⬝ᵥ w') {K : ℕ → V → ℝ} :
    SolvesTransformRecursion F u v ut t w K ↔ SolvesTransformRecursion F u v ut t w' K :=
  ⟨fun hK => ⟨hK.zero, fun C hC h1 R hR => h C hC h1 ▸ hK.base C hC h1 R hR, hK.step, hK.harmonic⟩,
    fun hK => ⟨hK.zero, fun C hC h1 R hR => h C hC h1 ▸ hK.base C hC h1 R hR, hK.step,
      hK.harmonic⟩⟩

variable {H : ℕ} [NeZero H]

/-- A vector on the unrolled system fixed on the left by its mean matrix has the same pairing with
`readAtResidue` and with the weights `H w` carried by the residue `r`. -/
theorem dotProduct_readAtResidue_eq_dotProduct_ite {ut : V × ZMod H → ℝ}
    (h : ut ᵥ* (depthUnrolledMod F H).meanMatrix = ut) (w : V → ℝ) (r : ZMod H) :
    ut ⬝ᵥ readAtResidue F H w r = ut ⬝ᵥ fun p => if p.2 = r then (H : ℝ) * w p.1 else 0 := by
  rw [dotProduct_readAtResidue h, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

open scoped Classical in
/-- **A critical class of period `h` becomes `h` critical classes**: over a critical class `C` of
period `h ∣ H` the system unrolled by depth modulo `H` has exactly `h` critical classes. -/
theorem ncard_isCriticalClass_depthUnrolledMod {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    {c₀ : C} {h : ℕ} (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod
      c₀ h) (hdvd : h ∣ H) :
    {Ct | IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧ ∀ p ∈ Ct, p.1 ∈ C}.ncard = h := by
  have : NeZero h := ⟨hper.pos.ne'⟩
  have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
    have := isIrreducible_restrict F C hC.1
    rwa [restrictSystem_meanMatrix] at this
  obtain ⟨φ, hφ⟩ := exists_isCyclicClassMap hirr hper
  have heq : {Ct | IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧ ∀ p ∈ Ct, p.1 ∈ C} =
      Set.range (depthUnrolledClass (H := H) hdvd φ) := by
    ext Ct
    constructor
    · rintro ⟨hCt, hsub⟩
      obtain ⟨p, hp⟩ := hCt.1.nonempty
      exact ⟨_, (eq_depthUnrolledClass_of_isCriticalClass hC hper hdvd hφ hCt ⟨p.1, hsub p hp⟩
        (i := p.2) hp).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨isCriticalClass_depthUnrolledClass hC hper hdvd hφ s, fun p hp => hp.1⟩
  rw [heq, ← Set.image_univ, Set.ncard_image_of_injective _
    (depthUnrolledClass_injective hC hper hdvd hφ), Set.ncard_univ, Nat.card_zmod]

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {Q : G.ProdFun}

/-- **The weighted generation at a law whose derivations all finish.** `Q` is a proper law, `κ₀` is
the tail vector of index zero and `R` a rule of critical height `k + 1`. The law of
`⟨gen_n, κ₀⟩ / n` given a node at depth `n` converges weakly, along all depths, to a probability law
on `[0, ∞)` with transform `1 - (t / (1 + t)) ^ (2 ^ (-k))` at every `t ≥ 0`. At `k = 0` it is the
exponential law of mean one; at `k ≥ 1` it has no finite mean and is no exponential law of any mean.
-/
theorem exists_tendsto_law_dotProduct_of_ruleHeight (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.offspringSystem Q hQ.1) 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ κ₀ / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ, Tendsto ν atTop (𝓝 μ₀) ∧
        (∀ᵐ x ∂(μ₀ : Measure ℝ), 0 ≤ x) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μ₀ : Measure ℝ) =
          1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) ∧
        (k = 0 → (μ₀ : Measure ℝ) = expMeasure 1) ∧
        (1 ≤ k → ¬ Integrable (fun x : ℝ => x) (μ₀ : Measure ℝ) ∧
          ∀ l : ℝ, 0 ≤ l → (μ₀ : Measure ℝ) ≠ expOfMean l) := by
  obtain ⟨ν, hν, μ₀, hlim, h0, h⟩ := exists_tendsto_law_dotProduct_tailVector hQ hcons hκ₀ hR
  refine ⟨ν, hν, μ₀, hlim, h0, h, fun hk => ?_, fun hk => not_integrable_and_ne_expOfMean h0 hk h⟩
  subst hk
  exact eq_expMeasure_one_of_integral_exp h0 fun t ht => by simpa using h t ht

open scoped Classical in
/-- **The limit law of a deep generation along the residue classes of the depth, the weights carried
by one residue.** Along `n ≡ r` modulo `H` the law of `gen_n / n` given a node at depth `n`
converges weakly, and the transform of the limit at `t w`, `w ≥ 0`, `t ≥ 0`, is
`1 - K k (R, 0) / κ_R`, as in `exists_tendsto_law_transformRecursion_residue`, where `K` solves the
recursion of the unrolled system reading `H w` at the rules `(S, r)` and `0` at the others. Here `Q`
is a proper law whose derivations all finish, `R` has critical height `k + 1`, `κ` is the tail
vector at that height, `H ≥ 1` is a common multiple of the periods of the critical classes of height
one that `R` reaches, and `u`, `v`, `ut` are the Perron vectors of the critical classes of the
unrolled system and the left entrance vectors of those of height one. -/
theorem exists_tendsto_law_transformRecursion_weights (hQ : G.IsProperLaw Q)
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
            (fun p => if p.2 = r then (H : ℝ) * w p.1 else 0) K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k (R, 0) / κ R := by
  obtain ⟨ν, hν, h⟩ := exists_tendsto_law_transformRecursion_residue hQ hcons hκ hR H hH huv hut
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨μ₀, hlim, hT⟩ := h r
  exact ⟨μ₀, hlim, fun w hw t ht K hK => hT w hw t ht K ((solvesTransformRecursion_congr_weights
    fun C hC h1 => dotProduct_readAtResidue_eq_dotProduct_ite (hut C hC h1).2.1 w r).2 hK)⟩

open scoped Classical in
/-- **The same at every proper law**, given that the derivation finishes: the transform of the limit
at `t w`, `w ≥ 0`, `t ≥ 0`, is `1 - K k (R, 0) / κ_R`, as in
`exists_tendsto_law_transformRecursion_residue_criticalHeight`, where `K` solves the recursion of
the unrolled system of the finite derivations reading `H w` at the rules `(S, r)` and `0` at the
others. Here `Q` is a proper law, `R` has critical height `k + 1`, `κ` is the tail vector at that
height of the law of the finite derivations, `H ≥ 1` is a common multiple of the periods, under `Q`,
of the critical classes of height one whose rules finish with probability one and through which a
finite derivation of positive probability from `R` passes, and `u`, `v`, `ut` are the Perron
vectors, under `Q`, of the critical classes of the unrolled system whose rules finish with
probability one and the left entrance vectors of those of height one. -/
theorem exists_tendsto_law_transformRecursion_weights_of_criticalHeight (hQ : G.IsProperLaw Q)
    {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector (G.finishingSystem Q hQ) k κ) {R : V}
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
            (fun p => if p.2 = r then (H : ℝ) * w p.1 else 0) K →
          ∫ x, Real.exp (-(t * (w ⬝ᵥ fun S => (x S : ℝ)))) ∂(μ₀ : Measure (V → ℝ≥0)) =
            1 - K k (R, 0) / κ R := by
  obtain ⟨ν, hν, h⟩ :=
    exists_tendsto_law_transformRecursion_residue_criticalHeight hQ hκ hR H hH huv hut
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨μ₀, hlim, hT⟩ := h r
  refine ⟨μ₀, hlim, fun w hw t ht K hK => hT w hw t ht K ((solvesTransformRecursion_congr_weights
    fun C hC h1 => ?_).2 hK)⟩
  obtain ⟨hC', hq⟩ := (isCriticalClass_depthUnrolledMod_finishingSystem_iff H hQ).1 hC
  exact dotProduct_readAtResidue_eq_dotProduct_ite
    ((isEntranceLeft_depthUnrolledMod_finishingSystem_iff hQ hq).2 (hut C hC' hq fun p hp =>
      (ruleHeight_depthUnrolledMod_finishingSystem H hQ p).symm.trans (h1 p hp))).2.1 w r

open scoped Classical in
/-- **The limit law of a weighted generation is the image of the joint limit law**, at a rule of
critical height one of a law whose derivations all finish: along the depths `n ≡ r` modulo `H` the
law of `⟨gen_n, w⟩ / n` given a node at depth `n`, `w ≥ 0`, converges weakly to the image of
`classMixVectorLaw` under `x ↦ ⟨x, w⟩`, and this image is a mixture of exponential laws. Here `Q` is
a proper law, `H ≥ 1` is a common multiple of the periods of the critical classes of height one that
`R` reaches, and the mixture is read at the Perron pairs, the depth-tail vector and the entrance
vectors of the height-one system unrolled by depth modulo `H`. -/
theorem exists_tendsto_law_image_classMixVectorLaw (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = 1) (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C →
      (∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C, (G.meanMatrix Q).Reachable R c) → ∃ (c₀ : C) (h : ℕ),
        ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix
        C (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u v
      κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (v C)
        (vt C))
    (hut : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (u C)
        (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) =
          (classMixVectorLaw (heightOneSystem (G.offspringSystem Q hQ.1)) H u v vt ut κ' r R).map
            (fun x => (fun S => (x S : ℝ)) ⬝ᵥ w) ∧
        (μ₀ : Measure ℝ) =
          classMixLaw (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u v vt ut
            κ' (readAtResidue (heightOneSystem (G.offspringSystem Q hQ.1)) H w r) (R, 0) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  obtain ⟨ν, hν, h⟩ :=
    exists_tendsto_law_dotProduct_classMixLaw hQ hcons hR H hH huv hκ' hvt hut hw
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨μ₀, hμ₀, hlim⟩ := h r
  exact ⟨μ₀, hμ₀.trans (map_dotProduct_classMixVectorLaw
    (reducibleCritical_depthUnrolledMod_heightOneSystem hQ hcons H hR.ge) huv hut κ' hw r R).symm,
    hμ₀, hlim⟩

open scoped Classical in
/-- **The same at every proper law**, given that the derivation finishes, at a rule of critical
height one. Here `Q` is a proper law, `w ≥ 0`, `H ≥ 1` is a common multiple of the periods, under
`Q`, of the critical classes of height one whose rules finish with probability one and through which
a finite derivation of positive probability from `R` passes, and the mixture is read at the Perron
pairs and the left entrance vectors under `Q` and at the depth-tail vector and the right entrance
vectors of the height-one system of the law of the finite derivations, all unrolled by depth modulo
`H`. -/
theorem exists_tendsto_law_image_classMixVectorLaw_of_criticalHeight (hQ : G.IsProperLaw Q) {R : V}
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
          (classMixVectorLaw (heightOneSystem (G.finishingSystem Q hQ)) H u v vt ut κ' r R).map
            (fun x => (fun S => (x S : ℝ)) ⬝ᵥ w) ∧
        (μ₀ : Measure ℝ) =
          classMixLaw (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u v vt ut
            κ' (readAtResidue (heightOneSystem (G.finishingSystem Q hQ)) H w r) (R, 0) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  obtain ⟨ν, hν, h⟩ :=
    exists_tendsto_law_dotProduct_classMixLaw_of_criticalHeight hQ hR H hH huv hκ' hvt hut hw
  have hcl := fun C => (isCriticalClass_unrolledHeightOne_finishing_iff hQ H (C := C)).1
  refine ⟨ν, hν, fun r => ?_⟩
  obtain ⟨μ₀, hμ₀, hlim⟩ := h r
  exact ⟨μ₀, hμ₀.trans (map_dotProduct_classMixVectorLaw
    (reducibleCritical_depthUnrolledMod_heightOneSystem (isProperLaw_finishingLaw hQ)
      (mass_finishingLaw hQ) H (R := R)
      (by rw [meanMatrix_finishingLaw, ruleHeight_extinctionDualRows hQ, hR]))
    (fun C hC => (isClassPerronPair_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (huv C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2))
    (fun C hC => (isEntranceLeft_unrolledHeightOne_finishing_iff hQ (hcl C hC).2.1
      (hcl C hC).2.2).2 (hut C (hcl C hC).1 (hcl C hC).2.1 (hcl C hC).2.2)) κ' hw r R).symm,
    hμ₀, hlim⟩

/-- **Where no critical class reaches another, every rule has critical height at most one**, so the
system of the rules of critical height at most one is the whole system. Here `Q` is a proper law and
the system is its offspring system. -/
theorem heightOneSystem_offspringSystem_eq_self (hQ : G.IsProperLaw Q)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c') :
    heightOneSystem (G.offspringSystem Q hQ.1) = G.offspringSystem Q hQ.1 := by
  refine heightOneSystem_eq_self fun R => ?_
  rw [meanMatrix_offspringSystem]
  by_contra h
  obtain ⟨C, hC, -, hh⟩ := exists_classHeight_eq_ruleHeight (M := G.meanMatrix Q) (R := R)
    (by omega)
  obtain ⟨C', hC', ⟨hne, c, hc, c', hc', hr⟩, -⟩ :=
    exists_classAbove_of_two_le (meanMatrix_nonneg_of_isProperLaw hQ) (C := C) (by omega)
  exact hNC C C' hC hC' hne c hc c' hc' hr

/-- **The same for the finite derivations**, where no critical class whose rules finish with
probability one reaches another. Here `Q` is a proper law. -/
theorem heightOneSystem_finishingSystem_eq_self (hQ : G.IsProperLaw Q)
    (hNC : ∀ C C', G.IsFinishingCriticalClass Q C → G.IsFinishingCriticalClass Q C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c') :
    heightOneSystem (G.finishingSystem Q hQ) = G.finishingSystem Q hQ := by
  have hM : G.withStop.meanMatrix (G.finishingLaw Q) = G.meanMatrix (G.extinctionDualRows Q) :=
    meanMatrix_finishingLaw Q
  have hcl : ∀ C, IsCriticalClass (G.withStop.meanMatrix (G.finishingLaw Q)) C ↔
      G.IsFinishingCriticalClass Q C := fun C => by rw [hM, isCriticalClass_extinctionDualRows_iff
          hQ]
  refine heightOneSystem_offspringSystem_eq_self (isProperLaw_finishingLaw hQ)
    fun C C' hC hC' hne c hc c' hc' => ?_
  have h1 := (hcl C).1 hC
  rw [hM, reachable_extinctionDualRows_iff_of_eq_one hQ (h1.2 c hc)]
  exact hNC C C' h1 ((hcl C').1 hC') hne c hc c' hc'

open scoped Classical in
/-- **The weights over one critical class add up to its weight on the grammar.** `Q` is a proper law
whose derivations all finish and no critical class of its mean matrix reaches another. For every
critical class `C` and every rule `R` the weights `π(R, 0)` of the critical classes over `C` of the
grammar unrolled by depth modulo `H`, read among the rules of critical height at most one, add up to
`π_C(R)`. Here `H ≥ 1`, and the weights are those of the mixtures at the Perron pairs, the
depth-tail vectors and the right entrance vectors of the two systems. -/
theorem sum_classMixWeight_unrolled_of_noCriticalReach (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    {u v vt : Set V → V → ℝ} {κ : V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hκ : IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ)
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) {H : ℕ} [NeZero H]
    {u' v' vt' : Set (V × ZMod H) → V × ZMod H → ℝ} {κ' : V × ZMod H → ℝ}
    (huv' : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix
        C (u' C) (v' C))
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u'
      v' κ')
    (hvt' : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) C (v' C)
        (vt' C))
    {C : Set V} (hC : IsCriticalClass (G.meanMatrix Q) C) (R : V) :
    ∑ Ct ∈ (criticalClasses
        (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H)).filter
        (fun Ct => ∀ p ∈ Ct, p.1 ∈ C),
      classMixWeight (depthUnrolledMod (heightOneSystem (G.offspringSystem Q hQ.1)) H) u' v' vt' κ'
          Ct (R, 0) =
        classMixWeight (G.offspringSystem Q hQ.1) u v vt κ C R := by
  rw [heightOneSystem_offspringSystem_eq_self hQ hNC] at huv' hκ' hvt' ⊢
  exact sum_classMixWeight_depthUnrolledMod (reducibleCritical_of_finish hQ hcons hNC ⟨C, hC⟩)
    huv hκ hvt huv' hκ' hvt' hC R 0

open scoped Classical in
/-- **The same at every proper law**: no critical class whose rules finish with probability one
reaches another, and the mixtures are those of the law conditioned on finishing. The vectors on the
unrolled grammar are those that `exists_tendsto_law_classMixVectorLaw_of_criticalHeight` reads. Here
`C` is a critical class whose rules finish with probability one, `H ≥ 1`, and the vectors on the
grammar are the Perron pairs under `Q` and the depth-tail vector and the right entrance vectors of
the law of the finite derivations. -/
theorem sum_classMixWeight_unrolled_of_isFinishingCriticalClass (hQ : G.IsProperLaw Q)
    (hNC : ∀ C C', G.IsFinishingCriticalClass Q C → G.IsFinishingCriticalClass Q C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    {u v vt : Set V → V → ℝ} {κ : V → ℝ}
    (huv : ∀ C, G.IsFinishingCriticalClass Q C → IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (hκ : IsDepthTailVector (G.finishingSystem Q hQ) u v κ)
    (hvt : ∀ C, G.IsFinishingCriticalClass Q C → IsEntranceRight (G.finishingSystem Q hQ) C (v C)
        (vt C))
    {H : ℕ} [NeZero H] {u' v' vt' : Set (V × ZMod H) → V × ZMod H → ℝ} {κ' : V × ZMod H → ℝ}
    (huv' : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u' C)
          (v' C))
    (hκ' : IsDepthTailVector (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u' v'
      κ')
    (hvt' : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      (∀ p ∈ C, G.extinctionVector Q p.1 = 1) → (∀ p ∈ C, G.criticalHeight Q p.1 = 1) →
        IsEntranceRight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C (v' C)
          (vt' C))
    {C : Set V} (hC : G.IsFinishingCriticalClass Q C) (R : V) :
    ∑ Ct ∈ (criticalClasses (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H)).filter
        (fun Ct => ∀ p ∈ Ct, p.1 ∈ C),
      classMixWeight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) u' v' vt' κ' Ct
          (R, 0) =
        classMixWeight (G.finishingSystem Q hQ) u v vt κ C R := by
  have hcl := fun C => isCriticalClass_extinctionDualRows_iff hQ (C := C)
  have hcl' := fun C => (isCriticalClass_unrolledHeightOne_finishing_iff hQ H (C := C)).1
  have huv₁ : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix C
        (u' C) (v' C) := fun C hC =>
    (isClassPerronPair_unrolledHeightOne_finishing_iff hQ (hcl' C hC).2.1 (hcl' C hC).2.2).2
      (huv' C (hcl' C hC).1 (hcl' C hC).2.1 (hcl' C hC).2.2)
  have hvt₁ : ∀ C, IsCriticalClass
      (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (heightOneSystem (G.finishingSystem Q hQ)) H) C (v' C)
        (vt' C) := fun C hC => hvt' C (hcl' C hC).1 (hcl' C hC).2.1 (hcl' C hC).2.2
  rw [heightOneSystem_finishingSystem_eq_self hQ hNC] at huv₁ hκ' hvt₁ ⊢
  refine sum_classMixWeight_depthUnrolledMod (F := G.finishingSystem Q hQ)
    (reducibleCritical_of_finish (isProperLaw_finishingLaw hQ) (mass_finishingLaw hQ)
      (fun C C' hC hC' hne c hc c' hc' => ?_) ⟨C, ?_⟩)
    (fun C hC => ?_) hκ (fun C hC => ?_)
    huv₁ hκ' hvt₁ ?_ R 0
  · rw [meanMatrix_finishingLaw] at hC hC' ⊢
    rw [reachable_extinctionDualRows_iff_of_eq_one hQ (((hcl C).1 hC).2 c hc)]
    exact hNC C C' ((hcl C).1 hC) ((hcl C').1 hC') hne c hc c' hc'
  · rw [meanMatrix_finishingLaw]
    exact (hcl C).2 hC
  · have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
      meanMatrix_finishingLaw Q
    rw [hM] at hC ⊢
    exact isClassPerronPair_extinctionDualRows hQ ((hcl C).1 hC) (huv C ((hcl C).1 hC))
  · have hM : (G.finishingSystem Q hQ).meanMatrix = G.meanMatrix (G.extinctionDualRows Q) :=
      meanMatrix_finishingLaw Q
    rw [hM] at hC
    exact hvt C ((hcl C).1 hC)
  · exact (congrArg (IsCriticalClass · C) (meanMatrix_finishingLaw Q)).mpr ((hcl C).2 hC)

end PricedGrammars.Skeleton
