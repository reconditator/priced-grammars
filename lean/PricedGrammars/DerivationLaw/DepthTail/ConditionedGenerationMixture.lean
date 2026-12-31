/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
import PricedGrammars.Classical.NonnegMatrix.BlockTriangular
import PricedGrammars.Classical.NonnegMatrix.CyclicClassPowerLimits
import PricedGrammars.Classical.Probability.LaplaceContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalClassPowerResidues
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosingLaw
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedDirection
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationResidues
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClasses
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitResidues

/-!
# The mixture law of a conditioned generation along residue classes

Let `Q` be a proper law whose derivations all finish, no critical class reaching another, and let
`w ≥ 0` weigh the rules. Where the critical classes have periods, the law of `⟨gen_n, w⟩ / n` given
a node at depth `n` need not converge along all `n`. This module proves that it converges weakly
along `n ≡ r` modulo `H`, for every common multiple `H ≥ 1` of the periods, and names the limit: a
mixture of exponential laws (`DepthTail.classMixLaw`) over the critical classes of the system
unrolled by depth modulo `H`. Each of these is one set `depthUnrolledClass` of one critical class of
the grammar, and the weights of those over one critical class add up to its weight.

## Main results

* `exists_tendsto_law_classMixLaw_residue` — the weak limit along `n ≡ r` modulo `H`.
* `exists_tendsto_law_classMixLaw_of_aperiodic` — aperiodic critical classes: the weak limit along
  all `n`, with no hypothesis on the powers of the mean matrix; the mixture of the unrolled system
  is then the mixture of the grammar, for every `H` and `r`.
* `exists_eq_depthUnrolledClass` — the critical class of the system, and the residue, that a
  critical class of the unrolled system comes from.
* `sum_classMixWeight_depthUnrolledMod` — the weights over one critical class add up to its weight.
* `tendsto_pow_mulVec_residue_classMixMean` — the means, read on the powers of the mean matrix.
* `integral_exp_neg_mul_classMixLaw` — the Laplace transform of the mixture.
* `reducibleCritical_of_finish` — a proper law whose derivations all finish, with a critical class
  and no critical class reaching another, meets the hypotheses of the depth tail.

## Modeling decisions

* The Perron pairs, the depth-tail vector and the entrance vectors of the unrolled system enter as
  data with their defining properties; `exists_perron_depthTail_entrance_vectors` gives them.
* The weights of the mixture at a rule are read at residue zero; the means read `w` through
  `readAtResidue` at the residue `r`.
* Convergence along a residue class is convergence along the filter
  `atTop ⊓ 𝓟 {n | (n : ZMod H) = r}`.

## Scope

* Finite skeletons, proper laws whose derivations all finish, no critical class reaching another,
  rules that reach a critical class. The law read is that of one weighting `w ≥ 0` of the generation
  vector.

## Tags

critical branching, conditioned derivations, period, mixture of exponential laws, depth residue
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory PricedGrammars.DepthTail MonotonePolySystem
open scoped Topology Matrix

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The Laplace transform of the mixture**: `Σ_C π_C(R) / (1 + t λ_C(w))` at every `t ≥ 0`. Here
the system is probabilistic with mean matrix of spectral radius one, no critical class reaches
another, each has a production with two references into it, `(u C, v C)` are the Perron pairs of its
critical classes, `vt C` and `ut C` their right and left entrance vectors, `w ≥ 0`, `κ` is the
vector that divides the weights and `κ_R > 0`. -/
theorem integral_exp_neg_mul_classMixLaw (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} {vt ut : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V} (hR : 0 < κ R) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, Real.exp (-t * x) ∂(classMixLaw F u v vt ut κ w R) =
      ∑ C ∈ criticalClasses F, classMixWeight F u v vt κ C R /
        (1 + t * classMixMean F u v ut w C) := by
  have hmem : ∀ C ∈ criticalClasses F, IsCriticalClass F.meanMatrix C := fun C hC => by
    simpa [criticalClasses] using hC
  have hint : ∀ C ∈ criticalClasses F, Integrable (fun x : ℝ => Real.exp (-t * x))
      (ENNReal.ofReal (classMixWeight F u v vt κ C R) • expOfMean (classMixMean F u v ut w C)) :=
    fun C hC => by
      have := isProbabilityMeasure_expOfMean (classMixMean_nonneg hF huv hut hw (hmem C hC))
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      exact integrable_exp_neg_mul_of_ae_nonneg aemeasurable_id (ae_nonneg_expOfMean _) ht
  unfold classMixLaw
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hnn : 0 ≤ classMixWeight F u v vt κ C R :=
    div_nonneg ((hvt C (hmem C hC)).1 R)
      (mul_pos (classConstant_pos hF (hmem C hC) (huv C (hmem C hC))) hR).le
  rw [integral_smul_measure, ENNReal.toReal_ofReal hnn,
    integral_exp_neg_mul_expOfMean (classMixMean_nonneg hF huv hut hw (hmem C hC)) ht,
    smul_eq_mul, mul_one_div]

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]

open scoped Classical in
/-- **Which critical class a critical class of the unrolled system comes from.** Over every
critical class `Ct` of the unrolled system lies one critical class `C` of the system, and for
every period `h ∣ H` of `C` with cyclic class map `φ` there is one residue `s` modulo `h` with
`Ct = depthUnrolledClass s`: the pairs `(S, i)`, `S` in `C`, with `φ S - i = s`. -/
theorem exists_eq_depthUnrolledClass
    {Ct : Set (V × ZMod H)} (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct) :
    ∃! C : Set V, IsCriticalClass F.meanMatrix C ∧ (∀ p ∈ Ct, p.1 ∈ C) ∧
      ∀ (c₀ : C) (h : ℕ) (hdvd : h ∣ H) (φ : C → ZMod h),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h →
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsCyclicClassMap c₀ h φ →
        ∃! s : ZMod h, Ct = depthUnrolledClass hdvd φ s := by
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
  obtain ⟨p, hp⟩ := hCt.1.nonempty
  refine ⟨C, ⟨hC, hsub, fun c₀ h hdvd φ hper hφ => ?_⟩, fun C' hC' =>
    IsClass.eq_of_mem hC'.1.1 hC.1 (hC'.2.1 p hp) (hsub p hp)⟩
  have h1 :=
    eq_depthUnrolledClass_of_isCriticalClass hC hper hdvd hφ hCt ⟨p.1, hsub p hp⟩ (i := p.2) hp
  exact ⟨_, h1, fun s hs => depthUnrolledClass_injective hC hper hdvd hφ (hs.symm.trans h1)⟩

open scoped Classical in
/-- **The weights over one critical class add up to its weight.** In a reducible critical system let
`π` be the weights of the mixture of the system and `π'` those of the unrolled system. For every
critical class `C`, every rule `R` and residue `i`, the sum of `π'(R, i)` over the critical classes
of the unrolled system that lie over `C` is `π_C(R)`. Here `π` and `π'` are read at the Perron
pairs, the depth-tail vectors and the right entrance vectors of the two systems. -/
theorem sum_classMixWeight_depthUnrolledMod (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {vt : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    {u' v' : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv' : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u' C) (v' C))
    {κ' : V × ZMod H → ℝ} (hκ' : IsDepthTailVector (depthUnrolledMod F H) u' v' κ')
    {vt' : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt' : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod F H) C (v' C) (vt' C))
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C) (R : V) (i : ZMod H) :
    ∑ Ct ∈ (criticalClasses (depthUnrolledMod F H)).filter (fun Ct => ∀ p ∈ Ct, p.1 ∈ C),
      classMixWeight (depthUnrolledMod F H) u' v' vt' κ' Ct (R, i) =
        classMixWeight F u v vt κ C R := by
  have hFt := reducibleCritical_depthUnrolledMod F H hF
  have hκκ := eq_of_isDepthTailVector_depthUnrolledMod H hF huv hκ huv' hκ'
  set s := (criticalClasses (depthUnrolledMod F H)).filter (fun Ct => ∀ p ∈ Ct, p.1 ∈ C) with hs
  have hmem : ∀ Ct, Ct ∈ s ↔ IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧ ∀ p ∈ Ct,
    p.1 ∈ C :=
    fun Ct => by simp [hs, criticalClasses]
  set b : V × ZMod H → ℝ :=
    ∑ Ct ∈ s, (classConstant (depthUnrolledMod F H) (u' Ct) (v' Ct))⁻¹ • vt' Ct with hb
  set b' : V × ZMod H → ℝ := fun p => (classConstant F (u C) (v C))⁻¹ * vt C p.1 with hb'
  have hbb : b = b' := by
    refine eq_of_mulVec_apply_eq (F := depthUnrolledMod F H) hFt.radius.le
      (N := {p | ∀ Ct, IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct → p ∉ Ct})
      (fun Ct hCt c hc hcN => hcN Ct hCt hc) (fun p _ => ?_) (fun p _ => ?_) fun p hp => ?_
    · rw [hb, Matrix.mulVec_sum]
      refine congrFun (Finset.sum_congr rfl fun Ct hCt => ?_) p
      rw [Matrix.mulVec_smul, (hvt' Ct ((hmem Ct).1 hCt).1).2.1]
    · obtain ⟨S, j⟩ := p
      rw [meanMatrix_depthUnrolledMod_mulVec]
      change (F.meanMatrix *ᵥ ((classConstant F (u C) (v C))⁻¹ • vt C)) S = _
      rw [Matrix.mulVec_smul, (hvt C hC).2.1]
      rfl
    · obtain ⟨C₀, hC₀, hpC₀⟩ : ∃ Ct, IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧
        p ∈ Ct := by
        by_contra hno
        exact hp fun Ct hCt hpCt => hno ⟨Ct, hCt, hpCt⟩
      obtain ⟨D, hD, hDsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hC₀
      have hzero : ∀ Ct ∈ s, Ct ≠ C₀ →
          (classConstant (depthUnrolledMod F H) (u' Ct) (v' Ct))⁻¹ * vt' Ct p = 0 :=
            fun Ct hCt hne => by
        have hCt' := ((hmem Ct).1 hCt).1
        rw [(hvt' Ct hCt').2.2.2 p fun c hc =>
          hFt.noCriticalReach C₀ Ct hC₀ hCt' hne.symm p hpC₀ c hc, mul_zero]
      have hbp : b p = ∑ Ct ∈ s, (classConstant (depthUnrolledMod F H) (u' Ct) (v' Ct))⁻¹ *
        vt' Ct p := by
        rw [hb, Finset.sum_apply]
        rfl
      rw [hbp]
      by_cases hpC : p.1 ∈ C
      · have hDC : D = C := IsClass.eq_of_mem hD.1 hC.1 (hDsub p hpC₀) hpC
        have hC₀s : C₀ ∈ s := (hmem C₀).2 ⟨hC₀, hDC ▸ hDsub⟩
        rw [Finset.sum_eq_single_of_mem C₀ hC₀s hzero, (hvt' C₀ hC₀).2.2.1 p hpC₀, mul_comm,
          ← div_eq_mul_inv, ← hκ'.on_class C₀ hC₀ p hpC₀, hκκ p.1 p.2, hκ.on_class C hC p.1 hpC,
          div_eq_inv_mul, ← (hvt C hC).2.2.1 p.1 hpC]
      · have hDC : D ≠ C := fun h => hpC (h ▸ hDsub p hpC₀)
        rw [Finset.sum_eq_zero fun Ct hCt => hzero Ct hCt fun h =>
          hpC (((hmem Ct).1 hCt).2 p (h ▸ hpC₀)), hb']
        change 0 = (classConstant F (u C) (v C))⁻¹ * vt C p.1
        rw [(hvt C hC).2.2.2 p.1 fun c hc =>
          hF.noCriticalReach D C hD hC hDC p.1 (hDsub p hpC₀) c hc, mul_zero]
  have h1 : ∀ Ct ∈ s, classMixWeight (depthUnrolledMod F H) u' v' vt' κ' Ct (R, i) =
      (classConstant (depthUnrolledMod F H) (u' Ct) (v' Ct))⁻¹ * vt' Ct (R, i) / κ R := fun Ct _ =>
        by
    rw [classMixWeight, hκκ R i, ← div_div, div_eq_inv_mul (vt' Ct (R, i))]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, classMixWeight, ← div_div,
    div_eq_inv_mul (vt C R)]
  have h2 := congrFun hbb (R, i)
  rw [hb, Finset.sum_apply] at h2
  exact congrArg (· / κ R) h2

open scoped Classical in
/-- **The means of the mixture along a residue class, on the powers of the mean matrix.** Let
`H` be a common multiple of the periods of the critical classes of a reducible critical system,
`Ct` a critical class of the unrolled system with depth-tail vector `κ'`, `(c, i) ∈ Ct`, `w ≥ 0`
and `r` a residue. Along `n ≡ r - i` modulo `H`, `(M ^ n w)_c` tends to `λ κ'(c, i)`, `λ` the
mean of `Ct` in the mixture for the residue `r`. -/
theorem tendsto_pow_mulVec_residue_classMixMean (hF : ReducibleCritical F)
    (hH : ∀ C : Set V, IsCriticalClass F.meanMatrix C → ∃ (c₀ : C) (h : ℕ),
      (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u C) (v C))
    {κ' : V × ZMod H → ℝ} (hκ' : IsDepthTailVector (depthUnrolledMod F H) u v κ')
    {ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod F H) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) {Ct : Set (V × ZMod H)}
    (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct) {c : V} {i : ZMod H}
      (hc : (c, i) ∈ Ct) :
    Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) c)
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r - i})
      (𝓝 (classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) Ct * κ' (c, i))) := by
  have hFt := reducibleCritical_depthUnrolledMod F H hF
  have hB := classConstant_pos hFt hCt (huv Ct hCt)
  have hres : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ∀ ρ : ZMod H, ∃ L : ℝ,
      Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) R)
        (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) (𝓝 L) := fun C hC R hR ρ => by
    obtain ⟨c₀, h, hper, hdvd⟩ := hH C hC
    exact exists_tendsto_pow_mulVec_residue hF hC hper hdvd hw hR ρ
  have h1 := tendsto_pow_mulVec_class hFt hCt (huv Ct hCt) (hut Ct hCt)
    (readAtResidue_nonneg F H hw r)
      (exists_tendsto_meanMatrix_depthUnrolledMod_pow_mulVec F H hres r Ct hCt) (c, i) hc
  have h2 : (ut Ct ⬝ᵥ readAtResidue F H w r) * v Ct (c, i) =
      classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) Ct * κ' (c, i) := by
    rw [hκ'.on_class Ct hCt (c, i) hc, classMixMean]
    field_simp
  rw [h2] at h1
  refine (h1.mono_left inf_le_left).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with n hn
  have hn' : (n : ZMod H) = r - i := hn
  rw [meanMatrix_depthUnrolledMod_pow_mulVec_readAtResidue, hn', add_sub_cancel, sub_self,
    ZMod.val_zero, add_zero]

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The hypotheses of the depth tail hold as soon as the derivations finish.** `Q` is a proper
law whose derivations all finish, with a critical class and no critical class reaching another.
Then the offspring system of `Q` is reducible critical: its mean matrix has spectral radius one
and every critical class has a production of positive probability with two references into the
class. -/
theorem reducibleCritical_of_finish {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    (hC : ∃ C, IsCriticalClass (G.meanMatrix Q) C) :
    ReducibleCritical (G.offspringSystem Q hQ.1) := by
  classical
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨C, hC⟩ := hC
  have : Nonempty V := hC.1.nonempty.to_subtype.map Subtype.val
  refine ⟨isProbabilistic_offspringSystem hQ, le_antisymm hrad ?_, hNC, hBR⟩
  exact hC.2.symm.le.trans
    (Matrix.spectralRadius_blockOn_le (G.offspringSystem Q hQ.1).meanMatrix_nonneg C)

open scoped Classical in
/-- **The mixture law of a conditioned generation along residue classes.** `Q` is a proper law
whose derivations all finish, and no critical class of its mean matrix reaches another; `H ≥ 1`
is a common multiple of the periods of the critical classes; `R` is a rule that reaches a
critical class; `w ≥ 0`; `r` is a residue modulo `H`. Along `n ≡ r` modulo `H`, the law of
`⟨gen_n, w⟩ / n` given a node at depth `n` converges weakly to the mixture of exponential laws
`Σ π_C(R, 0) Exp(mean λ_C)` of the unrolled system: `C` runs over its critical classes, `π_C =
ṽ^C / (B_C κ')` with its entrance vectors, constants and depth-tail vector, and `λ_C = B_C ⟨ũ^C,
w_r⟩`, `w_r` the vector that reads `w` at `r`. Each such `C` comes from one critical class of
the grammar (`exists_eq_depthUnrolledClass`). -/
theorem exists_tendsto_law_classMixLaw_residue {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    (H : ℕ) [NeZero H]
    (hH : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C → ∃ (c₀ : C) (h : ℕ),
      ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u C) (v C))
    {κ' : V × ZMod H → ℝ}
    (hκ' : IsDepthTailVector (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v κ')
    {vt ut : Set (V × ZMod H) → V × ZMod H → ℝ}
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧ ∃ c ∈ C, (G.meanMatrix Q).Reachable R c)
    (r : ZMod H) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) = classMixLaw (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u v vt ut κ'
          (readAtResidue (G.offspringSystem Q hQ.1) H w r) (R, 0) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  classical
  have hF := reducibleCritical_of_finish hQ hcons hNC (hR.imp fun _ h => h.1)
  have hFt := reducibleCritical_depthUnrolledMod _ H hF
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF.probabilistic
  have hw' := readAtResidue_nonneg (G.offspringSystem Q hQ.1) H hw r
  -- the rule is alive in the unrolled system
  obtain ⟨u₀, v₀, κ₀, -, -, huv₀, hκ₀, hpos, -, -⟩ := exists_perron_depthTail_entrance_vectors hF
  have hR0 : 0 < κ' (R, 0) := by
    rw [eq_of_isDepthTailVector_depthUnrolledMod H hF huv₀ hκ₀ huv hκ' R 0]
    exact (hpos R).2 hR
  have hR1 : 1 ≤ ruleHeight (G.meanMatrix Q) R := by
    exact (one_le_ruleHeight_iff (G.offspringSystem Q hQ.1).meanMatrix_nonneg).2 hR
  have hp : ∀ n : ℕ, IsProbabilityMeasure
      (((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) := fun n => by
    have := cond_isProbabilityMeasure (toMeasure_lt_height_ne_zero hQ hcons hR1 n)
    exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  refine ⟨fun n => ⟨_, hp n⟩, fun n => rfl,
    ⟨_, isProbabilityMeasure_classMixLaw hFt huv hκ' hvt hut hw' hR0⟩, rfl, ?_⟩
  refine tendsto_inf_principal_residue_of_tendsto r
    (ProbabilityMeasure.tendsto_of_tendsto_integral_exp_neg_mul_of_ae_nonneg
      (fun m => ?_) ?_ fun t ht => ?_)
  · exact (ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Ici).2
      (ae_of_all _ fun τ => div_nonneg
        (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hw S)) (Nat.cast_nonneg _))
  · change ∀ᵐ x ∂(classMixLaw _ u v vt ut κ' _ (R, 0)), 0 ≤ x
    unfold classMixLaw
    rw [ae_finsetSum_measure_iff]
    exact fun C _ => MeasureTheory.Measure.ae_smul_measure (ae_nonneg_expOfMean _) _
  · change Tendsto _ atTop (𝓝 (∫ x, Real.exp (-t * x) ∂(classMixLaw _ u v vt ut κ' _ (R, 0))))
    rw [integral_exp_neg_mul_classMixLaw hFt huv hvt hut hw' hR0 ht.le]
    have hlim := (tendsto_integral_cond_exp_residue (G.offspringSystem Q hQ.1) H hF huv hκ' vt ut
      hvt hut hw (fun C hC S hS ρ => by
        obtain ⟨c₀, h, hper, hdvd⟩ := hH C hC
        exact exists_tendsto_pow_mulVec_residue hF hC hper hdvd hw hS ρ) r R hR0 ht.le).congr
      fun n => integral_cond_exp_generationVector_eq_derivCensus Q hQ hcons w R t n
    refine hlim.comp (tendsto_inf.2 ⟨tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m
      (Nat.pos_of_ne_zero (NeZero.ne H))).trans (Nat.le_add_right _ _)) tendsto_id,
      tendsto_principal.2 (Eventually.of_forall fun m => ?_)⟩)
    change ((H * m + r.val : ℕ) : ZMod H) = r
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]

open scoped Classical in
/-- **The mixture law of a conditioned generation, aperiodic critical classes.** `Q` is a proper
law whose derivations all finish, no critical class of its mean matrix reaches another, and
every critical class is aperiodic; `R` is a rule that reaches a critical class and `w ≥ 0`. The
law of `⟨gen_n, w⟩ / n` given a node at depth `n` converges weakly, along all `n`, to the
mixture of exponential laws over the critical classes of the grammar; nothing is assumed on the
powers of the mean matrix. For every `H ≥ 1` and every residue `r`, `H = 1` included, the
mixture of the unrolled system is the same law. -/
theorem exists_tendsto_law_classMixLaw_of_aperiodic {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    (hNC : ∀ C C', IsCriticalClass (G.meanMatrix Q) C → IsCriticalClass (G.meanMatrix Q) C' →
      C ≠ C' → ∀ c ∈ C, ∀ c' ∈ C', ¬ (G.meanMatrix Q).Reachable c c')
    (hper : ∀ C : Set V, IsCriticalClass (G.meanMatrix Q) C → ∃ c₀ : C,
      ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ)
    {vt ut : Set V → V → ℝ}
    (hvt : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (G.meanMatrix Q) C →
      IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V}
    (hR : ∃ C, IsCriticalClass (G.meanMatrix Q) C ∧ ∃ c ∈ C, (G.meanMatrix Q).Reachable R c) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (ν n : Measure ℝ) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ,
        (μ₀ : Measure ℝ) = classMixLaw (G.offspringSystem Q hQ.1) u v vt ut κ w R ∧
        Tendsto ν atTop (𝓝 μ₀) ∧
        ∀ (H : ℕ) [NeZero H] (r : ZMod H) (u' v' vt' ut' : Set (V × ZMod H) → V × ZMod H → ℝ)
          (κ' : V × ZMod H → ℝ),
          (∀ C, IsCriticalClass (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C →
            IsClassPerronPair (depthUnrolledMod (G.offspringSystem Q hQ.1) H).meanMatrix C (u' C)
              (v' C) ∧
            IsEntranceRight (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (v' C) (vt' C) ∧
            IsEntranceLeft (depthUnrolledMod (G.offspringSystem Q hQ.1) H) C (u' C) (ut' C)) →
          IsDepthTailVector (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u' v' κ' →
          classMixLaw (depthUnrolledMod (G.offspringSystem Q hQ.1) H) u' v' vt' ut' κ'
            (readAtResidue (G.offspringSystem Q hQ.1) H w r) (R, 0) = (μ₀ : Measure ℝ) := by
  classical
  have hF := reducibleCritical_of_finish hQ hcons hNC (hR.imp fun _ h => h.1)
  have hκR : 0 < κ R := by
    obtain ⟨C, hC, c, hc, hRc⟩ := hR
    have hnn := (G.offspringSystem Q hQ.1).meanMatrix_nonneg
    have hcpos : 0 < κ c := by
      rw [hκ.on_class C hC c hc]
      exact div_pos ((huv C hC).1 c hc).2 (DepthTail.classConstant_pos hF hC (huv C hC))
    obtain ⟨m, hm0, hm⟩ := hRc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
    exact pos_of_reachable hnn hκ.nonneg hκ.fixed hcpos m R hm
  have hconv : ∀ C, IsCriticalClass (G.meanMatrix Q) C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((G.meanMatrix Q ^ k) *ᵥ w) R) atTop (𝓝 (L R)) := fun C hC =>
    exists_tendsto_pow_mulVec_of_aperiodic hF.probabilistic hF.radius.le hF.branching
      (fun D hD _ => hper D hD) hw C hC
      fun c _ => ruleHeight_le_one_of_forall_not_reachable
        (G.offspringSystem Q hQ.1).meanMatrix_nonneg hNC c
  obtain ⟨-, hlib⟩ := entranceVectors_depthTailVector_rowsLaw_eq_sum G Q hQ hF.radius hNC
    hF.branching u v huv κ hκ
  obtain ⟨ν, hν, μ₀, hμ₀, hlim⟩ := (hlib vt hvt).2.2 ut hut hcons w hw hconv R hκR
  refine ⟨ν, hν, μ₀, hμ₀, hlim, fun H _ r u' v' vt' ut' κ' hdata hκ' => ?_⟩
  obtain ⟨ν', hν', μ₁, hμ₁, hlim'⟩ := exists_tendsto_law_classMixLaw_residue hQ hcons hNC H
    (fun C hC => (hper C hC).imp fun c₀ hc₀ => ⟨1, hc₀, one_dvd H⟩) (fun C hC => (hdata C hC).1)
    hκ' (fun C hC => (hdata C hC).2.1) (fun C hC => (hdata C hC).2.2) hw hR r
  have hνν : ν' = ν := funext fun n => Subtype.ext ((hν' n).trans (hν n).symm)
  have hne : (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r} : Filter ℕ).NeBot := by
    refine Tendsto.neBot (f := fun m : ℕ => H * m + r.val) (x := atTop)
      (tendsto_inf.2 ⟨tendsto_atTop_mono (fun m => (Nat.le_mul_of_pos_left m
        (Nat.pos_of_ne_zero (NeZero.ne H))).trans (Nat.le_add_right _ _)) tendsto_id,
        tendsto_principal.2 (Eventually.of_forall fun m => ?_)⟩)
    change ((H * m + r.val : ℕ) : ZMod H) = r
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  rw [hνν] at hlim'
  rw [← hμ₁, tendsto_nhds_unique hlim' (hlim.mono_left inf_le_left)]

end PricedGrammars.Skeleton
