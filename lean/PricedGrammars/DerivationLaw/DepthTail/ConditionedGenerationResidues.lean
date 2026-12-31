/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailDeepGeneration
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# The conditioned generation along residue classes, reducible critical systems

In a reducible critical system no critical class reaches another. When the means of a weighting
converge only along residue classes modulo `H`, this module reads the system unrolled by depth and
proves the limit of the Laplace transform of `⟨Z_n, w⟩ / n` given survival along each residue of
`n`, a mixture of exponential transforms. It also transfers the result to the derivations of a
grammar.

## Main results

* `exists_perron_depthTail_entrance_vectors` — the Perron, depth-tail and entrance vectors exist.
* `exists_tendsto_meanMatrix_depthUnrolledMod_pow_mulVec` — residue-wise convergence of the means
  gives convergence on the unrolled system.
* `eq_of_isDepthTailVector_depthUnrolledMod` — the depth-tail vector of the unrolled system is that
  of the system.
* `tendsto_integral_cond_exp_residue` — the conditioned generation along a residue class.
* `Skeleton.integral_cond_exp_generationVector_eq_derivCensus` — the same transform read on the
  derivations.

## Modeling decisions

* The residue is carried by `MonotonePolySystem.depthUnrolledMod`, the weighting by `readAtResidue`.
* The mixture runs over the critical classes of the unrolled system.

## Scope

* Finite reducible critical systems: no critical class reaches another, and each has a branching
  production.

## Tags

critical branching, residue class, conditioned generation, mixture
-/

@[expose] public section

open Filter MonotonePolySystem MultitypeGaltonWatson MeasureTheory
open scoped Matrix Topology ProbabilityTheory

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The data of the reducible critical depth tail exist**: Perron pairs, the depth-tail vector
(positive exactly at the rules that reach a critical class) and the entrance vectors. -/
theorem exists_perron_depthTail_entrance_vectors {F : MonotonePolySystem V}
    (hF : ReducibleCritical F) :
    ∃ (u v : Set V → V → ℝ) (κ : V → ℝ) (vt ut : Set V → V → ℝ),
      (∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C)) ∧
      IsDepthTailVector F u v κ ∧
      (∀ R, 0 < κ R ↔ ∃ C, IsCriticalClass F.meanMatrix C ∧
        ∃ c ∈ C, Matrix.Reachable F.meanMatrix R c) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C)) ∧
      (∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C)) := by
  classical
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily F.meanMatrix_nonneg
  obtain ⟨-, κ, hκ, hpos⟩ := exists_isDepthTailVector hF huv
  have h1 : ∀ C : Set V, ∃ x : V → ℝ, IsCriticalClass F.meanMatrix C →
      IsEntranceRight F C (v C) x := fun C => by
    by_cases hC : IsCriticalClass F.meanMatrix C
    · obtain ⟨x, hx⟩ := exists_isEntranceRight hF hC (huv C hC)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hC⟩
  have h2 : ∀ C : Set V, ∃ x : V → ℝ, IsCriticalClass F.meanMatrix C →
      IsEntranceLeft F C (u C) x := fun C => by
    by_cases hC : IsCriticalClass F.meanMatrix C
    · obtain ⟨x, hx⟩ := exists_isEntranceLeft hF hC (huv C hC)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose vt hvt using h1
  choose ut hut using h2
  exact ⟨u, v, κ, vt, ut, huv, hκ, hpos, hvt, hut⟩

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] (F : MonotonePolySystem V) (H : ℕ) [NeZero H]

/-- **The means converge on the critical classes of the unrolled system** as soon as the powers of
the mean matrix applied to `w` converge along every residue class at the rules of the critical
classes. Here the means on the unrolled system are those of the vector that reads `w` at a residue
`r` (`readAtResidue`). -/
theorem exists_tendsto_meanMatrix_depthUnrolledMod_pow_mulVec {w : V → ℝ}
    (hres : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ∀ ρ : ZMod H, ∃ L : ℝ,
      Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) R)
        (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) (𝓝 L))
    (r : ZMod H) (Ct : Set (V × ZMod H))
    (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct) :
    ∃ L : V × ZMod H → ℝ, ∀ p ∈ Ct, Tendsto
      (fun k : ℕ => (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ readAtResidue F H w r) p) atTop
        (𝓝 (L p)) := by
  classical
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
  have key : ∀ p : V × ZMod H, ∃ l : ℝ, p ∈ Ct → Tendsto
      (fun k : ℕ => (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ readAtResidue F H w r) p) atTop
        (𝓝 l) := by
    rintro ⟨R, i⟩
    by_cases hp : (R, i) ∈ Ct
    · obtain ⟨L, hL⟩ := hres C hC R (hsub _ hp) (r - i)
      refine ⟨L, fun _ => ?_⟩
      have he : Tendsto (fun k : ℕ => k + (r - (i + (k : ZMod H))).val) atTop
          (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r - i}) := by
        refine tendsto_inf.2 ⟨tendsto_atTop_mono (fun k => Nat.le_add_right _ _) tendsto_id,
          tendsto_principal.2 (Eventually.of_forall fun k => ?_)⟩
        change ((k + (r - (i + (k : ZMod H))).val : ℕ) : ZMod H) = r - i
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        ring
      refine (hL.comp he).congr fun k => ?_
      rw [Function.comp_apply, meanMatrix_depthUnrolledMod_pow_mulVec_readAtResidue]
    · exact ⟨0, fun h => absurd h hp⟩
  choose L hL using key
  exact ⟨L, hL⟩

/-- **The depth-tail vector of the unrolled system is that of the system.** Here the system is
probabilistic with mean matrix of spectral radius one, no critical class reaches another, each has a
production with two references into it, and the two depth-tail vectors are read at the Perron pairs
of the two systems. -/
theorem eq_of_isDepthTailVector_depthUnrolledMod {F : MonotonePolySystem V} (H : ℕ) [NeZero H]
    (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ)
    {u' v' : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv' : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u' C) (v' C))
    {κ' : V × ZMod H → ℝ} (hκ' : IsDepthTailVector (depthUnrolledMod F H) u' v' κ') (R : V)
      (i : ZMod H) :
    κ' (R, i) = κ R := by
  have h1 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hF huv hκ) R
  have h2 := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible
    (reducibleCritical_depthUnrolledMod F H hF) huv' hκ') (R, i)
  refine tendsto_nhds_unique (h2.congr fun n => ?_) h1
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply]
  rw [iterate_evalReal_depthUnrolledMod]
  rfl

/-- **The conditioned generation along a residue class, Laplace form.** Let the system be reducible
critical (no critical class reaches another, each has a branching production), `H ≥ 1`, and `w ≥ 0`
such that the powers of the mean matrix applied to `w` converge along every residue class modulo `H`
at the rules of the critical classes. Then along `n ≡ r` modulo `H`, given that generation `n` is
not empty, the Laplace transform of `⟨Z_n, w⟩ / n` from one rule `R` tends to a mixture of
exponential transforms, read on the unrolled system: weights `π_C(R, 0)` over its critical classes
and means `λ_C` of the vector that reads `w` at `r`. Here `κ_(R, 0) > 0`, `t ≥ 0`, and the weights
and means are read at the Perron pairs, the depth-tail vector `κ` and the entrance vectors of the
unrolled system. -/
theorem tendsto_integral_cond_exp_residue [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    (hF : ReducibleCritical F) {u v : Set (V × ZMod H) → V × ZMod H → ℝ}
    (huv : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsClassPerronPair (depthUnrolledMod F H).meanMatrix C (u C) (v C))
    {κ : V × ZMod H → ℝ} (hκ : IsDepthTailVector (depthUnrolledMod F H) u v κ)
    (vt ut : Set (V × ZMod H) → V × ZMod H → ℝ)
    (hvt : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceRight (depthUnrolledMod F H) C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass (depthUnrolledMod F H).meanMatrix C →
      IsEntranceLeft (depthUnrolledMod F H) C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hres : ∀ C, IsCriticalClass F.meanMatrix C → ∀ R ∈ C, ∀ ρ : ZMod H, ∃ L : ℝ,
      Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) R)
        (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) (𝓝 L))
    (r : ZMod H) (R : V) (hR : 0 < κ (R, 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}])
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r})
      (𝓝 (∑ C ∈ criticalClasses (depthUnrolledMod F H),
        classMixWeight (depthUnrolledMod F H) u v vt κ C (R, 0) /
        (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C))) := by
  classical
  have hFt := reducibleCritical_depthUnrolledMod F H hF
  have hgw : ∀ p, 0 ≤ readAtResidue F H w r p := readAtResidue_nonneg F H hw r
  have hconv := exists_tendsto_meanMatrix_depthUnrolledMod_pow_mulVec F H hres r
  have hmem : ∀ C ∈ criticalClasses (depthUnrolledMod F H),
    IsCriticalClass (depthUnrolledMod F H).meanMatrix C :=
    fun C hC => by simpa [criticalClasses] using hC
  have hB : ∀ C ∈ criticalClasses (depthUnrolledMod F H), 0 <
    classConstant (depthUnrolledMod F H) (u C) (v C) :=
    fun C hC => classConstant_pos hFt (hmem C hC) (huv C (hmem C hC))
  have hlam : ∀ C ∈ criticalClasses (depthUnrolledMod F H),
      0 ≤ classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C := fun C hC =>
    mul_nonneg (hB C hC).le (dotProduct_nonneg_of_nonneg (hut C (hmem C hC)).1 hgw)
  have hκsum := hκ.eq_sum_entranceRight hFt hvt
  have hdt := tendsto_mul_one_sub_iterate_reducible hFt huv hκ
  have hP := tendsto_mul_one_sub_iterate_exp_reducible hFt huv vt ut hvt hut hgw hconv ht
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hs : ∀ n : ℕ, (fun S ↦ Real.exp (-(t * w S) / n)) ∈ Set.Icc (0 : V → ℝ) 1 := fun n ↦
    ⟨fun S ↦ (Real.exp_pos _).le, fun S ↦ Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (mul_nonneg ht (hw S))) (Nat.cast_nonneg n))⟩
  have hlim := ((tendsto_pi_nhds.1 hdt (R, 0)).sub (tendsto_pi_nhds.1 hP (R, 0))).div
    (tendsto_pi_nhds.1 hdt (R, 0)) hR.ne'
  have hval : (κ (R, 0) - (∑ C ∈ criticalClasses (depthUnrolledMod F H),
        ((classConstant (depthUnrolledMod F H) (u C) (v C))⁻¹ *
        (t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C /
          (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C))) • vt C)
            (R, 0)) /
        κ (R, 0) = ∑ C ∈ criticalClasses (depthUnrolledMod F H),
        classMixWeight (depthUnrolledMod F H) u v vt κ C (R, 0) /
          (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C) := by
    have hk : κ (R, 0) = ∑ C ∈ criticalClasses (depthUnrolledMod F H),
        (classConstant (depthUnrolledMod F H) (u C) (v C))⁻¹ * vt C (R, 0) := by
      conv_lhs => rw [hκsum]
      simp
    have hnum : κ (R, 0) - (∑ C ∈ criticalClasses (depthUnrolledMod F H),
        ((classConstant (depthUnrolledMod F H) (u C) (v C))⁻¹ *
        (t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C /
          (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C))) • vt C)
            (R, 0) =
        ∑ C ∈ criticalClasses (depthUnrolledMod F H),
          (classConstant (depthUnrolledMod F H) (u C) (v C))⁻¹ * vt C (R, 0) /
          (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C) := by
      rw [Finset.sum_apply]
      conv_lhs => rw [hk]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun C hC => ?_
      have h2 :
        (1 + t * classMixMean (depthUnrolledMod F H) u v ut (readAtResidue F H w r) C) ≠ 0 := by
        have := mul_nonneg ht (hlam C hC); positivity
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hnum, Finset.sum_div]
    refine Finset.sum_congr rfl fun C hC => ?_
    have h1 := (hB C hC).ne'
    have h3 := hR.ne'
    unfold classMixWeight
    field_simp
  rw [← hval]
  refine (hlim.mono_left inf_le_left).congr' ?_
  have hev1 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}, n ≠ 0 :=
    (eventually_ne_atTop 0).filter_mono inf_le_left
  have hev2 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r},
      0 < ((n : ℝ) • (1 - (depthUnrolledMod F H).evalReal^[n] 0)) (R, 0) :=
    ((tendsto_pi_nhds.1 hdt (R, 0)).eventually (lt_mem_nhds hR)).filter_mono inf_le_left
  have hev3 : ∀ᶠ n : ℕ in atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}, (n : ZMod H) = r :=
    eventually_inf_principal.2 (Eventually.of_forall fun n hn => hn)
  filter_upwards [hev1, hev2, hev3] with n hn hnR hnr
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h0 : (depthUnrolledMod F H).evalReal^[n] 0 (R, 0) = F.evalReal^[n] 0 R := by
    rw [iterate_evalReal_depthUnrolledMod]
    rfl
  have h1 : (depthUnrolledMod F H).evalReal^[n]
      (fun p => Real.exp (-(t * readAtResidue F H w r p) / n)) (R, 0) =
      F.evalReal^[n] (fun S ↦ Real.exp (-(t * w S) / n)) R := by
    rw [iterate_evalReal_depthUnrolledMod]
    simp only [zero_add, hnr, readAtResidue_self]
  have hy : 0 < 1 - (F.evalReal)^[n] 0 R := by
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul] at hnR
    rw [h0] at hnR
    exact pos_of_mul_pos_right hnR n.cast_nonneg
  have hint : ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}] =
      ((F.evalReal)^[n] (fun S ↦ Real.exp (-(t * w S) / n)) R - (F.evalReal)^[n] 0 R) /
        (1 - (F.evalReal)^[n] 0 R) := by
    rw [← hg, ← integral_cond_prod_pow_generationVector_single _ R (hs n) n]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [← Real.exp_nat_mul, ← Real.exp_sum, dotProduct, Finset.sum_div, Finset.mul_sum]
    refine (congrArg Real.exp (Finset.sum_congr rfl fun S _ ↦ ?_)).symm
    ring
  rw [hint]
  simp only [Pi.div_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  rw [h0, h1]
  field_simp
  ring

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplace transform of `⟨gen_n, w⟩ / n` given a node at depth `n`, read on the derivations of
a grammar, is the one read on the branching process of its offspring system. Here `Q` is a proper
law whose derivations all finish. -/
theorem integral_cond_exp_generationVector_eq_derivCensus {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (w : V → ℝ) (R : V) (t : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (-t * ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
      ∂(offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|{ω |
        generationVector (Pi.single R 1) n ω ≠ 0}] =
    ∫ x, Real.exp (-t * x) ∂
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n) := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF
  exact (MeasureTheory.integral_map (f := fun x : ℝ => Real.exp (-t * x))
      (φ := fun ω => (fun S => (MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω
        S : ℝ)) ⬝ᵥ w / n)
      (μ := (MultitypeGaltonWatson.offspringArrayLaw
        (G.offspringSystem Q hQ.1).offspringMeasure)[|
          {ω | MultitypeGaltonWatson.generationVector (Pi.single R 1) n ω ≠ 0}])
      (((Measurable.of_discrete
        (f := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w / n)).comp
        (MultitypeGaltonWatson.measurable_generationVector _ n)).aemeasurable)
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      ).symm.trans
      (congrArg (fun m => ∫ x, Real.exp (-t * x) ∂m)
        ((Measure.map_map (g := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w / n)
            (f := fun τ : G.Derivation R => DerivationLaw.derivCensus τ n)
            Measurable.of_discrete Measurable.of_discrete).symm.trans
          ((congrArg (fun μ => μ.map (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w / n))
            (Skeleton.map_derivCensus_cond_lt_height hQ hcons R n)).trans
            (Measure.map_map Measurable.of_discrete
              (MultitypeGaltonWatson.measurable_generationVector _ n))))).symm

end PricedGrammars.Skeleton
