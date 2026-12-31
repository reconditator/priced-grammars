/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.PolynomialSystem.DepthUnrolledModulo
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
public import PricedGrammars.DerivationLaw.DepthTail.TransformLimit
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.YaglomLimit
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalClassPowerResidues
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TailVectorFamily

/-!
# Transform limits along residue classes of the generation number

When critical classes are periodic the means of a weighting need not converge. Read along a residue
class `n ≡ r` modulo a common multiple `H` of the periods, they do: the system unrolled by depth has
a transform limit for the weighting that reads `w` at `r`. This module derives from it the limits of
the exponential start and the conditioned transforms of the generation vector along `n ≡ r`, on the
system and on the grammar.

## Main results

* `exists_isTransformLimit_depthUnrolledMod` — the transform limit of the unrolled system exists,
  with no convergence hypothesis on the weighting.
* `IsTransformLimit.tendsto_residue` — the limits of the exponential start along `n ≡ r`.
* `IsTransformLimit.tendsto_integral_cond_exp_residue` — the transform of the generation vector
  given survival, along `n ≡ r`, on the system.
* `IsTransformLimit.exists_one_sub_div_mem_residue` — these limits tend to one as `t → 0`.
* `exists_tendsto_pow_mulVec_of_aperiodic` — with aperiodic critical classes of height one the means
  converge for every nonnegative weighting.
* `PricedGrammars.Skeleton.tendsto_laplace_cond_lt_height_residue` — the same limit on the grammar.
* `PricedGrammars.Skeleton.exists_pos_tendsto_laplace_residue` — on the grammar, for some modulus,
  with no hypothesis on the periods.

## Modeling decisions

* The residue is carried by `MonotonePolySystem.depthUnrolledMod`, the weighting by `readAtResidue`.
* The transform is that of the generation vector paired with `w` and divided by `n`, given that
  generation `n` is not empty.

## Scope

* Finite systems of radius at most one with branching critical classes; the grammar statements ask a
  proper law whose derivations all finish.

## Tags

critical branching, residue class, Laplace transform, conditioned generation
-/

@[expose] public section

open Filter MonotonePolySystem MultitypeGaltonWatson MeasureTheory PricedGrammars.DepthTail
open scoped Matrix Topology ProbabilityTheory

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V] (H : ℕ) [NeZero H]

/-- The tail vectors of the system unrolled by depth are those of the system, at every residue. -/
theorem IsTailVector.depthUnrolledMod
    {k : ℕ} {κ : V → ℝ} (hκ : IsTailVector F k κ) :
    IsTailVector (MonotonePolySystem.depthUnrolledMod F H) k (fun p => κ p.1) := by
  refine ⟨fun p => hκ.nonneg p.1, ?_, ?_⟩
  · rintro ⟨R, i⟩ hp
    have h := hκ.tendsto R (by
      have := mt (le_ruleHeight_depthUnrolledMod_iff (F := F) H (k + 2) R i).2 (by omega)
      omega)
    refine h.congr fun n => ?_
    have e : (MonotonePolySystem.depthUnrolledMod F H).evalReal^[n] 0 (R, i) = F.evalReal^[n] 0 R :=
      iterate_evalReal_depthUnrolledMod F H 0 n R i
    rw [e]
  · rintro ⟨R, i⟩
    rw [ruleHeight_depthUnrolledMod (R, i)]
    exact hκ.pos_iff R

open scoped Classical in
/-- **The means of a weighting converge along residue classes at a critical class of height one**,
modulo any multiple `H` of the period of the class. Here the system is probabilistic, of spectral
radius at most one, with a production with two references into the class on every critical class,
and `w ≥ 0`. -/
theorem exists_tendsto_pow_mulVec_residue_height_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C : Set V} (hC : IsCriticalClass F.meanMatrix C)
    (hCL : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H) {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {R : V} (hR : R ∈ C) (ρ : ZMod H) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ((F.meanMatrix ^ n) *ᵥ w) R)
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = ρ}) (𝓝 L) := by
  have hL : ∀ R ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1}, ∀ S, F.meanMatrix R S ≠ 0 →
      S ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := fun R hR S hM =>
    Nat.le_of_lt_succ (ruleHeight_lt_closed F 2 R (Nat.lt_succ_of_le hR) S hM)
  have hRC := reducibleCritical_heightOneSystem F hF hrad hBR hC hCL
  have hC' : IsCriticalClass (heightOneSystem F).meanMatrix C :=
    (isCriticalClass_stopOutside_iff F hL).2 ⟨hC, fun c hc => hCL c hc⟩
  have e : (heightOneSystem F).meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) =
      F.meanMatrix.submatrix (Subtype.val : C → V) (Subtype.val : C → V) := by
    ext a b
    simp only [Matrix.submatrix_apply]
    have ha : (a : V) ∈ {S : V | ruleHeight F.meanMatrix S ≤ 1} := hCL a.1 a.2
    rw [meanMatrix_stopOutside_apply, if_pos ha]
  obtain ⟨L, hLim⟩ := exists_tendsto_pow_mulVec_residue hRC hC' (c₀ := c₀) (h := h)
    (by rw [e]; exact hper) hdvd hw hR ρ
  refine ⟨L, hLim.congr fun n => ?_⟩
  refine Finset.sum_congr rfl fun T _ => ?_
  change ((heightOneSystem F).meanMatrix ^ n) R T * w T = (F.meanMatrix ^ n) R T * w T
  rw [meanMatrix_stopOutside_pow_apply F hL n R (hCL R hR) T]

open scoped Classical in
/-- **The vector that reads `w` at a residue has convergent means on the critical classes of height
one of the unrolled system**, when `H` is a multiple of the periods of the critical classes of
height one. Here the system is probabilistic, of spectral radius at most one, with a production with
two references into the class on every critical class, and `w ≥ 0`. -/
theorem exists_tendsto_meanMatrix_depthUnrolledMod_pow_height_one (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    (hH : ∀ C : Set V, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ (c₀ : C) (h : ℕ),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) (Ct : Set (V × ZMod H))
    (hCt : IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct)
    (hCtL : ∀ p ∈ Ct, ruleHeight (depthUnrolledMod F H).meanMatrix p ≤ 1) :
    ∃ L : V × ZMod H → ℝ, ∀ p ∈ Ct, Tendsto
      (fun k : ℕ => (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ readAtResidue F H w r) p) atTop
        (𝓝 (L p)) := by
  have hM := F.meanMatrix_nonneg
  obtain ⟨C, hC, hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt
  obtain ⟨p₀, hp₀⟩ := hCt.1.nonempty
  have hCL : ∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1 := fun c hc => by
    have h1 : ruleHeight (depthUnrolledMod F H).meanMatrix (p₀.1, p₀.2) ≤ 1 := hCtL p₀ hp₀
    have h2 := mt (le_ruleHeight_depthUnrolledMod_iff (F := F) H 2 p₀.1 p₀.2).2 (by omega)
    have h3 := ruleHeight_le_of_reachable hM (hC.1.connected p₀.1 (hsub p₀ hp₀) c hc)
    omega
  obtain ⟨c₀, h, hper, hdvd⟩ := hH C hC hCL
  have key : ∀ p : V × ZMod H, ∃ l : ℝ, p ∈ Ct → Tendsto
      (fun k : ℕ => (((depthUnrolledMod F H).meanMatrix ^ k) *ᵥ readAtResidue F H w r) p) atTop
        (𝓝 l) := by
    rintro ⟨R, i⟩
    by_cases hp : (R, i) ∈ Ct
    · obtain ⟨L, hL⟩ :=
        exists_tendsto_pow_mulVec_residue_height_one H hF hrad hBR hC hCL hper hdvd hw
        (hsub _ hp) (r - i)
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

open scoped Classical in
/-- **The transform limit of the unrolled system exists with no convergence hypothesis on the
weighting.** `H` is a multiple of the periods of the critical classes of height one, `r` a residue
modulo `H`, and the weighting of the unrolled system reads `w` at `r`. Here `w ≥ 0`, `t ≥ 0`, and
the system is probabilistic, of spectral radius at most one, with a production with two references
into the class on every critical class and at least one critical class. -/
theorem exists_isTransformLimit_depthUnrolledMod (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    (hH : ∀ C : Set V, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ (c₀ : C) (h : ℕ),
        (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h ∧ h ∣ H)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) {t : ℝ} (ht : 0 ≤ t) :
    ∃ K, IsTransformLimit (depthUnrolledMod F H) t (readAtResidue F H w r) K := by
  obtain ⟨c, hc⟩ := hC₀.1.nonempty
  obtain ⟨Ct, hCt, -, -⟩ := IsCriticalClass.exists_depthUnrolledMod H hC₀ hc (0 : ZMod H)
  exact exists_isTransformLimit (isProbabilistic_depthUnrolledMod H hF)
    (spectralRadius_depthUnrolledMod_le H hrad)
    (branching_depthUnrolledMod H hBR) hCt (fun p => readAtResidue_nonneg F H hw r p)
    (fun Ct' hCt' hL' => exists_tendsto_meanMatrix_depthUnrolledMod_pow_height_one H hF hrad hBR hH
      hw r Ct' hCt' hL') ht

/-- **The limits along a residue class.** `K` is the transform limit of the unrolled system for
the vector that reads `w` at `r`. At a rule `R` of critical height at most `j + 1`, along `n ≡
r` modulo `H`, `(n + 1) ^ (2 ^ (-j)) (1 - 𝔉^n(exp(-t w / n))_R) → K j (R, 0)`. -/
theorem IsTransformLimit.tendsto_residue
    {w : V → ℝ} {r : ZMod H}
    {t : ℝ} {K : ℕ → V × ZMod H → ℝ}
      (hK : IsTransformLimit (depthUnrolledMod F H) t (readAtResidue F H w r) K)
    (j : ℕ) {R : V} (hR : ruleHeight F.meanMatrix R ≤ j + 1) :
    Tendsto (fun n : ℕ =>
      (1 - F.evalReal^[n] (expStart t w n) R) / Real.decayScale ((1 / 2 : ℝ) ^ j) n)
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 (K j (R, 0))) := by
  have h := (hK.tendsto j (R, 0)
    (by
      have := mt (le_ruleHeight_depthUnrolledMod_iff (F := F) H (j + 2) R 0).1 (by omega)
      omega)).mono_left
      (inf_le_left : atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r} ≤ atTop)
  refine h.congr' ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn
  have hn' : (n : ZMod H) = r := hn
  have e : (fun S => expStart t (readAtResidue F H w r) n (S, (0 : ZMod H) + (n : ZMod H))) =
      expStart t w n := by
    funext S
    change Real.exp (-(t * readAtResidue F H w r (S, (0 : ZMod H) + (n : ZMod H))) / n) =
      Real.exp (-(t * w S) / n)
    rw [zero_add, hn', readAtResidue_self]
  rw [iterate_evalReal_depthUnrolledMod, e]

open scoped Classical in
/-- The Laplace transform of `⟨Z_n, w⟩ / n` at `t`, given that generation `n` is not empty, tends
along a filter of generations to `1 - A / κ R`, `A` the limit of the scaled exponential start along
that filter and `κ` the tail vector at critical height `k + 1`, at a rule `R` of that height. Here
`w ≥ 0`, `t ≥ 0`, the filter is finer than `atTop` and every offspring measure is a probability law.
-/
theorem IsTailVector.tendsto_integral_cond_exp_of_tendsto
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector F k κ) {R : V} (hR : ruleHeight F.meanMatrix R = k + 1)
    {l : Filter ℕ} (hl : l ≤ atTop) {A : ℝ}
    (hA : Tendsto (fun n : ℕ => (1 - F.evalReal^[n] (expStart t w n) R) /
      Real.decayScale ((1 / 2 : ℝ) ^ k) n) l (𝓝 A)) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}]) l
      (𝓝 (1 - A / κ R)) := by
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  have hR2 := ((hκ.pos_iff R).1 hκR).2
  have hg : genFun F.offspringMeasure = F.evalReal :=
    funext (MonotonePolySystem.genFun_offspringMeasure F)
  have hs : ∀ n : ℕ, expStart t w n ∈ Set.Icc (0 : V → ℝ) 1 := fun n => expStart_mem ht hw n
  have hκl := (hκ.tendsto R hR2).mono_left hl
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)) (f := l)).sub (hA.div hκl hκR.ne')
  refine hlim.congr' ?_
  filter_upwards [hκl.eventually (lt_mem_nhds hκR)] with n hnR
  have hy : 0 < 1 - F.evalReal^[n] 0 R := by
    by_contra hcon
    have : (1 - F.evalReal^[n] 0 R) / Real.decayScale ((1 / 2 : ℝ) ^ k) n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) (Real.decayScale_pos _ n).le
    linarith
  have hint : ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}] =
      (F.evalReal^[n] (expStart t w n) R - F.evalReal^[n] 0 R) /
        (1 - F.evalReal^[n] 0 R) := by
    rw [← hg, ← integral_cond_prod_pow_generationVector_single _ R (hs n) n]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [expStart, ← Real.exp_nat_mul, ← Real.exp_sum, dotProduct,
      Finset.sum_div, Finset.mul_sum]
    refine (congrArg Real.exp (Finset.sum_congr rfl fun S _ ↦ ?_)).symm
    ring
  rw [hint]
  have hs0 := (Real.decayScale_pos ((1 / 2 : ℝ) ^ k) n).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hs0, eq_div_iff hy.ne', sub_mul, one_mul,
    div_mul_cancel₀ _ hy.ne']
  ring

open scoped Classical in
/-- **The conditioned generation along a residue class (system form).** `K` is the transform limit
of the unrolled system for the vector that reads `w` at `r`, `κ` the tail vector at critical height
`k + 1`. At a rule `R` of that height, given that generation `n` is not empty, along `n ≡ r` modulo
`H` the Laplace transform of `⟨Z_n, w⟩ / n` at `t` tends to `1 - K k (R, 0) / κ R`. Here `w ≥ 0`,
`t ≥ 0` and every offspring measure is a probability law. -/
theorem IsTransformLimit.tendsto_integral_cond_exp_residue
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {r : ZMod H}
    {K : ℕ → V × ZMod H → ℝ}
      (hK : IsTransformLimit (depthUnrolledMod F H) t (readAtResidue F H w r) K) {k : ℕ}
    {κ : V → ℝ} (hκ : IsTailVector F k κ) {R : V} (hR : ruleHeight F.meanMatrix R = k + 1) :
    Tendsto (fun n : ℕ => ∫ ω, Real.exp (-t *
        ((fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n))
        ∂(offspringArrayLaw F.offspringMeasure)[|{ω |
          generationVector (Pi.single R 1) n ω ≠ 0}])
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 (1 - K k (R, 0) / κ R)) :=
  IsTailVector.tendsto_integral_cond_exp_of_tendsto hw ht hκ hR inf_le_left
    (hK.tendsto_residue H k hR.le)

open scoped Classical in
/-- **The residue limits lose no mass as `t → 0`**: for every index `k`, residue `r` and `η > 0`
there is `δ > 0` such that for `0 ≤ t < δ` the transform limit of the unrolled system satisfies
`K k (R, 0) ≤ η κ R` at every rule `R`, `κ` the tail vector at critical height `k + 1`. Here the
system is probabilistic, of spectral radius at most one, with a production with two references into
the class on every critical class and at least one critical class, and `w ≥ 0`. -/
theorem IsTransformLimit.exists_forall_le_mul_tailVector_residue (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {C₀ : Set V} (hC₀ : IsCriticalClass F.meanMatrix C₀)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → ∀ K,
      IsTransformLimit (depthUnrolledMod F H) t (readAtResidue F H w r) K → ∀ κ,
        IsTailVector F k κ →
        ∀ R, K k (R, 0) ≤ η * κ R := by
  obtain ⟨c, hc⟩ := hC₀.1.nonempty
  obtain ⟨Ct, hCt, -, -⟩ := IsCriticalClass.exists_depthUnrolledMod H hC₀ hc (0 : ZMod H)
  obtain ⟨δ, hδ, h⟩ := exists_forall_le_mul_tailVector (isProbabilistic_depthUnrolledMod H hF)
    (spectralRadius_depthUnrolledMod_le H hrad)
    (branching_depthUnrolledMod H hBR) hCt (fun p => readAtResidue_nonneg F H hw r p) k hη
  exact ⟨δ, hδ, fun t ht htδ K hK κ hκ R =>
    h t ht htδ K hK (fun p => κ p.1) (IsTailVector.depthUnrolledMod H hκ) (R, 0)⟩

open scoped Classical in
/-- **The residue limits tend to one as `t → 0`**: at a rule `R` of critical height `k + 1`, for
every residue `r` and every `η > 0` there is `δ > 0` such that for `0 ≤ t < δ` the limit
`1 - K k (R, 0) / κ R` lies in `[1 - η, 1]`. Here the system is probabilistic, of spectral radius at
most one, with a production with two references into the class on every critical class, and `w ≥ 0`.
-/
theorem IsTransformLimit.exists_one_sub_div_mem_residue (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) {k : ℕ} {R : V}
    (hR : ruleHeight F.meanMatrix R = k + 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → ∀ K,
      IsTransformLimit (depthUnrolledMod F H) t (readAtResidue F H w r) K → ∀ κ,
        IsTailVector F k κ →
        1 - η ≤ 1 - K k (R, 0) / κ R ∧ 1 - K k (R, 0) / κ R ≤ 1 := by
  have hMnn := F.meanMatrix_nonneg
  obtain ⟨C₀, hC₀, -⟩ :=
    (one_le_ruleHeight_iff hMnn).1 (show 1 ≤ ruleHeight F.meanMatrix R by omega)
  obtain ⟨δ, hδ, h⟩ := exists_forall_le_mul_tailVector_residue H hF hrad hBR hC₀ hw r k hη
  refine ⟨δ, hδ, fun t ht htδ K hK κ hκ => ?_⟩
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  have h1 := h t ht htδ K hK κ hκ R
  have h2 : K k (R, 0) / κ R ≤ η := by rw [div_le_iff₀ hκR]; exact h1
  have h3 : 0 ≤ K k (R, 0) / κ R := div_nonneg (hK.nonneg k (R, 0)) hκR.le
  constructor <;> linarith

end

section

variable {V : Type*} [Fintype V] {F : MonotonePolySystem V} [DecidableEq V]

open scoped Classical in
/-- **With aperiodic critical classes of height one, the means of every nonnegative weighting
converge there.** Here the system is probabilistic, of spectral radius at most one, with a
production with two references into the class on every critical class. -/
theorem exists_tendsto_pow_mulVec_of_aperiodic (hF : F.IsProbabilistic)
    (hrad : spectralRadius ℂ (F.meanMatrix.map Complex.ofReal) ≤ 1)
    (hBR : ∀ C, IsCriticalClass F.meanMatrix C → ∃ R ∈ C, ∃ k, 0 < F.coeff R k ∧
      2 ≤ ∑ S, if S ∈ C then F.exponent R k S else 0)
    (hper : ∀ C : Set V, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ c₀ : C, (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) :
    ∀ C, IsCriticalClass F.meanMatrix C → (∀ c ∈ C, ruleHeight F.meanMatrix c ≤ 1) →
      ∃ Lim : V → ℝ, ∀ R ∈ C,
        Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ w) R) atTop (𝓝 (Lim R)) := by
  intro C hC hCL
  obtain ⟨c₀, hc₀⟩ := hper C hC hCL
  have e : (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod 1) = 0} : Filter ℕ) = atTop := by
    have h : {n : ℕ | (n : ZMod 1) = 0} = Set.univ :=
      Set.eq_univ_of_forall fun n => Subsingleton.elim (α := Fin 1) _ _
    rw [h, Filter.principal_univ, inf_top_eq]
  have key : ∀ R : V, ∃ l : ℝ, R ∈ C →
      Tendsto (fun k : ℕ => (F.meanMatrix ^ k *ᵥ w) R) atTop (𝓝 l) := by
    intro R
    by_cases hR : R ∈ C
    · obtain ⟨L, hL⟩ := exists_tendsto_pow_mulVec_residue_height_one 1 hF hrad hBR hC hCL hc₀
        (dvd_refl 1) hw hR (0 : ZMod 1)
      rw [e] at hL
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose Lim hLim using key
  exact ⟨Lim, hLim⟩

end

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

section

variable {V : Type*} [Fintype V] [DecidableEq V] (H : ℕ) [NeZero H]

open scoped Classical in
/-- **The conditioned generation along a residue class, on the grammar.** `Q` is a proper law whose
derivations all finish, `K` the transform limit of the unrolled offspring system for the vector that
reads `w` at `r`, `κ` the tail vector at critical height `k + 1`, `R` a rule of that height. Given a
node at depth `n`, along `n ≡ r` modulo `H` the Laplace transform of `⟨gen_n, w⟩ / n` at `t` tends
to `1 - K k (R, 0) / κ R`. Here `w ≥ 0` and `t ≥ 0`. -/
theorem tendsto_laplace_cond_lt_height_residue {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) {t : ℝ} (ht : 0 ≤ t) {r : ZMod H}
    {K : ℕ → V × ZMod H → ℝ}
    (hK : IsTransformLimit (depthUnrolledMod (G.offspringSystem Q hQ.1) H) t
      (readAtResidue (G.offspringSystem Q hQ.1) H w r) K) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
      ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
        {τ | n < DerivationLaw.height τ}]).map
        (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n))
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 (1 - K k (R, 0) / κ R)) := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    (G.offspringSystem Q hQ.1).isProbabilityMeasure_offspringMeasure hF
  obtain ⟨hrad, -⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  exact (hK.tendsto_integral_cond_exp_residue H hw ht hκ hR).congr fun n =>
    (MeasureTheory.integral_map (f := fun x : ℝ => Real.exp (-t * x))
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

open scoped Classical in
/-- **On the grammar, the limit transform along a residue class tends to one as `t → 0`.** Here `Q`
is a proper law whose derivations all finish, `w ≥ 0`, and the limit is `1 - K k (R, 0) / κ R` at a
rule `R` of critical height `k + 1`, with `κ` the tail vector at that height and `K` the transform
limit of the unrolled offspring system for the vector that reads `w` at the residue `r`. -/
theorem exists_one_sub_div_mem_residue_of_finish {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1)
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S) (r : ZMod H) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → ∀ K,
      IsTransformLimit (depthUnrolledMod (G.offspringSystem Q hQ.1) H) t
        (readAtResidue (G.offspringSystem Q hQ.1) H w r) K →
      ∀ κ, IsTailVector (G.offspringSystem Q hQ.1) k κ →
        1 - η ≤ 1 - K k (R, 0) / κ R ∧ 1 - K k (R, 0) / κ R ≤ 1 := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  exact IsTransformLimit.exists_one_sub_div_mem_residue H hF hrad hBR hw r hR hη

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- **The conditioned generation on the grammar, with no hypothesis on the periods.** `Q` is a
proper law whose derivations all finish. There is a modulus `m + 1` such that at every rule `R`
of critical height `k + 1`, with `κ` the tail vector, for every weighting `w ≥ 0` and residue
`r`: for every `t ≥ 0` the unrolled offspring system has a transform limit `K`, and given a node
at depth `n`, along `n ≡ r`, the Laplace transform of `⟨gen_n, w⟩ / n` at `t` tends to `1 - K k
(R, 0) / κ R`; and these limits tend to one as `t → 0`. -/
theorem exists_pos_tendsto_laplace_residue {G : Skeleton V} (Q : G.ProdFun)
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) :
    ∃ m : ℕ, ∀ (k : ℕ) (R : V), ruleHeight (G.meanMatrix Q) R = k + 1 →
      ∀ κ : V → ℝ, IsTailVector (G.offspringSystem Q hQ.1) k κ →
      ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ r : ZMod (m + 1),
        (∀ t : ℝ, 0 ≤ t → ∃ K : ℕ → V × ZMod (m + 1) → ℝ,
          IsTransformLimit (depthUnrolledMod (G.offspringSystem Q hQ.1) (m + 1)) t
            (readAtResidue (G.offspringSystem Q hQ.1) (m + 1) w r) K ∧
          Tendsto (fun n : ℕ => ∫ x, Real.exp (-t * x) ∂
            ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
              {τ | n < DerivationLaw.height τ}]).map
              (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n))
            (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod (m + 1)) = r}) (𝓝 (1 - K k (R, 0) / κ R))) ∧
        ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 ≤ t → t < δ → ∀ K,
          IsTransformLimit (depthUnrolledMod (G.offspringSystem Q hQ.1) (m + 1)) t
            (readAtResidue (G.offspringSystem Q hQ.1) (m + 1) w r) K →
          1 - η ≤ 1 - K k (R, 0) / κ R ∧ 1 - K k (R, 0) / κ R ≤ 1 := by
  have hF := Skeleton.isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  obtain ⟨H, hH0, hH⟩ := exists_pos_forall_isPeriod_dvd (G.offspringSystem Q hQ.1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hH0.ne'
  refine ⟨m, fun k R hR κ hκ w hw r => ⟨fun t ht => ?_, fun η hη => ?_⟩⟩
  · obtain ⟨C₀, hC₀, -⟩ := (one_le_ruleHeight_iff (G.offspringSystem Q hQ.1).meanMatrix_nonneg).1
      (show 1 ≤ ruleHeight (G.offspringSystem Q hQ.1).meanMatrix R from
        (Nat.succ_le_succ (Nat.zero_le k)).trans hR.ge)
    obtain ⟨K, hK⟩ := exists_isTransformLimit_depthUnrolledMod (m + 1) hF hrad hBR hC₀
      (fun C hC _ => hH C hC) hw r ht
    exact ⟨K, hK, tendsto_laplace_cond_lt_height_residue (m + 1) Q hQ hcons hw ht hK hκ hR⟩
  · obtain ⟨δ, hδ, h⟩ := exists_one_sub_div_mem_residue_of_finish (m + 1) Q hQ hcons hw r hR hη
    exact ⟨δ, hδ, fun t ht htδ K hK => h t ht htδ K hK κ hκ⟩

end

end PricedGrammars.Skeleton
