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
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailShiftedAssembly
public import PricedGrammars.DerivationLaw.DepthTail.TailVector
import PricedGrammars.Classical.MeasureTheory.AlmostSureLimits
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.DepthTail.ConditionedGenerationLaw
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledClasses
import PricedGrammars.DerivationLaw.DepthTail.DepthUnrolledCriticalClasses
import PricedGrammars.DerivationLaw.DepthTail.NearRootGivenDepth
import PricedGrammars.DerivationLaw.DepthTail.TailVectorRecursion
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitOneClass
import PricedGrammars.DerivationLaw.DepthTail.TransformLimitResidues
import PricedGrammars.DerivationLaw.SizeLaw.CriticalClassBranching

/-!
# The direction of a conditioned generation

At a proper law whose derivations all finish, when a rule reaches one critical class of height one,
and enters it at one residue of its period, the limit of the generation vector over `n` is a random
variable `W` times a fixed vector, along each residue class of `n`. This module proves it from the
limits of the exponential start: at an aperiodic class there is one direction, the left entrance
vector scaled by the class constant; at a periodic class entered at one residue there is one
direction for each residue of `n`, turned into the next by the mean matrix.

## Main results

* `IsCriticalClass.exists_unique_depthUnrolledMod_of_phase` — the one critical class of the
  unrolled system over a class entered at one residue.
* `tendsto_iterate_residue_of_depthUnrolledMod` — limits of the iterates of the unrolled system are
  limits along a residue class.
* `exists_tendsto_law_smul_of_tendsto_iterate` — from the limits of the exponential start to the
  limit law `W • u`.
* `exists_tendsto_law_smul_entranceLeft` — one aperiodic class of height one: one direction.
* `exists_tendsto_law_smul_residue` — one class of height one entered at one residue: one direction
  per residue.

## Modeling decisions

* `W` is carried by its law, a probability measure on `ℝ` with transform
  `1 - (t / (1 + t)) ^ (2 ^ (-k))`.
* The class is entered at one residue when all walks from the rule to one rule of the class have
  lengths congruent modulo the period.

## Scope

* Finite skeletons, proper laws whose derivations all finish, rules of positive critical height that
  reach exactly one critical class of height one. Other rules are not treated here.

## Tags

conditioned derivations, entrance vector, critical height, period
-/

@[expose] public section

open Filter MeasureTheory PricedGrammars.DepthTail MonotonePolySystem Matrix
open scoped Topology ProbabilityTheory NNReal

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {H : ℕ} [NeZero H]

/-- **Limits on the unrolled system are limits along a residue class.** Let the unrolled system
start from the exponential start of the vector that reads `w` at the residue `r`. If one minus its
`n`-th iterate at `(R, 0)`, divided by `a n`, tends to `A` along all `n`, then so does the same
quotient for the system at `R`, started from the exponential start of `w`, along `n ≡ r` modulo `H`.
-/
theorem tendsto_iterate_residue_of_depthUnrolledMod {w : V → ℝ} {r : ZMod H} {t : ℝ} {R : V}
    {a : ℕ → ℝ}
    {A : ℝ} (h : Tendsto (fun n : ℕ =>
      (1 - (depthUnrolledMod F H).evalReal^[n] (expStart t (readAtResidue F H w r) n) (R, 0)) / a n)
        atTop
      (𝓝 A)) :
    Tendsto (fun n : ℕ => (1 - F.evalReal^[n] (expStart t w n) R) / a n)
      (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 A) := by
  refine (h.mono_left (inf_le_left : atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r} ≤ atTop)).congr' ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with n hn
  have hn' : (n : ZMod H) = r := hn
  have e : (fun S => expStart t (readAtResidue F H w r) n (S, (0 : ZMod H) + (n : ZMod H))) =
      expStart t w n := by
    funext S
    change Real.exp (-(t * readAtResidue F H w r (S, (0 : ZMod H) + (n : ZMod H))) / n) =
      Real.exp (-(t * w S) / n)
    rw [zero_add, hn', readAtResidue_self]
  rw [iterate_evalReal_depthUnrolledMod, e]

/-- **The one critical class of the unrolled system that a rule reaches.** For a polynomial system
`F` and a modulus `H`, let `C` be a critical class of period `h ∣ H` reached from a rule `R`, the
only critical class of critical height one reached
from `R`, and let all walks from `R` to the rule `c₀` of `C` have lengths congruent modulo `h`.
Then the system unrolled modulo `H` has a critical class `Ct` over `C`, reached from `(R, 0)`, such
that a critical class of it equals `Ct` when it holds a pair `(a, m)` with a walk of length `m` from
`R` to `a` in `C`, or when it has critical height one and is reached from `(R, 0)`. -/
theorem IsCriticalClass.exists_unique_depthUnrolledMod_of_phase {C : Set V} [Fintype C]
    (hC : IsCriticalClass F.meanMatrix C) {R : V} (hRC : ∃ c ∈ C, F.meanMatrix.Reachable R c)
    (huniq : ∀ C', IsCriticalClass F.meanMatrix C' →
      (∀ c ∈ C', ruleHeight F.meanMatrix c = 1) →
      (∃ c ∈ C', F.meanMatrix.Reachable R c) → C' = C)
    {c₀ : C} {h : ℕ}
    (hper : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (hdvd : h ∣ H)
    (hphase : ∀ m n : ℕ, 0 < (F.meanMatrix ^ m) R c₀ → 0 < (F.meanMatrix ^ n) R c₀ →
      m ≡ n [MOD h]) :
    ∃ Ct : Set (V × ZMod H), IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct ∧
      (∀ p ∈ Ct, p.1 ∈ C) ∧ (∃ p ∈ Ct, (depthUnrolledMod F H).meanMatrix.Reachable (R, 0) p) ∧
      (∀ Ct', IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct' →
        ∀ a ∈ C, ∀ m : ℕ, (a, (m : ZMod H)) ∈ Ct' → 0 < (F.meanMatrix ^ m) R a → Ct' = Ct) ∧
      ∀ Ct', IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct' →
        (∀ p ∈ Ct', ruleHeight (depthUnrolledMod F H).meanMatrix p = 1) →
        (∃ p ∈ Ct', (depthUnrolledMod F H).meanMatrix.Reachable (R, 0) p) → Ct' = Ct := by
  classical
  have hMnn := F.meanMatrix_nonneg
  have hirr : (F.meanMatrix.submatrix (Subtype.val : C → V) Subtype.val).IsIrreducible := by
    have := isIrreducible_restrict F C hC.1
    rwa [restrictSystem_meanMatrix] at this
  obtain ⟨φ, hφ⟩ := Matrix.exists_isCyclicClassMap hirr hper
  -- the classes of the unrolled system over `C` that `(R, 0)` reaches are one class
  have hphase' : ∀ (a b : C) (m n : ℕ), 0 < (F.meanMatrix ^ m) R a → 0 < (F.meanMatrix ^ n) R b →
      φ a - (m : ZMod h) = φ b - (n : ZMod h) := by
    intro a b m n hm hn
    obtain ⟨l, -, hl⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr a c₀
    obtain ⟨l', -, hl'⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr b c₀
    have h1 := hφ.pow_apply_pos hirr hl
    have h2 := hφ.pow_apply_pos hirr hl'
    have h3 := pow_add_apply_pos hMnn hm
      (hl.trans_le (Matrix.pow_submatrix_le hMnn Subtype.val_injective l a c₀))
    have h4 := pow_add_apply_pos hMnn hn
      (hl'.trans_le (Matrix.pow_submatrix_le hMnn Subtype.val_injective l' b c₀))
    have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hphase _ _ h3 h4)
    push_cast at h5
    linear_combination h2 - h1 - h5
  obtain ⟨c₁, hc₁, m₁, hm₁0, hm₁⟩ := hRC
  obtain ⟨Ct, hCt, hcCt, hCtC⟩ := IsCriticalClass.exists_depthUnrolledMod H hC hc₁ (m₁ : ZMod H)
  have hRCt : (depthUnrolledMod F H).meanMatrix.Reachable (R, 0) (c₁, (m₁ : ZMod H)) := by
    have h := meanMatrix_depthUnrolledMod_pow_pos F H hm₁ 0
    rw [zero_add] at h
    exact ⟨m₁, hm₁0, h⟩
  have hmem : ∀ (Ct' : Set (V × ZMod H)), IsCriticalClass (depthUnrolledMod F H).meanMatrix Ct' →
      ∀ a ∈ C, ∀ m : ℕ, (a, (m : ZMod H)) ∈ Ct' → 0 < (F.meanMatrix ^ m) R a → Ct' = Ct := by
    intro Ct' hCt' a haC m ha hm
    rw [eq_depthUnrolledClass_of_isCriticalClass hC hper hdvd hφ hCt' ⟨a, haC⟩ ha,
      eq_depthUnrolledClass_of_isCriticalClass hC hper hdvd hφ hCt ⟨c₁, hc₁⟩ hcCt, map_natCast,
      map_natCast, hphase' ⟨a, haC⟩ ⟨c₁, hc₁⟩ m m₁ hm hm₁]
  refine ⟨Ct, hCt, hCtC, ⟨_, hcCt, hRCt⟩, hmem, ?_⟩
  rintro Ct' hCt' h1 ⟨⟨a, i⟩, ha, hr⟩
  obtain ⟨C', hC', hsub⟩ := exists_isCriticalClass_of_depthUnrolledMod H hCt'
  have haC' : a ∈ C' := hsub _ ha
  have hht : ruleHeight F.meanMatrix a = 1 :=
    (ruleHeight_depthUnrolledMod (a, i)).symm.trans (h1 _ ha)
  obtain rfl : C' = C := huniq C' hC' (fun c hc =>
    (ruleHeight_eq_of_mem hMnn hC' hc haC').trans hht)
    ⟨a, haC', reachable_fst_of_depthUnrolledMod F H hr⟩
  obtain ⟨m, -, hm⟩ := hr
  rw [meanMatrix_depthUnrolledMod_pow_apply] at hm
  split_ifs at hm with hi
  · rw [zero_add] at hi
    exact hmem Ct' hCt' a haC' m (hi ▸ ha) hm
  · exact absurd hm (lt_irrefl _)

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

open scoped Classical in
/-- **From the exponential start to the direction.** `Q` is a proper law whose derivations all
finish, `R` a rule of critical height `k + 1`, `κ` the tail vector at that height and `W ≥ 0`
with transform `1 - (t / (1 + t)) ^ (2 ^ (-k))`. If along `n ≡ r` modulo `H` the scaled iterates
from `exp(-t w / n)` tend to `(t ⟨w, u⟩ / (1 + t ⟨w, u⟩)) ^ (2 ^ (-k)) κ_R` for every weighting
`w ≥ 0`, one vector `u ≥ 0` serving for all, then along these `n` the law of `gen_n / n` given a
node at depth `n` converges weakly to the law of `W • u`. -/
theorem exists_tendsto_law_smul_of_tendsto_iterate {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k : ℕ} {κ : V → ℝ}
    (hκ : IsTailVector (G.offspringSystem Q hQ.1) k κ) {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {μW : ProbabilityMeasure ℝ}
    (hW : ∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x)
    (hWt : ∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μW : Measure ℝ) =
      1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k))
    (H : ℕ) [NeZero H] (r : ZMod H) {u : V → ℝ} (hu : ∀ S, 0 ≤ u S)
    (h : ∀ w : V → ℝ, (∀ S, 0 ≤ w S) → ∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ =>
      (1 - (G.offspringSystem Q hQ.1).evalReal^[n] (expStart t w n) R) /
        Real.decayScale ((1 / 2 : ℝ) ^ k) n) (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r})
      (𝓝 ((t * (w ⬝ᵥ u) / (1 + t * (w ⬝ᵥ u))) ^ ((1 / 2 : ℝ) ^ k) * κ R))) :
    ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
      (∀ n, (ν n : Measure (V → ℝ≥0)) =
        ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
          {τ | n < DerivationLaw.height τ}]).map
          (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
      ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
        (μ₀ : Measure (V → ℝ≥0)) = (μW : Measure ℝ).map (fun x S => (x * u S).toNNReal) ∧
        Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  have hκR : 0 < κ R := (hκ.pos_iff_ruleHeight_eq R).2 hR
  have key := fun (w : V → ℝ) (hw : ∀ S, 0 ≤ w S) (t : ℝ) (ht : 0 ≤ t) =>
    tendsto_integral_exp_neg_derivCensus hQ hcons hw ht hκ hR inf_le_left (h w hw t ht)
  obtain ⟨ν, hν, μ₀, hlim, hμ₀⟩ := exists_tendsto_law_derivCensus_div_of_tendsto_laplace hQ hcons
    (hR ▸ Nat.succ_le_succ (Nat.zero_le k)) H r fun w hw t ht => ⟨_, key w hw t ht⟩
  refine ⟨ν, hν, μ₀, toMeasure_eq_map_smul_of_integral_eq hW hu fun w hw => ?_, hlim⟩
  have h1 := hμ₀ w hw 1 zero_le_one _ (key w hw 1 zero_le_one)
  simp only [one_mul] at h1
  rw [h1, hWt (w ⬝ᵥ u) (Finset.sum_nonneg fun S _ => mul_nonneg (hw S) (hu S)),
    mul_div_assoc, div_self hκR.ne', mul_one]

open scoped Classical in
/-- **One aperiodic critical class of height one below the root: one direction.** `Q` is a
proper law whose derivations all finish; `R` is a rule of critical height `k + 1` that reaches
exactly one critical class `C` of height one, and `C` is aperiodic; `u`, `v` are the Perron
vectors of `C`, `B_C` its constant, `ũ` its left entrance vector and `κ₀` the tail vector at
critical height one. Then the vector `u' = B_C ũ` is positive exactly at the rules that `C`
reaches (its own among them), `⟨u', κ₀⟩ = 1`, and the law of `gen_n / n` given a node at depth
`n` converges weakly, along all `n`, to the law of `W • u'`, where `W ≥ 0` has transform `1 - (t
/ (1 + t)) ^ (2 ^ (-k))`. -/
theorem exists_tendsto_law_smul_entranceLeft {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.offspringSystem Q hQ.1) 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C) (hC1 : ∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1)
    (hRC : ∃ c ∈ C, (G.meanMatrix Q).Reachable R c)
    (huniq : ∀ C', IsCriticalClass (G.meanMatrix Q) C' →
      (∀ c ∈ C', ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C', (G.meanMatrix Q).Reachable R c) → C' = C)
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
          ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
            {τ | n < DerivationLaw.height τ}]).map
            (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
        ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
          (μ₀ : Measure (V → ℝ≥0)) = (μW : Measure ℝ).map
            (fun x S => (x * (classConstant (G.offspringSystem Q hQ.1) u v * ut S)).toNNReal) ∧
          Tendsto ν atTop (𝓝 μ₀) := by
  have hF := isProbabilistic_offspringSystem hQ
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  have hB : 0 < classConstant (G.offspringSystem Q hQ.1) u v :=
    (IsClassPerronPair.isBranchingPerronPair (F := G.offspringSystem Q hQ.1) hC (hBR C hC)
      huv).restrictSystem.2.2.2.2
  have hone : (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod 1) = 0} : Filter ℕ) = atTop := by
    have h : {n : ℕ | (n : ZMod 1) = 0} = Set.univ :=
      Set.eq_univ_of_forall fun n => Subsingleton.elim (α := Fin 1) _ _
    rw [h, principal_univ, inf_top_eq]
  refine ⟨fun S => (mul_pos_iff_of_pos_left hB).trans
      (IsEntranceLeft.pos_iff (F := G.offspringSystem Q hQ.1) huv hut S), ?_, ?_⟩
  · refine Eq.trans ?_ (classConstant_mul_dotProduct_tailVector_eq_one hF hrad hBR hC
      (fun c hc => (hC1 c hc).le) huv hut hκ₀)
    rw [dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => mul_assoc _ _ _
  · obtain ⟨κ, hκ, -, -⟩ := exists_isTailVector_of_finish Q hQ hcons k
    obtain ⟨-, -, μW, -, hW, hWt⟩ := exists_tendsto_law_dotProduct_tailVector hQ hcons hκ₀ hR
    refine ⟨μW, hW, hWt, ?_⟩
    have h := exists_tendsto_law_smul_of_tendsto_iterate hQ hcons hκ hR hW hWt 1 0
      (u := fun S => classConstant (G.offspringSystem Q hQ.1) u v * ut S)
      (fun S => mul_nonneg hB.le (hut.1 S)) (fun w hw t ht => by
        obtain ⟨c₀, hc₀⟩ := hper
        have hconv : ∀ S : V, ∃ l : ℝ, S ∈ C → Tendsto
            (fun m : ℕ => ((G.offspringSystem Q hQ.1).meanMatrix ^ m *ᵥ w) S) atTop (𝓝 l) := by
          intro S
          by_cases hS : S ∈ C
          · obtain ⟨l, hl⟩ := exists_tendsto_pow_mulVec_residue_height_one 1 hF hrad hBR hC
              (fun c hc => (hC1 c hc).le) hc₀ (dvd_refl 1) hw hS (0 : ZMod 1)
            rw [hone] at hl
            exact ⟨l, fun _ => hl⟩
          · exact ⟨0, fun h => absurd h hS⟩
        choose Lim hLim using hconv
        have h := tendsto_iterate_expStart_of_unique hF hrad hBR hC hC1 hRC huniq huv hut hw
          ⟨Lim, hLim⟩ ht hκ hR.le
        have e : w ⬝ᵥ (fun S => classConstant (G.offspringSystem Q hQ.1) u v * ut S) =
            classConstant (G.offspringSystem Q hQ.1) u v * (ut ⬝ᵥ w) := by
          rw [dotProduct, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun S _ => by ring
        rw [hone, e]
        exact h)
    rwa [hone] at h

open scoped Classical in
/-- **One critical class of height one below the root, entered at one residue: one direction per
residue.** `Q` is a proper law whose derivations all finish; `R` is a rule of critical height
`k + 1` that reaches exactly one critical class `C` of height one; `h` is the period of `C`, `H ≥ 1`
a multiple of `h`, and any two walks from `R` to the rule `c₀` of `C` have lengths congruent modulo
`h`. Then there are vectors `u'_r ≥ 0`, one for each residue `r` modulo `H`, with the following
properties.

* The mean matrix turns each into the next: `u'_r ᵥ* M_Q = u'_(r+1)`.
* `⟨u'_r, κ₀⟩ = 1`, `κ₀` the tail vector at critical height one.
* `u'_r` is positive exactly at the rules that `R` reaches through `C` by a walk of length `≡ r`.
* Along `n ≡ r` modulo `H`, the law of `gen_n / n` given a node at depth `n` converges weakly to the
  law of `W • u'_r`, where `W ≥ 0` has transform `1 - (t / (1 + t)) ^ (2 ^ (-k))`, the same for
  every residue. -/
theorem exists_tendsto_law_smul_residue {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {κ₀ : V → ℝ}
    (hκ₀ : IsTailVector (G.offspringSystem Q hQ.1) 0 κ₀) {k : ℕ} {R : V}
    (hR : ruleHeight (G.meanMatrix Q) R = k + 1) {C : Set V}
    (hC : IsCriticalClass (G.meanMatrix Q) C) (hC1 : ∀ c ∈ C, ruleHeight (G.meanMatrix Q) c = 1)
    (hRC : ∃ c ∈ C, (G.meanMatrix Q).Reachable R c)
    (huniq : ∀ C', IsCriticalClass (G.meanMatrix Q) C' →
      (∀ c ∈ C', ruleHeight (G.meanMatrix Q) c = 1) →
      (∃ c ∈ C', (G.meanMatrix Q).Reachable R c) → C' = C)
    {c₀ : C} {h : ℕ}
    (hper : ((G.meanMatrix Q).submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h)
    (H : ℕ) [NeZero H] (hdvd : h ∣ H)
    (hphase : ∀ m n : ℕ, 0 < (G.meanMatrix Q ^ m) R c₀ → 0 < (G.meanMatrix Q ^ n) R c₀ →
      m ≡ n [MOD h]) :
    ∃ u' : ZMod H → V → ℝ, (∀ r S, 0 ≤ u' r S) ∧
      (∀ r, u' r ᵥ* G.meanMatrix Q = u' (r + 1)) ∧ (∀ r, u' r ⬝ᵥ κ₀ = 1) ∧
      (∀ r S, 0 < u' r S ↔ ∃ c ∈ C, ∃ m n : ℕ, 0 < (G.meanMatrix Q ^ m) R c ∧
        0 < (G.meanMatrix Q ^ n) c S ∧ ((m + n : ℕ) : ZMod H) = r) ∧
      ∃ μW : ProbabilityMeasure ℝ, (∀ᵐ x ∂(μW : Measure ℝ), 0 ≤ x) ∧
        (∀ t : ℝ, 0 ≤ t → ∫ x, Real.exp (-t * x) ∂(μW : Measure ℝ) =
          1 - (t / (1 + t)) ^ ((1 / 2 : ℝ) ^ k)) ∧
        ∃ ν : ℕ → ProbabilityMeasure (V → ℝ≥0),
          (∀ n, (ν n : Measure (V → ℝ≥0)) =
            ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
              {τ | n < DerivationLaw.height τ}]).map
              (fun τ S => (DerivationLaw.derivCensus τ n S : ℝ≥0) / n)) ∧
          ∀ r : ZMod H, ∃ μ₀ : ProbabilityMeasure (V → ℝ≥0),
            (μ₀ : Measure (V → ℝ≥0)) =
              (μW : Measure ℝ).map (fun x S => (x * u' r S).toNNReal) ∧
            Tendsto ν (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r}) (𝓝 μ₀) := by
  obtain ⟨F, hFdef⟩ : ∃ F, F = G.offspringSystem Q hQ.1 := ⟨_, rfl⟩
  have hF : F.IsProbabilistic := hFdef ▸ isProbabilistic_offspringSystem hQ
  have hM : F.meanMatrix = G.meanMatrix Q := by rw [hFdef]; rfl
  obtain ⟨hrad, hBR⟩ := radius_le_one_and_branching_of_finish Q hQ hcons
  rw [← hFdef] at hrad hBR hκ₀
  rw [← hM] at hC hC1 hRC huniq hper hphase hR ⊢
  -- the data of the unrolled system
  have hFc := isProbabilistic_depthUnrolledMod H hF
  have hradc := spectralRadius_depthUnrolledMod_le H hrad
  have hBRc := branching_depthUnrolledMod H hBR
  obtain ⟨Ct, hCt, hCtC, ⟨p₀, hp₀, hRCt⟩, hmem, huniqc⟩ :=
    IsCriticalClass.exists_unique_depthUnrolledMod_of_phase hC hRC huniq hper hdvd hphase
  have hCt1 : ∀ p ∈ Ct, ruleHeight (depthUnrolledMod F H).meanMatrix p = 1 := fun p hp =>
    (ruleHeight_depthUnrolledMod p).trans (hC1 _ (hCtC p hp))
  -- its vectors
  obtain ⟨u, v, huv⟩ := exists_isPerronFamily (depthUnrolledMod F H).meanMatrix_nonneg
  have hpair := huv Ct hCt
  obtain ⟨ut, hut⟩ := exists_isEntranceLeft_of_ruleHeight_le_one hFc hradc hBRc hCt
    (fun p hp => (hCt1 p hp).le) hpair
  obtain ⟨B, hBdef⟩ : ∃ B, B = classConstant (depthUnrolledMod F H) (u Ct) (v Ct) := ⟨_, rfl⟩
  have hB : 0 < B := hBdef ▸
    (IsClassPerronPair.isBranchingPerronPair hCt (hBRc Ct hCt) hpair).restrictSystem.2.2.2.2
  have hH : (0 : ℝ) < H := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne H))
  have hu0 : ∀ (r : ZMod H) S, 0 ≤ B * H * ut (S, r) := fun r S =>
    mul_nonneg (mul_nonneg hB.le hH.le) (hut.1 _)
  have hweight : ∀ (w : V → ℝ) (r : ZMod H),
      B * (ut ⬝ᵥ readAtResidue F H w r) = w ⬝ᵥ fun S => B * H * ut (S, r) := fun w r => by
    rw [dotProduct_readAtResidue hut.2.1, ← mul_assoc, dotProduct, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  have hbelow : ∀ p : V × ZMod H, ut p ≠ 0 → ruleHeight F.meanMatrix p.1 ≤ 0 + 1 := fun p hp => by
    obtain ⟨c, hc, hr⟩ := (IsEntranceLeft.pos_iff hpair hut p).1 ((hut.1 p).lt_of_ne hp.symm)
    rw [← ruleHeight_depthUnrolledMod p]
    exact (ruleHeight_le_of_reachable (depthUnrolledMod F H).meanMatrix_nonneg hr).trans
      (hCt1 c hc).le
  refine ⟨fun r S => B * H * ut (S, r), hu0, fun r => ?_, fun r => ?_, fun r S => ?_, ?_⟩
  · funext S
    have e := congrFun (vecMul_pow_depthUnrolledMod hut.2.1 1 r) S
    rw [pow_one, Nat.cast_one] at e
    change ∑ T, B * H * ut (T, r) * F.meanMatrix T S = B * H * ut (S, r + 1)
    rw [← e]
    change _ = B * H * ∑ T, ut (T, r) * F.meanMatrix T S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => mul_assoc _ _ _
  · have h1 := classConstant_mul_dotProduct_tailVector_eq_one hFc hradc hBRc hCt
      (fun p hp => (hCt1 p hp).le) hpair hut (IsTailVector.depthUnrolledMod H hκ₀)
    rw [← hBdef] at h1
    rw [dotProduct_comm, ← hweight κ₀ r, ← h1]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : ut p = 0
    · rw [hp, zero_mul, zero_mul]
    · congr 1
      exact hκ₀.pow_mulVec_apply hF _ (hbelow p hp)
  · rw [mul_pos_iff_of_pos_left (mul_pos hB hH), IsEntranceLeft.pos_iff hpair hut]
    constructor
    · rintro ⟨⟨c, i⟩, hc, n, hn0, hn⟩
      obtain ⟨m, -, hm⟩ :=
        hRCt.trans (depthUnrolledMod F H).meanMatrix_nonneg (hCt.1.connected _ hp₀ _ hc)
      rw [meanMatrix_depthUnrolledMod_pow_apply] at hm hn
      split_ifs at hm with hi
      swap
      · exact absurd hm (lt_irrefl _)
      split_ifs at hn with hr
      swap
      · exact absurd hn (lt_irrefl _)
      refine ⟨c, hCtC _ hc, m, n, hm, hn, ?_⟩
      rw [hr, hi, zero_add, Nat.cast_add]
    · rintro ⟨c, hc, m, n, hm, hn, hr⟩
      obtain ⟨Ct', hCt', hcCt', -⟩ := IsCriticalClass.exists_depthUnrolledMod H hC hc (m : ZMod H)
      obtain rfl := hmem Ct' hCt' c hc m hcCt' hm
      refine ⟨(c, m), hcCt', ?_⟩
      have h1 := meanMatrix_depthUnrolledMod_pow_pos F H hn (m : ZMod H)
      rw [← Nat.cast_add, hr] at h1
      obtain ⟨l, hl0, hl⟩ := hCt'.1.connected _ hcCt' _ hcCt'
      exact ⟨l + n, by omega, pow_add_apply_pos (depthUnrolledMod F H).meanMatrix_nonneg hl h1⟩
  · obtain ⟨κ, hκ, -, -⟩ := exists_isTailVector_of_finish Q hQ hcons k
    have hRG : ruleHeight (G.meanMatrix Q) R = k + 1 := hM ▸ hR
    obtain ⟨-, -, μW, -, hW, hWt⟩ :=
      exists_tendsto_law_dotProduct_tailVector hQ hcons (hFdef ▸ hκ₀) hRG
    have hdir := fun r : ZMod H => exists_tendsto_law_smul_of_tendsto_iterate hQ hcons hκ hRG hW hWt
      H r (hu0 r) (fun w hw t ht => by
        rw [← hFdef] at hκ ⊢
        have hconv : ∀ p : V × ZMod H, ∃ l : ℝ, p ∈ Ct → Tendsto (fun m : ℕ =>
            ((depthUnrolledMod F H).meanMatrix ^ m *ᵥ readAtResidue F H w r) p) atTop (𝓝 l) := by
          rintro ⟨S, i⟩
          by_cases hS : (S, i) ∈ Ct
          · obtain ⟨l, hl⟩ := exists_tendsto_pow_mulVec_residue_height_one H hF hrad hBR hC
              (fun c hc => (hC1 c hc).le) hper hdvd hw (hCtC _ hS) (r - i)
            refine ⟨l, fun _ => ?_⟩
            have hs : Tendsto (fun m : ℕ => m + (r - (i + m)).val) atTop
                (atTop ⊓ 𝓟 {n : ℕ | (n : ZMod H) = r - i}) := by
              refine tendsto_inf.2 ⟨tendsto_atTop_mono (fun m => Nat.le_add_right _ _) tendsto_id,
                tendsto_principal.2 (Eventually.of_forall fun m => ?_)⟩
              change ((m + (r - (i + m)).val : ℕ) : ZMod H) = r - i
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
              ring
            exact (hl.comp hs).congr fun m =>
              (meanMatrix_depthUnrolledMod_pow_mulVec_readAtResidue F H w r m S i).symm
          · exact ⟨0, fun h => absurd h hS⟩
        choose Lim hLim using hconv
        have h1 := tendsto_iterate_expStart_of_unique hFc hradc hBRc hCt hCt1 ⟨_, hp₀, hRCt⟩ huniqc
          hpair hut (readAtResidue_nonneg F H hw r) ⟨Lim, hLim⟩ ht
            (IsTailVector.depthUnrolledMod H hκ)
          (k := k) ((ruleHeight_depthUnrolledMod (R, 0)).trans hR).le
        rw [← hBdef, hweight w r] at h1
        exact tendsto_iterate_residue_of_depthUnrolledMod h1)
    choose ν hν μ₀ hμ₀ hlim using hdir
    refine ⟨μW, hW, hWt, ν 0, hν 0, fun r => ⟨μ₀ r, hμ₀ r, ?_⟩⟩
    have e : ν r = ν 0 := funext fun n => Subtype.ext ((hν r n).trans (hν 0 n).symm)
    exact e ▸ hlim r

end PricedGrammars.Skeleton
