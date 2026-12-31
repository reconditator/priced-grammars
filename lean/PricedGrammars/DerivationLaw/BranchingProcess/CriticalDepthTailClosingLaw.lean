/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClosing
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer

/-!
# Convergence in law of `⟨Z_n, w⟩ / n` with the conditioned law defined

At a reducible critical system, from a rule with `κ R > 0`, the conditioned law of `⟨Z_n, w⟩ / n` is
a probability measure at every `n` and, for `w ≥ 0` with `(M^k w)|_C` convergent at every critical
class `C`, converges weakly to the class mixture.

## Main results

* `DepthTail.one_sub_iterate_evalReal_pos` — at a reducible critical system with `κ R > 0`,
  `(𝟙 − 𝔉^n(0)) R > 0` for every `n`: the conditioning event `Z_n ≠ 0` has positive mass.
* `DepthTail.condLaw` — the law of `⟨Z_n, w⟩ / n` from one type-`R` individual given `Z_n ≠ 0`.
* `DepthTail.isProbabilityMeasure_condLaw` — it is a probability measure for every `n`.
* `DepthTail.tendsto_condLaw_classMixLaw` — it converges weakly to `classMixLaw`, with no
  hypothesis on the laws.
* `PricedGrammars.Skeleton.entranceVectors_depthTailVector_rowsLaw_eq_sum` — the entrance vectors,
  each unique, the sum formula for the depth-tail vector, the class weights and the weak limit of
  the conditioned census law at the rows law of a proper law (`ρ(M_Q) = 1`, no critical class
  reaching another, every critical class branching).

## Modeling decisions

* `condLaw` is the pushforward of the conditional measure `ℙ[· | Z_n ≠ 0]` of the offspring array
  law under `ω ↦ ⟨Z_n(ω), w⟩ / n`; the weak convergence is stated for the family of probability
  measures built from it.

## Scope

Hypotheses as in `DepthTail.tendsto_cond_dotProduct_div_classMixLaw`, minus the laws `ν n`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology MultitypeGaltonWatson
open scoped Matrix

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

/-- **The survival event has positive mass at every `n`.** Here the system is reducible critical,
`(u_C, v_C)` is the Perron pair of every critical class `C`, `κ` is the depth-tail vector and
`κ R > 0`. -/
theorem one_sub_iterate_evalReal_pos (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) {R : V} (hR : 0 < κ R) (n : ℕ) :
    0 < 1 - (F.evalReal)^[n] 0 R := by
  have h1 := F.iterate_evalReal_le_one hF.probabilistic
  by_contra hneg
  have hz : 1 - (F.evalReal)^[n] 0 R = 0 :=
    le_antisymm (not_lt.1 hneg) (sub_nonneg.2 (h1 n R))
  have hzero : ∀ m, n ≤ m → (m : ℝ) * (1 - (F.evalReal)^[m] 0 R) = 0 := by
    intro m hm
    have hmono : ∀ k, (F.evalReal)^[k] 0 R ≤ (F.evalReal)^[k + 1] 0 R :=
      fun k => F.iterate_evalReal_le_iterate_evalReal_succ k R
    have hge : (F.evalReal)^[n] 0 R ≤ (F.evalReal)^[m] 0 R := by
      induction m, hm using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => exact ih.trans (hmono m)
    have : 1 - (F.evalReal)^[m] 0 R = 0 :=
      le_antisymm (by linarith) (sub_nonneg.2 (h1 m R))
    rw [this, mul_zero]
  have hK := tendsto_pi_nhds.1 (tendsto_mul_one_sub_iterate_reducible hF huv hκ) R
  have h0 : Tendsto (fun m : ℕ => (m : ℝ) * (1 - (F.evalReal)^[m] 0 R)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop n] with m hm using (hzero m hm).symm)
  have := tendsto_nhds_unique (by simpa using hK) h0
  linarith

/-- The law of `⟨Z_n, w⟩ / n` from one type-`R` individual, given `Z_n ≠ 0`. JUNK VALUES: the zero
measure where `Z_n ≠ 0` has probability zero; the point mass at `0` at `n = 0`. -/
def condLaw (F : MonotonePolySystem V) (w : V → ℝ) (R : V) (n : ℕ) : Measure ℝ :=
  ((offspringArrayLaw F.offspringMeasure)[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).map
    (fun ω ↦ (fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n)

/-- **The conditioned law is a probability measure at every `n`.** At a reducible critical system,
with `(u_C, v_C)` the Perron pair of every critical class `C`, `κ` the depth-tail vector and
`κ R > 0`, `condLaw F w R n` is a probability measure for every `w` and `n`. -/
theorem isProbabilityMeasure_condLaw (hF : ReducibleCritical F) {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (w : V → ℝ) {R : V} (hR : 0 < κ R) (n : ℕ) :
    IsProbabilityMeasure (condLaw F w R n) := by
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF.probabilistic
  have hpos := one_sub_iterate_evalReal_pos hF huv hκ hR n
  have hne : (offspringArrayLaw F.offspringMeasure)
      {ω | generationVector (Pi.single R 1) n ω ≠ 0} ≠ 0 := by
    intro h0
    have := measureReal_generationVector_ne_zero_single F.offspringMeasure R n
    rw [measureReal_def, h0, ENNReal.toReal_zero,
      show genFun F.offspringMeasure = F.evalReal from funext F.genFun_offspringMeasure] at this
    linarith
  have hc := cond_isProbabilityMeasure hne
  have hmeas : Measurable fun ω ↦
      (fun S ↦ (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ w / n :=
    (Measurable.of_discrete (f := fun x : V → ℕ ↦ (fun S ↦ (x S : ℝ)) ⬝ᵥ w / n)).comp
      (measurable_generationVector _ n)
  exact Measure.isProbabilityMeasure_map hmeas.aemeasurable

/-- **Convergence in law, the conditioned law defined.** For `w ≥ 0` with `(M^k w)|_C` convergent
and `κ R > 0`, `condLaw F w R n` converges weakly to `classMixLaw`. Here the system is reducible
critical, `(u_C, v_C)` is the Perron pair of every critical class `C`, `ṽ^C` and `ũ^C` are the
entrance vectors of `C`, `κ` is the depth-tail vector and `M` the mean matrix. -/
theorem tendsto_condLaw_classMixLaw (hF : ReducibleCritical F)
    {u v : Set V → V → ℝ}
    (huv : ∀ C, IsCriticalClass F.meanMatrix C → IsClassPerronPair F.meanMatrix C (u C) (v C))
    {κ : V → ℝ} (hκ : IsDepthTailVector F u v κ) (vt ut : Set V → V → ℝ)
    (hvt : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceRight F C (v C) (vt C))
    (hut : ∀ C, IsCriticalClass F.meanMatrix C → IsEntranceLeft F C (u C) (ut C))
    {w : V → ℝ} (hw : ∀ S, 0 ≤ w S)
    (hconv : ∀ C, IsCriticalClass F.meanMatrix C → ∃ L : V → ℝ, ∀ R ∈ C,
      Tendsto (fun k : ℕ => ((F.meanMatrix ^ k) *ᵥ w) R) atTop (𝓝 (L R)))
    (R : V) (hR : 0 < κ R) :
    ∃ ν : ℕ → ProbabilityMeasure ℝ, (∀ n, (ν n : Measure ℝ) = condLaw F w R n) ∧
      ∃ μ₀ : ProbabilityMeasure ℝ, (μ₀ : Measure ℝ) = classMixLaw F u v vt ut κ w R ∧
        Tendsto ν atTop (𝓝 μ₀) := by
  refine ⟨fun n => ⟨condLaw F w R n, isProbabilityMeasure_condLaw hF huv hκ w hR n⟩,
    fun n => rfl, ?_⟩
  exact tendsto_cond_dotProduct_div_classMixLaw hF huv hκ vt ut hvt hut hw hconv R hR _
    fun n => rfl

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The entrance vectors of a critical class exist and each is unique; the depth-tail vector is the
sum of the right entrance vectors over `B_C`; the class weights at a rule `R` with `κ R > 0` sum to
one; and, for `w ≥ 0` such that `M_Q^k w` converges on every critical class, the
conditioned census law of `⟨gen_n, w⟩ / n` from such a rule converges weakly to the class mixture.

The law `Q` is proper with `ρ(M_Q) = 1`; no critical class reaches another (`hNC`); every
critical class has a production of positive probability with two references into the class (`hBR`);
`u C`, `v C` are the Perron vectors of a critical class (`huv`). The masses are those of the rows
law of `Q` on the derivations of a rule. -/
theorem entranceVectors_depthTailVector_rowsLaw_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hrad : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) = 1)
    (hNC : ∀ C C', DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsCriticalClass (G.meanMatrix Q) C' → C ≠ C' →
      ∀ c ∈ C, ∀ c' ∈ C', ¬ Matrix.Reachable (G.meanMatrix Q) c c')
    (hBR : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ R ∈ C,
      ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, if S ∈ C then G.mult R p S else 0)
    (u v : Set V → V → ℝ)
    (huv : ∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      DepthTail.IsClassPerronPair (G.meanMatrix Q) C (u C) (v C))
    (κ : V → ℝ) (hκ : DepthTail.IsDepthTailVector (G.offspringSystem Q hQ.1) u v κ) :
    (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
      (∃ vt, DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) vt) ∧
      (∃ ut, DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) ut) ∧
      (∀ vt vt', DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) vt →
        DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) vt' → vt = vt') ∧
      ∀ ut ut', DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) ut →
        DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) ut' → ut = ut') ∧
    ∀ vt : Set V → V → ℝ, (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
        DepthTail.IsEntranceRight (G.offspringSystem Q hQ.1) C (v C) (vt C)) →
      κ = ∑ C ∈ DepthTail.criticalClasses (G.offspringSystem Q hQ.1),
          (DepthTail.classConstant (G.offspringSystem Q hQ.1) (u C) (v C))⁻¹ • vt C ∧
      (∀ R, 0 < κ R → ∑ C ∈ DepthTail.criticalClasses (G.offspringSystem Q hQ.1),
        DepthTail.classMixWeight (G.offspringSystem Q hQ.1) u v vt κ C R = 1) ∧
      ∀ ut : Set V → V → ℝ, (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C →
          DepthTail.IsEntranceLeft (G.offspringSystem Q hQ.1) C (u C) (ut C)) →
        ∀ hcons : (∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1),
        ∀ w : V → ℝ, (∀ S, 0 ≤ w S) →
          (∀ C, DepthTail.IsCriticalClass (G.meanMatrix Q) C → ∃ L : V → ℝ, ∀ R ∈ C,
            Tendsto (fun k : ℕ => ((G.meanMatrix Q ^ k) *ᵥ w) R) atTop (𝓝 (L R))) →
          ∀ R, 0 < κ R → ∃ ν : ℕ → ProbabilityMeasure ℝ,
            (∀ n, (ν n : Measure ℝ) =
              ((CriticalSize.derivPMFOfConsistent (G.rowsLaw Q hQ) hcons R).toMeasure[|
              {τ | n < DerivationLaw.height τ}]).map
              (fun τ => (fun S => (DerivationLaw.derivCensus τ n S : ℝ)) ⬝ᵥ w / n)) ∧
            ∃ μ₀ : ProbabilityMeasure ℝ,
              (μ₀ : Measure ℝ) = DepthTail.classMixLaw (G.offspringSystem Q hQ.1) u v vt ut κ w R ∧
              Tendsto ν atTop (𝓝 μ₀) := by
  exact
    (fun hF : DepthTail.ReducibleCritical (G.offspringSystem Q hQ.1) =>
      ⟨fun C hC => ⟨DepthTail.exists_isEntranceRight hF hC (huv C hC),
        DepthTail.exists_isEntranceLeft hF hC (huv C hC),
        fun _ _ h h' => DepthTail.IsEntranceRight.unique hF hC h h',
        fun _ _ h h' => DepthTail.IsEntranceLeft.unique hF hC h h'⟩,
        fun vt hvt => ⟨DepthTail.IsDepthTailVector.eq_sum_entranceRight hF hκ hvt,
          fun R hR => DepthTail.sum_classMixWeight hF huv hκ hvt hR,
          fun ut hut hcons w hw hconv R hR =>
            (DepthTail.tendsto_condLaw_classMixLaw hF huv hκ vt ut hvt hut hw hconv R hR).imp
              fun ν hν => ⟨fun n => (hν.1 n).trans
                ((Measure.map_map (g := fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w / n)
                  (f := fun τ : G.Derivation R => DerivationLaw.derivCensus τ n)
                  Measurable.of_discrete Measurable.of_discrete).symm.trans
                ((congrArg (fun μ => μ.map (fun x : V → ℕ => (fun S => (x S : ℝ)) ⬝ᵥ w / n))
                  (Skeleton.map_derivCensus_cond_lt_height hQ hcons R n)).trans
                  (Measure.map_map Measurable.of_discrete
                    (MultitypeGaltonWatson.measurable_generationVector _ n)))).symm, hν.2⟩⟩⟩)
      ⟨Skeleton.isProbabilistic_offspringSystem hQ, hrad, hNC, hBR⟩

end PricedGrammars.Skeleton
