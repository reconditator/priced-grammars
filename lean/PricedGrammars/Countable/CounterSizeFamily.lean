/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.Countable.UntruncatedCounter
import PricedGrammars.Countable.ExactDepthLimit

/-!
# The uncapped node counter carries the size-invariant family

Let `Q` be a law on a countable skeleton `G` finishing from its start `s`, and `P` the law of the
derivation from `s` (`CountableSkeleton.derivPMF`). The counter skeleton is the constrained
grammar of the node count on the rooted labelled copy by `ℕ`; a start weight `π` on the sizes gives
its root row `π(n)·p_n/Z_π` at the start size `n` (`p_n = Q_s(|τ| = n)`, `Z_π = Σ_n π(n)·p_n`),
and below the root the size-class conditionals of `Q`. The law on it, forgotten to `G`, gives a
derivation `τ` of size `n` the mass `q_n·Q(τ)/p_n` with `q_n` the root row. At a strictly
positive start weight of finite normaliser this is the law with the class factor `π` of the
size-invariant family of `P` (`ClassInvariantLaw.IsMember` over the node count), and every member
of that family arises so.

## Main results

* `CountableSkeleton.LabeledCopy.constrainedLaw_sizeStep_rows_root`,
  `CountableSkeleton.LabeledCopy.tsum_constrainedLaw_forget_sizeStep_eq_rootRow` — the root row
  of the counter skeleton, and the forgotten mass `q_n·Q(τ)/p_n`; any start weight with
  `0 < Z_π < ∞`.
* `CountableSkeleton.LabeledCopy.isMember_iff_forget_constrainedLaw_sizeStep` — a law on the
  derivations from `s` is a member of the size-invariant family of `P` iff it is the forgotten law
  of the counter skeleton at some strictly positive start weight with `0 < Z_π < ∞`.
* `CountableSkeleton.LabeledCopy.counterSkeleton_sizeFamily` — the statement whole.

## Modeling decisions

* **The family is the general one.** The size-invariant family is
  `ClassInvariantLaw.IsMember P Derivation.nodeCount`, the class-invariant family of a law on a
  countable set over the size classes; the same object serves a finite skeleton.
* **The base** is read as a measure on the derivations from `s` under the discrete σ-algebra
  (`CountableSkeleton.Derivation.instMeasurableSpace`); a law of the family is given by its
  singleton masses.
* **The start weight is a table row**, `π : ℕ → ℝ≥0∞` for the rows and `ℕ → ℝ≥0` for the class
  factor; nothing renormalises a row: the forgotten law is the named law of the size table read
  through forgetting.

## Scope

* The base finishes from `s` (`q(s) = 1`), so that `P` is a law; at a law that does not finish the
  formulas hold with the finishing mass in place of one, and no family is named.
* The finite skeleton's counter skeleton (`Skeleton.counterSkeleton`) is not bridged to this one.

## Tags

counter skeleton, size-invariant family, node counter, start weight, labelled copy
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Q : G.ProperLaw} {s : V}

open Classical in
/-- **The root row of the counter skeleton**: for a law `Q` and a start weight `π` with
`0 < Z_π < ∞`, at a kept start size `n` the law on the counter skeleton has the root row
`π(n)·p_n/Z_π`, `p_n = Q_s(|τ| = n)` and `Z_π = Σ_τ π(|τ|)·Q(τ)`. -/
theorem constrainedLaw_sizeStep_rows_root {π : ℕ → ℝ≥0∞}
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable (sizeTable G Q.rows s π)) none none)
    (e : (constrainedGrammar Q.rows (sizeStep G) s π hs).Production ⟨none, hx⟩) :
    (constrainedLaw Q (sizeStep G) s π hs hroot).rows ⟨none, hx⟩ e =
      π (ULift.down e.1) * evalProb Q.rows (sizeStep G) s (ULift.down e.1) /
        ∑' τ : G.Derivation s, π τ.nodeCount * G.derivMass Q.rows τ := by
  rw [liveLaw_rows_apply, extinctionDualRows_productiveTable, extinctionDualRows_maskedTable_none]
  congr 1
  rw [← extinctionVector_maskedTable_none (Φ := fun _ => ℕ),
    extinctionVector_maskedTable_none_eq_tsum]
  simp_rw [evalState_sizeStep]

open Classical in
/-- **The forgotten law of the counter skeleton gives a derivation of size `n` the mass
`q_n·Q(τ)/p_n`**: for a start weight `π` with `0 < Z_π < ∞`, the law on the counter skeleton
forgotten to `G` gives `τ` the mass `(π(n)·p_n/Z_π)·Q(τ)/p_n`, `n = |τ|`, the root row at `n` times
`Q(τ)/p_n` (which is `π(n)·Q(τ)/Z_π`). -/
theorem tsum_constrainedLaw_forget_sizeStep_eq_rootRow {π : ℕ → ℝ≥0∞}
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (τ : G.Derivation s) :
    ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s π hs).Derivation
        ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
      (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
        (constrainedGrammar Q.rows (sizeStep G) s π hs).derivMass
          (constrainedLaw Q (sizeStep G) s π hs hroot).rows τ' else 0) =
      π τ.nodeCount * evalProb Q.rows (sizeStep G) s τ.nodeCount /
          (∑' τ' : G.Derivation s, π τ'.nodeCount * G.derivMass Q.rows τ') *
        G.derivMass Q.rows τ / evalProb Q.rows (sizeStep G) s τ.nodeCount := by
  rw [tsum_liveLaw_forget_maskedTable _ _ _ _ hroot]
  simp_rw [evalState_sizeStep]
  set Z := ∑' τ' : G.Derivation s, π τ'.nodeCount * G.derivMass Q.rows τ'
  set p := evalProb Q.rows (sizeStep G) s τ.nodeCount
  have hpt : p ≠ ⊤ :=
    ne_top_of_le_ne_top (extinctionVector_ne_top Q s) (evalProb_le_extinctionVector _ _ _ _)
  by_cases hp : p = 0
  · have hτ : G.derivMass Q.rows τ = 0 := by
      have hle : G.derivMass Q.rows τ ≤ p := by
        rw [show p = evalProb Q.rows (sizeStep G) s τ.nodeCount from rfl, evalProb_sizeStep]
        exact le_of_eq_of_le (if_pos rfl).symm (ENNReal.le_tsum (f := fun τ' : G.Derivation s =>
          if τ'.nodeCount = τ.nodeCount then G.derivMass Q.rows τ' else 0) τ)
      exact nonpos_iff_eq_zero.mp (hle.trans hp.le)
    rw [hτ, hp]
    simp
  · simp only [div_eq_mul_inv]
    calc π τ.nodeCount * G.derivMass Q.rows τ * Z⁻¹
        = π τ.nodeCount * Z⁻¹ * G.derivMass Q.rows τ * (p * p⁻¹) := by
          rw [ENNReal.mul_inv_cancel hp hpt]; ring
      _ = _ := by ring

open Classical in
/-- **A member of the size-invariant family arises from a start weight of the counter skeleton, and
every such law is a member**: for a law `Q` finishing from `s`, a law `μ` on the derivations from
`s` is a member of the size-invariant family of `P = Q_s` (the class-invariant family over the node
count) iff for some strictly positive start weight `f` on the sizes with `0 < Z_f < ∞`, the law on
the counter skeleton at `f`, forgotten to `G`, gives every derivation its `μ`-mass. -/
theorem isMember_iff_forget_constrainedLaw_sizeStep (h1 : G.extinctionVector Q.rows s = 1)
    (μ : Measure (G.Derivation s)) :
    ClassInvariantLaw.IsMember (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount μ ↔
      ∃ (f : ℕ → ℝ≥0) (_ : ∀ n, 0 < f n)
        (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
          (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ 0)
        (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector
          (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ ⊤),
        ∀ τ : G.Derivation s, μ {τ} =
          ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s _ hs).Derivation
              ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
            (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
              (constrainedGrammar Q.rows (sizeStep G) s _ hs).derivMass
                (constrainedLaw Q (sizeStep G) s _ hs hroot).rows τ' else 0) := by
  have hP : ∀ τ : G.Derivation s, (G.derivPMF Q.rows h1).toMeasure {τ} = G.derivMass Q.rows τ :=
    fun τ => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton τ), derivPMF_apply]
  have hZ : ∀ f : ℕ → ℝ≥0, ClassInvariantLaw.classNormalizer (G.derivPMF Q.rows h1).toMeasure
      Derivation.nodeCount f = (rootedCopy G (fun _ => ℕ) s).extinctionVector
        (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none := fun f => by
    rw [ClassInvariantLaw.classNormalizer_eq, sizeTable, extinctionVector_maskedTable_none_eq_tsum]
    simp_rw [evalState_sizeStep, hP]
  have hmass : ∀ (f : ℕ → ℝ≥0) (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
        (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ 0)
      (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector
        (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ ⊤) (τ : G.Derivation s),
      ClassInvariantLaw.factorLaw (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount f {τ} =
        ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s _ hs).Derivation
            ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
          (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
            (constrainedGrammar Q.rows (sizeStep G) s _ hs).derivMass
              (constrainedLaw Q (sizeStep G) s _ hs hroot).rows τ' else 0) := by
    intro f hs hroot τ
    rw [tsum_liveLaw_forget_maskedTable _ _ _ _ hroot, ClassInvariantLaw.factorLaw_singleton,
      hZ, hP, sizeTable, extinctionVector_maskedTable_none_eq_tsum, evalState_sizeStep,
      div_eq_mul_inv, mul_comm]
  have hne : ∀ f : ℕ → ℝ≥0, (∀ n, 0 < f n) → (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ 0 := by
    intro f hf h0
    rw [sizeTable, extinctionVector_maskedTable_none_eq_tsum, ENNReal.tsum_eq_zero] at h0
    have h1' : ∑' τ : G.Derivation s, G.derivMass Q.rows τ = 1 := by rw [tsum_derivMass, h1]
    refine one_ne_zero (h1'.symm.trans (ENNReal.tsum_eq_zero.mpr fun τ => ?_))
    have := h0 τ
    rw [evalState_sizeStep] at this
    exact (mul_eq_zero.mp this).resolve_left (ENNReal.coe_ne_zero.mpr (hf _).ne')
  constructor
  · rintro ⟨f, hf, hZt, rfl⟩
    rw [hZ] at hZt
    exact ⟨f, hf, hne f hf, hZt, hmass f (hne f hf) hZt⟩
  · rintro ⟨f, hf, hs, hroot, hμ⟩
    refine ⟨f, hf, by rwa [hZ], Measure.ext_of_singleton fun τ => ?_⟩
    rw [hμ, hmass f hs hroot]

open Classical in
/-- **The counter skeleton carries the size-invariant family** (the statement whole): for a law
`Q` finishing from `s`, at every start weight `π` with `0 < Z_π < ∞` the root row of the counter
skeleton is `q_n = π(n)·p_n/Z_π` and its law, forgotten to `G`, gives a derivation of size `n`
the mass `q_n·Q(τ)/p_n`; and a law on the derivations from `s` is a member of the size-invariant
family of `P` iff it is so obtained at a strictly positive start weight. -/
theorem counterSkeleton_sizeFamily (h1 : G.extinctionVector Q.rows s = 1) :
    (∀ (π : ℕ → ℝ≥0∞)
        (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
        (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤),
      (∀ (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
          ((rootedCopy G (fun _ => ℕ) s).productiveTable (sizeTable G Q.rows s π)) none none)
          (e : (constrainedGrammar Q.rows (sizeStep G) s π hs).Production ⟨none, hx⟩),
        (constrainedLaw Q (sizeStep G) s π hs hroot).rows ⟨none, hx⟩ e =
          π (ULift.down e.1) * evalProb Q.rows (sizeStep G) s (ULift.down e.1) /
            ∑' τ : G.Derivation s, π τ.nodeCount * G.derivMass Q.rows τ) ∧
      ∀ τ : G.Derivation s,
        ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s π hs).Derivation
            ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
          (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
            (constrainedGrammar Q.rows (sizeStep G) s π hs).derivMass
              (constrainedLaw Q (sizeStep G) s π hs hroot).rows τ' else 0) =
          π τ.nodeCount * evalProb Q.rows (sizeStep G) s τ.nodeCount /
              (∑' τ' : G.Derivation s, π τ'.nodeCount * G.derivMass Q.rows τ') *
            G.derivMass Q.rows τ / evalProb Q.rows (sizeStep G) s τ.nodeCount) ∧
    ∀ μ : Measure (G.Derivation s),
      ClassInvariantLaw.IsMember (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount μ ↔
        ∃ (f : ℕ → ℝ≥0) (_ : ∀ n, 0 < f n)
          (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
            (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ 0)
          (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector
            (sizeTable G Q.rows s fun n => (f n : ℝ≥0∞)) none ≠ ⊤),
          ∀ τ : G.Derivation s, μ {τ} =
            ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s _ hs).Derivation
                ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
              (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
                (constrainedGrammar Q.rows (sizeStep G) s _ hs).derivMass
                  (constrainedLaw Q (sizeStep G) s _ hs hroot).rows τ' else 0) :=
  ⟨fun _ hs hroot => ⟨constrainedLaw_sizeStep_rows_root hs hroot,
      tsum_constrainedLaw_forget_sizeStep_eq_rootRow hs hroot⟩,
    isMember_iff_forget_constrainedLaw_sizeStep h1⟩

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
