/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.WielandtSharp
import PricedGrammars.DerivationLaw.BranchingProcess.SurvivalLawOnGrammar

/-!
# Witnesses for the subcritical survival law of a grammar

The two-rule skeleton `A → ⟨B⟩ | a`, `B → ⟨A⟩ | b` (rule `0` is `A`; production `0` the
reference, production `1` terminal) carries a derivation that reaches depth `n` exactly when its
first `n` nodes take the referencing production. At the law `(1/2, 1/2)` on both rules the depth
tail is `2^{−n}` exactly at both rules, the rate `ρ(M_Q) = 1/2` with equal constants. At the law
`(1/2, 1/2)` on `A` and `(1/8, 7/8)` on `B` the mean matrix is irreducible but periodic, of spectral
radius `1/4`, and the ratio of the depth tail from `A` to `ρ^n` alternates between `1` and `2`:
without primitivity the depth tail over `ρ^n` need not converge.

## Main results

* `SurvivalLawWitness.swap_survival` — at `(1/2, 1/2)`: a proper, strictly positive law,
  `ρ(M_Q) = 1/2`, and `Q_R(height > n) = (1/2)^n` at both rules.
* `SurvivalLawWitness.swap_survival_periodic` — at `(1/2, 1/2)`, `(1/8, 7/8)`: a proper,
  strictly positive law, `M_Q` irreducible and not primitive, `ρ(M_Q) = 1/4`, and
  `Q_A(height > n) / 4^{−n}` equals `1` at even `n` and `2` at odd `n`, so it has no limit.

## Modeling decisions

* **Witness data is literal.** The skeleton and the laws are written in place in the statements
  (`let` bindings); the `cost` fields are `0` and are not read.
* The depth tails are read through
  `Skeleton.toReal_tsum_lt_height_rowsLaw`, as the survival vector `𝟙 − 𝔉_Q^n(0)`.

## Scope

This module is a witness: two hand-built laws on one hand-built skeleton, showing the exact rate
in the simplest case and the failure of the per-rule limit without primitivity; nothing here is a
result about every grammar.

## Tags

witness, subcritical branching, periodic mean matrix, derivation height
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Matrix

namespace PricedGrammars.SurvivalLawWitness

open Skeleton

/-- **The exact rate.** On `A → ⟨B⟩ | a`, `B → ⟨A⟩ | b` at `(1/2, 1/2)`: a proper,
strictly positive law of spectral radius `1/2`, and the depth tail is exactly `(1/2)^n` at both
rules. -/
theorem swap_survival :
    let G : Skeleton (Fin 2) :=
      { Production := fun _ => Fin 2
        eFin := fun _ => inferInstance
        nonempty := fun _ => inferInstance
        mult := fun R p S => if (p : ℕ) = 0 ∧ S ≠ R then 1 else 0
        cost := fun _ _ => 0
        cost_nonneg := fun _ _ => le_rfl }
    let Q : G.ProdFun := fun _ _ => 1 / 2
    G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).realRadius = 1 / 2 ∧
    ∀ (hQ : G.IsProperLaw Q) (R : Fin 2) (n : ℕ),
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal = (1 / 2 : ℝ) ^ n := by
  intro G Q
  have hQ : G.IsProperLaw Q := ⟨fun _ _ => by norm_num [Q], fun R => by
    simp [Q, G]⟩
  have hM : G.meanMatrix Q = !![0, 1 / 2; 1 / 2, 0] := by
    ext R S
    fin_cases R <;> fin_cases S <;> simp [G, Q, meanMatrix, Fin.sum_univ_two]
  have hρ : (G.meanMatrix Q).realRadius = 1 / 2 := by
    rw [hM]
    refine Matrix.realRadius_eq_of_mulVec_eq (v := fun _ => 1) (fun i j => ?_) (fun _ => one_pos)
      (by norm_num) fun i => ?_
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hQ, fun _ _ => by norm_num [Q], hρ, fun hQ' R n => ?_⟩
  rw [toReal_tsum_lt_height_rowsLaw hQ' (by rw [hρ]; norm_num)]
  set F := G.offspringSystem Q hQ'.1
  have hev : ∀ x : Fin 2 → ℝ, F.evalReal x = ![1 / 2 * x 1 + 1 / 2, 1 / 2 * x 0 + 1 / 2] := by
    intro x
    ext R
    rw [MonotonePolySystem.evalReal]
    fin_cases R <;> exact (Fin.sum_univ_two _).trans (by simp [F, G, Q, offspringSystem])
  have hy : ∀ n, (1 - F.evalReal^[n] 0) = fun _ => (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => funext; simp
    | succ n ih =>
      funext R
      have h : F.evalReal^[n] 0 = fun _ => 1 - (1 / 2 : ℝ) ^ n := by
        funext S; have := congrFun ih S; simp only [Pi.sub_apply, Pi.one_apply] at this; linarith
      rw [Function.iterate_succ_apply', h, hev]
      fin_cases R <;> simp <;> ring
  rw [hy]

/-- **Without primitivity the per-rule limit fails.** On `A → ⟨B⟩ | a`, `B → ⟨A⟩ | b` at
`(1/2, 1/2)` on `A` and `(1/8, 7/8)` on `B`: a proper, strictly positive law whose mean
matrix is irreducible, not primitive, of spectral radius `1/4`; the depth tail from `A` over
`(1/4)^n` is `1` at even `n` and `2` at odd `n`, and has no limit. -/
theorem swap_survival_periodic :
    let G : Skeleton (Fin 2) :=
      { Production := fun _ => Fin 2
        eFin := fun _ => inferInstance
        nonempty := fun _ => inferInstance
        mult := fun R p S => if (p : ℕ) = 0 ∧ S ≠ R then 1 else 0
        cost := fun _ _ => 0
        cost_nonneg := fun _ _ => le_rfl }
    let Q : G.ProdFun := fun R p => if R = 0 then 1 / 2 else if (p : ℕ) = 0 then 1 / 8 else 7 / 8
    G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ (G.meanMatrix Q).IsIrreducible ∧
    ¬ (G.meanMatrix Q).IsPrimitive ∧ (G.meanMatrix Q).realRadius = 1 / 4 ∧
    ∀ hQ : G.IsProperLaw Q,
      let surv : ℕ → ℝ := fun n => (∑' τ : G.Derivation 0,
        if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
      (∀ m : ℕ, surv (2 * m) / (1 / 4 : ℝ) ^ (2 * m) = 1 ∧
        surv (2 * m + 1) / (1 / 4 : ℝ) ^ (2 * m + 1) = 2) ∧
      ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => surv n / (1 / 4 : ℝ) ^ n) atTop (𝓝 L) := by
  intro G Q
  have hQ : G.IsProperLaw Q := ⟨fun R p => by
    fin_cases R <;> fin_cases p <;> norm_num [Q], fun R => by
    fin_cases R <;> simp [Q, G]; norm_num⟩
  have hM : G.meanMatrix Q = !![0, 1 / 2; 1 / 8, 0] := by
    ext R S
    fin_cases R <;> fin_cases S <;> simp [G, Q, meanMatrix, Fin.sum_univ_two]
  have hnn : ∀ i j, 0 ≤ (!![0, 1 / 2; 1 / 8, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num
  have hρ : (G.meanMatrix Q).realRadius = 1 / 4 := by
    rw [hM]
    refine Matrix.realRadius_eq_of_mulVec_eq (v := ![1 / 2, 1 / 4]) hnn (fun i => ?_)
      (by norm_num) fun i => ?_
    · fin_cases i <;> norm_num
    · fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hirr : (G.meanMatrix Q).IsIrreducible := by
    rw [hM, Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hprim : ¬ (G.meanMatrix Q).IsPrimitive := by
    rw [hM, Matrix.isPrimitive_iff_pow_wielandt_pos hnn]
    intro h
    have := h 0 1
    norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
  refine ⟨hQ, fun R p => ?_, hirr, hprim, hρ, fun hQ' => ?_⟩
  · fin_cases R <;> fin_cases p <;> norm_num [Q]
  intro surv
  set F := G.offspringSystem Q hQ'.1
  have hs : ∀ n, surv n = (1 - F.evalReal^[n] 0) 0 := fun n =>
    toReal_tsum_lt_height_rowsLaw hQ' (by rw [hρ]; norm_num) n 0
  have hev : ∀ x : Fin 2 → ℝ, F.evalReal x = ![1 / 2 * x 1 + 1 / 2, 1 / 8 * x 0 + 7 / 8] := by
    intro x
    ext R
    rw [MonotonePolySystem.evalReal]
    fin_cases R <;> exact (Fin.sum_univ_two _).trans (by simp [F, G, Q, offspringSystem])
  set y : ℕ → Fin 2 → ℝ := fun n => 1 - F.evalReal^[n] 0 with hydef
  have hy : ∀ n, y (n + 1) 0 = 1 / 2 * y n 1 ∧ y (n + 1) 1 = 1 / 8 * y n 0 := fun n => by
    simp only [hydef, Function.iterate_succ_apply', hev, Pi.sub_apply, Pi.one_apply]
    constructor <;> simp <;> ring
  have heven : ∀ k, y (2 * k) 0 = (1 / 16) ^ k ∧ y (2 * k) 1 = (1 / 16) ^ k := by
    intro k
    induction k with
    | zero => simp [hydef]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, (hy (2 * k + 1)).1, (hy (2 * k + 1)).2,
        (hy (2 * k)).1, (hy (2 * k)).2, ih.1, ih.2, pow_succ]
      constructor <;> ring
  have he1 : ∀ m : ℕ, surv (2 * m) / (1 / 4 : ℝ) ^ (2 * m) = 1 := fun m => by
    rw [hs, show (1 - F.evalReal^[2 * m] 0) 0 = y (2 * m) 0 from rfl, (heven m).1, pow_mul]
    norm_num
  have ho2 : ∀ m : ℕ, surv (2 * m + 1) / (1 / 4 : ℝ) ^ (2 * m + 1) = 2 := fun m => by
    rw [hs, show (1 - F.evalReal^[2 * m + 1] 0) 0 = y (2 * m + 1) 0 from rfl, (hy _).1,
      (heven m).2, pow_succ, pow_mul]
    field_simp
    norm_num
    ring
  refine ⟨fun m => ⟨he1 m, ho2 m⟩, ?_⟩
  rintro ⟨L, hL⟩
  have he : Tendsto (fun k : ℕ => surv (2 * k) / (1 / 4 : ℝ) ^ (2 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
  have ho : Tendsto (fun k : ℕ => surv (2 * k + 1) / (1 / 4 : ℝ) ^ (2 * k + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun k => by dsimp only [id]; omega) tendsto_id)
  simp only [he1] at he
  simp only [ho2] at ho
  have h1 := tendsto_nhds_unique tendsto_const_nhds he
  have h2 := tendsto_nhds_unique tendsto_const_nhds ho
  linarith

end PricedGrammars.SurvivalLawWitness
