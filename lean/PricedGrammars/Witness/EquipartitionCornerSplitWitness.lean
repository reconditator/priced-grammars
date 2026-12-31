/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.EquipartitionCornerWitness
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Pricing.ChargedChartBijection

/-!
# Witness: the pressure does not fix the limit law of the code length per node

At a corner of the pressure at order one, the code length per node of a derivation of size `n`
gathers, as `n` grows, in the interval between the two one-sided slopes. How it is distributed
there is not a function of the pressure. On the skeleton `S → ⟨A⟩ | ⟨B⟩`, `A → a₁⟨A⟩ | a₂⟨A⟩ | e`,
`B → b₁⟨B⟩ | b₂⟨B⟩ | f`, with the rows of `A` and `B` fixed, the pressure at `S` is the greater of
the two components' pressures at every order, whatever the row of `S`; and the limit law puts the
mass `t` of `S → ⟨A⟩` at one end of the interval and `1 − t` at the other. Every `t` strictly
between zero and one occurs, at every positive charge.

## Main results

* `EquipartitionCornerWitness.exists_pricedGrammar_rows_startRow` — for every `t` in `(0, 1)` a
  priced grammar with the prescribed rows and start row `(t, 1 − t)`, with its pressure and its
  limit law; `EquipartitionCornerWitness.exists_pricedGrammar_startRow` is the same without the
  clause on the rows.
* `EquipartitionCornerWitness.exists_pressure_eq_and_limitLaw_ne` — two priced grammars at one
  charge with one pressure at every order and different limit laws of the code length per node.

## Modeling decisions

* The limit law is read on windows: with `λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))` and `λ_B = −ln(3/10)`, for
  `0 < ε < |λ_A − λ_B|`, the mass within `ε` of `λ_A` under the law conditioned on size `n` tends to
  the mass of the limit law at `λ_A`.
* The rows are pricing outputs of share vectors at any positive charge.

## Scope

* One skeleton, at the rows `(2/5, 1/5, 2/5)` of `A` and `(3/10, 3/10, 2/5)` of `B`.

## Tags

pressure, equipartition, code length, size conditioning, witness
-/

@[expose] public section

open Filter Topology

namespace PricedGrammars

namespace EquipartitionCornerWitness

/-- The rows on the witness skeleton with the start row `(t, 1 − t)`, `(2/5, 1/5, 2/5)` at rule `1`
and `(3/10, 3/10, 2/5)` at rule `2`. -/
noncomputable def startRows (t : ℝ) : skeleton.ProdFun := fun R p =>
  if R = 0 then (if p.val = 0 then t else 1 - t)
  else if R = 1 then (if p.val = 1 then 1 / 5 else 2 / 5)
  else if p.val ≤ 1 then 3 / 10 else 2 / 5

/-- The rows with the start row `(t, 1 − t)` on the witness skeleton are positive for `0 < t < 1`.
-/
theorem startRows_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (R : Fin 3) (p : skeleton.Production R) :
    0 < startRows t R p := by
  unfold startRows
  split_ifs <;> linarith

/-- The rows with the start row `(t, 1 − t)` on the witness skeleton are a proper law for
`0 < t < 1`. -/
theorem isProperLaw_startRows {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    skeleton.IsProperLaw (startRows t) := by
  refine ⟨fun R p => (startRows_pos h0 h1 R p).le, fun R => ?_⟩
  rcases Fin.fin3_cases R with rfl | rfl | rfl
  · rw [sum_production_zero]
    simp [startRows, toOne, toTwo]
  · rw [sum_production_one]
    norm_num [startRows, stayOneA, stayOneB, exitOne]
  · rw [sum_production_two]
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [startRows, stayTwoA, stayTwoB, exitTwo, h20, h21]

/-- **Every split of the limit law occurs at the rows `(2/5, 1/5, 2/5)` and `(3/10, 3/10, 2/5)`,
with one pressure.** At every positive charge `γ` and every `t` with `0 < t < 1` some priced grammar
on the witness skeleton has charge `γ`, probabilities `(2/5, 1/5, 2/5)` at the productions of `A`
and `(3/10, 3/10, 2/5)` at those of `B`, and probability `t` at `S → ⟨A⟩`; its pressure at `S` is
`max(ln((2/5)^β + (1/5)^β), ln(2·(3/10)^β))` at every order `β`, and for every window `ε` with
`0 < ε < |λ_A − λ_B|`, under the law conditioned on size `n`, the mass within `ε` of
`λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))` tends to `t` and the mass within `ε` of `λ_B = −ln(3/10)` tends to
`1 − t`. -/
theorem exists_pricedGrammar_rows_startRow {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ P : skeleton.PricedGrammar, P.charge = γ ∧
      (∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5) ∧
      (∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5) ∧ P.output 0 toOne = t ∧
      (∀ β : ℝ, skeleton.pressure P.output 0 β =
        ((max (Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β))
          (Real.log (2 * (3 / 10 : ℝ) ^ β)) : ℝ) : EReal)) ∧
      ∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal t)) ∧
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 - t))) := by
  have hA : ∀ p : skeleton.Production 1, startRows t 1 p = if p.val = 1 then 1 / 5 else 2 / 5 :=
    fun p => by simp [startRows]
  have hB : ∀ p : skeleton.Production 2, startRows t 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5 :=
    fun p => by simp [startRows]
  obtain ⟨P, hcharge, hout⟩ := skeleton.exists_pricedGrammar_charge_output
    skeleton_productive hγ (isProperLaw_startRows h0 h1) (startRows_pos h0 h1)
    (isSubcriticalLaw_of_rows (fun R p => (startRows_pos h0 h1 R p).le) hA hB)
  have hA' : ∀ p, P.output 1 p = if p.val = 1 then 1 / 5 else 2 / 5 := fun p => by
    rw [hout]
    exact hA p
  have hB' : ∀ p, P.output 2 p = if p.val ≤ 1 then 3 / 10 else 2 / 5 := fun p => by
    rw [hout]
    exact hB p
  have h2 : P.output 0 toOne = t := by
    rw [hout]
    simp [startRows, toOne]
  have h3 : P.output 0 toTwo = 1 - t := by
    rw [hout]
    simp [startRows, toTwo]
  refine ⟨P, hcharge, hA', hB', h2, pressure_zero_eq P hA' hB', fun ε hε hεG => ⟨?_, ?_⟩⟩
  · have h := tendsto_cond_near_one P hA' hB' hε hεG
    rwa [h2] at h
  · have h := tendsto_cond_near_two P hA' hB' hε hεG
    rwa [h3] at h

/-- **Every split of the limit law occurs, with one pressure.** At every positive charge `γ` and
every `t` with `0 < t < 1` some priced grammar on the witness skeleton has charge `γ` and
probability `t` at `S → ⟨A⟩`; its pressure at `S` is `max(ln((2/5)^β + (1/5)^β), ln(2·(3/10)^β))` at
every order `β`, and for every window `ε` with `0 < ε < |λ_A − λ_B|`, under the law conditioned on
size `n`, the mass within `ε` of `λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))` tends to `t` and the mass within
`ε` of `λ_B = −ln(3/10)` tends to `1 − t`. -/
theorem exists_pricedGrammar_startRow {γ : skeleton.ProdFun} (hγ : skeleton.IsPositiveCharge γ)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ∃ P : skeleton.PricedGrammar, P.charge = γ ∧ P.output 0 toOne = t ∧
      (∀ β : ℝ, skeleton.pressure P.output 0 β =
        ((max (Real.log ((2 / 5 : ℝ) ^ β + (1 / 5 : ℝ) ^ β))
          (Real.log (2 * (3 / 10 : ℝ) ^ β)) : ℝ) : EReal)) ∧
      ∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal t)) ∧
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) - -Real.log (3 / 10)| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 - t))) := by
  obtain ⟨P, hcharge, -, -, h⟩ := exists_pricedGrammar_rows_startRow hγ h0 h1
  exact ⟨P, hcharge, h⟩

/-- **One pressure, two limit laws.** At every positive charge there are two priced grammars on the
witness skeleton with that charge whose pressures at `S` agree at every order, while for every
window `ε` with `0 < ε < |λ_A − λ_B|` the mass within `ε` of `λ_A` of the code length per node,
under the law conditioned on size `n`, tends to `1/2` for the one and to `1/3` for the other. Here
`λ_A = −(⅔ ln(2/5) + ⅓ ln(1/5))` and `λ_B = −ln(3/10)`. -/
theorem exists_pressure_eq_and_limitLaw_ne {γ : skeleton.ProdFun}
    (hγ : skeleton.IsPositiveCharge γ) :
    ∃ P P' : skeleton.PricedGrammar, P.charge = γ ∧ P'.charge = γ ∧
      (∀ β : ℝ, skeleton.pressure P.output 0 β = skeleton.pressure P'.output 0 β) ∧
      ∀ ε : ℝ, 0 < ε →
        ε < |(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5)) - Real.log (3 / 10)| →
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 / 2))) ∧
        Tendsto (fun n : ℕ => ProbabilityTheory.cond (P'.derivationMeasure 0)
            {τ | DerivationLaw.nodeCount τ = n}
            {τ | |τ.codeLength P'.output / (n : ℝ) -
              -(2 / 3 * Real.log (2 / 5) + 1 / 3 * Real.log (1 / 5))| < ε})
          atTop (𝓝 (ENNReal.ofReal (1 / 3))) := by
  obtain ⟨P, hc, -, hp, hl⟩ := exists_pricedGrammar_startRow hγ (t := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨P', hc', -, hp', hl'⟩ := exists_pricedGrammar_startRow hγ (t := 1 / 3) (by norm_num)
    (by norm_num)
  exact ⟨P, P', hc, hc', fun β => (hp β).trans (hp' β).symm,
    fun ε h h' => ⟨(hl ε h h').1, (hl' ε h h').1⟩⟩

end EquipartitionCornerWitness

end PricedGrammars
