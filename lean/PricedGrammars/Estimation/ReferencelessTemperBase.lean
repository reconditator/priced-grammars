/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.ChartCoordinates
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Estimation.ShareTemperature
import PricedGrammars.Pricing.ReferencelessRulePricing

/-!
# Tempering about the base's row at a referenceless rule

At an admissible grammar, on either arm of the skeleton chosen by the cut flag, at a rule `L` none
of whose productions references a rule, the drawn row at a share vector `m` is `m/γ` normalised over
the rule, whatever the charges `γ L p` of its productions. Tempering the shares from any base share
vector `m⁰` at temperature `T > 0` is then row tempering about the base's drawn row: the drawn row
at the tempered shares is `P⁰ (P/P⁰)^{1/T}` normalised, with `P`, `P⁰` the drawn rows at `m`,
`m⁰`. When the base's drawn row is uniform this is `P^{1/T}` normalised.

## Main results

* `drawnChart_referenceless_row` — at an admissible grammar, on either arm, a share vector `m` and a
  rule referencing no rule, the drawn row is `(m/γ) / Σ (m/γ)` over the rule's productions, at a
  general charge.
* `temperedShares_referenceless_base` — at an admissible grammar, on either arm, for share vectors
  `m`, `m⁰` and a rule referencing no rule: the drawn rows at `m` and `m⁰` are the normalised `m/γ`
  and `m⁰/γ`; at every `T > 0` the drawn row at the shares tempered from `m⁰` is `P⁰ (P/P⁰)^{1/T}`
  normalised; and if the drawn row at `m⁰` is uniform (`1/n_L`), it is `P^{1/T}` normalised.

## Modeling decisions

* **Pricing coordinates.** Tempering moves shares only (`temperedShares`); every row here is the
  drawn row, the pricing output at the solved charges on the skeleton chosen by the cut
  flag. No row is edited; the tempering formula is a computed identity about the output.
* **General charges.** The charges of the referenceless rule's productions are the charge
  family's, positive by admissibility, and not assumed equal; the factor `1/γ` cancels inside
  the ratio `P/P⁰`.
* **Proportionality** is stated normalised over the rule's productions.

## Scope

* Only the row of a rule referencing no rule is computed. At rules that reference other rules
  the drawn row depends on the whole nonnegative fixed point, and tempering is in general
  not row tempering there (`treeSkeleton_temper_ne_rowTemper` is a witness); nothing is claimed
  about such rules here.
* The temperature is strictly positive.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The drawn row at a referenceless rule, at a general charge.** At an admissible grammar with
charge `γ`, on either arm, at a share vector `m` and a rule `L` none of whose productions references
a rule, the drawn row is `m/γ` normalised over the productions of `L`. -/
theorem drawnChart_referenceless_row {G : Skeleton V} {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {m : G.ProdFun} (hm : G.IsShareVector m)
    {L : V} (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) (p : G.Production L) :
    G.drawnChart cut γ m L p = m L p / γ L p / ∑ q : G.Production L, m L q / γ L q := by
  have hfix := ChargedLfp.isNonnegFixedPoint_chargedLfp (G :=
      G.cutIf cut)
    hadm.charge_pos hm.1 (G.cutIf_productive cut hadm.productive)
  exact (congrFun (congrFun ((G.cutIf cut).chart_eq γ m) L) p).trans
    ((G.cutIf cut).pricingOutput_of_forall_mult_eq_zero
      (G.cutIf_mult_eq_zero_of_forall cut hL) (hfix.2 L) p)

/-- **Share tempering is row tempering about the base's row at a referenceless rule.** At an
admissible grammar with charge `γ`, on either arm, for share vectors `m`, `m⁰` and a rule `L` none
of whose productions references a rule (its productions carrying any positive charges): the drawn
rows `P`, `P⁰` at `m`, `m⁰` are `m/γ`, `m⁰/γ` normalised over `L`; at every `T > 0` the drawn row at
the shares tempered from `m⁰` is `P⁰ (P/P⁰)^{1/T}` normalised over `L`; and when `P⁰` is uniform on
`L` it is `P^{1/T}` normalised over `L`. -/
theorem temperedShares_referenceless_base (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) (m m0 : G.ProdFun)
    (hm : G.IsShareVector m) (hm0 : G.IsShareVector m0) (L : V)
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) :
    (∀ p : G.Production L,
      G.drawnChart cut γ m L p = m L p / γ L p / ∑ q : G.Production L, m L q / γ L q) ∧
    (∀ p : G.Production L,
      G.drawnChart cut γ m0 L p = m0 L p / γ L p / ∑ q : G.Production L, m0 L q / γ L q) ∧
    (∀ T : ℝ, 0 < T → ∀ p : G.Production L,
      G.drawnChart cut γ (G.temperedShares m0 T m) L p =
        G.drawnChart cut γ m0 L p *
            (G.drawnChart cut γ m L p / G.drawnChart cut γ m0 L p) ^ (1 / T) /
          ∑ q : G.Production L, G.drawnChart cut γ m0 L q *
            (G.drawnChart cut γ m L q / G.drawnChart cut γ m0 L q) ^ (1 / T)) ∧
    ((∀ p : G.Production L, G.drawnChart cut γ m0 L p = 1 / G.n L) →
      ∀ T : ℝ, 0 < T → ∀ p : G.Production L,
        G.drawnChart cut γ (G.temperedShares m0 T m) L p =
          G.drawnChart cut γ m L p ^ (1 / T) /
            ∑ q : G.Production L, G.drawnChart cut γ m L q ^ (1 / T)) := by
  have hγ := hadm.charge_pos L
  have hP : ∀ p : G.Production L, 0 < G.drawnChart cut γ m L p := fun p => by
    rw [drawnChart_referenceless_row hadm cut hm hL p]
    exact div_pos (div_pos (hm.1 L p) (hγ p))
      (Finset.sum_pos (fun q _ => div_pos (hm.1 L q) (hγ q)) ⟨p, Finset.mem_univ _⟩)
  have h3 : ∀ T : ℝ, 0 < T → ∀ p : G.Production L,
      G.drawnChart cut γ (G.temperedShares m0 T m) L p =
        G.drawnChart cut γ m0 L p *
            (G.drawnChart cut γ m L p / G.drawnChart cut γ m0 L p) ^ (1 / T) /
          ∑ q : G.Production L, G.drawnChart cut γ m0 L q *
            (G.drawnChart cut γ m L q / G.drawnChart cut γ m0 L q) ^ (1 / T) := by
    intro T hT p
    have hsv := ((temperedShares_safe (m := m) hadm cut hm0).1 T hT).1
    have hA : 0 < ∑ q : G.Production L, m L q / γ L q :=
      Finset.sum_pos (fun q _ => div_pos (hm.1 L q) (hγ q)) ⟨p, Finset.mem_univ _⟩
    have hB : 0 < ∑ q : G.Production L, m0 L q / γ L q :=
      Finset.sum_pos (fun q _ => div_pos (hm0.1 L q) (hγ q)) ⟨p, Finset.mem_univ _⟩
    have hE : 0 < ∑ q : G.Production L, Real.exp (G.temperLogits m0 T m L q) :=
      Finset.sum_pos (fun q _ => Real.exp_pos _) ⟨p, Finset.mem_univ _⟩
    have hn : (0 : ℝ) < G.n L := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
    set A := ∑ q : G.Production L, m L q / γ L q
    set B := ∑ q : G.Production L, m0 L q / γ L q
    set E := ∑ q : G.Production L, Real.exp (G.temperLogits m0 T m L q)
    have hc : 0 < (B / A) ^ (1 / T) / B := div_pos (Real.rpow_pos_of_pos (div_pos hB hA) _) hB
    have key : ∀ q : G.Production L, G.drawnChart cut γ m0 L q *
        (G.drawnChart cut γ m L q / G.drawnChart cut γ m0 L q) ^ (1 / T) =
        (B / A) ^ (1 / T) / B * (Real.exp (G.temperLogits m0 T m L q) / γ L q) := by
      intro q
      rw [drawnChart_referenceless_row hadm cut hm hL, drawnChart_referenceless_row hadm cut hm0 hL,
        exp_temperLogits (hm0.1 L q) (hm.1 L q)]
      have h0 := hm0.1 L q
      have h1 := hm.1 L q
      have h2 := hγ q
      have e1 : m L q / γ L q / A / (m0 L q / γ L q / B) = m L q / m0 L q * (B / A) := by
        field_simp
      rw [e1, Real.mul_rpow (div_pos h1 h0).le (div_pos hB hA).le]
      field_simp
      exact div_self hB.ne'
    have lhs : ∀ q : G.Production L, G.temperedShares m0 T m L q / γ L q =
        G.n L / E * (Real.exp (G.temperLogits m0 T m L q) / γ L q) := by
      intro q
      simp only [temperedShares_eq, softmaxShare, E]
      ring
    rw [drawnChart_referenceless_row hadm cut hsv hL]
    simp only [key, lhs, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (div_pos hn hE).ne', mul_div_mul_left _ _ hc.ne']
  refine ⟨drawnChart_referenceless_row hadm cut hm hL, drawnChart_referenceless_row hadm cut hm0 hL,
    h3, fun h0 T hT p => ?_⟩
  have hn : (0 : ℝ) < G.n L := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p⟩
  have key : ∀ q : G.Production L, G.drawnChart cut γ m0 L q *
      (G.drawnChart cut γ m L q / G.drawnChart cut γ m0 L q) ^ (1 / T) =
      (G.n L : ℝ) ^ (1 / T) / G.n L * G.drawnChart cut γ m L q ^ (1 / T) := by
    intro q
    rw [h0 q, div_div_eq_mul_div, div_one, Real.mul_rpow (hP q).le hn.le]
    field_simp
  rw [h3 T hT p]
  simp only [key, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (div_pos (Real.rpow_pos_of_pos hn _) hn).ne']

end Skeleton

end PricedGrammars
