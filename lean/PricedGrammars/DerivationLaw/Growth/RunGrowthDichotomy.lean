/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Growth.GrowthOrderOnSurvival
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightSteps
import PricedGrammars.DerivationLaw.Growth.GrowthOwnRate
import PricedGrammars.DerivationLaw.Growth.SlowRunBound

/-!
# Every run is slow or grows at the order of a rule, and never both

Under a proper law, from every initial generation, almost surely exactly one of two things happens
to the generations of a run. From some generation on every rule present has own rate at most one,
and then one power of the number of the generation bounds the counts; or the run grows at an order
`n ^ j ρ ^ n` with `ρ > 1`, those of a rule. Every common multiple of the periods of the classes is
a modulus, and one exponent serves every modulus and every initial generation. Where every rule
finishes with positive probability, the first case is that the run dies out.

## Main results

* `PricedGrammars.Skeleton.exists_forall_ae_xor_growsAtOrder` — the two cases and that they exclude
  each other, with one exponent, at every common multiple of the periods of the classes.
* `PricedGrammars.Skeleton.exists_forall_ae_dies_xor_growsAtOrder` — a run dies out or grows, when
  every rule finishes with positive probability, and dying out is the first case; at every common
  multiple of the periods of the classes.
* `PricedGrammars.Skeleton.ae_exists_tendsto_div_ownRate_pow_iff_of_aperiodic` — over the power of
  the own rate alone the counts from a rule of own rate above one converge along all generations
  exactly when its own height is one, for aperiodic leading classes.

## Modeling decisions

* The first case is stated with the bound: every rule present from some generation on has own rate
  at most one, and for some `K` every count of generation `n` is at most `K (n + 1) ^ e`.
* The second case is `GrowsAtOrder`; its rate and its power are those of a rule and are unique
  (`GrowsAtOrder.unique`).

## Scope

* Finite skeletons, every proper law, every initial generation. The exponent `e` is not the least
  one, and no order is given in the first case.

## Tags

branching process, growth rate, extinction, dichotomy
-/

@[expose] public section

open Filter MeasureTheory Matrix MultitypeGaltonWatson PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A run that from some generation on holds only rules of own rate at most one grows at no order
with `ρ > 1`. -/
private theorem not_growsAtOrder_of_eventually_le {M : Matrix V V ℝ} {H : ℕ} {Z : ℕ → V → ℕ}
    (h : ∀ᶠ n in atTop, ∀ S, Z n S ≠ 0 → ownRate M S ≤ 1) :
    ¬ ∃ ρ : ℝ, 1 < ρ ∧ ∃ j, GrowsAtOrder M H Z ρ j := by
  rintro ⟨ρ, hρ, j, hg, -⟩
  obtain ⟨n, h1, -, S, hS, hr, -⟩ := (h.and hg).exists
  exact absurd (h1 S hS) (by rw [hr]; exact not_le.2 hρ)

/-- **Every run is slow or grows at the order of a rule, and never both.** `Q` is a proper law on
the skeleton `G` with mean matrix `M`. The periods of the classes of `M` have a common multiple
`H ≥ 1`. There is one exponent `e` such that for every such `H` and from every initial generation
`z₀` almost surely exactly one of two things happens.

* From some generation on every rule present has own rate at most one, and for some `K` every count
  of generation `n` is at most `K (n + 1) ^ e`.
* There are a rate `ρ > 1` and a power `j`, those of a rule, such that in every residue class modulo
  `H` the counts over `n ^ j ρ ^ n` converge to a vector that is not zero (`GrowsAtOrder`). -/
theorem exists_forall_ae_xor_growsAtOrder (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    (∃ H : ℕ, 0 < H ∧ IsClassPeriodMultiple (G.meanMatrix Q) H) ∧
    ∃ e : ℕ, ∀ H : ℕ, 0 < H → IsClassPeriodMultiple (G.meanMatrix Q) H → ∀ z₀ : V → ℕ,
      ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure,
        Xor ((∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 →
            ownRate (G.meanMatrix Q) S ≤ 1) ∧
          ∃ K : ℝ, ∀ n S, (generationVector z₀ n ω S : ℝ) ≤ K * ((n : ℝ) + 1) ^ e)
        (∃ ρ : ℝ, 1 < ρ ∧ ∃ j,
          GrowsAtOrder (G.meanMatrix Q) H (fun n => generationVector z₀ n ω) ρ j) := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  refine ⟨exists_isClassPeriodMultiple hM, Fintype.card V + 2, fun H hH hper z₀ => ?_⟩
  filter_upwards [ae_slow_or_growsAtOrder Q hQ hH
    (fun _ => hper.isPeriodMultiple_inv_smul hM hH) z₀, ae_exists_le_pow_of_ownRate_le_one Q hQ
    (j := Fintype.card V) (fun R _ => ((ruleHeight_le_card hM le_rfl).trans
      (Finset.card_le_univ _)).trans (Nat.le_succ _)) z₀] with ω h1 h2
  rcases h1 with ⟨hs, -⟩ | hg
  · exact Or.inl ⟨⟨hs, h2 hs⟩, not_growsAtOrder_of_eventually_le hs⟩
  · exact Or.inr ⟨hg, fun hs => not_growsAtOrder_of_eventually_le hs.1 hg⟩

/-- **When every rule finishes with positive probability a run dies out or grows at the order of a
rule, and never both.** `Q` is a proper law on the skeleton `G`. If every rule finishes with
positive probability, then for every common multiple `H ≥ 1` of the periods of the classes of the
mean matrix, and there is one, from every initial generation almost surely exactly one of two things
happens: some generation is empty, or the run grows at an order
`n ^ j ρ ^ n`, `ρ > 1`. Dying out is the first case there: almost surely some generation is empty
exactly when every rule present from some generation on has own rate at most one. -/
theorem exists_forall_ae_dies_xor_growsAtOrder (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    (hpos : ∀ R, 0 < G.extinctionVector Q R) :
    (∃ H : ℕ, 0 < H ∧ IsClassPeriodMultiple (G.meanMatrix Q) H) ∧
    ∀ H : ℕ, 0 < H → IsClassPeriodMultiple (G.meanMatrix Q) H → ∀ z₀ : V → ℕ,
      ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure,
        Xor (∃ n, generationVector z₀ n ω = 0)
          (∃ ρ : ℝ, 1 < ρ ∧ ∃ j,
            GrowsAtOrder (G.meanMatrix Q) H (fun n => generationVector z₀ n ω) ρ j) ∧
        ((∃ n, generationVector z₀ n ω = 0) ↔ ∀ᶠ n in atTop, ∀ S, generationVector z₀ n ω S ≠ 0 →
          ownRate (G.meanMatrix Q) S ≤ 1) := by
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  refine ⟨exists_isClassPeriodMultiple hM, fun H hH hper z₀ => ?_⟩
  filter_upwards [ae_dies_or_growsAtOrder Q hQ hpos hH
    (fun _ => hper.isPeriodMultiple_inv_smul hM hH) z₀] with ω h
  have hslow : (∃ n, generationVector z₀ n ω = 0) → ∀ᶠ n in atTop, ∀ S,
      generationVector z₀ n ω S ≠ 0 → ownRate (G.meanMatrix Q) S ≤ 1 := by
    rintro ⟨n, hn⟩
    filter_upwards [eventually_ge_atTop n] with m hm S hS
    have h0 : generationVector z₀ m ω = 0 := monotone_setOf_generationVector_eq_zero z₀ hm hn
    exact absurd (congrFun h0 S) hS
  refine ⟨?_, hslow, fun hs => h.resolve_right (not_growsAtOrder_of_eventually_le hs)⟩
  rcases h with hd | hg
  · exact Or.inl ⟨hd, not_growsAtOrder_of_eventually_le (hslow hd)⟩
  · exact Or.inr ⟨hg, fun hd => not_growsAtOrder_of_eventually_le (hslow hd) hg⟩

/-- **Over `r_R ^ n` alone, along all generations.** `R` is a rule of own rate `r_R > 1` whose
leading classes are aperiodic: `1` is a common multiple of their periods. The counts of the
generations from `R`, divided by `r_R ^ n`, converge almost surely at every rule, along all `n`,
exactly when the own height of `R` is one. Here `Q` is a proper law on the skeleton `G`. -/
theorem ae_exists_tendsto_div_ownRate_pow_iff_of_aperiodic (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {R : V} (hr : 1 < ownRate (G.meanMatrix Q) R)
    (hap : IsLeadingPeriodMultiple (G.meanMatrix Q) R 1) :
    (∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure, ∀ S, ∃ y : ℝ,
      Tendsto (fun n : ℕ => (generationVector (Pi.single R 1) n ω S : ℝ) /
        ownRate (G.meanMatrix Q) R ^ n) atTop (𝓝 y)) ↔
      ownHeight (G.meanMatrix Q) R = 1 := by
  simpa only [one_mul, add_zero] using
    ae_exists_tendsto_div_ownRate_pow_iff Q hQ hr one_pos hap 0

end PricedGrammars.Skeleton
