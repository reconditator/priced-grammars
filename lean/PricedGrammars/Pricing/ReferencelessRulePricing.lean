/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.ChargedOperator.ChargedAtShares
public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.Pricing.GatedShare
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Pricing.ShareSlice
import PricedGrammars.Pricing.MaskGatePricing
import PricedGrammars.Pricing.UnnormalizedSharePricing
import PricedGrammars.Solver.OnlySelfRefsChargedDefect

/-!
# The priced row of a rule whose productions reference no rule

Let `L` be a rule none of whose productions references a rule (`c_p ≡ 0`). Every production of
`L` then carries its own charge as its conditional mean, whatever the state, so the
fixed-point equation at `L` reads `Γ̄(L) = n_L / Σ_p m(L,p)/γ(L,p)` and the pricing output of `L`
is the normalised row `m(L,p)/γ(L,p) / Σ_q m(L,q)/γ(L,q)`. This file proves that closed form,
on any skeleton and on both arms of the skeleton chosen by the cut flag, and reads it against
a family of counts.

## Main results

* `pricingOutput_of_forall_mult_eq_zero`, `fixedPoint_of_forall_mult_eq_zero` — the row and the
  value of a fixed point of the charged operator at a referenceless rule, on any skeleton.
* `cutIf_mult_eq_zero_of_forall` — a referenceless rule of `G` stays referenceless on
  both arms of the skeleton chosen by the cut flag.
* `referenceless_pricingOutput_eq_count`, `referenceless_nonnegFixedPoint_eq_count` — on either arm
  of the skeleton chosen by the cut flag, with positive charges and positive counts on the rule, at
  the counted shares `m = n·count·γ / Σ count·γ` the row is the count frequency and the value
  of the fixed point the count-average of the charge (the row `m/γ` normalised at any shares is
  `pricingOutput_of_forall_mult_eq_zero` with `cutIf_mult_eq_zero_of_forall`).
* `not_forall_pricingOutput_eq_count_div_sum` — at an admissible charge, with a count of zero, no
  share vector reproduces the frequencies.
* `referenceless_mem_supportMask_iff`, `referenceless_repricedOutput_eq_count` — shares carrying
  the counted row are supported exactly on the positive counts, and at an admissible charge a gated
  closed share vector carrying it re-prices to the count frequency.
* `Skeleton.cutIf_pricingOutput_of_forall_mult_eq_zero` — the pricing output at a rule
  with no references on the skeleton chosen by the cut flag.

## Modeling decisions

* A referenceless rule is `∀ p S, G.mult L p S = 0`; the charges on its productions are the
  charge family's, never fitted to the counts.
* The counts are reals (positive in `referenceless_pricingOutput_eq_count` and
  `referenceless_nonnegFixedPoint_eq_count`, nonnegative with positive total in
  `referenceless_mem_supportMask_iff` and `referenceless_repricedOutput_eq_count`, and with no sign
  condition in `not_forall_pricingOutput_eq_count_div_sum`); corpus counts are an instance.
* The closed-share case is read through `repricedOutput`, which is the chart
  (`repricedOutput_eq`), i.e. the pricing output at the solved
  charge, itself a nonnegative fixed point by
  `isNonnegFixedPoint_chargedLfp_of_isClosedShare`.

## Scope

Only the row of the referenceless rule itself is computed; rows of rules referencing it depend on
the whole fixed point and are not addressed.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V]

/-- At a rule none of whose productions references a rule, the pricing output of any production at a
state that the charged operator fixes at that rule is its share over its charge, normalised over the
rule.
-/
theorem pricingOutput_of_forall_mult_eq_zero (H : Skeleton V) {γ m : H.ProdFun}
    {Γ : V → ℝ} {L : V} (hL : ∀ (p : H.Production L) (S : V), H.mult L p S = 0)
    (hΓ : H.chargedPhiAtShares γ m Γ L = Γ L) (p : H.Production L) :
    H.pricingOutput γ m Γ L p = m L p / γ L p / ∑ q : H.Production L, m L q / γ L q := by
  have hc : ∀ q : H.Production L, H.prodCharge γ Γ q = γ L q := fun q => by
    rw [prodCharge_of_onlySelfRefs γ Γ (fun q S h => absurd (hL q S) h) q, hL q L]
    simp
  have hnz : (H.n L : ℝ) ≠ 0 := by exact_mod_cast (H.n_ne_zero L)
  rw [chargedPhiAtShares_apply] at hΓ
  rw [pricingOutput_apply, hc p, ← hΓ]
  simp_rw [hc, div_eq_mul_inv]
  field_simp

/-- At a rule `L` none of whose productions references a rule, a state that the charged operator
fixes at `L` takes the value `n_L / Σ_p m(L,p)/γ(L,p)` there, with `n_L` the number of its
productions, `m` the shares and `γ` the charge. -/
theorem fixedPoint_of_forall_mult_eq_zero (H : Skeleton V) {γ m : H.ProdFun}
    {Γ : V → ℝ} {L : V} (hL : ∀ (p : H.Production L) (S : V), H.mult L p S = 0)
    (hΓ : H.chargedPhiAtShares γ m Γ L = Γ L) :
    Γ L = H.n L / ∑ q : H.Production L, m L q / γ L q := by
  have hc : ∀ q : H.Production L, H.prodCharge γ Γ q = γ L q := fun q => by
    rw [prodCharge_of_onlySelfRefs γ Γ (fun q S h => absurd (hL q S) h) q, hL q L]
    simp
  rw [chargedPhiAtShares_apply] at hΓ
  rw [← hΓ]
  simp_rw [hc, div_eq_mul_inv]

variable [DecidableEq V]

/-- A rule of `G` none of whose productions references a rule has the same property on both arms
of the skeleton chosen by the cut flag. -/
theorem cutIf_mult_eq_zero_of_forall (G : Skeleton V) (cut : Bool) {L : V}
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) :
    ∀ (p : G.Production L) (S : V), (G.cutIf cut).mult L p S = 0 := by
  intro p S
  cases cut
  · exact hL p S
  · change (Condensation.cutGraph G).mult L p S = 0
    by_cases hS : S ∈ Condensation.component G L
    · rw [Condensation.cutGraph_mult_of_mem G p hS]
      exact hL p S
    · exact Condensation.cutGraph_mult_of_not_mem G p hS

omit [DecidableEq V] in
/-- The counted row: with nonnegative counts of positive total and positive charges on `L`, the row
`m(L,p) = n_L·count(p)·γ(L,p) / Σ_q count(q)·γ(L,q)` has normalised share-over-charge equal to the
count frequency, and `n_L`, the number of productions of `L`, divided by the sum of the shares over
the charges is the count-average of the charge. -/
theorem countedRow_normalized (G : Skeleton V) {γ m : G.ProdFun} {L : V}
    (hγ : ∀ p : G.Production L, 0 < γ L p) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 ≤ count p) (hN : 0 < ∑ q, count q)
    (hm : ∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q) :
    (∀ p : G.Production L, m L p / γ L p / ∑ q : G.Production L, m L q / γ L q = count p / ∑ q,
        count q) ∧
      (G.n L : ℝ) / ∑ q : G.Production L, m L q / γ L q =
        (∑ q, count q * γ L q) / ∑ q, count q := by
  have hnz : (G.n L : ℝ) ≠ 0 := by exact_mod_cast (G.n_ne_zero L)
  have hD : 0 < ∑ q, count q * γ L q := by
    obtain ⟨q, -, hq⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := count) (by simpa using hN)
    exact lt_of_lt_of_le (mul_pos hq (hγ q))
      (Finset.single_le_sum (fun r _ => mul_nonneg (hcount r) (hγ r).le) (Finset.mem_univ q))
  have hq : ∀ q : G.Production L, m L q / γ L q = G.n L * count q / ∑ r, count r * γ L r := by
    intro q
    rw [hm q]
    field_simp [(hγ q).ne']
  have hS : ∑ q : G.Production L, m L q / γ L q = G.n L * (∑ q, count q) / ∑ r, count r * γ L r
      := by
    simp_rw [hq, ← Finset.sum_div, ← Finset.mul_sum]
  refine ⟨fun p => ?_, ?_⟩
  · rw [hS, hq p]
    field_simp [hN.ne', hD.ne']
  · rw [hS]
    field_simp [hN.ne', hD.ne']

/-- **At the counted shares the row of a referenceless rule is the count frequency.** On either arm
of the skeleton chosen by the cut flag, at a rule `L` none of whose productions references a rule,
with positive charges and positive counts on `L`: at any shares carrying the counted row
`m = n_L·count·γ / Σ count·γ` at `L`, `n_L` the number of its productions, and any nonnegative fixed
point, the output row at `L` is `count / Σ count`. -/
theorem referenceless_pricingOutput_eq_count (G : Skeleton V) {γ m : G.ProdFun} (cut : Bool)
    {L : V} (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0)
    (hγ : ∀ p : G.Production L, 0 < γ L p) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 < count p)
    (hm : ∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q)
    {Γ : V → ℝ} (hΓ : (G.cutIf cut).IsNonnegFixedPoint γ m Γ)
    (p : G.Production L) :
    (G.cutIf cut).pricingOutput γ m Γ L p = count p / ∑ q, count q := by
  rw [(G.cutIf cut).pricingOutput_of_forall_mult_eq_zero
    (G.cutIf_mult_eq_zero_of_forall cut hL) (hΓ.2 L) p]
  exact (G.countedRow_normalized hγ count (fun p => (hcount p).le)
    (have := G.nonempty L;
      Finset.sum_pos (fun q _ => hcount q) Finset.univ_nonempty)
    hm).1 p

/-- **At the counted shares the value of a nonnegative fixed point at a referenceless rule is the
count-average of the charge.** On either arm of the skeleton chosen by the cut flag, at a rule `L`
none of whose productions references a rule, with positive charges and positive counts on `L` and
shares carrying the counted row `m = n_L·count·γ / Σ count·γ` at `L`, `n_L` the number of its
productions, a nonnegative fixed point takes the value `Σ count·γ / Σ count` at `L`. -/
theorem referenceless_nonnegFixedPoint_eq_count (G : Skeleton V) {γ m : G.ProdFun}
    (cut : Bool) {L : V} (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0)
    (hγ : ∀ p : G.Production L, 0 < γ L p) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 < count p)
    (hm : ∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q)
    {Γ : V → ℝ} (hΓ : (G.cutIf cut).IsNonnegFixedPoint γ m Γ) :
    Γ L = (∑ q, count q * γ L q) / ∑ q, count q := by
  rw [(G.cutIf cut).fixedPoint_of_forall_mult_eq_zero
    (G.cutIf_mult_eq_zero_of_forall cut hL) (hΓ.2 L)]
  exact (G.countedRow_normalized hγ count (fun p => (hcount p).le)
    (have := G.nonempty L;
      Finset.sum_pos (fun q _ => hcount q) Finset.univ_nonempty)
    hm).2

/-- **A zero count is reproduced by no share vector.** At an admissible charge, on either arm of
the skeleton chosen by the cut flag, if a production `t` of a rule `L` has count zero, then at no
share vector and no nonnegative fixed point is the output row at `L` the count frequency `count
/ Σ count`: the output is strictly positive at `t`. -/
theorem not_forall_pricingOutput_eq_count_div_sum (G : Skeleton V) (s : V) {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {L : V} (count : G.Production L → ℝ)
    (t : G.Production L) (ht : count t = 0) (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hΓ : (G.cutIf cut).IsNonnegFixedPoint γ m Γ) :
    ¬ ∀ p : G.Production L,
      (G.cutIf cut).pricingOutput γ m Γ L p = count p / ∑ q, count q := by
  intro h
  have hpos := UnnormalizedSharePricing.pricingOutput_pos (G := G.cutIf cut)
    (fun R p => by cases cut <;> exact hadm.charge_pos R p) hm.1 hΓ L t
  rw [h t, ht, zero_div] at hpos
  exact lt_irrefl 0 hpos

omit [DecidableEq V] in
/-- **The counted row is supported exactly on the positive counts.** At a rule `L` with a
production, positive charges on `L` and nonnegative counts of positive total, shares carrying the
counted row `m = n_L·count·γ / Σ count·γ` at `L`, `n_L` the number of its productions, are positive
exactly at the positively counted productions. -/
theorem referenceless_mem_supportMask_iff (G : Skeleton V) {γ m : G.ProdFun} {L : V}
    (hγ : ∀ p : G.Production L, 0 < γ L p) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 ≤ count p) (hN : 0 < ∑ q, count q)
    (hrow : ∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q)
    (p : G.Production L) : p ∈ G.supportMask m L ↔ 0 < count p := by
  have hD : 0 < ∑ q, count q * γ L q := by
    obtain ⟨q, -, hq⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
      (f := fun _ => (0 : ℝ)) (g := count) (by simpa using hN)
    exact lt_of_lt_of_le (mul_pos hq (hγ q))
      (Finset.single_le_sum (fun r _ => mul_nonneg (hcount r) (hγ r).le) (Finset.mem_univ q))
  rw [mem_supportMask, hrow p]
  have hnp : (0 : ℝ) < G.n L := by exact_mod_cast Nat.pos_of_ne_zero (G.n_ne_zero L)
  constructor
  · intro h
    rcases (hcount p).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h
      simp at h
  · intro h
    exact div_pos (mul_pos (mul_pos hnp h) (hγ p)) hD

/-- **The re-priced counted row is the count frequency.** At an admissible charge, on either arm of
the skeleton chosen by the cut flag, at a rule `L` none of whose productions references a rule, with
nonnegative counts of positive total: a gated closed share vector carrying the counted row
`m = n_L·count·γ / Σ count·γ` at `L`, `n_L` the number of its productions, has re-priced output
`count / Σ count` at `L`. -/
theorem referenceless_repricedOutput_eq_count (G : Skeleton V) (s : V) {γ m : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (cut : Bool) {L : V}
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = 0) (count : G.Production L → ℝ)
    (hcount : ∀ p, 0 ≤ count p) (hN : 0 < ∑ q, count q)
    (hm : (G.cutIf cut).IsGatedClosedShare m)
    (hrow : ∀ p : G.Production L, m L p = G.n L * count p * γ L p / ∑ q, count q * γ L q)
    (p : G.Production L) :
    (G.cutIf cut).repricedOutput γ m L p = count p / ∑ q, count q := by
  refine (congrFun (congrFun (((G.cutIf cut).repricedOutput_eq γ m).trans
    ((G.cutIf cut).chart_eq γ m)) L) p).trans ?_
  have hfix :=
      (G.cutIf cut).isNonnegFixedPoint_chargedLfp_of_isClosedShare γ
    (fun R p => by cases cut <;> exact hadm.charge_pos R p) m ⟨hm.nonneg, hm.share⟩
    hm.productive
  rw [(G.cutIf cut).pricingOutput_of_forall_mult_eq_zero
    (G.cutIf_mult_eq_zero_of_forall cut hL) (hfix.2 L) p]
  exact (G.countedRow_normalized (hadm.charge_pos L) count hcount hN hrow).1 p

open MeasureTheory Matrix in
open scoped ENNReal in
/-- At a rule with no references, the pricing output of the skeleton chosen by the cut flag at a
nonnegative fixed point is the shares over the charge, normalised. -/
theorem cutIf_pricingOutput_of_forall_mult_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun}
    (cut : Bool) {L : V}
    (hL : ∀ (p : G.Production L) (S : V), G.mult L p S = (0 : ℕ)) {m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : (G.cutIf cut).IsNonnegFixedPoint γ m Γ) (p : G.Production L) :
    (G.cutIf cut).pricingOutput γ m Γ L p = m L p / γ L p / ∑ q, m L q / γ L q :=
  (G.cutIf cut).pricingOutput_of_forall_mult_eq_zero
    (G.cutIf_mult_eq_zero_of_forall cut hL) (hΓ.2 L) p

end Skeleton

end PricedGrammars
