/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import PricedGrammars.Countable.LapBlocks
import PricedGrammars.Countable.LapTotal

/-!
# Two stays whose side children finish with masses `0` and `1`: the stay row is not conditioned

The skeleton `R → a | ⟨R⟩⟨S_1⟩ | ⟨R⟩⟨S_2⟩`, `S_1 → ⟨S_1⟩`, `S_2 → b` (three copies of the production
of `S_1` and of `S_2`, rules `0 = R`, `1 = S_1`, `2 = S_2`) at the uniform law `1/3`. The component
of `R` is `{R}`, linear, and `R` is its only exit rule. The side child `S_1` never finishes (no
finite derivation, row mass `0`) and `S_2` finishes (row mass `1`). The stays of `R` carry the stay
mass `2/3`, but the laps (the blocks that end at `R`) carry only `1/3`: the laps through the first
stay do not exist. So the stay row followed by the caller's rows is NOT the inlined row conditioned
on the laps: the hypothesis that the pieces below the exit rules finish cannot be dropped from
`CountableSkeleton.blockLaw_update_stayRow_eq_conditioned`.

## Main results

All names are in the witness namespace `PricedGrammars.CountableSkeleton.TwoStaysWitness`.

* `stayRow_not_conditioned` — the component is linear, `R` is an exit rule, `S_1` lies outside the
  exit rules with row mass `0`, `S_2` has row mass `1`, the stay mass is `2/3`, the laps' total is
  `1/3`, and the identity of the stay row with the conditioned inlined row fails.

## Modeling decisions

* Every rule has the productions `Fin 3`, so the uniform law is one object; `S_1`'s three
  productions all reference `S_1`, `S_2`'s three are terminal.

## Scope

A witness: one finite skeleton with three rules at one law. The general statement is
`CountableSkeleton.blockLaw_update_stayRow_eq_conditioned_iff`.

## Tags

witness, Laps, stay row, lap, block, inlining, exit rule
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoStaysWitness

/-- **Two stays**: rule `0` has the exit `0` and the stays `1`, `2` (`⟨0⟩⟨1⟩`, `⟨0⟩⟨2⟩`); rule `1`
(`S_1`) references itself; rule `2` (`S_2`) is terminal. Rule `0` is `R`. -/
abbrev twoStays : CountableSkeleton (Fin 3) where
  Production _ := Fin 3
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult r p := if r = 0 then (if p = 0 then 0 else Finsupp.single 0 1 + Finsupp.single p 1)
    else if r = 1 then Finsupp.single 1 1 else 0

/-- **The uniform law** `1/3` at every rule of `twoStays`. -/
def thirdLaw : twoStays.ProperLaw where
  productionLaw _ := PMF.uniformOfFintype (Fin 3)

theorem thirdLaw_rows (r p : Fin 3) : thirdLaw.rows r p = 3⁻¹ := by
  change PMF.uniformOfFintype (Fin 3) p = _
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]

/-- On the skeleton `twoStays`, rule `S_1` reaches only itself. -/
theorem eq_one_of_reach_one {T : Fin 3} (h : twoStays.Reach 1 T) : T = 1 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    obtain ⟨p, hp⟩ := hbc
    by_contra hne
    exact hp (by simp [Ne.symm hne])

/-- On the skeleton `twoStays`, rule `S_2` reaches only itself. -/
theorem eq_two_of_reach_two {T : Fin 3} (h : twoStays.Reach 2 T) : T = 2 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    subst ih
    obtain ⟨p, hp⟩ := hbc
    exact absurd (by simp) hp

/-- **The component of `R` is `{R}`** on the skeleton `twoStays`. -/
theorem mem_component_iff {S : Fin 3} : S ∈ twoStays.component 0 ↔ S = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩⟩
  have h2 := h.2
  fin_cases S
  · rfl
  · exact absurd (eq_one_of_reach_one h2) (by decide)
  · exact absurd (eq_two_of_reach_two h2) (by decide)

/-- The production `p` of `R` is a stay iff `p ≠ 0`, on the skeleton `twoStays`. -/
theorem isStay_iff (p : Fin 3) : twoStays.IsStay (R := 0) p ↔ p ≠ 0 := by
  constructor
  · rintro ⟨S, hS, -⟩ rfl
    exact hS (by simp)
  · intro hp
    exact ⟨0, by simp [hp], Relation.ReflTransGen.refl⟩

/-- **The exit rules of the component are `{R}`** on the skeleton `twoStays`. -/
theorem mem_exitRuleSet_iff {U : Fin 3} : U ∈ twoStays.exitRuleSet 0 ↔ U = 0 := by
  refine ⟨fun h => mem_component_iff.mp h.1, fun h => ?_⟩
  subst h
  exact ⟨mem_component_iff.mpr rfl, 0, fun h => (isStay_iff 0).mp h rfl⟩

open Classical in
/-- **The component is linear**: every production of `R` references `R` at most once, on the
skeleton `twoStays`. -/
theorem linear : ∀ U ∈ twoStays.component 0, ∀ p : twoStays.Production U,
    ((twoStays.mult U p).filter (· ∈ twoStays.component 0)).degree ≤ 1 := by
  intro U hU p
  obtain rfl := mem_component_iff.mp hU
  by_cases hp : p = 0
  · subst hp
    exact le_of_eq_of_le (by rw [show twoStays.mult 0 0 = 0 by simp, Finsupp.filter_zero]; rfl)
      zero_le_one
  · have hb : twoStays.mult 0 p = Finsupp.single 0 1 + Finsupp.single p 1 := by
      simp [twoStays, hp]
    rw [hb, Finsupp.filter_add, Finsupp.filter_single_of_pos _ (mem_component_iff.mpr rfl),
      Finsupp.filter_single_of_neg _ (fun h => hp (mem_component_iff.mp h)), add_zero,
      Finsupp.degree_single]

/-- **`S_1` has no finite piece**: the killed region at any set not holding `S_1` has no derivation
from `S_1`, on the skeleton `twoStays`. -/
theorem isEmpty_block_one {V₀ : Set (Fin 3)} (h1 : (1 : Fin 3) ∉ V₀) :
    IsEmpty (twoStays.Block V₀ 1) := by
  refine ⟨fun d => ?_⟩
  suffices ∀ R (d : twoStays.Block V₀ R), R = 1 → False from this 1 d rfl
  intro R d
  induction d with
  | @node R p ch ih =>
    intro hR
    subst hR
    have hb : (twoStays.killedRegion V₀).mult 1 p 1 = 1 := by
      rw [killedRegion_mult_apply, if_neg h1]
      simp
    exact ih 1 ⟨0, by rw [hb]; exact one_pos⟩ rfl

/-- **`S_1`'s row mass is `0`** on the skeleton `twoStays` at the uniform law. -/
theorem rowMass_one : twoStays.rowMass thirdLaw.rows (twoStays.exitRuleSet 0) 1 = 0 := by
  have := isEmpty_block_one (V₀ := twoStays.exitRuleSet 0)
    (fun h => absurd (mem_exitRuleSet_iff.mp h) (by decide))
  exact tsum_empty

/-- **`S_2`'s row mass is `1`** on the skeleton `twoStays` at the uniform law. -/
theorem rowMass_two : twoStays.rowMass thirdLaw.rows (twoStays.exitRuleSet 0) 2 = 1 := by
  rw [rowMass, tsum_derivation_eq (G := twoStays.killedRegion (twoStays.exitRuleSet 0)) 2]
  have hb : ∀ p : Fin 3, (twoStays.killedRegion (twoStays.exitRuleSet 0)).mult 2 p = 0 := by
    intro p
    ext S
    rw [killedRegion_mult_apply]
    simp [twoStays]
  calc _ = ∑' p : Fin 3, thirdLaw.rows 2 p := tsum_congr fun p => by
        rw [tsum_blockLaw_node, hb, Finsupp.prod_zero_index, mul_one]
    _ = 1 := thirdLaw.tsum_rows 2

/-- **The stay mass of `R` is `2/3`** on the skeleton `twoStays` at the uniform law. -/
theorem stayMass_zero : twoStays.stayMass thirdLaw.rows 0 = 2 / 3 := by
  rw [stayMass, tsum_fintype, Fin.sum_univ_three]
  rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {p | twoStays.IsStay (R := 0) p} from
      fun h => (isStay_iff 0).mp h rfl),
    Set.indicator_of_mem (show (1 : Fin 3) ∈ {p | twoStays.IsStay (R := 0) p} from
      (isStay_iff 1).mpr (by decide)),
    Set.indicator_of_mem (show (2 : Fin 3) ∈ {p | twoStays.IsStay (R := 0) p} from
      (isStay_iff 2).mpr (by decide)),
    thirdLaw_rows, thirdLaw_rows, zero_add, ← two_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- **The stays' series**: `Σ_{p stay} Q(p|R)·Π_S rm(S)^{c_p(S)} = 1/3`; the stay through `S_1`
contributes `0`, the stay through `S_2` contributes `1/3`. Here `Q` is the uniform law on the
skeleton `twoStays`, `rm` is the row mass at the exit rules and `c_p` counts the references left
when those to exit rules are cut. -/
theorem tsum_stay_value : ∑' p : Fin 3, {p : twoStays.Production 0 | twoStays.IsStay p}.indicator
    (fun p => thirdLaw.rows 0 p * ((twoStays.killedRegion (twoStays.exitRuleSet 0)).mult 0 p).prod
      fun S k => twoStays.rowMass thirdLaw.rows (twoStays.exitRuleSet 0) S ^ k) p = 3⁻¹ := by
  rw [tsum_fintype, Fin.sum_univ_three]
  have hk : ∀ p : Fin 3, p ≠ 0 →
      (twoStays.killedRegion (twoStays.exitRuleSet 0)).mult 0 p = Finsupp.single p 1 := by
    intro p hp
    ext S
    rw [killedRegion_mult_apply]
    by_cases hS : S = 0
    · subst hS
      rw [if_pos (mem_exitRuleSet_iff.mpr rfl), Finsupp.single_apply, if_neg hp]
    · rw [if_neg (fun h => hS (mem_exitRuleSet_iff.mp h))]
      simp [hp, Finsupp.single_apply, Ne.symm hS]
  rw [Set.indicator_of_notMem (show (0 : Fin 3) ∉ {p | twoStays.IsStay (R := 0) p} from
      fun h => (isStay_iff 0).mp h rfl),
    Set.indicator_of_mem (show (1 : Fin 3) ∈ {p | twoStays.IsStay (R := 0) p} from
      (isStay_iff 1).mpr (by decide)),
    Set.indicator_of_mem (show (2 : Fin 3) ∈ {p | twoStays.IsStay (R := 0) p} from
      (isStay_iff 2).mpr (by decide))]
  rw [hk 1 (by decide), hk 2 (by decide), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), rowMass_one, rowMass_two, thirdLaw_rows, thirdLaw_rows]
  simp

/-- **The laps carry `1/3`**: only the stay through `S_2` has laps (no derivation goes through
`S_1`, `CountableSkeleton.TwoStaysWitness.isEmpty_block_one`). Here the grammar is the skeleton
`twoStays` at the uniform law. -/
theorem tsum_laps : ∑' blk : twoStays.Block (twoStays.exitRuleSet 0) 0,
    (if twoStays.blockMult (twoStays.exitRuleSet 0) blk ≠ 0 then
      twoStays.blockLaw thirdLaw.rows (twoStays.exitRuleSet 0) 0 blk else 0) = 3⁻¹ := by
  refine Eq.trans ?_ ((tsum_blockLaw_blockMult_ne_zero_eq_tsum_stay linear thirdLaw.rows
    (mem_component_iff.mpr rfl)).trans tsum_stay_value)
  exact tsum_congr fun _ => by congr

open Classical in
/-- **The stay row is not the conditioned inlined row on the skeleton `twoStays` at the uniform
law**: the component of `R` is linear, `R` is an exit rule, `S_1` lies outside the exit rules with
row mass `0` while `S_2` has row mass `1`, the stay mass is `2/3` and the laps carry `1/3`; and the
block law at the rows with `R`'s row replaced by its stay row is not, at every block, the inlined
row conditioned on the laps. -/
theorem stayRow_not_conditioned :
    (∀ U ∈ twoStays.component 0, ∀ p : twoStays.Production U,
      ((twoStays.mult U p).filter (· ∈ twoStays.component 0)).degree ≤ 1) ∧
    (0 : Fin 3) ∈ twoStays.exitRuleSet 0 ∧ (1 : Fin 3) ∉ twoStays.exitRuleSet 0 ∧
    twoStays.rowMass thirdLaw.rows (twoStays.exitRuleSet 0) 1 = 0 ∧
    twoStays.rowMass thirdLaw.rows (twoStays.exitRuleSet 0) 2 = 1 ∧
    twoStays.stayMass thirdLaw.rows 0 = 2 / 3 ∧
    ∑' blk : twoStays.Block (twoStays.exitRuleSet 0) 0,
      (if twoStays.blockMult (twoStays.exitRuleSet 0) blk ≠ 0 then
        twoStays.blockLaw thirdLaw.rows (twoStays.exitRuleSet 0) 0 blk else 0) = 3⁻¹ ∧
    ¬ ∀ blk : twoStays.Block (twoStays.exitRuleSet 0) 0,
      twoStays.blockLaw (Function.update thirdLaw.rows 0 (twoStays.stayRow thirdLaw.rows 0))
          (twoStays.exitRuleSet 0) 0 blk =
        if twoStays.blockMult (twoStays.exitRuleSet 0) blk ≠ 0 then
          twoStays.blockLaw thirdLaw.rows (twoStays.exitRuleSet 0) 0 blk /
            ∑' blk' : twoStays.Block (twoStays.exitRuleSet 0) 0,
              (if twoStays.blockMult (twoStays.exitRuleSet 0) blk' ≠ 0 then
                twoStays.blockLaw thirdLaw.rows (twoStays.exitRuleSet 0) 0 blk' else 0)
        else 0 := by
  refine ⟨linear, mem_exitRuleSet_iff.mpr rfl, fun h => absurd (mem_exitRuleSet_iff.mp h)
    (by decide), rowMass_one, rowMass_two, stayMass_zero, tsum_laps, fun h => ?_⟩
  have hC := (tsum_blockLaw_blockMult_ne_zero_eq_tsum_stay linear thirdLaw.rows
    (mem_component_iff.mpr rfl)).trans tsum_stay_value
  have hiff := (blockLaw_update_stayRow_eq_conditioned_iff linear thirdLaw.rows
    (mem_exitRuleSet_iff.mpr rfl) (by rw [hC]; simp) (by rw [hC]; simp)).mp
      (fun blk => by convert h blk)
  have hT : (3 : ℝ≥0∞)⁻¹ = 2 / 3 := (hC.symm.trans hiff).trans stayMass_zero
  have h3 : (3 : ℝ≥0∞)⁻¹ * 3 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have h23 : (2 / 3 : ℝ≥0∞) * 3 = 2 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have := congrArg (· * (3 : ℝ≥0∞)) hT
  simp only [h3, h23] at this
  exact absurd this (by norm_num)

end TwoStaysWitness

end CountableSkeleton

end PricedGrammars

end
