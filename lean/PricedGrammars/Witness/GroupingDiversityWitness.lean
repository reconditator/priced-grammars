/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PricedGrammars.StructureChange.ChangeShares
public import PricedGrammars.Witness.GroupingTripleWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropyLedger
import PricedGrammars.DerivationLaw.Visitation.VisitationIteration
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.StructureChange.GroupingDiversityBase
import PricedGrammars.Witness.DiversityStaySplitWitness

/-!
# Grouping productions: the Diversity base and the offered shares, three witnesses

Three witness grammars for grouping productions under a fresh rule `X`.

* On `R → a | b | c` (all-exit), grouping `{a, b}` keeps the base law `(1/3, 1/3, 1/3)`: the
  grouped skeleton has `2/3` on `R → ⟨X⟩`, `1/3` on `c` and `1/2` on each copy, and the export `3`
  before and after.
* On the cyclic witness `L → ⟨L⟩ | a | b`, grouping `{a, b}` moves the base solved charge of `L`
  from `√(3/2)` to `(√17 − 1)/4` and its export from about `3.586` to about `3.923`: in a cyclic
  component the export can move.
* On `R → a | b | c` at the unit charge and equal shares, grouping `{a, b}` makes the keep vector
  and the law vector differ at `R → ⟨X⟩`.

## Main results

* `GroupingDiversityWitness.triple_diversityExportVector`,
  `GroupingDiversityWitness.triple_graph_diversityExportVector`,
  `GroupingDiversityWitness.triple_rows`,
  `GroupingDiversityWitness.triple_graph_rows_groupProduction`,
  `GroupingDiversityWitness.triple_graph_rows_kept`,
  `GroupingDiversityWitness.triple_graph_rows_copy` — the all-exit witness: export `3` before and
  after, base rows `1/3`, then `2/3`, `1/3`, `1/2`.
* `GroupingDiversityWitness.selfLoopGraph` — the cyclic witness skeleton `L → ⟨L⟩ | a | b`.
* `GroupingDiversityWitness.selfLoop_diversityBase_solvedCharge`,
  `GroupingDiversityWitness.lt_selfLoop_diversityExportVector`,
  `GroupingDiversityWitness.selfLoop_diversityExportVector_lt` — the base solved charge `√(3/2)` and
  the export of `L` between `3.585` and `3.587`.
* `GroupingDiversityWitness.selfLoopPairGrouping`,
  `GroupingDiversityWitness.selfLoopPairGrouping_members` — the grouping of `{a, b}` in the cyclic
  witness and its grouped set.
* `GroupingDiversityWitness.groupedSelfLoop_diversityBase_solvedCharge`,
  `GroupingDiversityWitness.lt_groupedSelfLoop_diversityExportVector`,
  `GroupingDiversityWitness.groupedSelfLoop_diversityExportVector_lt` — after grouping,
  `(√17 − 1)/4` and the export of `L` between `3.922` and `3.924`.
* `GroupingTripleWitness.shareRules_keep_law_groupProduction` — on the all-exit triple at the unit
  charge and equal shares, the keep vector gives `R → ⟨X⟩` the share `4/3` and the law vector
  `8/5`.

## Modeling decisions

* **Any grouping of the two productions.** The statements quantify over every grouping whose
  grouped set is the named pair; the grouped skeleton is fixed by it.
* **Closed forms, then numerics.** The solved charges satisfy `2Γ̄² = 3` and `2Γ̄² + Γ̄ − 2 = 0`;
  the export of `L` is `exp(H/(1 − P_stay))` before grouping and `2·exp(H/(1 − P_stay))` after, read
  through the visits of the cyclic component, and the numerical brackets come from series bounds on
  the logarithms and on the exponential.

## Scope

Three witness grammars at equal shares: two at the Diversity charge, one at the unit charge.
Nothing general is claimed here.

## Tags

witness, diversity, grouping, export, cyclic component, binary entropy, keep vector, law vector
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GroupingDiversityWitness

open Skeleton GroupingTripleWitness

/-! ### The all-exit witness -/

/-- `R → a | b | c` is productive. -/
theorem tripleGraph_productive : tripleGraph.Productive := fun _ =>
  .step (0 : Fin 3) fun _ h => absurd rfl h

/-- `R` is all-exit. -/
theorem tripleGraph_isAllExit : Condensation.IsAllExit tripleGraph () := fun _ ⟨_, _, h⟩ =>
  h rfl

/-- The base rows of `R → a | b | c` are `1/3`. -/
theorem triple_rows (p : tripleGraph.Production ()) : tripleGraph.diversityBase.rows () p = 1 / 3
    := by
  change tripleGraph.diversityRows tripleGraph.diversityExportVector tripleGraph.equalShares () p
      = _
  rw [tripleGraph.diversityRows_eq_div_of_isAllExit tripleGraph_productive
    tripleGraph.diversityExportVector_pos tripleGraph.isShareVector_equalShares
        tripleGraph_isAllExit p]
  have hb : ∀ q : tripleGraph.Production (), Condensation.below tripleGraph
      tripleGraph.diversityExportVector
      () q = 1 := fun q => by
    unfold Condensation.below
    exact Finset.prod_eq_one fun S _ => pow_zero _
  simp only [hb, equalShares, unitCharge, mul_one]
  simp

/-- **The export of `R → a | b | c`** is `3`. -/
theorem triple_diversityExportVector : tripleGraph.diversityExportVector () = 3 := by
  rw [tripleGraph.diversityExportVector_eq_n_of_forall_mult_eq_zero tripleGraph_productive
    (fun _ _ => rfl)]
  change ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3
  simp

section TripleGrouping

variable (g : tripleGraph.Grouping)

/-- **The export of `R` after grouping** is still `3`. -/
theorem triple_graph_diversityExportVector : g.graph.diversityExportVector (some ()) = 3 :=
  (Grouping.diversityExportVector_graph_some tripleGraph_productive
    tripleGraph_isAllExit ()).trans triple_diversityExportVector

variable {g} (hg : g.members = {0, 1})
include hg

/-- The base rows of `R → a | b | c` give the grouped pair `{a, b}` the mass `2/3`. -/
theorem triple_groupedMass_rows : g.groupedMass tripleGraph.diversityBase.rows = 2 / 3 := by
  rw [Grouping.groupedMass, hg, Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
  change tripleGraph.diversityBase.rows () 0 + tripleGraph.diversityBase.rows () 1 = _
  rw [triple_rows, triple_rows]
  norm_num

/-- **After grouping `{a, b}` in `R → a | b | c`**, the base row of `R → ⟨X⟩` is `2/3`. -/
theorem triple_graph_rows_groupProduction :
    g.graph.diversityBase.rows (some ()) g.groupProduction = 2 / 3 := by
  rw [Grouping.diversityBase_rows_graph tripleGraph_productive
    tripleGraph_isAllExit, Grouping.groupProduction, Grouping.carriedLaw_groupProductionOf,
    triple_groupedMass_rows hg]

omit hg in
/-- **After grouping `{a, b}`**, the base row of the kept `c` is `1/3`. -/
theorem triple_graph_rows_kept (q : tripleGraph.Production ()) (h : ¬ g.IsGrouped () q) :
    g.graph.diversityBase.rows (some ()) (g.keptProduction q h) = 1 / 3 := by
  rw [Grouping.diversityBase_rows_graph tripleGraph_productive
    tripleGraph_isAllExit, Grouping.carriedLaw_kept]
  exact triple_rows q

/-- **After grouping `{a, b}` in `R → a | b | c`**, the base row of each copy at `X` is `1/2`. -/
theorem triple_graph_rows_copy (e : g.graph.Production none) :
    g.graph.diversityBase.rows none e = 1 / 2 := by
  rw [Grouping.diversityBase_rows_graph tripleGraph_productive
    tripleGraph_isAllExit, Grouping.carriedLaw_copy, triple_groupedMass_rows hg]
  change tripleGraph.diversityBase.rows () e.1.2 / _ = _
  rw [triple_rows]
  norm_num

end TripleGrouping

/-! ### The cyclic witness `L → ⟨L⟩ | a | b` -/

/-- **The cyclic witness skeleton** `L → ⟨L⟩ | a | b`: one rule, production `0` references it once,
productions `1` and `2` are terminal; zero surcharge. -/
abbrev selfLoopGraph : Skeleton Unit where
  Production _ := Fin 3
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The cyclic witness is productive. -/
theorem selfLoopGraph_productive : selfLoopGraph.Productive := fun _ =>
  .step (1 : Fin 3) fun _ h => absurd rfl h

/-- The one component of the cyclic witness is everything. -/
theorem selfLoop_component : Condensation.component selfLoopGraph () = Finset.univ :=
  Finset.eq_univ_of_forall fun T => by
    cases T
    exact Condensation.mem_component_self _ _

/-- Every charge of the cyclic witness is `1`, at every field. -/
theorem selfLoop_charge (pool : Unit → ℝ) (p : selfLoopGraph.Production ()) :
    Condensation.charge selfLoopGraph pool () p = 1 := by
  unfold Condensation.charge Condensation.below
  rw [Finset.prod_eq_one fun S hS => absurd (by rw [selfLoop_component]; exact Finset.mem_univ _)
    (Finset.mem_filter.1 hS).2, inv_one]

section SelfLoopPricing

variable {pool : Unit → ℝ} (hpool : ∀ S, 0 < pool S)
include hpool

omit hpool in
/-- A solved charge through a production of the cyclic witness at equal shares: `1 + c_p Γ̄`, with
`c_p` the number of references of the production `p` and `Γ̄` the Diversity solved charge at the
field `pool`. -/
theorem selfLoop_prodCharge (p : selfLoopGraph.Production ()) :
    selfLoopGraph.diversityProdCharge pool selfLoopGraph.equalShares () p =
      1 + (selfLoopGraph.mult () p () : ℝ) *
        selfLoopGraph.diversityChargedLfp pool selfLoopGraph.equalShares () := by
  rw [diversityProdCharge_eq_charge_add_inSum, selfLoop_charge, diversityInSum_apply,
      selfLoop_component,
    Fintype.univ_unit, Finset.sum_singleton]

/-- **The solved charge of the cyclic witness** is `√(3/2)`, at equal shares and every positive
field. -/
theorem selfLoop_diversityChargedLfp :
    selfLoopGraph.diversityChargedLfp pool selfLoopGraph.equalShares () = Real.sqrt (3 / 2)
        := by
  have hm := selfLoopGraph.isShareVector_equalShares
  have hΓpos :=
      (selfLoopGraph.diversityChargedLfp_isNonnegFixedPoint_and_pos
          selfLoopGraph_productive hpool hm.1).2 ()
  have h := selfLoopGraph.n_div_diversityChargedLfp_eq_sum selfLoopGraph_productive
    hpool hm ()
  have hn : selfLoopGraph.n () = 3 := Fintype.card_fin 3
  rw [hn] at h
  change _ = ∑ p : Fin 3, _ at h
  rw [Fin.sum_univ_three, selfLoop_prodCharge, selfLoop_prodCharge,
      selfLoop_prodCharge] at h
  set Γ := selfLoopGraph.diversityChargedLfp pool selfLoopGraph.equalShares ()
  have e : ∀ p : Fin 3, selfLoopGraph.equalShares () p = 1 := fun _ => rfl
  simp only [e] at h
  norm_num at h
  have hsq : Γ ^ 2 = 3 / 2 := by
    field_simp at h
    nlinarith
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) hΓpos.le, hsq]

/-- The stay probability of the cyclic witness: `P₀ = Γ̄/(3(1 + Γ̄))`. Here the shares are equal and
the field is positive. -/
theorem selfLoop_rows_zero :
    selfLoopGraph.diversityRows pool selfLoopGraph.equalShares () 0 =
      Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))) := by
  rw [diversityRows_apply, selfLoop_prodCharge, selfLoop_diversityChargedLfp hpool]
  have hn : selfLoopGraph.n () = 3 := Fintype.card_fin 3
  rw [hn]
  change (1 : ℝ) * _ / (_ * (1 + ((if (0 : Fin 3) = 0 then 1 else 0 : ℕ) : ℝ) * _)) = _
  simp

/-- An exit probability of the cyclic witness: `P = Γ̄/3`. Here the shares are equal and the field
is positive. -/
theorem selfLoop_rows_exit (p : selfLoopGraph.Production ()) (hp : p ≠ 0) :
    selfLoopGraph.diversityRows pool selfLoopGraph.equalShares () p = Real.sqrt (3 / 2) / 3 := by
  rw [diversityRows_apply, selfLoop_prodCharge, selfLoop_diversityChargedLfp hpool]
  have hn : selfLoopGraph.n () = 3 := Fintype.card_fin 3
  rw [hn]
  change (1 : ℝ) * _ / (_ * (1 + ((if p = 0 then 1 else 0 : ℕ) : ℝ) * _)) = _
  simp [hp]

/-- **The diversity from the cyclic witness `L → ⟨L⟩ | a | b`** at equal shares: `exp(H/(1 − P₀))`,
`H` the entropy of the row and `P₀` the stay probability, at every positive field. -/
theorem selfLoop_exportMap :
    selfLoopGraph.exportMap selfLoopGraph.equalShares pool () =
      Real.exp ((Real.negMulLog (Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2)))) +
        2 * Real.negMulLog (Real.sqrt (3 / 2) / 3)) /
        (1 - Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))))) := by
  obtain ⟨hP, hPpos, hsub, -⟩ := selfLoopGraph.diversityRows_isProperLaw_and_summable
    selfLoopGraph_productive hpool
        selfLoopGraph.isShareVector_equalShares
  have h0 := selfLoop_rows_zero hpool
  have h1 := selfLoop_rows_exit hpool 1 (by decide)
  have h2 := selfLoop_rows_exit hpool 2 (by decide)
  set Q := selfLoopGraph.diversityRows pool selfLoopGraph.equalShares with hQ
  set P₀ := Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))) with hP₀
  have hsum : Q () 0 + Q () 1 + Q () 2 = 1 := by
    have := hP.2 ()
    change ∑ p : Fin 3, Q () p = 1 at this
    rwa [Fin.sum_univ_three] at this
  have hlt : P₀ < 1 := by
    have := hPpos () 1
    have := hPpos () 2
    linarith
  have hM : selfLoopGraph.meanMatrix Q () () = P₀ := by
    rw [meanMatrix_apply]
    change ∑ p : Fin 3, Q () p * ((if p = 0 then 1 else 0 : ℕ) : ℝ) = _
    rw [Fin.sum_univ_three]
    simp [h0]
  have hvis : CriticalVisits.visits selfLoopGraph Q () = fun _ => 1 / (1 - P₀) := by
    symm
    refine CriticalVisits.eq_visits_of_eq_single_add_transpose hP.1 hP.2 hsub ()
      ?_
    funext T
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.univ_unit, Finset.sum_singleton, hM, if_true]
    have : 1 - P₀ ≠ 0 := by linarith
    field_simp
    ring
  rw [exportMap_apply, derivationDiversity_eq,
    EntropyLedger.derivationEntropy_eq_sum_visits_mul selfLoopGraph hP hsub, hvis]
  congr 1
  rw [Fintype.univ_unit, Finset.sum_singleton, DerivationLaw.ruleEntropy_def]
  change 1 / (1 - P₀) * ∑ p : Fin 3, Real.negMulLog (Q () p) = _
  rw [Fin.sum_univ_three, h0, h1, h2]
  ring

end SelfLoopPricing

/-! ### Numerics of the cyclic witness -/

/-- Two-sided bound on `−log(1 − y)` for `y ∈ [0.1010204, 0.1010208]`, from ten terms of the
logarithmic series and its remainder. -/
theorem neg_log_one_sub_bounds_selfLoop (y : ℝ) (h0 : 0.1010204 ≤ y) (h1 : y ≤ 0.1010208) :
    0.106494 ≤ -Real.log (1 - y) ∧ -Real.log (1 - y) ≤ 0.106496 := by
  have hx : |y| < 1 := by rw [abs_of_pos (by linarith)]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_pos (show (0:ℝ) < y by linarith), abs_le] at h
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∑ i ∈ Finset.range 10, a ^ (i + 1) / (i + 1) ≤
        ∑ i ∈ Finset.range 10, b ^ (i + 1) / (i + 1) := by
    intro a b ha hab
    refine Finset.sum_le_sum fun i _ => ?_
    gcongr
  have hlo := hmono _ _ (by norm_num) h0
  have hhi := hmono _ _ (by linarith) h1
  have herr : y ^ (10 + 1) / (1 - y) ≤ (0.1010208 : ℝ) ^ 11 / (1 - 0.1010208) := by
    gcongr
  generalize ∑ i ∈ Finset.range 10, y ^ (i + 1) / ((i : ℝ) + 1) = S at h hlo hhi
  generalize y ^ (10 + 1) / (1 - y) = E at h herr
  norm_num [Finset.sum_range_succ] at hlo hhi herr
  constructor <;> linarith [h.1, h.2]

/-- Two-sided bound on `−log(3/4)`, from ten terms of the logarithmic series and its remainder. -/
theorem neg_log_three_quarters_bounds :
    0.287681 ≤ -Real.log (1 - 1 / 4) ∧ -Real.log (1 - 1 / 4) ≤ 0.287683 := by
  have hx : |(1 / 4 : ℝ)| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := Real.abs_log_sub_add_sum_range_le hx 10
  rw [abs_of_pos (show (0:ℝ) < 1 / 4 by norm_num), abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

/-- **The diversity of the cyclic witness, numerically**: with `Γ̄ = √(3/2)`, `P₀ = Γ̄/(3(1 + Γ̄))`
and `P = Γ̄/3`, `3.585 < exp((−P₀ log P₀ − 2 P log P)/(1 − P₀)) < 3.587`. -/
theorem selfLoop_exp_bounds :
    (3.585 : ℝ) < Real.exp ((Real.negMulLog (Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2)))) +
        2 * Real.negMulLog (Real.sqrt (3 / 2) / 3)) /
        (1 - Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))))) ∧
    Real.exp ((Real.negMulLog (Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2)))) +
        2 * Real.negMulLog (Real.sqrt (3 / 2) / 3)) /
        (1 - Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))))) < 3.587 := by
  set w := Real.sqrt (3 / 2) with hw
  have hw2 : w ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hwlo : (1.2247448 : ℝ) < w := by rw [hw, Real.lt_sqrt (by norm_num)]; norm_num
  have hwhi : w < 1.2247449 := by rw [hw, Real.sqrt_lt' (by norm_num)]; norm_num
  have hwpos : 0 < w := by linarith
  set L := Real.log 2 with hL
  have hLlo := Real.log_two_gt_d9
  have hLhi := Real.log_two_lt_d9
  obtain ⟨hAlo, hAhi⟩ := neg_log_one_sub_bounds_selfLoop (5 - 4 * w) (by linarith) (by linarith)
  obtain ⟨hBlo, hBhi⟩ := neg_log_three_quarters_bounds
  set A := -Real.log (1 - (5 - 4 * w)) with hA
  set B := -Real.log (1 - 1 / 4) with hB
  -- the logarithms
  have hlog3 : Real.log 3 = 2 * L - B := by
    rw [hB, hL, show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num)
      (by norm_num), Real.log_pow]
    push_cast
    ring
  have hlogw : Real.log w = (Real.log 3 - L) / 2 := by
    rw [hw, Real.log_sqrt (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have hlog1w : Real.log (1 + w) = L + A := by
    have h4 : (1 + w) * (1 - (5 - 4 * w)) = 2 := by nlinarith
    have h5 : 0 < 1 - (5 - 4 * w) := by linarith
    have := Real.log_mul (show (1 + w) ≠ 0 by positivity) h5.ne'
    rw [h4] at this
    rw [hA, hL, this]
    ring
  have hP1 : Real.log (w / 3) = Real.log w - Real.log 3 :=
    Real.log_div hwpos.ne' (by norm_num)
  have hP0 : Real.log (w / (3 * (1 + w))) = Real.log w - Real.log 3 - Real.log (1 + w) := by
    rw [Real.log_div hwpos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
    ring
  have hP0' : w / (3 * (1 + w)) = 1 - 2 * w / 3 := by
    field_simp
    nlinarith
  have hE : (Real.negMulLog (w / (3 * (1 + w))) + 2 * Real.negMulLog (w / 3)) /
      (1 - w / (3 * (1 + w))) = w / 2 * (3 * L - B) + (w - 1) * (L + A) := by
    simp only [Real.negMulLog_def]
    rw [hP0, hP1, hlog1w, hlogw, hlog3, hP0']
    field_simp
    linear_combination (-10 * L - 2 * Real.log (1 - 1 / 4) +
      4 * Real.log (1 - (5 - 4 * w))) * hw2
  rw [hE]
  have hc1 : 0 ≤ (w - 1.2247448) * (3 * L - B - 1.791758) :=
    mul_nonneg (by linarith) (by linarith)
  have hc2 : 0 ≤ (w - 1.2247448) * (L + A - 0.799641) := mul_nonneg (by linarith) (by linarith)
  have hc3 : 0 ≤ (1.2247449 - w) * (3 * L - B - 1.791758) :=
    mul_nonneg (by linarith) (by linarith)
  have hc4 : 0 ≤ (1.2247449 - w) * (L + A - 0.799641) := mul_nonneg (by linarith) (by linarith)
  have hlo : (1.2768 : ℝ) < w / 2 * (3 * L - B) + (w - 1) * (L + A) := by
    ring_nf at hc1 hc2 ⊢
    linarith
  have hhi : w / 2 * (3 * L - B) + (w - 1) * (L + A) < 1.2771 := by
    ring_nf at hc3 hc4 ⊢
    linarith
  have he1lo := Real.exp_one_gt_d9
  have he1hi := Real.exp_one_lt_d9
  constructor
  · have h := Real.exp_bound (x := (0.2768 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 10) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hsplit : Real.exp 1.2768 = Real.exp 1 * Real.exp 0.2768 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 0.2768 := Real.exp_pos _
    have : (3.585 : ℝ) < Real.exp 1.2768 := by
      rw [hsplit]
      calc (3.585 : ℝ) < 2.7182818283 * 1.3189 := by norm_num
        _ ≤ 2.7182818283 * Real.exp 0.2768 := by gcongr; linarith [h.2]
        _ < Real.exp 1 * Real.exp 0.2768 := mul_lt_mul_of_pos_right he1lo hpos
    exact this.trans (Real.exp_lt_exp.mpr hlo)
  · have h := Real.exp_bound (x := (0.2771 : ℝ)) (by rw [abs_of_pos (by norm_num)]; norm_num)
      (n := 10) (by norm_num)
    rw [abs_sub_le_iff] at h
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hsplit : Real.exp 1.2771 = Real.exp 1 * Real.exp 0.2771 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp 0.2771 := Real.exp_pos _
    have : Real.exp 1.2771 < 3.587 := by
      rw [hsplit]
      calc Real.exp 1 * Real.exp 0.2771 < 2.7182818286 * Real.exp 0.2771 :=
            mul_lt_mul_of_pos_right he1hi hpos
        _ ≤ 2.7182818286 * 1.3193 := by gcongr; linarith [h.1]
        _ < 3.587 := by norm_num
    exact (Real.exp_lt_exp.mpr hhi).trans this

/-- **The base solved charge of the cyclic witness** is `√(3/2)`. -/
theorem selfLoop_diversityBase_solvedCharge :
    selfLoopGraph.diversityBase.solvedCharge () = Real.sqrt (3 / 2) :=
  selfLoop_diversityChargedLfp selfLoopGraph.diversityExportVector_pos

/-- The export of the cyclic witness, in closed form: `exp((−P₀ log P₀ − 2 P log P)/(1 − P₀))` with
`Γ̄ = √(3/2)`, `P₀ = Γ̄/(3(1 + Γ̄))` and `P = Γ̄/3`. -/
theorem selfLoop_diversityExportVector_eq :
    selfLoopGraph.diversityExportVector () =
      Real.exp ((Real.negMulLog (Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2)))) +
        2 * Real.negMulLog (Real.sqrt (3 / 2) / 3)) /
        (1 - Real.sqrt (3 / 2) / (3 * (1 + Real.sqrt (3 / 2))))) := by
  have hfix : selfLoopGraph.exportMap selfLoopGraph.equalShares selfLoopGraph.diversityExportVector
      () =
      selfLoopGraph.diversityExportVector () :=
    congrFun (selfLoopGraph.isDiversityExportVector_diversityExportVectorAt
        selfLoopGraph.equalShares).2 _
  rw [← hfix, selfLoop_exportMap selfLoopGraph.diversityExportVector_pos]

/-- **The export of the cyclic witness is above `3.585`.** -/
theorem lt_selfLoop_diversityExportVector : 3.585 < selfLoopGraph.diversityExportVector () := by
  rw [selfLoop_diversityExportVector_eq]
  exact selfLoop_exp_bounds.1

/-- **The export of the cyclic witness is below `3.587`.** -/
theorem selfLoop_diversityExportVector_lt : selfLoopGraph.diversityExportVector () < 3.587 := by
  rw [selfLoop_diversityExportVector_eq]
  exact selfLoop_exp_bounds.2

/-! ### The cyclic witness after grouping `{a, b}` -/

/-- **The grouping of `{a, b}`** in `L → ⟨L⟩ | a | b`: productions `1` and `2` of the one rule. -/
def selfLoopPairGrouping : selfLoopGraph.Grouping where
  rule := ()
  members := {1, 2}
  two_le_card := by decide

/-- The grouping of `{a, b}` in the cyclic witness groups exactly productions `1` and `2`. -/
theorem selfLoopPairGrouping_members : selfLoopPairGrouping.members = {1, 2} := rfl

section GroupedSelfLoop

variable (lg : selfLoopGraph.Grouping) (hlg : lg.members = {1, 2})
include hlg

/-- A production of the cyclic witness is grouped exactly when it is not the stay. Here the grouping
is of `{a, b}` in `L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem selfLoop_isGrouped_iff (q : Fin 3) : lg.IsGrouped () q ↔ q ≠ 0 := by
  have h := lg.isGrouped_rule_iff q
  change lg.IsGrouped () q ↔ q ∈ lg.members at h
  rw [h, hlg]
  fin_cases q <;> simp

/-- The stay is kept. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its productions `1` and
`2`. -/
theorem selfLoop_not_isGrouped_zero : ¬ lg.IsGrouped () 0 := fun h =>
  (selfLoop_isGrouped_iff lg hlg 0).1 h rfl

/-- The productions of the grouped rule are the stay and `L → ⟨X⟩`. Here the grouping is of `{a, b}`
in `L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem selfLoop_sum_some {M : Type*} [AddCommMonoid M] (f : lg.graph.Production (some ()) → M) :
    ∑ p, f p = f (lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg hlg)) + f lg.groupProduction
        := by
  refine Fintype.sum_eq_add _ _ (fun h => by cases h) fun p hp => ?_
  exfalso
  rcases p with ⟨q, hq⟩ | ⟨u, hu⟩
  · have : q = 0 := by
      by_contra hq0
      exact hq ((selfLoop_isGrouped_iff lg hlg q).2 hq0)
    subst this
    exact hp.1 rfl
  · exact hp.2 rfl

/-- The fresh rule references nothing. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its
productions `1` and `2`. -/
theorem selfLoop_mult_none (e : lg.graph.Production none) (x : Option Unit) : lg.graph.mult none e x
    = 0
    := by
  cases x with
  | none => rfl
  | some S =>
    obtain ⟨⟨r, q⟩, hq⟩ := e
    have hq' : lg.IsGrouped () q := hq
    have hq0 : q ≠ 0 := (selfLoop_isGrouped_iff lg hlg q).1 hq'
    change (if q = 0 then 1 else 0) = 0
    rw [if_neg hq0]

/-- The grouped rule has two productions. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its
productions `1` and `2`. -/
theorem selfLoop_n_some : lg.graph.n (some ()) = 2 := by
  have := selfLoop_sum_some lg hlg (fun _ => (1 : ℕ))
  simpa [Skeleton.n, Finset.card_univ] using this

/-- The fresh rule has two productions. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its
productions `1` and `2`. -/
theorem selfLoop_n_none : lg.graph.n none = 2 := by
  rw [lg.graph_n_none, hlg]
  rfl

omit hlg in
/-- The grouped cyclic witness is productive. -/
theorem groupedSelfLoop_productive : lg.graph.Productive := lg.graph_productive
    selfLoopGraph_productive

/-- Nothing is reachable from the fresh rule. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`,
its productions `1` and `2`. -/
theorem selfLoop_not_reach_none (x : Option Unit) : ¬ Condensation.ReachByStep lg.graph none x := by
  intro h
  obtain ⟨y, ⟨e, he⟩, -⟩ := Relation.TransGen.head'_iff.1 h
  exact he (selfLoop_mult_none lg hlg e y)

/-- The fresh rule is not in the component of the grouped rule. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem selfLoop_none_not_mem_component_some : none ∉ Condensation.component lg.graph (some ())
    := by
  rw [Condensation.mem_component_iff]
  rintro (h | ⟨-, h⟩)
  · exact (Option.some_ne_none ()).symm h
  · exact selfLoop_not_reach_none lg hlg _ h

/-- The component of the grouped rule is the grouped rule alone. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem selfLoop_component_some : Condensation.component lg.graph (some ()) = {some ()} := by
  ext x
  rw [Finset.mem_singleton]
  constructor
  · intro h
    rcases x with _ | ⟨⟩
    · exact absurd h (selfLoop_none_not_mem_component_some lg hlg)
    · rfl
  · rintro rfl
    exact Condensation.mem_component_self _ _

/-- The export of the fresh rule is `2`. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its
productions `1` and `2`. -/
theorem selfLoop_field_none : lg.graph.diversityExportVector none = 2 := by
  rw [lg.graph.diversityExportVector_eq_n_of_forall_mult_eq_zero (groupedSelfLoop_productive lg)
    (fun e S => selfLoop_mult_none lg hlg e S), selfLoop_n_none lg hlg]
  norm_num

section GroupedSelfLoopPricing

variable {pool : Option Unit → ℝ} (hpool : ∀ S, 0 < pool S) (hp2 : pool none = 2)
include hpool hp2

omit hpool hp2 in
/-- The charge of the stay after grouping is `1`. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem selfLoop_charge_stay :
    Condensation.charge lg.graph pool (some ()) (lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg
        hlg)) =
      1 := by
  unfold Condensation.charge Condensation.below
  rw [Finset.prod_filter, Fintype.prod_option, if_pos (selfLoop_none_not_mem_component_some lg hlg),
    show lg.graph.mult (some ()) (lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg hlg)) none = 0
        from
      rfl, pow_zero, one_mul, Fintype.univ_unit, Finset.prod_singleton,
    if_neg (not_not_intro (by
      rw [selfLoop_component_some lg hlg]; exact Finset.mem_singleton_self _)),
    inv_one]

omit hpool in
/-- The charge of `L → ⟨X⟩` is `1/2`: the export of `X` is `2`. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b` and the field is `2` at `X`. -/
theorem selfLoop_charge_group :
    Condensation.charge lg.graph pool (some ()) lg.groupProduction = 1 / 2 := by
  unfold Condensation.charge Condensation.below
  rw [Finset.prod_filter, Fintype.prod_option, if_pos (selfLoop_none_not_mem_component_some lg hlg),
    show lg.graph.mult (some ()) lg.groupProduction none = 1 from rfl, pow_one, hp2,
    Fintype.univ_unit, Finset.prod_singleton,
    if_neg (not_not_intro (by
      rw [selfLoop_component_some lg hlg]; exact Finset.mem_singleton_self _)),
    mul_one, one_div]

omit hpool hp2 in
/-- The charge of a copy is `1`. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, its
productions `1` and `2`. -/
theorem selfLoop_charge_copy (e : lg.graph.Production none) :
    Condensation.charge lg.graph pool none e = 1 := by
  unfold Condensation.charge Condensation.below
  refine (inv_eq_one.2 (Finset.prod_eq_one fun S _ => ?_))
  rw [selfLoop_mult_none lg hlg e S, pow_zero]

omit hpool hp2 in
/-- The solved charge through the stay: `1 + Γ̄(L)`. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`, and the shares are equal. -/
theorem selfLoop_prodCharge_stay :
    lg.graph.diversityProdCharge pool lg.graph.equalShares (some ())
        (lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg hlg)) =
      1 + lg.graph.diversityChargedLfp pool lg.graph.equalShares (some ()) := by
  rw [diversityProdCharge_eq_charge_add_inSum, selfLoop_charge_stay lg hlg,
    diversityInSum_apply, selfLoop_component_some lg hlg, Finset.sum_singleton]
  change 1 + (((if (0 : Fin 3) = 0 then 1 else 0 : ℕ) : ℝ)) * _ = _
  simp

omit hpool in
/-- The production charge of `L → ⟨X⟩`: `1/2`. Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, the shares are equal and the field is `2` at `X`. -/
theorem selfLoop_prodCharge_group :
    lg.graph.diversityProdCharge pool lg.graph.equalShares (some ()) lg.groupProduction
        = 1 / 2 := by
  rw [diversityProdCharge_eq_charge_add_inSum, selfLoop_charge_group lg hlg hp2,
    diversityInSum_apply, selfLoop_component_some lg hlg, Finset.sum_singleton,
    show lg.graph.mult (some ()) lg.groupProduction (some ()) = 0 from rfl]
  simp

omit hpool hp2 in
/-- The solved charge through a copy: `1`. Here the grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`,
its productions `1` and `2`, and the shares are equal. -/
theorem selfLoop_prodCharge_copy (e : lg.graph.Production none) :
    lg.graph.diversityProdCharge pool lg.graph.equalShares none e = 1 := by
  rw [diversityProdCharge_eq_charge_add_inSum, selfLoop_charge_copy lg hlg,
    diversityInSum_apply]
  simp [selfLoop_mult_none lg hlg e]

/-- **The solved charge of `L` after grouping** is `(√17 − 1)/4`. Here the grouping is of `{a, b}`
in `L → ⟨L⟩ | a | b`, the shares are equal and the field is positive, with value `2` at `X`. -/
theorem groupedSelfLoop_diversityChargedLfp :
    lg.graph.diversityChargedLfp pool lg.graph.equalShares (some ()) = (Real.sqrt 17
        - 1) / 4 := by
  have hm := lg.graph.isShareVector_equalShares
  have hWpos := (lg.graph.diversityChargedLfp_isNonnegFixedPoint_and_pos
    (groupedSelfLoop_productive lg) hpool hm.1).2 (some ())
  have h := lg.graph.n_div_diversityChargedLfp_eq_sum (groupedSelfLoop_productive lg)
    hpool hm (some ())
  rw [selfLoop_n_some lg hlg, selfLoop_sum_some lg hlg, selfLoop_prodCharge_stay lg hlg,
    selfLoop_prodCharge_group lg hlg hp2] at h
  have e1 : lg.graph.equalShares (some ()) (lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg
      hlg))
      = 1 :=
    rfl
  have e2 : lg.graph.equalShares (some ()) lg.groupProduction = 1 := rfl
  rw [e1, e2] at h
  set a := lg.graph.diversityChargedLfp pool lg.graph.equalShares (some ())
  have hq : 2 * a ^ 2 + a - 2 = 0 := by
    push_cast at h
    field_simp at h
    nlinarith
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  have : (a - (Real.sqrt 17 - 1) / 4) * (a + (Real.sqrt 17 + 1) / 4) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · nlinarith

/-- **The diversity from `L` after grouping** is `2·exp(h(P)/P)` with `P = (√17 − 1)/4`. Here the
grouping is of `{a, b}` in `L → ⟨L⟩ | a | b`, the shares are equal and the field is positive, with
value `2` at `X`. -/
theorem groupedSelfLoop_exportMap :
    lg.graph.exportMap lg.graph.equalShares pool (some ()) =
      2 * Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) / ((Real.sqrt 17 - 1) / 4)) := by
  obtain ⟨hP, hPpos, hsub, -⟩ := lg.graph.diversityRows_isProperLaw_and_summable
    (groupedSelfLoop_productive lg) hpool
        lg.graph.isShareVector_equalShares
  set st := lg.keptProduction 0 (selfLoop_not_isGrouped_zero lg hlg) with hst
  have hW := groupedSelfLoop_diversityChargedLfp lg hlg hpool hp2
  set Q := lg.graph.diversityRows pool lg.graph.equalShares with hQ
  set P := (Real.sqrt 17 - 1) / 4 with hPdef
  have hgr : Q (some ()) lg.groupProduction = P := by
    rw [hQ, diversityRows_apply, selfLoop_prodCharge_group lg hlg hp2, hW, selfLoop_n_some
        lg hlg,
      show lg.graph.equalShares (some ()) lg.groupProduction = 1 from rfl]
    push_cast
    ring
  have hsum : Q (some ()) st + Q (some ()) lg.groupProduction = 1 := by
    have h := hP.2 (some ())
    rwa [selfLoop_sum_some lg hlg] at h
  have hst1 : Q (some ()) st = 1 - P := by linarith
  have hPp : 0 < P := hgr ▸ hPpos _ _
  have hnone : ∀ e : lg.graph.Production none, Q none e = 1 / 2 := by
    have hc : ∀ e : lg.graph.Production none, Q none e =
        lg.graph.diversityChargedLfp pool lg.graph.equalShares none / 2 := fun e => by
      rw [hQ, diversityRows_apply, selfLoop_prodCharge_copy lg hlg, selfLoop_n_none lg hlg,
        show lg.graph.equalShares none e = 1 from rfl]
      push_cast
      ring
    have h := hP.2 none
    simp only [hc, Finset.sum_const, Finset.card_univ] at h
    have hn : Fintype.card (lg.graph.Production none) = 2 := selfLoop_n_none lg hlg
    rw [hn] at h
    intro e
    rw [hc]
    norm_num at h
    linarith
  have hnone_sum : ∑ e : lg.graph.Production none, Real.negMulLog (Q none e) = Real.log 2 := by
    have hn : Fintype.card (lg.graph.Production none) = 2 := selfLoop_n_none lg hlg
    simp only [hnone, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, Real.negMulLog_def,
      one_div, Real.log_inv]
    push_cast
    ring
  -- the mean matrix
  have hMs : ∀ x, lg.graph.meanMatrix Q (some ()) x = if x = none then P else 1 - P := by
    intro x
    rw [meanMatrix_apply, selfLoop_sum_some lg hlg, hst1, hgr]
    cases x with
    | none =>
      rw [show lg.graph.mult (some ()) st none = 0 from rfl,
        show lg.graph.mult (some ()) lg.groupProduction none = 1 from rfl]
      simp
    | some S =>
      rw [show lg.graph.mult (some ()) st (some S) = 1 from rfl,
        show lg.graph.mult (some ()) lg.groupProduction (some S) = 0 from rfl]
      simp
  have hMn : ∀ x, lg.graph.meanMatrix Q none x = 0 := by
    intro x
    rw [meanMatrix_apply]
    simp [selfLoop_mult_none lg hlg]
  -- the visits from `L`
  have hvis : CriticalVisits.visits lg.graph Q (some ()) =
      fun T => if T = none then 1 else 1 / P := by
    symm
    refine CriticalVisits.eq_visits_of_eq_single_add_transpose hP.1 hP.2 hsub
      (some ()) ?_
    funext T
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Fintype.sum_option, Fintype.univ_unit, Finset.sum_singleton, hMs, hMn]
    rcases T with _ | ⟨⟩
    · simp only [reduceCtorEq, if_false, if_true, zero_mul, zero_add]
      field_simp
    · simp only [reduceCtorEq, if_false, if_true, zero_mul, zero_add]
      field_simp
      ring
  rw [exportMap_apply, derivationDiversity_eq,
    EntropyLedger.derivationEntropy_eq_sum_visits_mul lg.graph hP hsub, hvis]
  have h2 : (2 : ℝ) * Real.exp (Real.binEntropy P / P) =
      Real.exp (Real.log 2 + Real.binEntropy P / P) := by
    rw [Real.exp_add, Real.exp_log two_pos]
  rw [h2]
  congr 1
  rw [Fintype.sum_option, Fintype.univ_unit, Finset.sum_singleton, DerivationLaw.ruleEntropy_def,
    DerivationLaw.ruleEntropy_def, hnone_sum, selfLoop_sum_some lg hlg, ← hst, hst1, hgr]
  simp only [if_true, reduceCtorEq, if_false, one_mul]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  field_simp
  ring

end GroupedSelfLoopPricing

/-- **The base solved charge of `L` after grouping** is `(√17 − 1)/4`. Here the grouping is of
`{a, b}` in `L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem groupedSelfLoop_diversityBase_solvedCharge :
    lg.graph.diversityBase.solvedCharge (some ()) = (Real.sqrt 17 - 1) / 4 :=
  groupedSelfLoop_diversityChargedLfp lg hlg lg.graph.diversityExportVector_pos
      (selfLoop_field_none lg hlg)

/-- The export of `L` after grouping `{a, b}`, in closed form: `2·exp(h(P)/P)` with `P = (√17 −
1)/4` and `h` the binary entropy. -/
theorem groupedSelfLoop_diversityExportVector_eq :
    lg.graph.diversityExportVector (some ()) =
      2 * Real.exp (Real.binEntropy ((Real.sqrt 17 - 1) / 4) / ((Real.sqrt 17 - 1) / 4)) := by
  have hfix : lg.graph.exportMap lg.graph.equalShares lg.graph.diversityExportVector (some ()) =
      lg.graph.diversityExportVector (some ()) :=
    congrFun (lg.graph.isDiversityExportVector_diversityExportVectorAt lg.graph.equalShares).2 _
  rw [← hfix, groupedSelfLoop_exportMap lg hlg lg.graph.diversityExportVector_pos
      (selfLoop_field_none lg hlg)]

/-- **The export of `L` after grouping is above `3.922`.** Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem lt_groupedSelfLoop_diversityExportVector : 3.922 < lg.graph.diversityExportVector (some ())
    := by
  rw [groupedSelfLoop_diversityExportVector_eq lg hlg]
  linarith [StaySplitWitness.exp_binEntropy_split_bounds.1]

/-- **The export of `L` after grouping is below `3.924`.** Here the grouping is of `{a, b}` in
`L → ⟨L⟩ | a | b`, its productions `1` and `2`. -/
theorem groupedSelfLoop_diversityExportVector_lt : lg.graph.diversityExportVector (some ()) < 3.924
    := by
  rw [groupedSelfLoop_diversityExportVector_eq lg hlg]
  linarith [StaySplitWitness.exp_binEntropy_split_bounds.2]

end GroupedSelfLoop

end GroupingDiversityWitness

open PricedGrammars.Skeleton in
/-- **KEEP and LAW differ at a grouping that moves a solved charge.** Grouping `{a, b}` in
`R → a | b | c` at the unit charge and equal shares, the keep vector hands `R → ⟨X⟩` the share
`4/3` (the grouped total `2`, the row rescaled from three productions to two) while the law
vector hands it `8/5`. -/
theorem GroupingTripleWitness.shareRules_keep_law_groupProduction
    (g : PricedGrammars.GroupingTripleWitness.tripleGraph.Grouping)
    (hg : g.members =
      {(0 : PricedGrammars.GroupingTripleWitness.tripleGraph.Production g.rule),
        (1 : PricedGrammars.GroupingTripleWitness.tripleGraph.Production g.rule)}) :
    ∃ k l, (g.shareRules g.graph.unitCharge
    PricedGrammars.GroupingTripleWitness.tripleGraph.unitCharge
    PricedGrammars.GroupingTripleWitness.tripleGraph.equalShares).keep = Option.some k ∧
    (g.shareRules g.graph.unitCharge
    PricedGrammars.GroupingTripleWitness.tripleGraph.unitCharge
    PricedGrammars.GroupingTripleWitness.tripleGraph.equalShares).law = Option.some l ∧ k
    (Option.some ()) g.groupProduction = (4 / 3 : ℝ) ∧ l (Option.some ()) g.groupProduction = (8 / 5
        : ℝ) := by
  refine ⟨g.keepShares tripleGraph.equalShares, carryingShares g, g.shareRules_keep _ _ _, ?_, ?_,
    carryingShares_groupProduction g⟩
  · rw [g.shareRules_law, ← chart_carryingShares g hg, lawShares_chart
      (g.graph_productive GroupingDiversityWitness.tripleGraph_productive)
      (γ := g.graph.unitCharge) (fun _ _ => one_pos) (isShareVector_carryingShares g hg)]
  · rw [g.keepShares_some isShareVector_equalShares, n_some g hg, Grouping.groupProduction,
      g.carriedLaw_groupProductionOf, Grouping.groupedMass, hg,
      Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)]
    simp [equalShares, unitCharge, n]
    norm_num

end PricedGrammars
