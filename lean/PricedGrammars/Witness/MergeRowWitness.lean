/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.Merge
public import PricedGrammars.StructureChange.QuotientGrammar
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.StructureChange.CoarseningPricing

/-!
# A merge that is not a bisimulation re-prices the merged rule

When a merge identifies two rules whose productions differ, the merged rule keeps both
productions, and the pricing of the merged grammar is not the pricing of either rule. This file
computes the smallest instance: the grammar `s → ⟨A⟩⟨B⟩`, `A → ⟨D⟩`, `B → ⟨E⟩⟨E⟩`, `D → d`,
`E → e`, at the unit charge and equal shares, has solved charges `Γ̄(A) = 2`, `Γ̄(B) = 3` and
one-production rows (every production has output `1`); every merge identifying exactly `A` and
`B` gives the merged rule two productions, the images of `A → ⟨D⟩` and `B → ⟨E⟩⟨E⟩`, solved
charge `12/5` and row `(3/5, 2/5)`. Such a merge exists (the quotient by the class map). Its
production maps are not bijections, so it is no bisimulation merge, and the pricing is not
carried. The witness guards the hypothesis `μ.IsBisimulation` of the carried-pricing theorem of
`BisimulationMergePricing`: without it the merged pricing is not the fine one.

## Main results

* `MergeRowWitness.fine_chargedLfp_A_eq`, `MergeRowWitness.fine_chargedLfp_B_eq`,
  `MergeRowWitness.fine_chart_eq_one` — the fine pricing: `Γ̄(A) = 2`, `Γ̄(B) = 3`, every output
  `1`.
* `MergeRowWitness.exists_merge` — a merge identifying exactly `A` and `B` exists.
* `MergeRowWitness.coarse_n_vmap_eq_two`, `MergeRowWitness.coarse_chargedLfp_eq`,
  `MergeRowWitness.coarse_chart_first_eq`, `MergeRowWitness.coarse_chart_second_eq` — at every
  such merge the merged rule has two productions, solved charge `12/5`, and row `(3/5, 2/5)`.

The sum over the productions of a coarse rule as a sum over the fine productions over it, when the
merge identifies none of them (`Merge.sum_production_eq_sum_fiber`), is proved in
`PricedGrammars.StructureChange.Merge`.

## Modeling decisions

* **Every merge, not one.** The coarse clauses are proved for every merge of the witness whose
  rule map identifies exactly `A` and `B`; the coarse grammar is determined by the merge only up
  to renaming, and the proof reads it only through the merge.
* **Pricing coordinates only.** Both pricings are the from-zero solves at the unit charge and
  equal shares, and the rows are the pricing output (the chart).

## Scope

This is a witness: it shows that bijectivity of the production maps cannot be dropped from the
carried-pricing results, on one concrete grammar.

## Tags

witness, merge, bisimulation, pricing, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Merge

variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

end Merge

namespace MergeRowWitness

/-- **The witness grammar**: rules `s = 0`, `A = 1`, `B = 2`, `D = 3`, `E = 4`, one production
each: `s → ⟨A⟩⟨B⟩`, `A → ⟨D⟩`, `B → ⟨E⟩⟨E⟩`, `D → d`, `E → e`. -/
def graph : Skeleton (Fin 5) where
  Production _ := Unit
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R _ S :=
    if R = 0 ∧ (S = 1 ∨ S = 2) then 1 else if R = 1 ∧ S = 3 then 1 else if R = 2 ∧ S = 4 then 2
    else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The fine solved charges: `Γ̄(s) = 6`, `Γ̄(A) = 2`, `Γ̄(B) = 3`, `Γ̄(D) = Γ̄(E) = 1`, on the
witness grammar at the unit charge and equal shares. -/
noncomputable def fineSolvedCharge : Fin 5 → ℝ := ![6, 2, 3, 1, 1]

/-- Every production type of the witness has one element. -/
instance (R : Fin 5) : Unique (graph.Production R) := inferInstanceAs (Unique Unit)

/-- The fine solved charges are positive. -/
theorem fineSolvedCharge_pos (R : Fin 5) : 0 < fineSolvedCharge R := by
  fin_cases R <;> norm_num [fineSolvedCharge]

/-- At the unit charge and the fine solved charges, the production of a rule of the witness grammar
has solved charge `Γ̄(R)`. -/
theorem prodCharge_fineSolvedCharge (R : Fin 5) (p : graph.Production R) :
    graph.prodCharge graph.unitCharge fineSolvedCharge p = fineSolvedCharge R := by
  simp only [Skeleton.prodCharge, Skeleton.unitCharge]
  fin_cases R <;> simp [graph, fineSolvedCharge, Fin.sum_univ_five] <;> norm_num

/-- The fine solved charges are a fixed point on the witness grammar at the unit charge and equal
shares. -/
theorem isNonnegFixedPoint_fineSolvedCharge :
    graph.IsNonnegFixedPoint graph.unitCharge graph.equalShares fineSolvedCharge := by
  refine ⟨fun R => (fineSolvedCharge_pos R).le, fun R => ?_⟩
  rw [Skeleton.chargedPhiAtShares, show graph.n R = 1 from Fintype.card_unit,
    Fintype.sum_unique, prodCharge_fineSolvedCharge]
  change ((1 : ℕ) : ℝ) / (1 * (fineSolvedCharge R)⁻¹) = fineSolvedCharge R
  rw [Nat.cast_one, one_mul, one_div, inv_inv]

/-- The from-zero solves of the witness grammar at the unit charge and equal shares are the fine
solved charges. -/
theorem chargedLfp_graph :
    graph.chargedLfp graph.unitCharge graph.equalShares = fineSolvedCharge :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    Skeleton.isShareVector_equalShares.1 isNonnegFixedPoint_fineSolvedCharge

/-- **The fine solved charge of `A`** is `Γ̄(A) = 2`, at the unit charge and equal shares. -/
theorem fine_chargedLfp_A_eq :
    graph.chargedLfp graph.unitCharge graph.equalShares 1 = 2 := by
  rw [chargedLfp_graph]; rfl

/-- **The fine solved charge of `B`** is `Γ̄(B) = 3`, on the witness grammar at the unit charge and
equal shares. -/
theorem fine_chargedLfp_B_eq :
    graph.chargedLfp graph.unitCharge graph.equalShares 2 = 3 := by
  rw [chargedLfp_graph]; rfl

/-- **The fine rows**: every production of the witness has pricing output `1`, the row of a
one-production rule, at the unit charge and equal shares. -/
theorem fine_chart_eq_one (R : Fin 5) (p : graph.Production R) :
    graph.chart graph.unitCharge graph.equalShares R p = 1 := by
  rw [Skeleton.chart, chargedLfp_graph, Skeleton.pricingOutput_apply,
    show graph.n R = 1 from Fintype.card_unit, prodCharge_fineSolvedCharge]
  change 1 * fineSolvedCharge R / (((1 : ℕ) : ℝ) * fineSolvedCharge R) = 1
  rw [Nat.cast_one, one_mul, div_self (fineSolvedCharge_pos R).ne']

/-- The class map identifying `A` and `B`. -/
def blockMap : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]

/-- The class map identifies exactly `A` and `B`. -/
theorem blockMap_eq_iff (R S : Fin 5) :
    blockMap R = blockMap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) := by
  revert R S
  decide

/-- The class map is onto the four blocks. -/
theorem blockMap_surjective : Function.Surjective blockMap := by
  decide

/-- **A merge of the witness grammar identifying exactly `A` and `B`**: the quotient by the class
map. -/
noncomputable def merge :
    Merge graph 0 (QuotientGrammar.quotientGraph graph blockMap blockMap_surjective) where
  toCoarsening := QuotientGrammar.quotientCoarsening graph blockMap blockMap_surjective
  vmap_surjective := blockMap_surjective
  start_fiber := by
    intro R h
    change blockMap R = blockMap 0 at h
    revert R
    decide
  emap_onto := by
    intro A q
    obtain ⟨e, he, hf⟩ := (QuotientGrammar.mem_quotMults graph blockMap).mp q.2
    subst he
    exact ⟨e.1, e.2, Sigma.ext rfl (heq_of_eq (Subtype.ext hf))⟩

/-- **A merge of the witness grammar identifying exactly `A` and `B` exists.** -/
theorem exists_merge :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Skeleton U)
      (μ : Merge graph 0 H),
      ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)) :=
  ⟨Fin 4, inferInstance, inferInstance, _, merge, blockMap_eq_iff⟩

/-! ### Every merge identifying exactly `A` and `B` -/

section Coarse

variable {U : Type} [Fintype U] {H : Skeleton U}

/-- The coarse solved charges, read at the fine rules: `29/5` at `s`, `12/5` at `A` and `B`, `1` at
`D` and `E`, at the unit charge and equal shares. -/
noncomputable def coarseValue : Fin 5 → ℝ := ![29 / 5, 12 / 5, 12 / 5, 1, 1]

/-- The production charge of the image of each fine production at the coarse solved charges: `29/5`,
`2`, `3`, `1`, `1`, at the unit charge. -/
noncomputable def coarseProdCharge : Fin 5 → ℝ := ![29 / 5, 2, 3, 1, 1]

/-- The coarse candidate solved charges: a coarse rule of a merge of the witness grammar reads the
value `coarseValue` of a fine rule over it.
-/
noncomputable def coarseSolvedCharge (μ : Merge graph 0 H) : U → ℝ :=
  fun u => coarseValue (Function.surjInv μ.vmap_surjective u)

variable (μ : Merge graph 0 H)
  (hiff : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2)))
include hiff

/-- The coarse candidate at the image of a fine rule is the coarse solved charge read at that rule
(`coarseValue`). Here the merge of the witness grammar identifies exactly `A` and `B`. -/
theorem coarseSolvedCharge_vmap (R : Fin 5) : coarseSolvedCharge μ (μ.vmap R)
    = coarseValue R := by
  have key : ∀ R' : Fin 5, μ.vmap R' = μ.vmap R → coarseValue R' = coarseValue R := by
    intro R' h
    rcases (hiff R' R).mp h with rfl | ⟨h₁ | h₁, h₂ | h₂⟩ <;> subst_vars <;> rfl
  exact key _ (Function.surjInv_eq μ.vmap_surjective _)

/-- The merge identifies no two fine productions over a coarse rule: the images of `A → ⟨D⟩` and
`B → ⟨E⟩⟨E⟩` differ, since they have one and two children. Here the merge of the witness grammar
identifies exactly `A` and `B`. -/
theorem imgProd_injOn [DecidableEq U] (u : U) :
    Set.InjOn μ.imgProd ↑(Finset.univ.filter (fun x : Prods graph => μ.vmap x.1 = u)) := by
  rintro ⟨a, pa⟩ hx ⟨b, pb⟩ hy hxy
  by_cases hab : a = b
  · subst hab
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
  · exfalso
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hx hy
    have hx' : μ.vmap a = u := hx
    have hy' : μ.vmap b = u := hy
    have tot : ∀ (R : Fin 5) (p : graph.Production R),
        ∑ S, (H.mult (μ.vmap R) (μ.emap R p) S : ℝ) = ∑ S', (graph.mult R p S' : ℝ) :=
      fun R p => by simpa using (μ.sum_mult_comp_vmap R p (fun _ => 1)).symm
    have ht : ∑ S, (H.mult (μ.vmap a) (μ.emap a pa) S : ℝ) =
        ∑ S, (H.mult (μ.vmap b) (μ.emap b pb) S : ℝ) :=
      congrArg (fun e : Prods H => ∑ S, (H.mult e.1 e.2 S : ℝ)) hxy
    rw [tot, tot] at ht
    rcases (hiff a b).mp (hx'.trans hy'.symm) with h | ⟨h₁ | h₁, h₂ | h₂⟩
    · exact hab h
    all_goals subst_vars
    all_goals first
      | exact hab rfl
      | simp [graph] at ht

/-- A sum over the fine productions over the image of `R`, of a function `g` of the rule, is
`g(A) + g(B)` at `A` or `B` and `g(R)` elsewhere. Here the merge of the witness grammar identifies
exactly `A` and `B`. -/
theorem sum_fiber [DecidableEq U] (R : Fin 5) (g : Fin 5 → ℝ) :
    ∑ x ∈ Finset.univ.filter (fun x : Prods graph => μ.vmap x.1 = μ.vmap R), g x.1 =
      if R = 1 ∨ R = 2 then g 1 + g 2 else g R := by
  rw [Finset.filter_congr (fun x _ => hiff x.1 R), Finset.sum_filter, Fintype.sum_sigma]
  fin_cases R <;> simp [Fin.sum_univ_five]

/-- The number of productions of the image of `R`: two at the merged rule, one elsewhere. Here the
merge of the witness grammar identifies exactly `A` and `B`. -/
theorem n_vmap (R : Fin 5) : (H.n (μ.vmap R) : ℝ) = if R = 1 ∨ R = 2 then 2 else 1 := by
  classical
  have h : (H.n (μ.vmap R) : ℝ) = ∑ q : H.Production (μ.vmap R), (fun _ : Prods H => (1 : ℝ)) ⟨_, q⟩
      :=
    by simp [Skeleton.n]
  rw [h]
  refine (Merge.sum_production_eq_sum_fiber μ (μ.vmap R) (fun _ : Prods H => (1 : ℝ))
    (imgProd_injOn μ hiff _)).trans ?_
  refine (sum_fiber μ hiff R (fun _ => (1 : ℝ))).trans ?_
  split_ifs <;> norm_num

/-- At the coarse candidate, the image of a fine production of `R` has the production charge
`coarseProdCharge R` at the unit charge. Here the merge of the witness grammar identifies exactly
`A` and `B`. -/
theorem prodCharge_emap (R : Fin 5) (p : graph.Production R) :
    H.prodCharge H.unitCharge (coarseSolvedCharge μ) (μ.emap R p) = coarseProdCharge R := by
  have hx : (fun S' => coarseSolvedCharge μ (μ.vmap S')) = coarseValue :=
    funext (coarseSolvedCharge_vmap μ hiff)
  rw [← μ.prodCharge_pullProdFun, hx]
  change graph.prodCharge graph.unitCharge coarseValue p = coarseProdCharge R
  simp only [Skeleton.prodCharge, Skeleton.unitCharge]
  fin_cases R <;> simp [graph, coarseValue, coarseProdCharge, Fin.sum_univ_five] <;> norm_num

/-- The share-weighted sum of inverse solved charges at the image of `R`, at the unit charge, equal
shares and the coarse candidate: at `A` or `B` it is the sum of the inverses of the charges of
`A → ⟨D⟩` and `B → ⟨E⟩⟨E⟩`, elsewhere the one inverse. Here the merge of the witness grammar
identifies exactly `A` and `B`. -/
theorem sum_inv_prodCharge (R : Fin 5) :
    ∑ q : H.Production (μ.vmap R),
        H.equalShares (μ.vmap R) q * (H.prodCharge H.unitCharge (coarseSolvedCharge μ) q)⁻¹ =
      if R = 1 ∨ R = 2 then (coarseProdCharge 1)⁻¹ + (coarseProdCharge 2)⁻¹
      else (coarseProdCharge R)⁻¹ := by
  classical
  refine (Finset.sum_congr rfl fun q _ => one_mul _).trans ?_
  change ∑ q : H.Production (μ.vmap R),
      (fun e : Prods H => (H.prodCharge H.unitCharge (coarseSolvedCharge μ) e.2)⁻¹) ⟨_, q⟩ = _
  refine (Merge.sum_production_eq_sum_fiber μ (μ.vmap R)
    (fun e : Prods H => (H.prodCharge H.unitCharge (coarseSolvedCharge μ) e.2)⁻¹)
    (imgProd_injOn μ hiff _)).trans ?_
  rw [Finset.sum_congr rfl fun x _ => congrArg Inv.inv (prodCharge_emap μ hiff x.1 x.2)]
  exact sum_fiber μ hiff R (fun R => (coarseProdCharge R)⁻¹)

/-- The coarse candidate is a fixed point at the unit charge and equal shares. Here the merge of the
witness grammar identifies exactly `A` and `B`. -/
theorem isNonnegFixedPoint_coarseSolvedCharge :
    H.IsNonnegFixedPoint H.unitCharge H.equalShares (coarseSolvedCharge μ) := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · obtain ⟨R, rfl⟩ := μ.vmap_surjective u
    rw [coarseSolvedCharge_vmap μ hiff]
    fin_cases R <;> norm_num [coarseValue]
  · obtain ⟨R, rfl⟩ := μ.vmap_surjective u
    rw [Skeleton.chargedPhiAtShares, sum_inv_prodCharge μ hiff, n_vmap μ hiff,
      coarseSolvedCharge_vmap μ hiff, show coarseProdCharge 1 = 2 from rfl,
      show coarseProdCharge 2 = 3 from rfl]
    fin_cases R <;> simp [coarseValue, coarseProdCharge] <;> norm_num

/-- The coarse from-zero solves are the candidate, at the unit charge and equal shares. Here the
merge of the witness grammar identifies exactly `A` and `B`. -/
theorem chargedLfp_coarse :
    H.chargedLfp H.unitCharge H.equalShares = coarseSolvedCharge μ :=
  ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint (fun _
      _ => one_pos)
    Skeleton.isShareVector_equalShares.1
        (isNonnegFixedPoint_coarseSolvedCharge μ hiff)

/-- At the unit charge and equal shares, along a merge that identifies exactly the rules `1` and
`2`: the row of the image of a fine production, its pricing output at the coarse solved charges. -/
theorem chart_emap (R : Fin 5) (p : graph.Production R) :
    H.chart H.unitCharge H.equalShares (μ.vmap R) (μ.emap R p) =
      coarseValue R / ((if R = 1 ∨ R = 2 then 2 else 1) * coarseProdCharge R) := by
  rw [Skeleton.chart, chargedLfp_coarse μ hiff, Skeleton.pricingOutput_apply,
    n_vmap μ hiff, prodCharge_emap μ hiff, coarseSolvedCharge_vmap μ hiff]
  exact congrArg (· / _) (one_mul _)

omit hiff in
/-- **The merged rule has two productions** at every merge of the witness grammar identifying
exactly `A` and `B`: the images of `A → ⟨D⟩` and `B → ⟨E⟩⟨E⟩`. -/
theorem coarse_n_vmap_eq_two
    (hiff : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) :
    H.n (μ.vmap 1) = 2 := by
  have h := n_vmap μ hiff 1
  norm_num at h
  exact_mod_cast h

omit hiff in
/-- **The merged rule's solved charge** is `12/5` at every merge of the witness grammar identifying
exactly `A` and `B`, at the unit charge and equal shares. -/
theorem coarse_chargedLfp_eq
    (hiff : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) :
    H.chargedLfp H.unitCharge H.equalShares (μ.vmap 1) = 12 / 5 := by
  rw [chargedLfp_coarse μ hiff, coarseSolvedCharge_vmap μ hiff]
  norm_num [coarseValue]

omit hiff in
/-- **The merged row, first entry**: at every merge of the witness grammar identifying exactly `A`
and `B`, the image of `A → ⟨D⟩` has pricing output `3/5` at the unit charge and equal shares. -/
theorem coarse_chart_first_eq
    (hiff : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) :
    H.chart H.unitCharge H.equalShares (μ.vmap 1) (μ.emap 1 ()) = 3 / 5 := by
  refine (chart_emap μ hiff 1 ()).trans ?_
  rw [show coarseProdCharge 1 = 2 from rfl]
  norm_num [coarseValue]

omit hiff in
/-- **The merged row, second entry**: at every merge of the witness grammar identifying exactly `A`
and `B`, the image of `B → ⟨E⟩⟨E⟩` has pricing output `2/5` at the unit charge and equal shares. -/
theorem coarse_chart_second_eq
    (hiff : ∀ R S : Fin 5, μ.vmap R = μ.vmap S ↔ R = S ∨ ((R = 1 ∨ R = 2) ∧ (S = 1 ∨ S = 2))) :
    H.chart H.unitCharge H.equalShares (μ.vmap 2) (μ.emap 2 ()) = 2 / 5 := by
  refine (chart_emap μ hiff 2 ()).trans ?_
  rw [show coarseProdCharge 2 = 3 from rfl, show coarseValue 2 = 12 / 5 from rfl]
  norm_num

end Coarse

end MergeRowWitness

end PricedGrammars
