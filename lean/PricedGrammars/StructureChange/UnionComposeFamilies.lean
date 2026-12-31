/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.Pricing.FamilyBaseReadout
public import PricedGrammars.StructureChange.GrammarOps
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Diversity.DiversityBaseInvariance
import PricedGrammars.Pricing.ReachAgreementSolve
import PricedGrammars.StructureChange.StructureChangeAdmissibility
import PricedGrammars.StructureChange.UnionComposeAdmissibility
import PricedGrammars.StructureChange.UnionPricing

/-!
# The union and the composition under a cost family

A cost family charges the union of grammars and the composition `G₁[X := s₂]` by its own charge
on the new skeleton. A local family reads at a rule only the sub-skeleton the rule reaches, and a
component of a union (resp. the grammar `G₂` of a composition) keeps that sub-skeleton; so the
family charges it as before, and the base readout of the family (the cut solve at the family's
charge and equal shares) keeps its solved charges and rows. At equal start shares the start row
of the union is proportional to the reciprocals of the solved charges through the start
productions.

Under the Diversity family the fresh start productions of a union leave the component of the fresh
start, so they are cut productions: the Diversity charge of the production `i` is
`1/eff_D(s_i)`, the solved charge through it in the base is that charge, and the base row at the
fresh start gives the production of component `i` the probability `eff_D(s_i)/Σ_j eff_D(s_j)`.

## Main results

* `Skeleton.unionGraph_family_charge_some`, `Skeleton.unionGraph_familyReadout_solvedCharge_some`,
  `Skeleton.unionGraph_familyBaseRows_some`, `Skeleton.unionGraph_family_chart_none` — a local
  family keeps every component's charge and base readout when every component is productive, and a
  family satisfying the contract, under which every component is admissible, prices the start row at
  share vectors of the components and equal start shares by the reciprocal solved charges through
  the start productions.
* `Skeleton.unionGraph_diversityBase_some`, `Skeleton.unionGraph_diversityCharge_none`,
  `Skeleton.unionGraph_diversityBase_prodSolvedCharge_none`,
  `Skeleton.unionGraph_diversityBase_rows_none` — when every component is admissible under the
  Diversity family, the Diversity base of the union keeps every component's base, charges the fresh
  start productions by `1/eff_D(s_i)` as cut productions, and its row there is proportional to the
  components' Diversity fields at their starts.
* `Skeleton.composeGraph_diversityBase_inr` — when both grammars are admissible under the Diversity
  family, the Diversity base of the composition keeps the base of `G₂`.
* `Skeleton.composeGraph_precondition_isAdmissibleGrammar`,
  `Skeleton.composeGraph_family_charge_inr`, `Skeleton.composeGraph_family_chargedLfp_inr`,
  `Skeleton.composeGraph_family_chart_inr`, `Skeleton.composeGraph_family_chargedLfp_inl`,
  `Skeleton.composeGraph_family_charge_inl_of_not_reach`,
  `Skeleton.composeGraph_family_chargedLfp_inl_of_not_reach`,
  `Skeleton.composeGraph_familyReadout_solvedCharge_inr`, `Skeleton.composeGraph_familyBaseRows_inr`
  — the composition under a cost family: when both grammars are admissible under a family satisfying
  the contract, the composition preconditioned at a start of `G₁` other than `X` is admissible and,
  at share vectors, a kept rule of `G₁` is solved on the layer over `X`; when both grammars are
  productive, a local family keeps the charges, from-zero solves, chart and base readout of `G₂`,
  and the charges and from-zero solves of the outer rules not reaching `X`.
* `Skeleton.composeGraph_family_chart_inl_of_not_reach` — for a local family, two grammars
  with every rule productive, any shares `m₁`, `m₂`, and a rule `R ≠ X` of `G₁` not
  reaching `X`: the chart of the composition at the family's charge and the composed shares, at
  the copy of `R`, equals the chart of `G₁` at the family's charge on `G₁` and `m₁`.

## Modeling decisions

* **The family's own charge.** The union and the composition are charged by the family on the
  new skeleton; the charge of a fresh start production is the family's value there.
* **Base readout.** The base readout of a family is `PricingReadout.familyReadout` and its rows
  `PricingReadout.familyBaseRows`; their transport needs no component supply.
* **Reach is reflexive.** "Not reaching `X`" is `¬ G₁.Reach R X`; it implies `R ≠ X`, which is
  kept as the separate argument naming the copy `Sum.inl ⟨R, h⟩`.

## Scope

The generic statements need locality of the family and every rule of the grammars productive (for
the kept charges), and the family's skeleton ticket (for positivity of the charge of the fresh start
productions); the kept chart of an outer rule says nothing about the rules of `G₁` that reach `X`,
whose from-zero solves can change. Nothing here reads a derivation law.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### The union under a local family -/

section UnionFamily

universe u

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type u} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- **A local family keeps every component's charge on the union** (every component with
every rule productive). -/
theorem unionGraph_family_charge_some [Nonempty ι] (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod : ∀ i, (G i).Productive) (i : ι) (R : V i)
    (p : (G i).Production R) :
    (𝓕.family _).charge (unionGraph G s) (some ⟨i, R⟩) p = (𝓕.family (V i)).charge (G i) R p :=
  h𝓕.charge_eq_of_reach (hprod i)
    (unionGraph_productive G s hprod) (unionAgreement G s i R) CountFlow.UsedReaches.refl p

/-- **A local family keeps every component's base readout solved charges on the union** (every
component with every rule productive). -/
theorem unionGraph_familyReadout_solvedCharge_some [Nonempty ι] (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.IsLocal) (hprod : ∀ i, (G i).Productive) (i : ι)
    (R : V i) :
    (PricingReadout.familyReadout (𝓕.family _) (unionGraph G s)).solvedCharge (some ⟨i, R⟩) =
      (PricingReadout.familyReadout (𝓕.family (V i)) (G i)).solvedCharge R :=
  ReachAgreement.chargedLfp_eq (unionAgreement G s i R).cut
    (fun S _ p => unionGraph_family_charge_some G s 𝓕 h𝓕 hprod i S p) (fun _ _ _ => rfl) R
    CountFlow.UsedReaches.refl

/-- **A local family keeps every component's base rows on the union** (every component with
every rule productive). -/
theorem unionGraph_familyBaseRows_some [Nonempty ι] (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod : ∀ i, (G i).Productive) (i : ι) (R : V i)
    (p : (G i).Production R) :
    PricingReadout.familyBaseRows (𝓕.family _) (unionGraph G s) (some ⟨i, R⟩) p =
      PricingReadout.familyBaseRows (𝓕.family (V i)) (G i) R p :=
  ReachAgreement.chart_eq (unionAgreement G s i R).cut
    (fun S _ p => unionGraph_family_charge_some G s 𝓕 h𝓕 hprod i S p) (fun _ _ _ => rfl) R
    CountFlow.UsedReaches.refl p

/-- **The start row of the union at equal start shares**: if every component is admissible under a
family satisfying the contract, at share vectors of the components and equal start shares the start
row of the pricing at the family's charge is proportional to the reciprocals `(γ°_i + Γ̄_i(s_i))⁻¹`,
`γ°_i` being the family's charge of the start production `i` and `Γ̄_i(s_i)` the solved charge of
component `i` at its start.
-/
theorem unionGraph_family_chart_none [Nonempty ι] (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.SatisfiesContract)
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) ((𝓕.family (V i)).charge (G i)))
    (m : ∀ i, (G i).ProdFun) (hm : ∀ i, (G i).IsShareVector (m i)) (i : ι) :
    (unionGraph G s).chart ((𝓕.family _).charge (unionGraph G s))
        (unionProdFun G s m fun _ => 1) none i =
      ((𝓕.family _).charge (unionGraph G s) none i +
          (G i).chargedLfp ((𝓕.family (V i)).charge (G i)) (m i) (s i))⁻¹ /
        ∑ j : ι, ((𝓕.family _).charge (unionGraph G s) none j +
          (G j).chargedLfp ((𝓕.family (V j)).charge (G j)) (m j) (s j))⁻¹ := by
  have hprod : ∀ i, (G i).Productive := fun i => (hadm i).productive
  have hUprod := unionGraph_productive G s hprod
  have hUacc : (unionGraph G s).IsAdmissibleGrammar none
      ((𝓕.family _).charge (unionGraph G s)) :=
    (h𝓕.ticket _).isAdmissibleGrammar
      (unionGraph_isPreconditioned G s fun i => (hadm i).preconditioned) hUprod
  have hγU : (𝓕.family _).charge (unionGraph G s) =
      unionProdFun G s (fun i => (𝓕.family (V i)).charge (G i))
        (fun i => (𝓕.family _).charge (unionGraph G s) none i) := by
    funext x p
    rcases x with _ | ⟨i, R⟩
    · rfl
    · exact unionGraph_family_charge_some G s 𝓕 h𝓕.isLocal hprod i R p
  have key := unionGraph_chart_none_normalized G s
    (γ := fun i => (𝓕.family (V i)).charge (G i))
    (γ₀ := fun i => (𝓕.family _).charge (unionGraph G s) none i) (m₀ := fun _ => 1)
    (fun i => (hadm i).charge_pos) (fun i => hUacc.charge_pos none i) (fun i => (hm i).1)
    (fun _ => one_pos) hprod i
  rw [← hγU] at key
  simpa only [one_mul] using key

end UnionFamily

/-! ### The union under the Diversity family -/

section UnionDiversity

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {V : ι → Type*}
  [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (G : ∀ i, Skeleton (V i)) (s : ∀ i, V i)

/-- No production of the union references the fresh start. -/
theorem unionGraph_mult_to_none (x : Option (Σ j, V j)) (p : (unionGraph G s).Production x) :
    (unionGraph G s).mult x p none = 0 := by
  rcases x with _ | x
  · exact (addStart_mult_none (sigmaGraph G) (unionTarget s) (p : ι) none).trans
      (if_neg (Option.some_ne_none _).symm)
  · rfl

/-- No rule of the union reaches the fresh start along a nonempty path. -/
theorem unionGraph_not_reach_none (x : Option (Σ j, V j)) :
    ¬ Condensation.ReachByStep (unionGraph G s) x none := by
  intro h
  cases h with
  | single hr =>
    obtain ⟨p, hp⟩ := hr
    exact hp (unionGraph_mult_to_none G s _ p)
  | tail _ hr =>
    obtain ⟨p, hp⟩ := hr
    exact hp (unionGraph_mult_to_none G s _ p)

/-- The component of the fresh start is the fresh start alone. -/
theorem eq_none_of_mem_component_none {x : Option (Σ j, V j)}
    (hx : x ∈ Condensation.component (unionGraph G s) none) : x = none := by
  simp only [Condensation.component, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx with hx | ⟨_, hx⟩
  · exact hx
  · exact absurd hx (unionGraph_not_reach_none G s x)

/-- The start of a component does not lie in the component of the fresh start. -/
theorem some_not_mem_component_none (i : ι) :
    (some ⟨i, s i⟩ : Option (Σ j, V j)) ∉ Condensation.component (unionGraph G s) none :=
  fun h => Option.some_ne_none _ (eq_none_of_mem_component_none G s h)

/-- **The Diversity charge of a fresh start production** at a field is the reciprocal of the field
at the start of its component: the production leaves the component of the fresh start. -/
theorem unionGraph_charge_none (pool : Option (Σ j, V j) → ℝ) (i : ι) :
    Condensation.charge (unionGraph G s) pool none i = (pool (some ⟨i, s i⟩))⁻¹ := by
  have hmn : ∀ T, (unionGraph G s).mult none i T = if T = some ⟨i, s i⟩ then 1 else 0 :=
    addStart_mult_none (sigmaGraph G) (unionTarget s) i
  unfold Condensation.charge Condensation.below
  congr 1
  rw [Finset.prod_eq_single_of_mem (some ⟨i, s i⟩)
    (by simpa using some_not_mem_component_none G s i)]
  · rw [hmn, if_pos rfl, pow_one]
  · intro T _ hT
    rw [hmn, if_neg hT, pow_zero]

/-- The cut skeleton of the union has no reference at the fresh start. -/
theorem cutGraph_unionGraph_mult_none (i : ι) (T : Option (Σ j, V j)) :
    (Condensation.cutGraph (unionGraph G s)).mult none i T = 0 := by
  by_cases hT : T ∈ Condensation.component (unionGraph G s) none
  · refine (Condensation.cutGraph_mult_of_mem (unionGraph G s) (R := none) (S := T)
      (show (unionGraph G s).Production none from i) hT).trans ?_
    rw [eq_none_of_mem_component_none G s hT]
    exact unionGraph_mult_to_none G s none i
  · exact Condensation.cutGraph_mult_of_not_mem (unionGraph G s) (R := none) (S := T)
      (show (unionGraph G s).Production none from i) hT

/-- **The Diversity production charge of a fresh start production** is its charge: it is a cut
production. -/
theorem unionGraph_diversityProdCharge_none (pool : Option (Σ j, V j) → ℝ)
    (m : (unionGraph G s).ProdFun) (i : ι) :
    (unionGraph G s).diversityProdCharge pool m none i =
      Condensation.charge (unionGraph G s) pool none i := by
  rw [diversityProdCharge_eq_charge_add_inSum (unionGraph G s) pool m none i,
    diversityInSum_apply (unionGraph G s) pool m none i, add_eq_left]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [eq_none_of_mem_component_none G s hT, unionGraph_mult_to_none G s none i, Nat.cast_zero,
    zero_mul]

/-- The operator of the cut skeleton at the fresh start does not read the state. -/
theorem cutGraph_unionGraph_chargedPhiAtShares_none (γ m : (unionGraph G s).ProdFun)
    (x : Option (Σ j, V j) → ℝ) :
    (Condensation.cutGraph (unionGraph G s)).chargedPhiAtShares γ m x none =
      Fintype.card ι / ∑ i : ι, m none i * (γ none i)⁻¹ := by
  change ((Condensation.cutGraph (unionGraph G s)).n none : ℝ) /
      ∑ p : (Condensation.cutGraph (unionGraph G s)).Production none,
        m none p * ((Condensation.cutGraph (unionGraph G s)).prodCharge γ x p)⁻¹ = _
  refine congrArg₂ (· / ·) rfl (Finset.sum_congr rfl fun (i : ι) _ => ?_)
  have hc : (Condensation.cutGraph (unionGraph G s)).prodCharge γ x (R := none) i = γ none i := by
    simp only [prodCharge, cutGraph_unionGraph_mult_none G s i, Nat.cast_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  change m none i * ((Condensation.cutGraph (unionGraph G s)).prodCharge γ x (R := none) i)⁻¹ = _
  rw [hc]

/-- **The Diversity from-zero solve at the fresh start**: at a strictly positive field and positive
shares of the start productions, the from-zero cut solve at the fresh start is `k / Σ_i m_i/γ_i`,
with `k` the number of components, `m_i` the share of the start production `i` and `γ_i` its charge
at the field. -/
theorem unionGraph_diversityChargedLfp_none (pool : Option (Σ j, V j) → ℝ)
    (hpool : ∀ x, 0 < pool x) (m : (unionGraph G s).ProdFun) (hm : ∀ i : ι, 0 < m none i) :
    (unionGraph G s).diversityChargedLfp pool m none =
      Fintype.card ι / ∑ i : ι, m none i * (Condensation.charge (unionGraph G s) pool none i)⁻¹
          := by
  set c : ℝ := Fintype.card ι /
    ∑ i : ι, m none i * (Condensation.charge (unionGraph G s) pool none i)⁻¹ with hc_def
  have hcpos : 0 < c := by
    refine div_pos (Nat.cast_pos.2 Fintype.card_pos) (Finset.sum_pos (fun i _ => ?_)
      Finset.univ_nonempty)
    exact mul_pos (hm i) (inv_pos.2 (Condensation.charge_pos (unionGraph G s) pool hpool none i))
  have hit : ∀ k : ℕ, ((Condensation.cutGraph (unionGraph G s)).chargedPhiAtShares
      (Condensation.charge (unionGraph G s) pool) m)^[k + 1] 0 none = c := fun k => by
    rw [Function.iterate_succ_apply', cutGraph_unionGraph_chargedPhiAtShares_none]
  rw [diversityChargedLfp_eq]
  change (⨆ k : ℕ, ((Condensation.cutGraph (unionGraph G s)).chargedPhiAtShares
    (Condensation.charge (unionGraph G s) pool) m)^[k] 0 none) = c
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k => ?_) (fun w hw => ⟨1, ?_⟩)
  · rcases k with _ | k
    · exact hcpos.le
    · exact (hit k).le
  · rw [hit 0]; exact hw

/-- **The Diversity base of the union keeps each component's base**: if every component is
admissible under the Diversity family, at every rule of a component the union's Diversity field,
charge, base solved charge and base rows are the component's. -/
theorem unionGraph_diversityBase_some
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (G i).diversityCharge) (i : ι) (R : V i) :
    (unionGraph G s).diversityExportVector (some ⟨i, R⟩) = (G i).diversityExportVector R ∧
      (∀ p : (G i).Production R,
        (unionGraph G s).diversityCharge (some ⟨i, R⟩) p = (G i).diversityCharge R p) ∧
      (unionGraph G s).diversityBase.solvedCharge (some ⟨i, R⟩) =
        (G i).diversityBase.solvedCharge R ∧
      ∀ p : (G i).Production R,
        (unionGraph G s).diversityBase.rows (some ⟨i, R⟩) p = (G i).diversityBase.rows R p := by
  have hprod : ∀ i, (G i).Productive := fun i => (hadm i).productive
  have ht := (unionAgreement G s i R).diversityBase_transport (hprod i)
    (unionGraph_productive G s hprod) ⟨R, CountFlow.UsedReaches.refl⟩
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2⟩

/-- **The fresh start productions of the union are charged `1/eff_D(s_i)` by the Diversity family**
(every component admissible under the Diversity family), `eff_D(s_i)` being the Diversity field of
component `i` at its start. -/
theorem unionGraph_diversityCharge_none
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (G i).diversityCharge) (i : ι) :
    (unionGraph G s).diversityCharge none i = diversityStartCharge G s i := by
  rw [diversityCharge_eq, unionGraph_charge_none, (unionGraph_diversityBase_some G s hadm i _).1,
    diversityStartCharge, one_div]

/-- **A fresh start production of the union is a cut production of the Diversity base**: the solved
charge through it is its charge `1/eff_D(s_i)` (every component admissible under the Diversity
family), `eff_D(s_i)` being the Diversity field of component `i` at its start. -/
theorem unionGraph_diversityBase_prodSolvedCharge_none
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (G i).diversityCharge) (i : ι) :
    (unionGraph G s).diversityBase.prodSolvedCharge none i = diversityStartCharge G s i := by
  rw [← unionGraph_diversityCharge_none G s hadm i]
  exact unionGraph_diversityProdCharge_none G s _ _ i

/-- **The Diversity base row at the fresh start of the union is proportional to the components'
Diversity fields**, `eff_D(s_i)/Σ_j eff_D(s_j)` (every component admissible under the Diversity
family). -/
theorem unionGraph_diversityBase_rows_none
    (hadm : ∀ i, (G i).IsAdmissibleGrammar (s i) (G i).diversityCharge) (i : ι) :
    (unionGraph G s).diversityBase.rows none i =
      (G i).diversityExportVector (s i) / ∑ j, (G j).diversityExportVector (s j) := by
  have hfield : ∀ (i : ι) (R : V i),
      (unionGraph G s).diversityExportVector (some ⟨i, R⟩) = (G i).diversityExportVector R :=
    fun i R => (unionGraph_diversityBase_some G s hadm i R).1
  have hf : ∀ j : ι, 0 < (G j).diversityExportVector (s j) := fun j => (G
      j).diversityExportVector_pos _
  have hW := unionGraph_diversityChargedLfp_none G s (unionGraph G s).diversityExportVector
    (unionGraph G s).diversityExportVector_pos (unionGraph G s).equalShares (fun _ => one_pos)
  have hch : ∀ j : ι, Condensation.charge (unionGraph G s) (unionGraph G s).diversityExportVector
      none j =
      ((G j).diversityExportVector (s j))⁻¹ := fun j => by
    rw [unionGraph_charge_none, hfield]
  have hrow := diversityRows_apply (unionGraph G s) (unionGraph G s).diversityExportVector
    (unionGraph G s).equalShares none i
  have hpw' := unionGraph_diversityProdCharge_none G s (unionGraph G
      s).diversityExportVector
    (unionGraph G s).equalShares i
  rw [hpw', hW, hch i] at hrow
  simp only [hch, inv_inv] at hrow
  have hF : (∑ x : ι,
      (unionGraph G s).equalShares none x * (G x).diversityExportVector (s x)) =
        ∑ j : ι, (G j).diversityExportVector (s j) :=
    Finset.sum_congr rfl fun x _ => one_mul _
  rw [hF] at hrow
  rw [diversityBase_rows, hrow]
  change (1 : ℝ) * _ / ((Fintype.card ι : ℝ) * _) = _
  have hk : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hS : 0 < ∑ j : ι, (G j).diversityExportVector (s j) :=
    Finset.sum_pos (fun j _ => hf j) Finset.univ_nonempty
  have := (hf i).ne'
  have := hS.ne'
  field_simp

end UnionDiversity

/-! ### The composition under the Diversity family -/

section ComposeDiversity

variable {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂) (s₂ : V₂)

/-- **The composition under the Diversity family keeps the base of `G₂`**: if both grammars are
admissible under the Diversity family, at every rule of `G₂` the Diversity base of `G₁[X := s₂]`
has the field, charge, solved charge and rows of the Diversity base of `G₂`. -/
theorem composeGraph_diversityBase_inr (s₁ : V₁)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ G₁.diversityCharge)
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ G₂.diversityCharge) (R : V₂) :
    (composeGraph G₁ X G₂ s₂).diversityExportVector (Sum.inr R) = G₂.diversityExportVector R ∧
      (∀ p : G₂.Production R,
        (composeGraph G₁ X G₂ s₂).diversityCharge (Sum.inr R) p = G₂.diversityCharge R p) ∧
      (composeGraph G₁ X G₂ s₂).diversityBase.solvedCharge (Sum.inr R) =
        G₂.diversityBase.solvedCharge R ∧
      ∀ p : G₂.Production R,
        (composeGraph G₁ X G₂ s₂).diversityBase.rows (Sum.inr R) p = G₂.diversityBase.rows R p := by
  have ht := (composeAgreementRight G₁ X G₂ s₂ R).diversityBase_transport hadm₂.productive
    (composeGraph_productive G₁ X G₂ s₂ hadm₁.productive hadm₂.productive)
    ⟨R, CountFlow.UsedReaches.refl⟩
  exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.2⟩

/-- **The kept rules of `G₁` re-solve as the layer of `G₁` over `{X}`.** At a positive charge
`γ` of the productive composition and positive unnormalised shares of both grammars, the from-zero
solve of the composition at a kept rule `R` of `G₁` is the layer solve of `G₁` over `{X}`
with `X` priced at the composition's solved charge at `s₂`, at any charge `γ₁` of `G₁` with the
composition's values off `X`. -/
theorem composeGraph_chargedLfp_inl_eq_layerChargedLfp {V₁ : Type*} {V₂ : Type*}
    [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁)
    (X : V₁) (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂)
    (γ : (G₁.composeGraph X G₂ s₂).ProdFun) (γ₁ m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun)
    (hγ : (G₁.composeGraph X G₂ s₂).IsPositiveCharge γ) (hm₁ : G₁.IsUnnormalizedShares m₁)
    (hm₂ : G₂.IsUnnormalizedShares m₂) (hprod : (G₁.composeGraph X G₂ s₂).Productive)
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R), γ₁ R p = γ (Sum.inl (Subtype.mk R h)) p) (R
        : V₁)
    (h : R ≠ X) : (G₁.composeGraph X G₂ s₂).chargedLfp γ (G₁.composeProdFun X G₂ s₂ m₁
        m₂) (Sum.inl
    (Subtype.mk R h)) = G₁.layerChargedLfp {X} γ₁ m₁ (fun _ ↦
        (G₁.composeGraph X G₂ s₂).chargedLfp
    γ (G₁.composeProdFun X G₂ s₂ m₁ m₂) (Sum.inr s₂))
    (Subtype.mk R (Finset.notMem_singleton.mpr h)) := by
  set Γ := (composeGraph G₁ X G₂ s₂).chargedLfp γ (composeProdFun G₁ X G₂ s₂ m₁
      m₂) with hΓdef
  have hΓ : (composeGraph G₁ X G₂ s₂).IsNonnegFixedPoint γ
      (composeProdFun G₁ X G₂ s₂ m₁ m₂) Γ :=
    ChargedLfp.isNonnegFixedPoint_chargedLfp hγ
      (composeProdFun_isUnnormalizedShares G₁ X G₂ s₂ hm₁ hm₂) hprod
  set u : V₁ → ℝ := fun _ => Γ (Sum.inr s₂) with hu
  let x : {S : V₁ // S ∉ ({X} : Finset V₁)} → ℝ :=
    fun S => Γ (Sum.inl ⟨S.1, Finset.notMem_singleton.1 S.2⟩)
  have hext : layerExtend {X} u x = composePull X s₂ Γ := by
    funext S
    by_cases hS : S = X
    · subst hS
      rw [layerExtend_of_mem u x (Finset.mem_singleton_self S)]
      unfold composePull
      rw [dif_pos rfl]
    · rw [layerExtend_of_not_mem u x (Finset.notMem_singleton.2 hS)]
      unfold composePull
      rw [dif_neg hS]
  have hx : (G₁.layerSkeleton {X}).IsNonnegFixedPoint (G₁.layerCharge {X} γ₁ u)
      (G₁.layerShares {X} m₁) x := by
    refine ⟨fun S => hΓ.1 _, fun S => ?_⟩
    have h1 := G₁.layerPhiAtShares_apply {X} γ₁ m₁ u x S
    rw [hext] at h1
    have h2 := composeGraph_chargedPhiAtShares_inl G₁ X G₂ s₂ γ γ₁ m₁ m₂ Γ
      ⟨S.1, Finset.notMem_singleton.1 S.2⟩ (fun p => hγ₁ S.1 _ p)
    exact h1.trans (h2.symm.trans (hΓ.2 _))
  have hpos : (G₁.layerSkeleton {X}).IsPositiveCharge (G₁.layerCharge {X} γ₁ u) := by
    intro S p
    have hS := hγ (Sum.inl ⟨S.1, Finset.notMem_singleton.1 S.2⟩) p
    rw [← hγ₁ S.1 (Finset.notMem_singleton.1 S.2) p] at hS
    rw [layerCharge_apply]
    refine add_pos_of_pos_of_nonneg hS (Finset.sum_nonneg fun T _ => ?_)
    exact mul_nonneg (Nat.cast_nonneg _) (hΓ.1 _)
  have hmul : (G₁.layerSkeleton {X}).IsUnnormalizedShares (G₁.layerShares {X} m₁) :=
    fun S p => hm₁ S.1 p
  have key :=
      ChargedLfp.chargedLfp_eq_of_isNonnegFixedPoint
          hpos hmul hx
  rw [layerChargedLfp_eq, key]

/-- **The substituted grammar keeps its from-zero solves.** In the composition `G₁[X := G₂]` at
the composed charge and shares, every rule of `G₂` has its own from-zero solve. -/
theorem composeGraph_chargedLfp_inr {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁) (X : V₁)
    (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂) (γ₁ m₁ : G₁.ProdFun)
    (γ₂ m₂ : G₂.ProdFun) (R : V₂) : (G₁.composeGraph X G₂ s₂).chargedLfp (G₁.composeProdFun
    X G₂ s₂ γ₁ γ₂) (G₁.composeProdFun X G₂ s₂ m₁ m₂) (Sum.inr R) = G₂.chargedLfp γ₂ m₂ R :=
  ReachAgreement.chargedLfp_eq (composeAgreementRight G₁ X G₂ s₂ R)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl

/-- **An outer rule not reaching the substituted rule keeps its from-zero solve.** In the
composition `G₁[X := G₂]` at the composed charge and shares, a rule `R ≠ X` of `G₁` that does not
reach `X` has its from-zero solve in `G₁`. -/
theorem composeGraph_chargedLfp_inl_of_not_reach {V₁ : Type*} {V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : PricedGrammars.Skeleton V₁)
    (X : V₁) (G₂ : PricedGrammars.Skeleton V₂) (s₂ : V₂) (γ₁ m₁ : G₁.ProdFun)
    (γ₂ m₂ : G₂.ProdFun) (R : V₁) (h : R ≠ X) (hR : ¬G₁.Reach R X) : (G₁.composeGraph X G₂
    s₂).chargedLfp (G₁.composeProdFun X G₂ s₂ γ₁ γ₂) (G₁.composeProdFun X G₂ s₂ m₁ m₂)
    (Sum.inl (Subtype.mk R h)) = G₁.chargedLfp γ₁ m₁ R :=
  ReachAgreement.chargedLfp_eq (composeAgreementLeft G₁ X G₂ s₂ R h hR)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl

end ComposeDiversity

section ComposeFamilyChart

universe u

/-- **An outer rule reaching no substituted rule keeps its chart** in the composition charged by a
local family, at any shares of the two grammars. Here `G₁` and `G₂` are productive. -/
theorem composeGraph_family_chart_inl_of_not_reach {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive)
    (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun) (R : V₁) (h : R ≠ X) (hR : ¬ G₁.Reach R X)
    (p : G₁.Production R) :
    (composeGraph G₁ X G₂ s₂).chart ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inl ⟨R, h⟩) p =
      G₁.chart ((𝓕.family V₁).charge G₁) m₁ R p :=
  ReachAgreement.chart_eq (composeAgreementLeft G₁ X G₂ s₂ R h hR)
    (fun _ hS q => h𝓕.charge_eq_of_reach hprod₁
      (composeGraph_productive G₁ X G₂ s₂ hprod₁ hprod₂)
      (composeAgreementLeft G₁ X G₂ s₂ R h hR) hS q)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl p

/-- **The composition under a family satisfying the contract is admissible**: if both grammars are
admissible under the family, the composition `G₁[X := s₂]`, preconditioned at its start, is
admissible at the family's charge. Here the start of `G₁` is not the substituted rule `X`. -/
theorem composeGraph_precondition_isAdmissibleGrammar {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (hX : s₁ ≠ X) (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u})
    (h𝓕 : 𝓕.SatisfiesContract) (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) :
    ((composeGraph G₁ X G₂ s₂).precondition (composeStart X s₁ hX)).IsAdmissibleGrammar
      ((composeGraph G₁ X G₂ s₂).reachStart (composeStart X s₁ hX))
      ((𝓕.family _).charge ((composeGraph G₁ X G₂ s₂).precondition (composeStart X s₁ hX))) :=
  h𝓕.ticket.precondition_isAdmissibleGrammar (composeStart X s₁ hX)
    (composeGraph_productive G₁ X G₂ s₂ hadm₁.productive hadm₂.productive)

/-- **The substituted grammar keeps its charges** in the composition charged by a local family
(both grammars with every rule productive). -/
theorem composeGraph_family_charge_inr {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive) (R : V₂)
    (p : G₂.Production R) :
    (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inr R) p = (𝓕.family V₂).charge G₂ R p :=
  h𝓕.charge_eq_of_reach hprod₂
    (composeGraph_productive G₁ X G₂ s₂ hprod₁ hprod₂) (composeAgreementRight G₁ X G₂ s₂ R)
    CountFlow.UsedReaches.refl p

/-- **The substituted grammar keeps its from-zero solves** in the composition charged by a local
family, at any shares (both grammars with every rule productive). -/
theorem composeGraph_family_chargedLfp_inr {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive)
    (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun) (R : V₂) :
    (composeGraph G₁ X G₂ s₂).chargedLfp ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inr R) =
      G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ R :=
  ReachAgreement.chargedLfp_eq (composeAgreementRight G₁ X G₂ s₂ R)
    (fun S _ p => composeGraph_family_charge_inr G₁ X G₂ s₂ 𝓕 h𝓕 hprod₁ hprod₂ S p)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl

/-- **The substituted grammar keeps its chart** in the composition charged by a local family, at
any shares (both grammars with every rule productive). -/
theorem composeGraph_family_chart_inr {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive) (m₁ : G₁.ProdFun)
    (m₂ : G₂.ProdFun) (R : V₂) (p : G₂.Production R) :
    (composeGraph G₁ X G₂ s₂).chart ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inr R) p =
      G₂.chart ((𝓕.family V₂).charge G₂) m₂ R p :=
  ReachAgreement.chart_eq (composeAgreementRight G₁ X G₂ s₂ R)
    (fun S _ p => composeGraph_family_charge_inr G₁ X G₂ s₂ 𝓕 h𝓕 hprod₁ hprod₂ S p)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl p

/-- **A kept rule of `G₁` is solved on the layer over `X`**: if both grammars are admissible under
a family satisfying the contract, at share vectors the from-zero solve of the composition
at a kept rule of `G₁` is the layer solve of `G₁` over `{X}` with `X` priced at the solved charge
of `s₂` in `G₂`, at any charge of `G₁` with the family's values on the composition off `X`. -/
theorem composeGraph_family_chargedLfp_inl {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (s₁ X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.SatisfiesContract)
    (hadm₁ : G₁.IsAdmissibleGrammar s₁ ((𝓕.family V₁).charge G₁))
    (hadm₂ : G₂.IsAdmissibleGrammar s₂ ((𝓕.family V₂).charge G₂)) {m₁ : G₁.ProdFun}
    {m₂ : G₂.ProdFun} (hm₁ : G₁.IsShareVector m₁) (hm₂ : G₂.IsShareVector m₂) (γ₁ : G₁.ProdFun)
    (hγ₁ : ∀ (R : V₁) (h : R ≠ X) (p : G₁.Production R),
      γ₁ R p = (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p)
    (R : V₁) (h : R ≠ X) :
    (composeGraph G₁ X G₂ s₂).chargedLfp ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inl ⟨R, h⟩) =
      G₁.layerChargedLfp {X} γ₁ m₁
        (fun _ => G₂.chargedLfp ((𝓕.family V₂).charge G₂) m₂ s₂)
        ⟨R, Finset.notMem_singleton.mpr h⟩ := by
  have hCprod := composeGraph_productive G₁ X G₂ s₂ hadm₁.productive hadm₂.productive
  have key := composeGraph_chargedLfp_inl_eq_layerChargedLfp G₁ X G₂ s₂
    ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂)) γ₁ m₁ m₂
    (h𝓕.isLocal.isPositiveCharge_of_hasSkeletonTickets h𝓕.ticket hCprod) hm₁.1 hm₂.1
    hCprod hγ₁ R h
  rw [composeGraph_family_chargedLfp_inr G₁ X G₂ s₂ 𝓕 h𝓕.isLocal
    hadm₁.productive hadm₂.productive m₁ m₂ s₂] at key
  exact key

/-- **An outer rule reaching no substituted rule keeps its charges** in the composition charged by
a local family (both grammars with every rule productive). -/
theorem composeGraph_family_charge_inl_of_not_reach {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive)
    (R : V₁) (h : R ≠ X) (hR : ¬ G₁.Reach R X) (p : G₁.Production R) :
    (𝓕.family _).charge (composeGraph G₁ X G₂ s₂) (Sum.inl ⟨R, h⟩) p =
      (𝓕.family V₁).charge G₁ R p :=
  h𝓕.charge_eq_of_reach hprod₁
    (composeGraph_productive G₁ X G₂ s₂ hprod₁ hprod₂) (composeAgreementLeft G₁ X G₂ s₂ R h hR)
    CountFlow.UsedReaches.refl p

/-- **An outer rule reaching no substituted rule keeps its from-zero solve** in the composition
charged by a local family, at any shares (both grammars with every rule
productive). -/
theorem composeGraph_family_chargedLfp_inl_of_not_reach {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive)
    (m₁ : G₁.ProdFun) (m₂ : G₂.ProdFun) (R : V₁) (h : R ≠ X) (hR : ¬ G₁.Reach R X) :
    (composeGraph G₁ X G₂ s₂).chargedLfp ((𝓕.family _).charge (composeGraph G₁ X G₂ s₂))
        (composeProdFun G₁ X G₂ s₂ m₁ m₂) (Sum.inl ⟨R, h⟩) =
      G₁.chargedLfp ((𝓕.family V₁).charge G₁) m₁ R :=
  ReachAgreement.chargedLfp_eq (composeAgreementLeft G₁ X G₂ s₂ R h hR)
    (fun _ hS p => h𝓕.charge_eq_of_reach hprod₁
      (composeGraph_productive G₁ X G₂ s₂ hprod₁ hprod₂) (composeAgreementLeft G₁ X G₂ s₂ R h hR)
      hS p)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl

/-- **The substituted grammar keeps its base readout solved charges** in the composition, under
a local family (both grammars with every rule productive). -/
theorem composeGraph_familyReadout_solvedCharge_inr {V₁ V₂ : Type u} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁)
    (G₂ : Skeleton V₂) (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive)
    (R : V₂) :
    (PricingReadout.familyReadout (𝓕.family _) (composeGraph G₁ X G₂ s₂)).solvedCharge (Sum.inr R)
        =
      (PricingReadout.familyReadout (𝓕.family V₂) G₂).solvedCharge R :=
  ReachAgreement.chargedLfp_eq (composeAgreementRight G₁ X G₂ s₂ R).cut
    (fun S _ p => composeGraph_family_charge_inr G₁ X G₂ s₂ 𝓕 h𝓕 hprod₁ hprod₂ S p)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl

/-- **The substituted grammar keeps its base rows** in the composition, under a local family (both
grammars with every rule productive). -/
theorem composeGraph_familyBaseRows_inr {V₁ V₂ : Type u} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : Skeleton V₁) (X : V₁) (G₂ : Skeleton V₂)
    (s₂ : V₂) (𝓕 : UniformCostFamily.{u}) (h𝓕 : 𝓕.IsLocal)
    (hprod₁ : G₁.Productive) (hprod₂ : G₂.Productive) (R : V₂)
    (p : G₂.Production R) :
    PricingReadout.familyBaseRows (𝓕.family _) (composeGraph G₁ X G₂ s₂) (Sum.inr R) p =
      PricingReadout.familyBaseRows (𝓕.family V₂) G₂ R p :=
  ReachAgreement.chart_eq (composeAgreementRight G₁ X G₂ s₂ R).cut
    (fun S _ p => composeGraph_family_charge_inr G₁ X G₂ s₂ 𝓕 h𝓕 hprod₁ hprod₂ S p)
    (fun _ _ _ => rfl) R CountFlow.UsedReaches.refl p

end ComposeFamilyChart

end Skeleton

end PricedGrammars
