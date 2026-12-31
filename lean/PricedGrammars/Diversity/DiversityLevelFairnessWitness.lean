/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityStayExitClosedForm
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Diversity.DiversityAcyclicCount
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityLevelFairness
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# Witnesses on the limits of level fairness

Three two-rule skeletons, computed at the Diversity base.

## Main results

* `Skeleton.LevelFairnessWitness.selfLoopBelow_isAcyclicComponent_zero`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_not_isAcyclicComponent_one`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_strictlyBelow`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_one`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_abs_diversityExportVector_sub_lt`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_solvedCharge_zero`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_abs_solvedCharge_sub_lt`,
  `Skeleton.LevelFairnessWitness.selfLoopBelow_exists_isStayFree_prob_abs_sub_lt` — on
  `R → c | ⟨B⟩`, `B → b⟨B⟩ | b′` (a cyclic `B` strictly below the acyclic `R`), `Γ̄_D(B) = √2`,
  `eff_D(B) ≈ 2.35186`, `Γ̄_D(R) = 2/(1 + eff_D(B)) ≈ 0.59668`, and the stay-free derivations
  `R → c` and `R → ⟨B⟩, B → b′` have base probabilities `≈ 0.29834` and `≈ 0.49615`: the
  stay-free derivations from `R` are not equiprobable.
* `Skeleton.LevelFairnessWitness.twoStay_component`,
  `Skeleton.LevelFairnessWitness.twoStay_isLinearComponent`,
  `Skeleton.LevelFairnessWitness.twoStay_isAcyclicStrictlyBelow`,
  `Skeleton.LevelFairnessWitness.twoStay_diversityCharge_zero_one`,
  `Skeleton.LevelFairnessWitness.twoStay_solvedCharge`,
  `Skeleton.LevelFairnessWitness.twoStay_exists_stayCount_eq_one_prob_ratio` — on
  `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t₁ | t₂` (a single-rule linear component with two stays, nothing
  cyclic below), `γ_D(⟨A⟩⟨T⟩) = 1/2`, `Γ̄_D(A) = (1 + √5)/2`, and two derivations with one stay
  each stand in the ratio `(1 + Γ̄_D(A))/(1 + 2Γ̄_D(A)) ≈ 0.61803`.
* `Skeleton.LevelFairnessWitness.branchPair_isBranchingComponent`,
  `Skeleton.LevelFairnessWitness.branchPair_existsUnique_isStay`,
  `Skeleton.LevelFairnessWitness.branchPair_exists_stayCount_eq_three_prob_ne` — on
  `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b` (a branching component with one stay per rule), two derivations
  from `A` with three stays each have different base probabilities.

## Modeling decisions

* **Pricing coordinates only.** Every probability is read off the Diversity pricing at the Diversity
  export vector and equal shares: the solved charges are identified from the pricing
  equations, the rows are the pricing output.
* **Decimals as intervals.** A decimal value is stated as an interval of half a unit in its last
  digit.

## Scope

Three explicit skeletons over two rules; each is a witness that a hypothesis of the level-fairness
statements cannot be dropped.

## Tags

diversity, level fairness, witness, golden ratio
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### Nodes whose children depend only on the rule -/

/-- **The harmonic-mean equation of the base solved charge**: `Γ̄_D(R)·Σ_p 1/Γ̄_D(p) = n_R`. Here
`G` is productive. -/
theorem diversityBase_solvedCharge_mul_sum_inv {V : Type*} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (hG : G.Productive) (R : V) :
    G.diversityBase.solvedCharge R * ∑ p : G.Production R,
        (G.diversityBase.prodSolvedCharge R p)⁻¹ = G.n R := by
  have hP := (G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
    G.isShareVector_equalShares).1.2 R
  have hn : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero R)
  simp only [diversityRows_apply] at hP
  rw [diversityBase_solvedCharge, diversityBase_prodSolvedCharge, Finset.mul_sum]
  rw [← mul_one (G.n R : ℝ), ← hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hw := G.diversityProdCharge_pos hG G.diversityExportVector_pos
    G.isShareVector_equalShares.1 R p
  change _ = _ * (1 * _ / _)
  field_simp

namespace LevelFairnessWitness

/-! ### A cyclic rule strictly below an acyclic one -/

/-- The skeleton `R → c | ⟨B⟩`, `B → b⟨B⟩ | b′`: rule `0` is `R` (production `0` is `c`,
production `1` is `⟨B⟩`), rule `1` is `B` (production `0` is `b⟨B⟩`, production `1` is `b′`). -/
abbrev selfLoopBelow : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if S = 1 ∧ ((R = 0 ∧ p = 1) ∨ (R = 1 ∧ p = 0)) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The skeleton `selfLoopBelow` is productive: both rules have a terminal production. -/
theorem selfLoopBelow_productive : selfLoopBelow.Productive := by
  intro R
  refine .step (if R = 0 then 0 else 1) fun S h => absurd h ?_
  fin_cases R <;> simp

/-- On the skeleton `selfLoopBelow`, no rule reaches rule `0` along a nonempty chain of references.
-/
theorem selfLoopBelow_not_reach_zero (S : Fin 2) :
    ¬ Condensation.ReachByStep selfLoopBelow S 0 := by
  suffices h : ∀ T, Condensation.ReachByStep selfLoopBelow S T → T ≠ 0 from fun hS => h 0 hS rfl
  intro T h
  induction h with
  | single h => obtain ⟨p, hp⟩ := h; rintro rfl; simp at hp
  | tail _ h _ => obtain ⟨p, hp⟩ := h; rintro rfl; simp at hp

/-- On the skeleton `selfLoopBelow`, the component of rule `0` is `{0}`. -/
theorem selfLoopBelow_component_zero : Condensation.component selfLoopBelow 0 = {0} := by
  ext S
  simp [Condensation.mem_component_iff, selfLoopBelow_not_reach_zero]

/-- On the skeleton `selfLoopBelow`, rule `0` is acyclic. -/
theorem selfLoopBelow_isAcyclicComponent_zero : Condensation.IsAcyclicComponent selfLoopBelow 0 :=
  ⟨selfLoopBelow_component_zero, fun ⟨p, hp⟩ => by simp at hp⟩

/-- On the skeleton `selfLoopBelow`, rule `1` is cyclic. -/
theorem selfLoopBelow_not_isAcyclicComponent_one : ¬ Condensation.IsAcyclicComponent selfLoopBelow 1
    :=
  fun h => h.2 ⟨0, by simp⟩

/-- On the skeleton `selfLoopBelow`, rule `1` lies strictly below rule `0`. -/
theorem selfLoopBelow_strictlyBelow : Condensation.StrictlyBelow selfLoopBelow 1 0 :=
  ⟨Relation.TransGen.single ⟨1, by simp⟩, by rw [selfLoopBelow_component_zero]; simp⟩

/-- On the skeleton `selfLoopBelow`, rule `1` is a stay-exit rule: production `0` is its stay and
production `1` its exit. -/
theorem selfLoopBelow_isStayExit : selfLoopBelow.IsStayExit 1 0 1 where
  ne := by decide
  cover := fun p => by fin_cases p <;> simp
  stay_mult := fun S => by fin_cases S <;> simp
  exit_mult := fun S => by simp

/-- The charges of rule `0`: `1` on `c` and `1/eff(B)` on `⟨B⟩`. -/
theorem selfLoopBelow_charge (pool : Fin 2 → ℝ) :
    Condensation.charge selfLoopBelow pool 0 0 = 1 ∧
      Condensation.charge selfLoopBelow pool 0 1 = (pool 1)⁻¹ := by
  simp [Condensation.charge, Condensation.below, selfLoopBelow_component_zero, Finset.filter_ne']

/-- On the skeleton `selfLoopBelow`, both productions of rule `0` are exits. -/
theorem selfLoopBelow_isExit_zero (p : Fin 2) : Condensation.IsExit selfLoopBelow 0 p := by
  rintro ⟨S, hS, hm⟩
  rw [selfLoopBelow_component_zero, Finset.mem_singleton] at hS
  subst hS
  simp at hm

/-- The base solved charges through the productions of rule `0` of the skeleton `selfLoopBelow`: `1`
on `c` and `1/eff_D(B)` on `⟨B⟩`. -/
theorem selfLoopBelow_prodSolvedCharge_zero :
    selfLoopBelow.diversityBase.prodSolvedCharge 0 0 = 1 ∧
      selfLoopBelow.diversityBase.prodSolvedCharge 0 1 = (selfLoopBelow.diversityExportVector 1)⁻¹
          := by
  rw [diversityBase_prodSolvedCharge, diversityProdCharge_eq_charge_of_isExit _ _ _
    (selfLoopBelow_isExit_zero 0), diversityProdCharge_eq_charge_of_isExit _ _ _
    (selfLoopBelow_isExit_zero 1)]
  exact selfLoopBelow_charge _

/-- **The base solved charge of rule `0`** of the skeleton `selfLoopBelow`:
`Γ̄_D(R) = 2/(1 + eff_D(B))`. -/
theorem selfLoopBelow_solvedCharge_zero :
    selfLoopBelow.diversityBase.solvedCharge 0 = 2 / (1 + selfLoopBelow.diversityExportVector 1)
        := by
  have h :=
      selfLoopBelow.diversityBase_solvedCharge_mul_sum_inv selfLoopBelow_productive
          0
  have hpos := selfLoopBelow.diversityExportVector_pos 1
  change _ * ∑ p : Fin 2, _ = _ at h
  rw [Fin.sum_univ_two, selfLoopBelow_prodSolvedCharge_zero.1,
      selfLoopBelow_prodSolvedCharge_zero.2, inv_one,
    inv_inv] at h
  have hn : (selfLoopBelow.n 0 : ℝ) = 2 := by simp [Skeleton.n]
  rw [hn] at h
  rw [eq_div_iff (by positivity)]
  linarith

/-- The base solved charge of rule `1` of the skeleton `selfLoopBelow` is `√2`, and its Diversity
export vector lies in `(2.351855, 2.351865)`. -/
theorem selfLoopBelow_one :
    selfLoopBelow.diversityBase.solvedCharge 1 = Real.sqrt 2 ∧
      (2.351855 : ℝ) < selfLoopBelow.diversityExportVector 1 ∧ selfLoopBelow.diversityExportVector 1
          < 2.351865 :=
  ⟨selfLoopBelow_isStayExit.diversityChargedLfp_equalShares selfLoopBelow_productive
    selfLoopBelow.diversityExportVector_pos,
    selfLoopBelow_isStayExit.diversityExportVector_bounds selfLoopBelow_productive⟩

/-- The terminal derivation of each rule of the skeleton `selfLoopBelow`: `c` from rule `0`, `b′`
from rule `1`. -/
def selfLoopBelowExit (S : Fin 2) : selfLoopBelow.Derivation S :=
  .node (if S = 0 then 0 else 1) fun T i =>
    (Fin.cast (by fin_cases S <;> simp : selfLoopBelow.mult S (if S = 0 then 0 else 1) T = 0)
        i).elim0

/-- The terminal production of each rule references nothing. -/
theorem selfLoopBelow_mult_exit (S T : Fin 2) : selfLoopBelow.mult S (if S = 0 then 0 else 1) T = 0
    := by
  fin_cases S <;> simp

/-- The terminal derivation of a rule of the skeleton `selfLoopBelow` has one application, `c` at
rule `0` and `b′` at rule `1`. -/
theorem selfLoopBelowExit_uses (S : Fin 2) :
    (selfLoopBelowExit S).uses = {⟨S, if S = 0 then 0 else 1⟩} :=
  Derivation.uses_node_of_mult_eq_zero _ (selfLoopBelow_mult_exit S) _

/-- On the skeleton `selfLoopBelow`, the probability of the terminal derivation of a rule is the row
of its production, at any rows. -/
theorem selfLoopBelowExit_prob (Q : selfLoopBelow.ProdFun) (S : Fin 2) :
    (selfLoopBelowExit S).prob Q = Q S (if S = 0 then 0 else 1) :=
  Derivation.prob_node_of_mult_eq_zero _ _ (selfLoopBelow_mult_exit S) _

/-- The base rows of the two terminal productions and of `⟨B⟩` on the skeleton `selfLoopBelow`. -/
theorem selfLoopBelow_rows :
    selfLoopBelow.diversityBase.rows 0 0 = selfLoopBelow.diversityBase.solvedCharge 0 / 2 ∧
      selfLoopBelow.diversityBase.rows 0 1 =
        selfLoopBelow.diversityExportVector 1 / (1 + selfLoopBelow.diversityExportVector 1) ∧
      selfLoopBelow.diversityBase.rows 1 1 = Real.sqrt 2 / 2 := by
  have hpos := selfLoopBelow.diversityExportVector_pos 1
  have hn : (selfLoopBelow.n 0 : ℝ) = 2 := by simp [Skeleton.n]
  refine ⟨?_, ?_, ?_⟩
  · rw [diversityBase_rows, diversityRows_apply, ← diversityBase_prodSolvedCharge,
      selfLoopBelow_prodSolvedCharge_zero.1, hn]
    change 1 * _ / _ = _
    rw [diversityBase_solvedCharge]
    ring
  · rw [diversityBase_rows, diversityRows_apply, ← diversityBase_prodSolvedCharge,
      selfLoopBelow_prodSolvedCharge_zero.2, hn,
          ← diversityBase_solvedCharge, selfLoopBelow_solvedCharge_zero]
    change 1 * _ / _ = _
    field_simp
  · rw [diversityBase_rows, selfLoopBelow_isStayExit.diversityRows_exit,
        ← diversityBase_solvedCharge,
      selfLoopBelow_one.1]
    change 1 * _ / 2 = _
    rw [one_mul]

/-- Decimal bounds on the base solved charge of `R` on the skeleton `selfLoopBelow`:
`0.5966827 < Γ̄_D(R) < 0.5966846`. -/
theorem selfLoopBelow_solvedCharge_zero_bounds :
    (0.5966827 : ℝ) < selfLoopBelow.diversityBase.solvedCharge 0 ∧
      selfLoopBelow.diversityBase.solvedCharge 0 < 0.5966846 := by
  obtain ⟨-, he1, he2⟩ := selfLoopBelow_one
  have hW0 := selfLoopBelow_solvedCharge_zero
  constructor
  · rw [hW0, lt_div_iff₀ (by linarith)]; nlinarith
  · rw [hW0, div_lt_iff₀ (by linarith)]; nlinarith

/-- **The Diversity export vector of the cyclic rule `B`** of the skeleton `selfLoopBelow` is
`eff_D(B) ≈ 2.35186`. -/
theorem selfLoopBelow_abs_diversityExportVector_sub_lt :
    |selfLoopBelow.diversityExportVector 1 - 2.35186| < 0.000005 := by
  obtain ⟨-, he1, he2⟩ := selfLoopBelow_one
  rw [abs_lt]; constructor <;> linarith

/-- **The base solved charge of the acyclic rule `R`** of the skeleton `selfLoopBelow` is
`Γ̄_D(R) ≈ 0.59668`. -/
theorem selfLoopBelow_abs_solvedCharge_sub_lt :
    |selfLoopBelow.diversityBase.solvedCharge 0 - 0.59668| < 0.000005 := by
  obtain ⟨hW0lo, hW0hi⟩ := selfLoopBelow_solvedCharge_zero_bounds
  rw [abs_lt]; constructor <;> linarith

/-- **Stay-free derivations that are not equiprobable.** On the skeleton `selfLoopBelow`, the
stay-free derivations `R → c` and `R → ⟨B⟩, B → b′` have base probabilities `≈ 0.29834` and
`≈ 0.49615`. -/
theorem selfLoopBelow_exists_isStayFree_prob_abs_sub_lt :
    ∃ τ₁ τ₂ : selfLoopBelow.Derivation 0,
      τ₁.uses = {⟨0, 0⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨1, 1⟩} ∧
      selfLoopBelow.IsStayFree τ₁ ∧ selfLoopBelow.IsStayFree τ₂ ∧
      |τ₁.prob selfLoopBelow.diversityBase.rows - 0.29834| < 0.000005 ∧
      |τ₂.prob selfLoopBelow.diversityBase.rows - 0.49615| < 0.000005 := by
  obtain ⟨-, he1, he2⟩ := selfLoopBelow_one
  obtain ⟨hr00, hr01, hr11⟩ := selfLoopBelow_rows
  obtain ⟨hW0lo, hW0hi⟩ := selfLoopBelow_solvedCharge_zero_bounds
  have hs1 : (1.41421356 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : Real.sqrt 2 < 1.41421357 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨selfLoopBelowExit 0, .node (1 : Fin 2) fun S _ => selfLoopBelowExit S, ?_, ?_,
    selfLoopBelow_isExit_zero _, selfLoopBelow_isExit_zero 1, ?_, ?_⟩
  · rw [selfLoopBelowExit_uses]
    rfl
  · rw [Derivation.uses_node_const]
    simp [selfLoopBelowExit_uses]
  · rw [selfLoopBelowExit_prob]
    change |selfLoopBelow.diversityBase.rows 0 0 - _| < _
    rw [hr00, abs_lt]; constructor <;> linarith
  · rw [Derivation.prob_node_const]
    simp only [Fin.prod_univ_two, selfLoopBelowExit_prob]
    simp only [Fin.isValue, if_true, and_true, if_false, pow_zero, pow_one, one_mul, and_false,
      or_false, zero_ne_one, one_ne_zero]
    rw [hr01, hr11]
    have hx1 : (0.7016577 : ℝ) < selfLoopBelow.diversityExportVector 1 / (1
        + selfLoopBelow.diversityExportVector 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hx2 : selfLoopBelow.diversityExportVector 1 / (1 + selfLoopBelow.diversityExportVector 1)
        < 0.7016587 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    rw [abs_lt]; constructor <;> nlinarith

/-! ### Two stays at a single-rule linear component -/

/-- The skeleton `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t₁ | t₂`: rule `0` is `A` (productions `0`, `1`,
`2` in that order), rule `1` is `T`. -/
abbrev twoStay : Skeleton (Fin 2) where
  Production := fun R => Fin (if R = 0 then 3 else 2)
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if R = 0 ∧ ((p.val = 0 ∧ S = 0) ∨ p.val = 1) then 1 else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- The terminal production of each rule of the skeleton `twoStay`: `a` for rule `0`, `t₁` for rule
`1`. -/
def twoStayExitProd (S : Fin 2) : twoStay.Production S :=
  ⟨if S = 0 then 2 else 0, by fin_cases S <;> simp⟩

/-- The terminal productions of the skeleton `twoStay` reference nothing. -/
theorem twoStay_mult_exit (S T : Fin 2) : twoStay.mult S (twoStayExitProd S) T = 0 := by
  fin_cases S <;> simp [twoStayExitProd]

/-- Rule `1` of the skeleton `twoStay` references nothing. -/
theorem twoStay_mult_one (p : twoStay.Production 1) (T : Fin 2) : twoStay.mult 1 p T = 0 := by
  simp

/-- The skeleton `twoStay` is productive. -/
theorem twoStay_productive : twoStay.Productive := fun S =>
  .step (twoStayExitProd S) fun T h => absurd (twoStay_mult_exit S T) h

/-- Rule `1` of the skeleton `twoStay` reaches no rule along a nonempty chain of references. -/
theorem twoStay_not_reach_one (T : Fin 2) : ¬ Condensation.ReachByStep twoStay 1 T := by
  suffices h : ∀ S T, Condensation.ReachByStep twoStay S T → S ≠ 1 from fun h1 => h 1 T h1 rfl
  intro S T h
  induction h with
  | single h => obtain ⟨p, hp⟩ := h; rintro rfl; exact hp (twoStay_mult_one p _)
  | tail _ _ ih => exact ih

/-- The components of the two rules of the skeleton `twoStay` are singletons. -/
theorem twoStay_component (R : Fin 2) : Condensation.component twoStay R = {R} := by
  ext S
  rw [Condensation.mem_component_iff, Finset.mem_singleton]
  refine ⟨fun h => h.elim id fun ⟨hRS, hSR⟩ => ?_, Or.inl⟩
  fin_cases R <;> fin_cases S
  · rfl
  · exact absurd hSR (twoStay_not_reach_one 0)
  · exact absurd hRS (twoStay_not_reach_one 0)
  · rfl

/-- Rule `1` of the skeleton `twoStay` is acyclic. -/
theorem twoStay_isAcyclicComponent_one : Condensation.IsAcyclicComponent twoStay 1 :=
  ⟨twoStay_component 1, fun ⟨p, hp⟩ => hp (twoStay_mult_one p 1)⟩

/-- Rule `0` of the skeleton `twoStay` has a linear component. -/
theorem twoStay_isLinearComponent : Condensation.IsLinearComponent twoStay 0 := by
  refine ⟨fun h => h.2 ⟨(0 : Fin 3), by simp⟩, fun S hS p => ?_⟩
  rw [twoStay_component, Finset.mem_singleton] at hS
  subst hS
  rw [Condensation.stayMult, twoStay_component, Finset.sum_singleton]
  dsimp only
  split <;> omega

/-- Nothing cyclic lies strictly below rule `0` of the skeleton `twoStay`. -/
theorem twoStay_isAcyclicStrictlyBelow : Condensation.IsAcyclicStrictlyBelow twoStay 0 := by
  intro S hS
  have h := hS.2
  rw [twoStay_component, Finset.mem_singleton] at h
  fin_cases S
  · exact absurd rfl h
  · exact twoStay_isAcyclicComponent_one

/-- Rule `1` of the skeleton `twoStay` exports its two productions: `eff_D(T) = 2`. -/
theorem twoStay_field_one : twoStay.diversityExportVector 1 = 2 := by
  rw [twoStay.diversityExportVector_eq_n_of_forall_mult_eq_zero twoStay_productive
    twoStay_mult_one]
  simp [Skeleton.n]

/-- The charges of rule `0` of the skeleton `twoStay` at an export vector `pool`: `1` on `⟨A⟩` and
on `a`, `1/pool(T)` on `⟨A⟩⟨T⟩`. -/
theorem twoStay_charge (pool : Fin 2 → ℝ) :
    Condensation.charge twoStay pool 0 0 = 1 ∧
      Condensation.charge twoStay pool 0 1 = (pool 1)⁻¹ ∧
      Condensation.charge twoStay pool 0 2 = 1 := by
  have he : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [Condensation.charge, Condensation.below, twoStay_component, Finset.filter_ne', he]

/-- The base solved charges through the productions of rule `0` of the skeleton `twoStay`:
`1 + Γ̄_D(A)`, `1/2 + Γ̄_D(A)` and `1`. -/
theorem twoStay_prodSolvedCharge :
    twoStay.diversityBase.prodSolvedCharge 0 0 = 1 + twoStay.diversityBase.solvedCharge 0 ∧
      twoStay.diversityBase.prodSolvedCharge 0 1 = 1 / 2
          + twoStay.diversityBase.solvedCharge 0 ∧
      twoStay.diversityBase.prodSolvedCharge 0 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := twoStay_charge twoStay.diversityExportVector
  simp only [diversityBase_prodSolvedCharge, diversityBase_solvedCharge,
    diversityProdCharge_eq_charge_add_inSum, diversityInSum_apply, twoStay_component,
    Finset.sum_singleton, h0, h1, h2, twoStay_field_one]
  norm_num

/-- **The base solved charge of rule `0` of the skeleton `twoStay` is the golden ratio**:
`Γ̄_D(A) = (1 + √5)/2`. -/
theorem twoStay_solvedCharge : twoStay.diversityBase.solvedCharge 0 = (1
    + Real.sqrt 5) / 2 := by
  have h := twoStay.diversityBase_solvedCharge_mul_sum_inv twoStay_productive 0
  obtain ⟨h0, h1, h2⟩ := twoStay_prodSolvedCharge
  have hΓ := (twoStay.diversityChargedLfp_isNonnegFixedPoint_and_pos twoStay_productive
    twoStay.diversityExportVector_pos twoStay.isShareVector_equalShares.1).2 0
  rw [← diversityBase_solvedCharge] at hΓ
  change _ * ∑ p : Fin 3, _ = _ at h
  rw [Fin.sum_univ_three, h0, h1, h2] at h
  have hn : (twoStay.n 0 : ℝ) = 3 := by simp [Skeleton.n]
  rw [hn] at h
  set Γ := twoStay.diversityBase.solvedCharge 0
  have hq : Γ ^ 2 = Γ + 1 := by
    have e : (Γ ^ 2 - Γ - 1) * (2 * Γ + 3) = 0 := by
      field_simp at h
      nlinarith
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · linarith
  have h1Γ : 1 < Γ := by nlinarith
  have h5 : Real.sqrt 5 = 2 * Γ - 1 := by
    rw [show (5 : ℝ) = (2 * Γ - 1) ^ 2 by nlinarith, Real.sqrt_sq (by linarith)]
  rw [h5]
  ring

/-- The terminal derivation of each rule of the skeleton `twoStay`: `a` from rule `0`, `t₁` from
rule `1`. -/
def twoStayExit (S : Fin 2) : twoStay.Derivation S :=
  .node (twoStayExitProd S) fun T i => (Fin.cast (twoStay_mult_exit S T) i).elim0

/-- The terminal derivation of a rule of the skeleton `twoStay` has one application, its terminal
production. -/
theorem twoStayExit_uses (S : Fin 2) : (twoStayExit S).uses = {⟨S, twoStayExitProd S⟩} :=
  Derivation.uses_node_of_mult_eq_zero _ (twoStay_mult_exit S) _

/-- The probability of a terminal derivation is its row. -/
theorem twoStayExit_prob (Q : twoStay.ProdFun) (S : Fin 2) :
    (twoStayExit S).prob Q = Q S (twoStayExitProd S) :=
  Derivation.prob_node_of_mult_eq_zero _ _ (twoStay_mult_exit S) _

/-- The terminal derivation of a rule of the skeleton `twoStay` has no stay. -/
theorem twoStayExit_stayCount (S : Fin 2) : twoStay.stayCount (twoStayExit S) = 0 := by
  classical
  have : IsEmpty (Σ T : Fin 2, Fin (twoStay.mult S (twoStayExitProd S) T)) :=
    ⟨fun c => (Fin.cast (twoStay_mult_exit S c.1) c.2).elim0⟩
  have h : ¬ Condensation.IsStay twoStay S (twoStayExitProd S) := fun ⟨T, _, hT⟩ =>
    hT (twoStay_mult_exit S T)
  rw [twoStayExit, stayCount_node, Finset.univ_eq_empty, Finset.sum_empty, if_neg h,
    add_zero]

/-- The terminal productions are `2` at rule `0` and `0` at rule `1`. -/
theorem twoStayExitProd_eq : twoStayExitProd 0 = 2 ∧ twoStayExitProd 1 = 0 :=
  ⟨Fin.ext (by simp [twoStayExitProd]), Fin.ext (by simp [twoStayExitProd])⟩

/-- **The charge of `⟨A⟩⟨T⟩`** of the skeleton `twoStay`, at the Diversity export vector, is
`γ_D(⟨A⟩⟨T⟩) = 1/2`. -/
theorem twoStay_diversityCharge_zero_one : twoStay.diversityCharge 0 1 = 1 / 2 := by
  rw [diversityCharge_eq, (twoStay_charge _).2.1, twoStay_field_one, one_div]

/-- **Two derivations with one stay each, in the golden ratio.** On the skeleton `twoStay`, the
derivation `A → ⟨A⟩⟨T⟩, A → a, T → t₁` stands to the derivation `A → ⟨A⟩, A → a` (one stay each) in
the ratio `(1 + Γ̄_D(A))/(1 + 2Γ̄_D(A)) ≈ 0.61803`. -/
theorem twoStay_exists_stayCount_eq_one_prob_ratio :
    ∃ τ₁ τ₂ : twoStay.Derivation 0,
      τ₁.uses = {⟨0, 0⟩, ⟨0, 2⟩} ∧ τ₂.uses = {⟨0, 1⟩, ⟨0, 2⟩, ⟨1, 0⟩} ∧
      twoStay.stayCount τ₁ = 1 ∧ twoStay.stayCount τ₂ = 1 ∧
      τ₂.prob twoStay.diversityBase.rows / τ₁.prob twoStay.diversityBase.rows =
        (1 + twoStay.diversityBase.solvedCharge 0) /
          (1 + 2 * twoStay.diversityBase.solvedCharge 0) ∧
      |τ₂.prob twoStay.diversityBase.rows /
          τ₁.prob twoStay.diversityBase.rows - 0.61803| < 0.000005 := by
  classical
  refine ⟨.node (0 : twoStay.Production 0) fun S _ => twoStayExit S,
    .node (1 : twoStay.Production 0) fun S _ => twoStayExit S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Derivation.uses_node_const]
    simp [twoStayExit_uses, twoStayExitProd_eq]
  · rw [Derivation.uses_node_const]
    simp [twoStayExit_uses, twoStayExitProd_eq]
  · have hst : Condensation.IsStay twoStay 0 0 := ⟨0, Condensation.mem_component_self _ _, by simp⟩
    rw [stayCount_node, if_pos hst, Finset.sum_eq_zero fun c _ => by simp [twoStayExit_stayCount],
      add_zero]
  · have hst : Condensation.IsStay twoStay 0 1 := ⟨0, Condensation.mem_component_self _ _, by simp⟩
    rw [stayCount_node, if_pos hst, Finset.sum_eq_zero fun c _ => by simp [twoStayExit_stayCount],
      add_zero]
  · have hW :=
      (twoStay.diversityChargedLfp_isNonnegFixedPoint_and_pos twoStay_productive
      twoStay.diversityExportVector_pos twoStay.isShareVector_equalShares.1).2 0
    rw [← diversityBase_solvedCharge] at hW
    obtain ⟨h0, h1, h2⟩ := twoStay_prodSolvedCharge
    have hn : (twoStay.n 0 : ℝ) = 3 := by simp [Skeleton.n]
    have hr : ∀ p : twoStay.Production 0, twoStay.diversityBase.rows 0 p =
        twoStay.diversityBase.solvedCharge 0 / (3
            * twoStay.diversityBase.prodSolvedCharge 0 p) := fun p => by
      rw [diversityBase_rows, diversityRows_apply, hn]
      change 1 * _ / _ = _
      rw [one_mul]
      rfl
    have hT : twoStay.diversityBase.rows 1 0 = 1 / 2 := by
      have h := twoStay.prob_diversityBase_of_strictlyBelow twoStay_productive
        twoStay_isAcyclicStrictlyBelow 1
        ⟨Relation.TransGen.single ⟨1, by simp⟩, by rw [twoStay_component]; simp⟩ (twoStayExit 1)
      rw [twoStayExit_prob, twoStayExitProd_eq.2, twoStay_field_one] at h
      rw [h, one_div]
    rw [Derivation.prob_node_const, Derivation.prob_node_const]
    simp only [Fin.prod_univ_two, twoStayExit_prob, twoStayExitProd_eq]
    have e0 : ((0 : twoStay.Production 0) : ℕ) = 0 := rfl
    have e1 : ((1 : twoStay.Production 0) : ℕ) = 1 := rfl
    simp only [e0, e1, true_and, and_true, or_true, true_or, if_true, pow_one, one_ne_zero,
      and_false, false_or]
    simp only [zero_ne_one, if_false, pow_zero, mul_one]
    rw [hr 1, hr 0, hr 2, h0, h1, h2, hT]
    have hratio : twoStay.diversityBase.solvedCharge 0 / (3 * (1 / 2
        + twoStay.diversityBase.solvedCharge 0)) *
        (twoStay.diversityBase.solvedCharge 0 / (3 * 1) * (1 / 2)) /
          (twoStay.diversityBase.solvedCharge 0 / (3 * (1
              + twoStay.diversityBase.solvedCharge 0)) *
            (twoStay.diversityBase.solvedCharge 0 / (3 * 1))) =
        (1 + twoStay.diversityBase.solvedCharge 0) / (1 + 2
            * twoStay.diversityBase.solvedCharge 0) := by
      field_simp
    rw [hratio]
    refine ⟨rfl, ?_⟩
    have hs1 : (2.236067 : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 5 < 2.236069 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [twoStay_solvedCharge, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]; nlinarith

/-! ### A branching component with one stay per rule -/

/-- The skeleton `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩ | b`: rule `0` is `A`, rule `1` is `B`; production
`0` of each rule is the stay, production `1` the exit. -/
abbrev branchPair : Skeleton (Fin 2) where
  Production := fun _ => Fin 2
  eFin := fun _ => inferInstance
  nonempty := fun _ => inferInstance
  mult := fun R p S => if p = 0 then (if R = 0 ∧ S = 1 then 2 else if R = 1 ∧ S = 0 then 1 else 0)
    else 0
  cost := fun _ _ => 0
  cost_nonneg := fun _ _ => le_refl 0

/-- Production `1` of each rule of the skeleton `branchPair` is terminal. -/
theorem branchPair_mult_one (S T : Fin 2) : branchPair.mult S 1 T = 0 := by
  simp

/-- The skeleton `branchPair` is productive. -/
theorem branchPair_productive : branchPair.Productive := fun S =>
  .step 1 fun T h => absurd (branchPair_mult_one S T) h

/-- The two rules of the skeleton `branchPair` form one component. -/
theorem branchPair_component (R : Fin 2) : Condensation.component branchPair R = Finset.univ := by
  have h01 : Condensation.ReachByStep branchPair 0 1 := Relation.TransGen.single ⟨0, by simp⟩
  have h10 : Condensation.ReachByStep branchPair 1 0 := Relation.TransGen.single ⟨0, by simp⟩
  ext S
  simp only [Finset.mem_univ, iff_true, Condensation.mem_component_iff]
  fin_cases R <;> fin_cases S
  · exact Or.inl rfl
  · exact Or.inr ⟨h01, h10⟩
  · exact Or.inr ⟨h10, h01⟩
  · exact Or.inl rfl

/-- The charges are all `1`. -/
theorem branchPair_charge (pool : Fin 2 → ℝ) (R : Fin 2) (p : branchPair.Production R) :
    Condensation.charge branchPair pool R p = 1 := by
  simp [Condensation.charge, Condensation.below, branchPair_component]

/-- Production `0` of each rule of the skeleton `branchPair` is its only stay. -/
theorem branchPair_isStay_iff (S : Fin 2) (p : branchPair.Production S) :
    Condensation.IsStay branchPair S p ↔ p = 0 := by
  constructor
  · rintro ⟨T, _, hT⟩
    by_contra hp
    exact hT (by simp [hp])
  · rintro rfl
    fin_cases S
    · exact ⟨1, by rw [branchPair_component]; simp, by simp⟩
    · exact ⟨0, by rw [branchPair_component]; simp, by simp⟩

/-- The base solved charges through the productions of the skeleton `branchPair`: `1 + 2Γ̄_D(B)` and
`1` at `A`, `1 + Γ̄_D(A)` and `1` at `B`. -/
theorem branchPair_prodSolvedCharge :
    branchPair.diversityBase.prodSolvedCharge 0 0 = 1 + 2
        * branchPair.diversityBase.solvedCharge 1 ∧
      branchPair.diversityBase.prodSolvedCharge 0 1 = 1 ∧
      branchPair.diversityBase.prodSolvedCharge 1 0 = 1
          + branchPair.diversityBase.solvedCharge 0 ∧
      branchPair.diversityBase.prodSolvedCharge 1 1 = 1 := by
  simp only [diversityBase_prodSolvedCharge, diversityBase_solvedCharge,
    diversityProdCharge_eq_charge_add_inSum, diversityInSum_apply, branchPair_component,
    branchPair_charge, Fin.sum_univ_two]
  norm_num

/-- The base solved charges `x = Γ̄_D(A)`, `y = Γ̄_D(B)` of the skeleton `branchPair` solve
`x·(1 + y) = 1 + 2y` and `y·(2 + x) = 2(1 + x)`, and lie in `(1, 2)` and `(4/3, 3/2)`. -/
theorem branchPair_solvedCharge :
    branchPair.diversityBase.solvedCharge 0 * (1 + branchPair.diversityBase.solvedCharge 1) =
        1 + 2 * branchPair.diversityBase.solvedCharge 1 ∧
      branchPair.diversityBase.solvedCharge 1 * (2 + branchPair.diversityBase.solvedCharge 0) =
        2 * (1 + branchPair.diversityBase.solvedCharge 0) ∧
      1 < branchPair.diversityBase.solvedCharge 0
          ∧ branchPair.diversityBase.solvedCharge 0 < 2 ∧
      4 / 3 < branchPair.diversityBase.solvedCharge 1 ∧ branchPair.diversityBase.solvedCharge 1
          < 3 / 2 := by
  have hA :=
      branchPair.diversityBase_solvedCharge_mul_sum_inv branchPair_productive 0
  have hB :=
      branchPair.diversityBase_solvedCharge_mul_sum_inv branchPair_productive 1
  have hpos :=
      (branchPair.diversityChargedLfp_isNonnegFixedPoint_and_pos branchPair_productive
    branchPair.diversityExportVector_pos branchPair.isShareVector_equalShares.1).2
  obtain ⟨h00, h01, h10, h11⟩ := branchPair_prodSolvedCharge
  have hn : ∀ R, (branchPair.n R : ℝ) = 2 := fun R => by simp [Skeleton.n]
  change _ * ∑ p : Fin 2, _ = _ at hA hB
  rw [Fin.sum_univ_two, h00, h01, hn] at hA
  rw [Fin.sum_univ_two, h10, h11, hn] at hB
  rw [← diversityBase_solvedCharge] at hpos
  have hx := hpos 0
  have hy := hpos 1
  set x := branchPair.diversityBase.solvedCharge 0
  set y := branchPair.diversityBase.solvedCharge 1
  have e1 : x * (1 + y) = 1 + 2 * y := by
    field_simp at hA
    nlinarith
  have e2 : y * (2 + x) = 2 * (1 + x) := by
    field_simp at hB
    nlinarith
  have hx1 : 1 < x := by nlinarith
  have hx2 : x < 2 := by nlinarith
  refine ⟨e1, e2, hx1, hx2, ?_, ?_⟩ <;> nlinarith

/-- The terminal derivation of each rule of the skeleton `branchPair`. -/
def branchPairExit (S : Fin 2) : branchPair.Derivation S :=
  .node 1 fun T i => (Fin.cast (branchPair_mult_one S T) i).elim0

/-- The derivation of the skeleton `branchPair` with the stay of its rule at the root and terminal
derivations as children. -/
def branchPairOne (S : Fin 2) : branchPair.Derivation S :=
  .node 0 fun T _ => branchPairExit T

/-- The derivation of the skeleton `branchPair` with the stay of its rule at the root and the
derivations `branchPairOne` as children. -/
def branchPairTwo (S : Fin 2) : branchPair.Derivation S :=
  .node 0 fun T _ => branchPairOne T

/-- The derivation of the skeleton `branchPair` that applies `A → ⟨B⟩⟨B⟩` at the root, whose first
child is `branchPairTwo` and whose second child is terminal. -/
def branchPairMixed : branchPair.Derivation 0 :=
  .node 0 fun T i => if i.val = 0 then branchPairTwo T else branchPairExit T

/-- On the skeleton `branchPair`, the probability of the terminal derivation of a rule is the row of
its production, at any rows. -/
theorem branchPairExit_prob (Q : branchPair.ProdFun) (S : Fin 2) :
    (branchPairExit S).prob Q = Q S 1 :=
  Derivation.prob_node_of_mult_eq_zero _ _ (branchPair_mult_one S) _

/-- The stay counts of three derivations of the skeleton `branchPair`: `0` for the terminal
derivation of a rule, `1` for `branchPairOne`, and for `branchPairTwo` one more than the stay
multiplicity of the root's stay. -/
theorem branchPair_stayCount :
    (∀ S, branchPair.stayCount (branchPairExit S) = 0) ∧
      (∀ S, branchPair.stayCount (branchPairOne S) = 1) ∧
      (∀ S, branchPair.stayCount (branchPairTwo S) = 1 + Condensation.stayMult branchPair S 0) := by
  classical
  have hE : ∀ S, branchPair.stayCount (branchPairExit S) = 0 := fun S => by
    have : IsEmpty (Σ T : Fin 2, Fin (branchPair.mult S 1 T)) :=
      ⟨fun c => (Fin.cast (branchPair_mult_one S c.1) c.2).elim0⟩
    have h : ¬ Condensation.IsStay branchPair S 1 := fun h =>
      absurd ((branchPair_isStay_iff S 1).1 h) (by simp)
    rw [branchPairExit, stayCount_node, Finset.univ_eq_empty, Finset.sum_empty, if_neg h,
      add_zero]
  have hO : ∀ S, branchPair.stayCount (branchPairOne S) = 1 := fun S => by
    rw [branchPairOne, stayCount_node, if_pos ((branchPair_isStay_iff S 0).2 rfl),
      Finset.sum_eq_zero fun c _ => by simp [hE], add_zero]
  refine ⟨hE, hO, fun S => ?_⟩
  rw [branchPairTwo, stayCount_node, if_pos ((branchPair_isStay_iff S 0).2 rfl),
    ← sum_ite_mem_component_eq_stayMult]
  simp [hO]

/-- The stay multiplicities of the stays of the skeleton `branchPair`: two from `A`, one from `B`.
-/
theorem branchPair_stayMult (S : Fin 2) :
    Condensation.stayMult branchPair S 0 = if S = 0 then 2 else 1 := by
  classical
  fin_cases S <;> simp [Condensation.stayMult, branchPair_component]

/-- **The component of `A` is branching**: on the skeleton `branchPair`, the stay of `A` carries two
occurrences of its component. -/
theorem branchPair_isBranchingComponent : Condensation.IsBranchingComponent branchPair 0 := by
  classical
  exact ⟨0, Condensation.mem_component_self _ _, 0, by rw [branchPair_stayMult]; simp⟩

/-- **One stay per rule**: every rule of the skeleton `branchPair` has exactly one stay. -/
theorem branchPair_existsUnique_isStay :
    ∀ S, ∃! p : branchPair.Production S, Condensation.IsStay branchPair S p :=
  fun S => ⟨0, (branchPair_isStay_iff S 0).2 rfl, fun p hp => (branchPair_isStay_iff S p).1 hp⟩

/-- **Equal stay counts, different base probabilities.** On the skeleton `branchPair`, the
derivations `A → ⟨B⟩⟨B⟩, B → ⟨A⟩ → a, B → ⟨A⟩ → a` and
`A → ⟨B⟩⟨B⟩, B → ⟨A⟩ → ⟨B⟩⟨B⟩ → (b, b), B → b` both have three stays and different base
probabilities. -/
theorem branchPair_exists_stayCount_eq_three_prob_ne :
    ∃ τ τ' : branchPair.Derivation 0,
      branchPair.stayCount τ = 3 ∧ branchPair.stayCount τ' = 3 ∧
      τ.prob branchPair.diversityBase.rows ≠ τ'.prob branchPair.diversityBase.rows := by
  classical
  obtain ⟨hE, hO, hT⟩ := branchPair_stayCount
  have hs0 : ∀ {M : Type} [AddCommMonoid M] (g : Fin (branchPair.mult 0 0 0) → M),
      ∑ y, g y = 0 := fun g => Fin.sum_univ_zero g
  have hs1 : ∀ {M : Type} [AddCommMonoid M] (g : Fin (branchPair.mult 0 0 1) → M),
      ∑ y, g y = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ := fun g => Fin.sum_univ_two g
  have hp0 : ∀ g : Fin (branchPair.mult 0 0 0) → ℝ, ∏ y, g y = 1 := fun g => Fin.prod_univ_zero g
  have hp1 : ∀ g : Fin (branchPair.mult 0 0 1) → ℝ,
      ∏ y, g y = g ⟨0, by decide⟩ * g ⟨1, by decide⟩ := fun g => Fin.prod_univ_two g
  refine ⟨branchPairTwo 0, branchPairMixed, by rw [hT, branchPair_stayMult]; simp, ?_, ?_⟩
  · rw [branchPairMixed, stayCount_node, if_pos ((branchPair_isStay_iff 0 0).2 rfl),
      Fintype.sum_sigma, Fin.sum_univ_two, hs0, hs1]
    simp [branchPair_component, hT, branchPair_stayMult, hE]
  · set Q := branchPair.diversityBase.rows
    have hOne : ∀ T, (branchPairOne T).prob Q = Q T 0 * ∏ U, Q U 1 ^ branchPair.mult T 0 U :=
      fun T => by
        rw [branchPairOne, Derivation.prob_node_const]
        simp only [branchPairExit_prob]
    have hOne1 : (branchPairOne 1).prob Q = Q 1 0 * Q 0 1 := by
      rw [hOne]; simp
    have hOne0 : (branchPairOne 0).prob Q = Q 0 0 * Q 1 1 ^ 2 := by
      rw [hOne]; simp
    have hTwo0 : (branchPairTwo 0).prob Q = Q 0 0 * (Q 1 0 * Q 0 1) ^ 2 := by
      rw [branchPairTwo, Derivation.prob_node_const]; simp [hOne1]
    have hTwo1 : (branchPairTwo 1).prob Q = Q 1 0 * (Q 0 0 * Q 1 1 ^ 2) := by
      rw [branchPairTwo, Derivation.prob_node_const]; simp [hOne0]
    have hMix : branchPairMixed.prob Q = Q 0 0 * (Q 1 0 * (Q 0 0 * Q 1 1 ^ 2) * Q 1 1) := by
      rw [branchPairMixed, Derivation.prob_node, Fintype.prod_sigma, Fin.prod_univ_two, hp0,
        hp1]
      simp [hTwo1, branchPairExit_prob]
    rw [hTwo0, hMix]
    obtain ⟨-, -, hx1, hx2, hy1, hy2⟩ := branchPair_solvedCharge
    obtain ⟨h00, h01, h10, h11⟩ := branchPair_prodSolvedCharge
    have hn : ∀ R, (branchPair.n R : ℝ) = 2 := fun R => by simp [Skeleton.n]
    have hr : ∀ R p, Q R p =
        branchPair.diversityBase.solvedCharge R / (2
            * branchPair.diversityBase.prodSolvedCharge R p) :=
      fun R p => by
        simp only [Q, diversityBase_rows, diversityRows_apply, hn]
        change 1 * _ / _ = _
        rw [one_mul]
        rfl
    rw [hr 0 0, hr 0 1, hr 1 0, hr 1 1, h00, h01, h10, h11]
    set x := branchPair.diversityBase.solvedCharge 0
    set y := branchPair.diversityBase.solvedCharge 1
    have key : (1 + x) * y ^ 2 < 2 * x * (1 + 2 * y) := by nlinarith
    intro h
    field_simp at h
    nlinarith [mul_pos (mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < y))
      (mul_pos (by linarith : (0 : ℝ) < 1 + x) (by linarith : (0 : ℝ) < 1 + 2 * y))]

end LevelFairnessWitness

end Skeleton

end PricedGrammars
