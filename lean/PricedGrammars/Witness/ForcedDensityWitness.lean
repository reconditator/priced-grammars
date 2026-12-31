/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Sweep.Ramp.RepeatDensityRatio
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw

/-!
# Witness: a forced law whose density ratio against its base is unbounded

On the grammar `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a` (rules `S = 0`, `A = 1`), take a proper,
strictly positive, subcritical law `P` and the Laps setting with minimum one on the
cyclic component `{A}`, minimum zero on `{S}`, width one everywhere and the switch off. Every entry
into `A` must then take the stay `A → c⟨A⟩` once before it may exit. The forced law
(`Laps.DecoratedSkeleton.forcedLaw`) from `S` gives a derivation either mass zero (an `A`-piece
that exits at once) or `q^{-k}` times its mass under `P`, where `k` is the number of entries into
`A` and `q = P(c⟨A⟩ | A)`. Every `k` is reached by a derivation of positive forced mass, so the
largest density ratio of the forced law against the base law is infinite.

## Main definitions

* `ForcedDensityWitness.skeleton` — the grammar `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a`.
* `ForcedDensityWitness.setting` — minimum one on `{A}`, zero on `{S}`, width one, switch off.
* `ForcedDensityWitness.entryMass` — the entry-window average of the decoration sums of a
  derivation; at `S` it is the forced point mass.
* `ForcedDensityWitness.exitA`, `ForcedDensityWitness.stayExitA`, `ForcedDensityWitness.spine` —
  the derivations `a`, `c a` from `A`, and the derivation from `S` with `k` entries into `A`, each
  `A`-piece `c a`.

## Main results

* `ForcedDensityWitness.cycComponents_eq` — the cyclic components are `{S}` and `{A}`.
* `ForcedDensityWitness.entryMass_eq` — for a proper `P` with `P(c⟨A⟩ | A) > 0`: every
  derivation has entry mass `0` or `q^{-k}` times its likelihood, `k` its entries into `A`.
* `ForcedDensityWitness.forcedLaw_densityRatio` — for a proper, strictly positive, subcritical
  `P`: the cyclic components; the forced point mass of every derivation from `S` is `0` or `q^{-k}`
  times its base point mass; every `k` is the entry count of a derivation of positive forced
  mass; and `RepeatPenalty.maxDensityRatio` of the forced law against the base law is `⊤`.

## Modeling decisions

* **The grammar is a literal.** The rules are `Fin 2` with `S = 0`, `A = 1`; each rule has two
  productions, `0` (the one with references) and `1` (the terminal one); terminals are not
  modelled. Charges play no part (the cost field is zero).
* **The base and the forced law are the objects.** The base point masses are those of
  `Skeleton.derivationMeasure`, the forced ones those of `Laps.DecoratedSkeleton.forcedLaw`;
  both are read off the rows of `P`, which is an argument. Nothing here edits a row or a law.
* **Entries** are counted by `Skeleton.entryCount {A} A`: the `A`-children of `S`-nodes. At a
  node whose rule lies outside the set, the entries are the sum of the children's entries; that
  general lemma is another module's (`Skeleton.entryCount_node_of_not_mem` of
  `DiversityPricing`).

## Scope

This is a single witness grammar at a single setting. It shows that a forced law need not have a
bounded density ratio against its base; it says nothing about the discovery exponent of a forced
law, and nothing about other grammars or settings.

## Tags

forced law, decorated skeleton, density ratio, entry count, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace ForcedDensityWitness

open Skeleton Condensation Laps

/-- **The witness grammar** `S → ⟨S⟩⟨A⟩ | b`, `A → c⟨A⟩ | a`: rules `S = 0`, `A = 1`, productions
`0` (with references) and `1` (terminal) at each rule. -/
abbrev skeleton : Skeleton (Fin 2) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p.val = 0 ∧ (R = 0 ∨ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The witness setting**: minimum one on every cyclic component containing `A`, zero otherwise;
width one everywhere; switch off. -/
abbrev setting : DecoratedSkeleton skeleton :=
  ⟨fun C => if (1 : Fin 2) ∈ C.1 then 1 else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

theorem refs_one {U : Fin 2} (h : Refs skeleton 1 U) : U = 1 := by
  obtain ⟨p, hp⟩ := h
  by_contra hU
  exact hp (by simp [hU])

theorem reach_one {U : Fin 2} (h : Condensation.ReachByStep skeleton 1 U) : U = 1 := by
  induction h with
  | single h => exact refs_one h
  | tail _ h ih => subst ih; exact refs_one h

theorem refs_self (R : Fin 2) : Refs skeleton R R := ⟨0, by fin_cases R <;> simp⟩

theorem component_one : component skeleton 1 = {1} :=
  Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun _ hS =>
    ((mem_component_iff _ _ _).1 hS).elim id fun h => reach_one h.1⟩

theorem component_zero : component skeleton 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | h
  · exact h
  · fin_cases S
    · rfl
    · exact absurd (reach_one h.2) (by decide : ¬ (0 : Fin 2) = 1)

theorem not_isAcyclicComponent (R : Fin 2) : ¬ IsAcyclicComponent skeleton R := fun h => h.2
    (refs_self R)

/-- **The cyclic components of the witness grammar are `{S}` and `{A}`.** -/
theorem cycComponents_eq : cycComponents skeleton = {{0}, {1}} := by
  ext C
  rw [mem_cycComponents, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    fin_cases R
    · exact Or.inl component_zero
    · exact Or.inr component_one
  · rintro (rfl | rfl)
    · exact ⟨0, not_isAcyclicComponent 0, component_zero⟩
    · exact ⟨1, not_isAcyclicComponent 1, component_one⟩

theorem isCyclicExitRule_one : IsCyclicExitRule skeleton 1 :=
  ⟨not_isAcyclicComponent 1, ⟨1, fun ⟨S, _, hS⟩ => hS (by simp)⟩⟩

theorem bound_eq : setting.bound = 1 := by
  refine le_antisymm (Finset.sup_le fun C _ => ?_) ?_
  · change (if (1 : Fin 2) ∈ C.1 then 1 else 0) + 1 - 1 ≤ 1
    split_ifs <;> omega
  · have h1 : ({1} : Finset (Fin 2)) ∈ cycComponents skeleton := by
      rw [cycComponents_eq]; simp
    refine le_trans ?_ (Finset.le_sup (f := fun C : skeleton.CycComponent =>
      setting.minimum C + setting.width C - 1) (Finset.mem_univ ⟨{1}, h1⟩))
    simp

theorem entryMin_zero : setting.entryMin 0 = 0 := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg (not_isAcyclicComponent 0)]
  simp [cycComponentOf, component_zero]

theorem entryMin_one : setting.entryMin 1 = 1 := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg (not_isAcyclicComponent 1)]
  simp [cycComponentOf, component_one]

theorem isStay_one_iff (q : skeleton.Production 1) : IsStay skeleton 1 q ↔ q = 0 := by
  rw [IsStay, component_one]
  fin_cases q <;> simp

theorem stayRow_one {P : skeleton.ProdFun} (hP0 : 0 < P 1 0) (q : skeleton.Production 1) :
    stayRow skeleton P 1 q = if q = 0 then 1 else 0 := by
  classical
  have hf : (Finset.univ.filter fun q => IsStay skeleton 1 q) = {0} := by
    ext q; simp [isStay_one_iff]
  unfold stayRow
  rw [hf]
  split_ifs with hq
  · subst hq
    simp [keepRow, hP0.ne']
  · exact keepRow_of_not_mem (by simpa using hq)

theorem target_one (v : setting.Label) : setting.target 1 v = (v.1 : ℕ) - 1 := by
  unfold DecoratedSkeleton.target
  rw [if_pos isCyclicExitRule_one.2]

variable {P : skeleton.ProdFun}

/-- The entry-window average of the decoration sums of a derivation of the witness grammar, at the
witness setting under `P`: at the start rule this is the forced point mass. -/
def entryMass (P : skeleton.ProdFun) {R : Fin 2} (τ : skeleton.Derivation R) : ℝ :=
  ∑ w, setting.entryFactor R w * setting.decorationMass P τ w

/-- Below a spent copy of `A` the decoration sum is the likelihood under `P`. Here `P` is a proper
law on the witness grammar, at the witness setting. -/
theorem decorationMass_spent_one (hPp : skeleton.IsProperLaw P) {U : Fin 2} (hU : U = 1)
    (t : skeleton.Derivation U) :
    setting.decorationMass P t ((0 : Fin (setting.bound + 1)), false) = t.prob P := by
  subst hU
  refine DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent hPp t fun S U hS hSU hU => ?_
  have hS1 : S = 1 := (Relation.reflTransGen_iff_eq_or_transGen.1 hS).elim id reach_one
  subst hS1
  exact absurd (by rw [component_one, refs_one hSU]; simp) hU

/-- At `S` the entry mass of a node is the row times the children's entry masses. Here `P` is a
proper law on the witness grammar. -/
theorem entryMass_zero_node (hPp : skeleton.IsProperLaw P) (p : skeleton.Production 0)
    (ch : ∀ S, Fin (skeleton.mult 0 p S) → skeleton.Derivation S) :
    entryMass P (Derivation.node p ch) =
      P 0 p * ∏ o : Σ S, Fin (skeleton.mult 0 p S), entryMass P (ch o.1 o.2) := by
  unfold entryMass
  simp only [DecoratedSkeleton.entryFactor, entryMin_zero,
    DecoratedSkeleton.entryWidth_eq_one (σ := setting) fun _ => rfl]
  rw [DecoratedSkeleton.sum_labelWindow_one_mul (by omega),
    DecoratedSkeleton.decorationMass_node_of_spent hPp (Or.inl ⟨not_isAcyclicComponent 0, rfl⟩)]
  refine congrArg _ (Finset.prod_congr rfl fun o _ => Finset.sum_congr rfl fun w _ => ?_)
  congr 1
  by_cases h : o.1 ∈ component skeleton 0 ∧ ¬ IsAcyclicComponent skeleton 0
  · have h0 : o.1 = 0 := by rw [component_zero] at h; simpa using h.1
    rw [if_pos h, h0, entryMin_zero, DecoratedSkeleton.labelWindow_false_zero_one]
  · rw [if_neg h]
    simp only [DecoratedSkeleton.entryFactor, DecoratedSkeleton.entryWidth_eq_one (σ := setting)
        fun _ => rfl]

/-- At `A`, entered with count one, a node must take the stay; below it the likelihood of `P`
applies. Here `P` is a proper law on the witness grammar with `P 1 0 > 0`, the probability of its
stay at `A`. -/
theorem entryMass_one_node (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0) (p : skeleton.Production
    1)
    (ch : ∀ S, Fin (skeleton.mult 1 p S) → skeleton.Derivation S) :
    entryMass P (Derivation.node p ch) =
      (if p = 0 then 1 else 0) * ∏ o : Σ S, Fin (skeleton.mult 1 p S), (ch o.1 o.2).prob P := by
  have ha : 1 < setting.bound + 1 := by rw [bound_eq]; omega
  have hC : ({1} : Finset (Fin 2)) ∈ cycComponents skeleton := by rw [cycComponents_eq]; simp
  unfold entryMass
  simp only [DecoratedSkeleton.entryFactor, entryMin_one,
    DecoratedSkeleton.entryWidth_eq_one (σ := setting) fun _ => rfl]
  rw [DecoratedSkeleton.sum_labelWindow_one_mul ha,
    DecoratedSkeleton.decorationMass_node_of_labelFactor_eq _ p ch
      (fun o w => if o.1 ∈ ({1} : Finset (Fin 2)) then
        labelWindow false (setting.target 1 (⟨1, ha⟩, false)) 1 w else setting.entryFactor o.1 w)
      (DecoratedSkeleton.labelFactor_eq_prod_of_inComponentChildren_le_one (σ := setting) hC
        (Finset.mem_singleton_self 1) _ p (by fin_cases p <;> simp [inComponentChildren])),
    DecoratedSkeleton.keepRow_keptSet_of_isCyclicExitRule isCyclicExitRule_one (by simp) p,
        stayRow_one hP0]
  refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
  have ho : o.1 = 1 := by
    by_contra h
    have := o.2.2
    simp [h] at this
  have hmem : o.1 ∈ ({1} : Finset (Fin 2)) := by simp [ho]
  simp only [hmem, if_true, target_one, Nat.sub_self]
  rw [DecoratedSkeleton.sum_labelWindow_one_mul (by omega)]
  exact decorationMass_spent_one hPp ho _

theorem fst_eq_one_of_mem_uses : ∀ {R : Fin 2} (τ : skeleton.Derivation R), R = 1 →
    ∀ u ∈ τ.uses, u.1 = 1
  | R, .node p ch, hR, u, hu => by
    rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum] at hu
    rcases hu with rfl | ⟨o, -, ho⟩
    · exact hR
    · refine fst_eq_one_of_mem_uses (ch o.1 o.2) ?_ u ho
      by_contra h
      have := o.2.2
      subst hR
      simp [h] at this

theorem entryCount_one (τ : skeleton.Derivation 1) : skeleton.entryCount {1} 1 τ = 1 := by
  rw [entryCount_eq, if_pos (Finset.mem_singleton_self 1), if_pos rfl,
    Multiset.filter_eq_nil.2 fun u hu => by simp [fst_eq_one_of_mem_uses τ rfl u hu]]
  simp

/-- **The entry mass of every derivation**: `0`, or `q^{-k}` times its likelihood, `k` its entries
into `A`. Here `P` is proper and `q`, the probability `P 1 0`, is positive. -/
theorem entryMass_eq (hPp : skeleton.IsProperLaw P) (hP0 : 0 < P 1 0) {R : Fin 2}
    (τ : skeleton.Derivation R) : entryMass P τ = 0 ∨
      entryMass P τ = (P 1 0)⁻¹ ^ skeleton.entryCount {1} 1 τ * τ.prob P := by
  induction τ with
  | @node R p ch ih =>
    have hR : R = 0 ∨ R = 1 := by fin_cases R <;> simp
    rcases hR with rfl | rfl
    · rw [entryMass_zero_node hPp, entryCount_node_of_not_mem (Finset.mem_singleton_self 1)
        (by simp), Derivation.prob_node]
      by_cases h0 : ∃ o : Σ S, Fin (skeleton.mult 0 p S), entryMass P (ch o.1 o.2) = 0
      · obtain ⟨o, ho⟩ := h0
        exact Or.inl (by rw [Finset.prod_eq_zero (Finset.mem_univ o) ho, mul_zero])
      · simp only [not_exists] at h0
        refine Or.inr ?_
        have hprod : ∏ o : Σ S, Fin (skeleton.mult 0 p S), entryMass P (ch o.1 o.2) =
            ∏ o : Σ S, Fin (skeleton.mult 0 p S),
              (P 1 0)⁻¹ ^ skeleton.entryCount {1} 1 (ch o.1 o.2) * (ch o.1 o.2).prob P :=
          Finset.prod_congr rfl fun o _ => (ih o.1 o.2).resolve_left (h0 o)
        rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]
    · rw [entryMass_one_node hPp hP0, entryCount_one, Derivation.prob_node]
      split_ifs with hp
      · subst hp
        refine Or.inr ?_
        rw [pow_one, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
      · exact Or.inl (zero_mul _)

/-- The derivation `A → a` of the witness grammar. -/
def exitA : skeleton.Derivation 1 :=
  .node 1 fun _ i => absurd i.2 (by simp)

/-- The derivation `A → c⟨A⟩`, `A → a`: one stay, then the exit, in the witness grammar. -/
def stayExitA : skeleton.Derivation 1 :=
  .node 0 fun S i => if h : S = 1 then h ▸ exitA else absurd i.2 (by simp [h])

/-- The derivation from `S` with `k` stays `S → ⟨S⟩⟨A⟩`, each `A`-piece `c a`, then `S → b`, in the
witness grammar. -/
def spine : ℕ → skeleton.Derivation 0
  | 0 => .node 1 fun _ i => absurd i.2 (by simp)
  | k + 1 => .node 0 fun S _ =>
      if h : S = 0 then h ▸ spine k else (Fin.eq_one_of_ne_zero S h) ▸ stayExitA

theorem entryCount_spine (k : ℕ) : skeleton.entryCount {1} 1 (spine k) = k := by
  induction k with
  | zero =>
    rw [spine, entryCount_node_of_not_mem (Finset.mem_singleton_self 1) (by simp)]
    exact Finset.sum_eq_zero fun o _ => absurd o.2.2 (by simp)
  | succ k ih =>
    rw [spine, entryCount_node_of_not_mem (Finset.mem_singleton_self 1) (by simp),
      Fintype.sum_sigma, Fin.sum_univ_two]
    simp [ih, entryCount_one]

theorem entryMass_stayExitA_pos (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P) :
    0 < entryMass P stayExitA := by
  rw [stayExitA, entryMass_one_node hPp (hPpos 1 0), if_pos rfl, one_mul]
  exact Finset.prod_pos fun o _ => Derivation.prob_pos_of_useCount fun T p _ => hPpos T p

theorem entryMass_spine_pos (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (k : ℕ) : 0 < entryMass P (spine k) := by
  induction k with
  | zero =>
    rw [spine, entryMass_zero_node hPp]
    exact mul_pos (hPpos 0 1) (Finset.prod_pos fun o _ => absurd o.2.2 (by simp))
  | succ k ih =>
    rw [spine, entryMass_zero_node hPp, Fintype.prod_sigma, Fin.prod_univ_two]
    simpa using mul_pos (hPpos 0 0) (mul_pos ih (entryMass_stayExitA_pos hPp hPpos))

/-- **A forced law with an unbounded density ratio.** For a proper, strictly positive, subcritical
law `P` on the witness grammar, with `q = P(c⟨A⟩ | A)`: the cyclic components are `{S}` and `{A}`;
the forced law of the witness setting from `S` gives every derivation either mass `0` or `q^{-k}`
times its base mass, `k` its entries into `A`; every `k` is the entry count of a derivation of
positive forced mass; and the largest density ratio of the forced law against the base law is `⊤`.
-/
theorem forcedLaw_densityRatio (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P) :
    cycComponents skeleton = {{0}, {1}} ∧
    (∀ τ : skeleton.Derivation 0, setting.forcedLaw P hPp 0 {τ} = 0 ∨
      setting.forcedLaw P hPp 0 {τ} =
        ENNReal.ofReal ((P 1 0)⁻¹ ^ skeleton.entryCount {1} 1 τ) *
          skeleton.derivationMeasure P hPp 0 {τ}) ∧
    (∀ k : ℕ, ∃ τ : skeleton.Derivation 0, skeleton.entryCount {1} 1 τ = k ∧
      setting.forcedLaw P hPp 0 {τ} ≠ 0) ∧
    RepeatPenalty.maxDensityRatio (setting.forcedLaw P hPp 0)
      (skeleton.derivationMeasure P hPp 0) = ⊤ := by
  have hq : 0 < P 1 0 := hPpos 1 0
  have hq1 : P 1 0 < 1 := by
    have h := hPp.2 1
    rw [Fin.sum_univ_two] at h
    linarith [hPpos 1 1]
  have hc : ∀ k : ℕ, 0 ≤ (P 1 0)⁻¹ ^ k := fun k => pow_nonneg (inv_nonneg.2 hq.le) k
  have hforced : ∀ τ : skeleton.Derivation 0,
      setting.forcedLaw P hPp 0 {τ} = ENNReal.ofReal (entryMass P τ) := fun τ =>
    (DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hPsub
      (not_isAcyclicComponent 0) τ).symm
  have hbase : ∀ τ : skeleton.Derivation 0,
      skeleton.derivationMeasure P hPp 0 {τ} = ENNReal.ofReal (τ.prob P) := fun τ =>
    RootConditioning.derivationMeasure_singleton _ hPp hPsub τ
  have hprob : ∀ τ : skeleton.Derivation 0, 0 < τ.prob P := fun τ =>
    Derivation.prob_pos_of_useCount fun T p _ => hPpos T p
  refine ⟨cycComponents_eq, fun τ => ?_, fun k => ⟨spine k, entryCount_spine k, ?_⟩, ?_⟩
  · rcases entryMass_eq hPp hq τ with h | h
    · exact Or.inl (by rw [hforced, h, ENNReal.ofReal_zero])
    · exact Or.inr (by rw [hforced, h, hbase, ENNReal.ofReal_mul (hc _)])
  · rw [hforced]
    exact (ENNReal.ofReal_pos.2 (entryMass_spine_pos hPp hPpos k)).ne'
  · have hk : ∀ k : ℕ, ENNReal.ofReal ((P 1 0)⁻¹ ^ k) ≤ RepeatPenalty.maxDensityRatio
        (setting.forcedLaw P hPp 0) (skeleton.derivationMeasure P hPp 0) := by
      intro k
      have hE := (entryMass_eq hPp hq (spine k)).resolve_left
        (entryMass_spine_pos hPp hPpos k).ne'
      rw [entryCount_spine] at hE
      have h0 : ENNReal.ofReal ((spine k).prob P) ≠ 0 := (ENNReal.ofReal_pos.2 (hprob _)).ne'
      have hle := RepeatPenalty.measure_singleton_le_maxDensityRatio_mul
        (setting.forcedLaw P hPp 0) (skeleton.derivationMeasure P hPp 0) (τ := spine k)
        (by rw [hbase]; exact h0) (by rw [hbase]; exact ENNReal.ofReal_ne_top)
      rw [hforced, hE, hbase, ENNReal.ofReal_mul (hc _)] at hle
      exact (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).1 hle
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (r : ℝ) (one_lt_inv₀ hq |>.2 hq1)
    calc (r : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal ((P 1 0)⁻¹ ^ k) := ENNReal.ofReal_le_ofReal hk'.le
      _ ≤ _ := hk k

end ForcedDensityWitness

end PricedGrammars
