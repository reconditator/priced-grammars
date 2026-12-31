/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic

/-!
# The largest subtree mass of a cyclic component; the forced-stay factor of a no-choice component

Fix a grammar `G`, a cyclic component `C` (`Condensation.cycComponents`) and a proper law `P`.

* Under a strictly positive `P`, every derivation from a rule of `C` has probability at most a
  number `c < 1` fixed by `C`: so the largest subtree mass `Laps.largestSubtreeMass` of `C`
  is below one. A derivation that keeps applying productions of probability one stays inside `C`
  by stays, and must at some point choose a production of probability below one, because a rule of
  a cyclic component with a single production of positive probability has that production as its
  stay, and the derivation is finite.
* On a no-choice component (`Laps.IsNoChoice`: every rule of `C` has exactly one stay, with
  exactly one in-component child) of a productive grammar every segment (`Laps.Segment`: a stay at
  an exit rule and the walk from its continuation down to the next exit rule) has mass one,
  whatever the value of a side reference, and a segment exists: the forced-stay factor
  `Laps.forcedStayFactor`, the supremum of the segment masses, is one.

## Main results

* `Laps.exists_lt_one_forall_prob_le` — for a proper, strictly positive law and a cyclic
  component `C`: some `c < 1` bounds the probability of every derivation from every rule of `C`.
* `Laps.largestSubtreeMass_nonneg` — for a nonnegative law.
* `Laps.largestSubtreeMass_lt_one` — for a proper, strictly positive law and a cyclic
  component.
* `Laps.ExitRuleWalk.nonempty_of_isProductive` — from a productive rule of a cyclic component an
  exit-rule walk (a walk down the exit-free rules of the component to an exit rule, a rule of the
  component that offers an exit) exists; `Laps.ExitRuleWalk.exists_isCyclicExitRule` — an exit-rule
  walk ends at an exit rule.
* `Laps.nonempty_segment` — a cyclic component of a productive grammar has a segment.
* `Laps.forcedStayFactor_eq_one_of_isNoChoice` — for a proper law, a productive grammar and a
  no-choice cyclic component: the forced-stay factor is one at every value `c`.
* `Laps.prob_le_largestExitRuleWalkMass_mul` — for a proper law and a cyclic component `C`: a
  derivation from a rule `S` of `C` has probability at most the largest exit-rule-walk mass from `S`
  (side references priced at the largest subtree mass) times the largest subtree mass.
* `Laps.inComponentChildren_le_one_of_isNoChoice` — in a no-choice cyclic component every
  production has at most one in-component child occurrence; `Laps.isStay_of_mult_ne_zero` —
  in a cyclic component a production with an in-component child is a stay.
* `Laps.DecoratedSkeleton.labelFactor_eq_prod_of_inComponentChildren_le_one` — at a rule of a cyclic
  component, the label factor of a production with at most one in-component child occurrence is a
  product over its child occurrences.
* `Laps.DecoratedSkeleton.entryMin_of_mem` — a rule of a cyclic component enters with the
  component's minimum; `Laps.DecoratedSkeleton.entries_spent_of_mem` — with width one everywhere and
  minimum `0` off `C`, every entry met below a rule of `C` has the window `{0}`.

## Modeling decisions

* The bound `c` of `exists_lt_one_forall_prob_le` is a common bound of the production
  probabilities that are below one (finitely many), not the supremum itself; the supremum is then
  below one (`largestSubtreeMass_lt_one`).
* Positivity of the law is used only to make a production of probability one the only production
  of its rule.
* For the forced-stay factor, productivity is what supplies an exit rule in the component and an
  exit-rule walk from every rule of it; the law plays no role in the existence of a segment.

## Scope

The bound `c < 1` is not explicit and is not claimed to be the largest subtree mass. Strict
positivity is a hypothesis of the bound and is not dropped: on `A → ⟨B⟩ | x`, `B → ⟨A⟩ | y` with
`P(⟨B⟩ | A) = P(y | B) = 1`, the derivation `A → ⟨B⟩ → y` has probability one (an example, not
formalised here). The forced-stay factor is computed only on no-choice components; nothing here
bounds a forced law.

## Tags

cyclic component, largest subtree mass, forced-stay factor, no-choice component, exit-rule walk,
exit rule
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace PricedGrammars

namespace Laps

open Skeleton Condensation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A rule of a cyclic component has a component that is not acyclic, equal to the cyclic
component. -/
theorem component_eq_and_not_isAcyclicComponent {C : Finset V} (hC : C ∈ cycComponents G) {S : V}
    (hS : S ∈ C) : component G S = C ∧ ¬ IsAcyclicComponent G S := by
  obtain ⟨R, hR, rfl⟩ := (mem_cycComponents G C).1 hC
  have hcomp : component G S = component G R := component_eq_of_mem G hS
  refine ⟨hcomp, fun h => hR ?_⟩
  have hRS : R = S := by
    have := mem_component_self G R
    rw [← hcomp, h.1, Finset.mem_singleton] at this
    exact this
  exact hRS ▸ h

/-- **A uniform bound below one on the derivations from a cyclic component**: for a proper, strictly
positive law, some `c < 1` bounds the probability of every derivation from every rule of a cyclic
component. -/
theorem exists_lt_one_forall_prob_le {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {C : Finset V} (hC : C ∈ cycComponents G) :
    ∃ c : ℝ, c < 1 ∧ ∀ R ∈ C, ∀ τ : G.Derivation R, τ.prob P ≤ c := by
  classical
  obtain ⟨θ, hθ1, hθ, -⟩ := exists_bound_of_lt_one
    (fun e : Σ S : V, G.Production S => P e.1 e.2) (fun e : Σ S : V, G.Production S => P e.1 e.2)
  refine ⟨θ, hθ1, fun R hR τ => ?_⟩
  induction τ with
  | @node R p ch ih =>
    have hprod0 : ∀ c : Σ S, Fin (G.mult R p S), 0 ≤ (ch c.1 c.2).prob P :=
      fun c => Derivation.prob_nonneg hPp.1 _
    have hprod1 : ∀ c : Σ S, Fin (G.mult R p S), (ch c.1 c.2).prob P ≤ 1 :=
      fun c => EntropyLedger.prob_le_one hPp _
    rw [Derivation.prob_node]
    rcases (PoweredComponent.apply_le_one hPp p).lt_or_eq with hlt | heq
    · have hle : ∏ c : Σ S, Fin (G.mult R p S), (ch c.1 c.2).prob P ≤ 1 :=
        Finset.prod_le_one (fun c _ => hprod0 c) (fun c _ => hprod1 c)
      exact (mul_le_of_le_one_right (hPp.1 R p) hle).trans (hθ ⟨R, p⟩ hlt)
    · -- `p` is the only production of `R`, hence its stay
      have honly : ∀ q : G.Production R, q = p := by
        intro q
        by_contra hq
        have hsum := hPp.2 R
        have hpair : P R q + P R p ≤ ∑ r, P R r := by
          rw [← Finset.sum_pair hq]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun r _ _ => hPp.1 R r
        have := hPpos R q
        linarith
      obtain ⟨q, j, hj, hqj⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hR
      obtain rfl := honly q
      set c₀ : Σ S, Fin (G.mult R q S) := ⟨j, ⟨0, Nat.pos_of_ne_zero hqj⟩⟩
      rw [heq, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      refine (mul_le_of_le_one_right (hprod0 c₀) ?_).trans (ih j _ hj)
      exact Finset.prod_le_one (fun c _ => hprod0 c) (fun c _ => hprod1 c)

omit [DecidableEq V] in
/-- **The largest subtree mass is nonnegative**, at every set of rules, for a law with nonnegative
probabilities. -/
theorem largestSubtreeMass_nonneg {P : G.ProdFun} (hP : ∀ R (p : G.Production R), 0 ≤ P R p)
    (C : Finset V) : 0 ≤ largestSubtreeMass G P C :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun τ => Derivation.prob_nonneg hP τ

/-- **The largest subtree mass of a cyclic component is below one**, for a proper, strictly positive
law. -/
theorem largestSubtreeMass_lt_one {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) {C : Finset V} (hC : C ∈ cycComponents G) :
    largestSubtreeMass G P C < 1 := by
  obtain ⟨c, hc1, hc⟩ := exists_lt_one_forall_prob_le hPp hPpos hC
  refine lt_of_le_of_lt (Real.iSup_le (fun R => Real.iSup_le
    (fun τ => (hc R R.2 τ).trans (le_max_left c 0)) (le_max_right c 0)) (le_max_right c 0)) ?_
  exact max_lt hc1 zero_lt_one

namespace ExitRuleWalk

variable {C : Finset V}

/-- An exit-rule walk in a set `C` of rules ends at an exit rule of `C`. -/
theorem exists_isCyclicExitRule : ∀ {S : V}, ExitRuleWalk G C S → ∃ g ∈ C, IsCyclicExitRule G g
  | _, .arrive hS hg => ⟨_, hS, hg⟩
  | _, .step _ _ _ _ w => exists_isCyclicExitRule w

/-- **From a productive rule of a cyclic component an exit-rule walk exists.** -/
theorem nonempty_of_isProductive (hC : C ∈ cycComponents G) {S : V} (hS : G.IsProductive S)
    (hSC : S ∈ C) : Nonempty (ExitRuleWalk G C S) := by
  induction hS with
  | @step S p _ ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hSC
    by_cases hg : HasExit G S
    · exact ⟨.arrive hSC ⟨hnac, hg⟩⟩
    · have hstay : IsStay G S p := by
        by_contra hp
        exact hg ⟨p, hp⟩
      obtain ⟨T, hT, hpT⟩ := hstay
      rw [hcomp] at hT
      obtain ⟨w⟩ := ih T hpT hT
      exact ⟨.step hSC ⟨hnac, hg⟩ p hpT w⟩

end ExitRuleWalk

/-- **A cyclic component of a productive grammar has a segment.** -/
theorem nonempty_segment (hG : G.Productive) {C : Finset V} (hC : C ∈ cycComponents G) :
    Nonempty (Segment G C) := by
  obtain ⟨R, -, rfl⟩ := (mem_cycComponents G C).1 hC
  obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (hG R) (mem_component_self G R)
  obtain ⟨g, hg, hexitRule⟩ := w.exists_isCyclicExitRule
  obtain ⟨p, j, hj, hpj⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hg
  obtain ⟨w'⟩ := ExitRuleWalk.nonempty_of_isProductive hC (hG j) hj
  exact ⟨⟨g, hg, hexitRule, p, j, hpj, w'⟩⟩

/-- On a no-choice cyclic component an exit-rule walk is not lossy, for a proper law. -/
theorem ExitRuleWalk.not_isLossy_of_isNoChoice {P : G.ProdFun} (hP : G.IsProperLaw P)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) :
    ∀ {S : V} (w : ExitRuleWalk G C S), ¬ w.IsLossy P
  | _, .arrive _ _ => id
  | S, .step hS hf q _ w => by
      have hall : ∀ r : G.Production S, IsStay G S r := fun r => by
        by_contra hr
        exact hf.2 ⟨r, hr⟩
      have huniq : ∀ {a b : G.Production S}, IsStay G S a → IsStay G S b → a = b :=
        fun ha hb => (hnc S hS).1.unique ha hb
      have hq1 : P S q = 1 := by
        have hsum := hP.2 S
        rw [Finset.sum_eq_single q (fun r _ hr => absurd (huniq (hall r) (hall q)) hr)
          (fun h => absurd (Finset.mem_univ q) h)] at hsum
        exact hsum
      have hk : inComponentChildren G C S q = 1 := (hnc S hS).2 q (hall q)
      simp only [IsLossy, hq1, hk, lt_irrefl, false_or]
      exact not_isLossy_of_isNoChoice hP hC hnc w

/-- On a no-choice cyclic component every segment has mass one, for a proper law and at every value
`c` of a side reference. -/
theorem Segment.mass_eq_one_of_isNoChoice {P : G.ProdFun} (hP : G.IsProperLaw P)
    {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) (s : Segment G C) (c : ℝ) :
    s.mass P c = 1 := by
  classical
  refine s.mass_eq_one_of_not_isLossy hP ?_
  have hstay := s.isStay hC
  have huniq : ∀ {a b : G.Production s.exitRule}, IsStay G s.exitRule a → IsStay G s.exitRule b → a
      = b :=
    fun ha hb => (hnc s.exitRule s.exitRule_mem).1.unique ha hb
  have hset : (Finset.univ.filter fun q => IsStay G s.exitRule q) = {s.stay} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hq => huniq hq hstay, fun h => h ▸ hstay⟩
  have hrow : stayRow G P s.exitRule s.stay = 1 := by
    have := sum_keepRow (P s.exitRule) (A := Finset.univ.filter fun q => IsStay G s.exitRule q)
      ⟨s.stay, by rw [hset]; exact Finset.mem_singleton_self _⟩
    rw [Finset.sum_eq_single s.stay (fun q _ hq => keepRow_of_not_mem
      (by rw [hset, Finset.mem_singleton]; exact hq)) (fun h => absurd (Finset.mem_univ _) h)]
      at this
    unfold stayRow
    convert this
  have hk : inComponentChildren G C s.exitRule s.stay = 1 := (hnc s.exitRule s.exitRule_mem).2 _
      hstay
  simp only [Segment.IsLossy, hrow, hk, lt_irrefl, false_or]
  exact ExitRuleWalk.not_isLossy_of_isNoChoice hP hC hnc s.walk

/-- **No choice, forced-stay factor one**: on a no-choice cyclic component of a productive grammar
and for a proper law, the forced-stay factor is one at every value `c` of a side reference. -/
theorem forcedStayFactor_eq_one_of_isNoChoice (hG : G.Productive) {P : G.ProdFun}
    (hP : G.IsProperLaw P) {C : Finset V} (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C)
    (c : ℝ) : forcedStayFactor G C P c = 1 := by
  have := nonempty_segment hG hC
  unfold forcedStayFactor
  simp only [Segment.mass_eq_one_of_isNoChoice hP hC hnc, ciSup_const]

open MeasureTheory PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingAnnotation in
open scoped ENNReal in
/-- **A derivation from a rule of a cyclic component weighs at most the largest exit-rule-walk mass
times the largest subtree mass**: the walk down the exit-free rules to the first exit rule, times
the subtree there. Here `P` is proper. -/
theorem prob_le_largestExitRuleWalkMass_mul {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {P : G.ProdFun} (hP :
        G.IsProperLaw P)
    {S : V} (τ : G.Derivation S) (hS : S ∈ C) :
    PricedGrammars.Skeleton.Derivation.prob P τ ≤
    PricedGrammars.Laps.largestExitRuleWalkMass G C P
    (PricedGrammars.Laps.largestSubtreeMass G P C) S *
    PricedGrammars.Laps.largestSubtreeMass G P C := by
  have hc0 := largestSubtreeMass_nonneg hP.1 C
  have hc1 := largestSubtreeMass_le_one hP C
  induction τ with
  | @node S p ch ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
    by_cases hg : HasExit G S
    · exact (prob_le_largestSubtreeMass hP hS _).trans
        (le_mul_of_one_le_left hc0 (one_le_largestExitRuleWalkMass hP hc0 hc1 hS ⟨hnac, hg⟩))
    · have hstay : IsStay G S p := by
        by_contra h
        exact hg ⟨p, h⟩
      obtain ⟨T, hT, hpT⟩ := hstay
      rw [hcomp] at hT
      set c := largestSubtreeMass G P C
      set o₀ : Σ U, Fin (G.mult S p U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hpT⟩⟩
      rw [Derivation.prob_node]
      calc P S p * ∏ o : Σ U, Fin (G.mult S p U), (ch o.1 o.2).prob P
          ≤ P S p * ((ch o₀.1 o₀.2).prob P * c ^ (inComponentChildren G C S p - 1)) :=
            mul_le_mul_of_nonneg_left (prod_le_mul_pow_inComponentChildren _
              (fun o => Derivation.prob_nonneg hP.1 _) (o₀ := o₀) hT
              (fun o _ ho => prob_le_largestSubtreeMass hP ho _)
              (fun o _ => EntropyLedger.prob_le_one hP _)) (hP.1 S p)
        _ ≤ P S p * ((largestExitRuleWalkMass G C P c T * c) *
              c ^ (inComponentChildren G C S p - 1)) := by
            gcongr
            · exact hP.1 S p
            · exact ih T o₀.2 hT
        _ = P S p * c ^ (inComponentChildren G C S p - 1) * largestExitRuleWalkMass G C P c T * c
            := by
            ring
        _ ≤ largestExitRuleWalkMass G C P c S * c :=
            mul_le_mul_of_nonneg_right (mul_largestExitRuleWalkMass_le_of_isExitFree hP hc0 hc1 hS
              ⟨hnac, hg⟩ p hpT) hc0

open MeasureTheory PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingAnnotation in
open scoped ENNReal in
/-- In a decorated skeleton, a rule of a cyclic component enters with the component's minimum. -/
theorem DecoratedSkeleton.entryMin_of_mem {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {m : ℕ}
    (hmin : σ.minimum (Subtype.mk C hC) = m) {U : V} (hU : U ∈ C) : σ.entryMin U = m := by
  obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hU
  unfold entryMin
  rw [dif_neg hnac]
  have h : cycComponentOf G hnac = ⟨C, hC⟩ := Subtype.ext hcomp
  rw [h, hmin]

open MeasureTheory PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingAnnotation PricedGrammars.DerivationNodes in
open scoped ENNReal in
/-- A production of a rule of a no-choice cyclic component has at most one in-component child
occurrence. -/
theorem inComponentChildren_le_one_of_isNoChoice {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G)
    (hnc : PricedGrammars.Laps.IsNoChoice G C) {S : V} (hS : S ∈ C)
    (p : G.Production S) :
    PricedGrammars.Laps.inComponentChildren G C S p ≤ (1 : ℕ) := by
  by_cases hp : IsStay G S p
  · exact ((hnc S hS).2 p hp).le
  · have hcomp := (component_eq_and_not_isAcyclicComponent hC hS).1
    refine le_of_eq_of_le (Finset.sum_eq_zero fun U hU => ?_) zero_le_one
    by_contra h
    exact hp ⟨U, hcomp ▸ hU, h⟩

open MeasureTheory PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingAnnotation PricedGrammars.DerivationNodes in
open scoped ENNReal in
/-- At a rule of a cyclic component, a production with an in-component child is a stay. -/
theorem isStay_of_mult_ne_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {S : V} (hS : S ∈ C) {q :
        G.Production S}
    {T : V} (hT : G.mult S q T ≠ (0 : ℕ)) (hTC : T ∈ C) :
        PricedGrammars.Condensation.IsStay
    G S q :=
  ⟨T, (component_eq_and_not_isAcyclicComponent hC hS).1 ▸ hTC, hT⟩

open MeasureTheory PricedGrammars.ReplicatingDuplication
  PricedGrammars.ReplicatingAnnotation PricedGrammars.DerivationNodes in
open scoped ENNReal in
/-- **The label factor of a production with at most one in-component child** at a rule of a cyclic
component is a product over the child occurrences: the point `(target, false)` for the in-component
occurrence and the entry window for every other. -/
theorem DecoratedSkeleton.labelFactor_eq_prod_of_inComponentChildren_le_one {V : Type} [Fintype V]
    [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {C : Finset V}
    (hC : C ∈ PricedGrammars.Condensation.cycComponents G) {S : V} (hS : S ∈ C) (v :
        σ.Label)
    (p : G.Production S) (hp : PricedGrammars.Laps.inComponentChildren G C S p ≤ (1 : ℕ))
    (c : PricedGrammars.ReplicatingDuplication.ValueTuple G (fun _ ↦ σ.Label) p) :
    σ.labelFactor S v p c = ∏ o, if o.fst ∈ C then PricedGrammars.Laps.labelWindow
    Bool.false (σ.target S v) (1 : ℕ) (c o) else σ.entryFactor o.fst (c o) := by
  classical
  obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
  unfold labelFactor
  by_cases hex : ∃ o : Σ U, Fin (G.mult S p U), o.1 ∈ C ∧ (v.1 : ℕ) ≠ 0
  · obtain ⟨o₀, ho₀, hv⟩ := hex
    have hD : σ.designations S v p = {some o₀} := by
      have hdes : ∀ o : Σ U, Fin (G.mult S p U), σ.IsDesignable S v o ↔ o = o₀ := by
        intro o
        constructor
        · rintro (h | h)
          · exact absurd h.1 hnac
          · exact eq_of_mem_of_inComponentChildren_le_one hp (hcomp ▸ h.2.2) ho₀
        · rintro rfl
          exact Or.inr ⟨hnac, hv, hcomp ▸ ho₀⟩
      unfold designations
      rw [if_pos ⟨o₀, by simpa using (hdes o₀).2 rfl⟩]
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, hdes]
      constructor
      · rintro ⟨o, rfl, rfl⟩
        rfl
      · rintro rfl
        exact ⟨o₀, rfl, rfl⟩
    rw [hD, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
    refine Finset.prod_congr rfl fun o _ => ?_
    unfold occFactor
    rw [if_neg hnac, hcomp]
    by_cases ho : o.1 ∈ C
    · obtain rfl := eq_of_mem_of_inComponentChildren_le_one hp ho ho₀
      rw [if_pos ho, if_neg hv, if_pos rfl, if_pos ho]
    · rw [if_neg ho, if_neg ho]
  · push Not at hex
    have hD : σ.designations S v p = {none} := by
      unfold designations
      rw [if_neg]
      rintro ⟨o, ho⟩
      rcases (Finset.mem_filter.mp ho).2 with h | h
      · exact hnac h.1
      · exact h.2.1 (hex o (hcomp ▸ h.2.2))
    rw [hD, Finset.card_singleton, Finset.sum_singleton, Nat.cast_one, inv_one, one_mul]
    refine Finset.prod_congr rfl fun o _ => ?_
    unfold occFactor
    rw [if_neg hnac, hcomp]
    by_cases ho : o.1 ∈ C
    · have hv0 := hex o ho
      have ht : σ.target S v = 0 := by
        unfold target
        split_ifs <;> omega
      rw [if_pos ho, if_pos hv0, if_pos ho, ht]
    · rw [if_neg ho, if_neg ho]

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G}

/-- From a rule of a cyclic component `C`, with width one everywhere and minimum `0` off `C`, every
entry made below (a reference to a rule outside the referring rule's component) has the window
`{0}`: a derivation never re-enters the component it left. -/
theorem entries_spent_of_mem {C : Finset V} (hC : C ∈ cycComponents G)
    (hwid : ∀ D, σ.width D = 1) (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {S : V}
    (hS : S ∈ C) : ∀ S' U, Relation.ReflTransGen (Refs G) S S' → Refs G S' U →
      U ∉ component G S' → σ.entryMin U = 0 ∧ σ.entryWidth U = 1 := by
  intro S' U hSS' hS'U hU
  refine ⟨entryMin_of_not_mem hC hother fun hUC => hU ?_, entryWidth_eq_one hwid U⟩
  have hS'C : S' ∈ C := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hSS' with h | h
    · exact h ▸ hS
    · obtain ⟨R, -, rfl⟩ := (mem_cycComponents G C).1 hC
      exact mem_component_of_reach_of_reach G hS hUC h (Relation.TransGen.single hS'U)
  rw [(component_eq_and_not_isAcyclicComponent hC hS'C).1]
  exact hUC

end DecoratedSkeleton

end Laps

end PricedGrammars
