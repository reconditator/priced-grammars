/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# A bound, geometric in the minimum, on the forced masses of derivations entering a component

Fix a grammar `G`, a proper subcritical law `P`, a cyclic component `C`, and a setting of the
decorated skeleton with minimum `m` on `C`, width one on every cyclic component, minimum `0` on
every other cyclic component and the switch off. Write `c_C` for the largest subtree mass of `C`
(`Laps.largestSubtreeMass`) and `f_C` for the forced-stay factor of `C` at `c_C`
(`Laps.forcedStayFactor`). Every derivation having a node in `C` has forced mass at most
`c_C · f_C ^ m`.

The bound is read node by node through the decoration sums
(`Laps.DecoratedSkeleton.decorationMass`). From a rule `S` of `C` at count `k` the decoration sum is
at most `M_S · c_C · f_C ^ k`, where `M_S` is the largest exit-rule-walk mass from `S`
(`Laps.largestExitRuleWalkMass`, defined in `PricedGrammars.Sweep.Laps.ForcedStaySegments`): at an
exit rule with a positive count the forced stay and the walk to the next exit rule form a segment,
of mass at most `f_C`; at an exit-free rule one step of the walk is paid; every other in-component
child is a side reference, at most `c_C`; every child outside `C` is at most one; at count `0` the
decoration sum is the likelihood under `P`, at most `M_S · c_C`
(`Laps.prob_le_largestExitRuleWalkMass_mul`).

## Main results

* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_spine` — the headline, under the hypotheses above
  (proper subcritical `P`; minimum `m` on `C`, width one everywhere, minimum `0` elsewhere, switch
  off).
* `Laps.DecoratedSkeleton.decorationMass_le_spine` — for a proper `P`, at width one everywhere and
  minimum `0` off `C`: from a rule of `C` at a label with the bit off and count `k`, the decoration
  sum is at most `M_S · c_C · f_C ^ k`.
* `Laps.DecoratedSkeleton.decorationMass_le_of_enters` — the same setting with minimum `m` on `C`:
  from a rule outside `C`, at `(0, false)`, a derivation with a node in `C` has decoration sum at
  most `c_C · f_C ^ m`.
* `Laps.DecoratedSkeleton.decorationMass_node_le_of_count_ne_zero` — the bound at one node of a rule
  of a cyclic component carrying a positive count, from bounds on its children (proper `P`, any
  setting).

The exit-rule-walk masses, the counting and row facts and the entry facts these proofs read live in
`PricedGrammars.Sweep.Laps.ForcedStaySegments`,
`PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass`,
`PricedGrammars.Sweep.Laps.DecoratedSkeleton`,
`PricedGrammars.Sweep.Laps.DecoratedLaw` and
`PricedGrammars.Sweep.Laps.LapsSubcritical`.

## Modeling decisions

* **The walk between forced stays is priced by a supremum.** `Laps.largestExitRuleWalkMass` takes
  the supremum over all exit-rule walks from a rule (a walk may round a cycle of exit-free rules any
  number of times); it lies in `[0, 1]` for a proper law and `0 ≤ c ≤ 1`, and is at least one at an
  exit rule. JUNK VALUE `0` when there is no exit-rule walk.
* **Side references at `c_C`.** Every decoration sum from a rule of `C` at a label with the bit off
  is at most `c_C`, because `M_S ≤ 1` and `f_C ≤ 1`; this is what prices a side reference.
* **No re-entry.** A derivation that leaves `C` never returns to it (`C` is a component of the
  dependency graph), so with minimum `0` off `C` and width one everywhere every entry below a
  rule of `C` draws the count `0` (`Laps.DecoratedSkeleton.entries_spent_of_mem`), and at count `0`
  the decoration sum is the likelihood under `P`
  (`Laps.DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent`).
* The setting's rows name the law of the labelled derivations; a generator draws from their draw
  law, and their door share vector is `Laps.DecoratedSkeleton.installedShares`. Nothing here edits a
  row.

## Scope

The headline is stated at width one on every cyclic component, minimum `0` on every other cyclic
component and the switch off; `PricedGrammars.Sweep.Laps.ForcedStayRoundsAnyWidth` proves it at
every width of `C` and treats every other setting. Strict positivity of `P` and admissibility of the
grammar are not used. The bound holds for every `m` and is not claimed tight; it falls geometrically
only when `f_C < 1` (`Laps.forcedStayFactor_lt_one_iff`), and on a no-choice component `f_C = 1`
(`Laps.forcedStayFactor_eq_one_of_isNoChoice`). The bound is on a point mass, not on an event.

## Tags

forced law, forced-stay factor, largest subtree mass, exit-rule walk, chain, decoration sum
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **The decoration sum at a positive count, through the designated child**: at a node of a rule
`S` of a cyclic component `C` carrying a positive count and applying `p`, if every in-component
child's decoration sum is at most `c` at every label with the bit off, the designated child's is at
most `X o` at the label the continuation receives, `keep · X o · c ^ (inComponentChildren − 1)` is
at most `Y` for every in-component occurrence `o`, and `keep ≤ Y` when `p` has no in-component child
(`keep` the restricted row of `p`), then the decoration sum of the node is at most `Y`. Here `P` is
proper and the bound `c` is nonnegative. -/
theorem decorationMass_node_le_of_count_ne_zero (hPp : G.IsProperLaw P) {C : Finset V}
    (hC : C ∈ cycComponents G) {S : V} (hS : S ∈ C) {v : σ.Label} (hv : (v.1 : ℕ) ≠ 0)
    (p : G.Production S) (ch : ∀ U, Fin (G.mult S p U) → G.Derivation U) {c : ℝ} (hc0 : 0 ≤ c)
    (X : (Σ U, Fin (G.mult S p U)) → ℝ) {Y : ℝ}
    (hside : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → ∀ w : σ.Label, w.2 = false →
      σ.decorationMass P (ch o.1 o.2) w ≤ c)
    (hdes : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → ∀ w : σ.Label, w.2 = false →
      (w.1 : ℕ) = σ.target S v → σ.decorationMass P (ch o.1 o.2) w ≤ X o)
    (hY : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C →
      keepRow (P S) (σ.keptSet S v) p * (X o * c ^ (inComponentChildren G C S p - 1)) ≤ Y)
    (hnone : (∀ o : Σ U, Fin (G.mult S p U), o.1 ∉ C) →
      keepRow (P S) (σ.keptSet S v) p ≤ Y) :
    σ.decorationMass P (Derivation.node p ch) v ≤ Y := by
  obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
  set keep := keepRow (P S) (σ.keptSet S v) p with hkeep
  set D := σ.designations S v p with hD
  have hkeep0 : 0 ≤ keep := keepRow_nonneg (hPp.1 S) _ _
  set T : Option (Σ U, Fin (G.mult S p U)) → ℝ := fun d => ∏ o : Σ U, Fin (G.mult S p U),
    ∑ w : σ.Label, σ.occFactor S v d o w * σ.decorationMass P (ch o.1 o.2) w with hT
  have hform : σ.decorationMass P (Derivation.node p ch) v =
      keep * (((D.card : ℝ))⁻¹ * ∑ d ∈ D, T d) := by
    rw [decorationMass.eq_1]
    have h1 : ∀ c : ValueTuple G (fun _ => σ.Label) p,
        σ.rows P ⟨S, v⟩ ⟨p, c⟩ * ∏ o, σ.decorationMass P (ch o.1 o.2) (c o) =
          keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, ∏ o,
            (σ.occFactor S v d o (c o) * σ.decorationMass P (ch o.1 o.2) (c o))) := by
      intro c
      change keep * σ.labelFactor S v p c * _ = _
      unfold labelFactor
      calc keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, ∏ o, σ.occFactor S v d o (c o)) *
            ∏ o, σ.decorationMass P (ch o.1 o.2) (c o)
          = keep * ((D.card : ℝ)⁻¹ * ((∑ d ∈ D, ∏ o, σ.occFactor S v d o (c o)) *
            ∏ o, σ.decorationMass P (ch o.1 o.2) (c o))) := by ring
        _ = _ := by
          rw [Finset.sum_mul]
          simp_rw [Finset.prod_mul_distrib]
    rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    exact (Fintype.prod_sum fun o w =>
      σ.occFactor S v d o w * σ.decorationMass P (ch o.1 o.2) w).symm
  have hA0 : ∀ d o, 0 ≤ ∑ w : σ.Label,
      σ.occFactor S v d o w * σ.decorationMass P (ch o.1 o.2) w := fun d o =>
    Finset.sum_nonneg fun w _ => mul_nonneg (σ.occFactor_nonneg _ _ _ _ _)
      (decorationMass_nonneg hPp.1 _ _)
  have hA1 : ∀ d o, ∑ w : σ.Label,
      σ.occFactor S v d o w * σ.decorationMass P (ch o.1 o.2) w ≤ 1 := fun d o =>
    sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _) (σ.sum_occFactor _ _ _ _)
      fun w _ => decorationMass_le_one hPp _ _
  have hterm : ∀ d ∈ D, keep * T d ≤ Y := by
    intro d hd
    rcases d with _ | o₀
    · have hnd := σ.none_mem_designations hd
      have hout : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∉ C := fun o ho =>
        hnd o (Or.inr ⟨hnac, hv, hcomp ▸ ho⟩)
      calc keep * T none ≤ keep * 1 :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun o _ => hA0 _ o)
              fun o _ => hA1 _ o) hkeep0
        _ = keep := mul_one _
        _ ≤ Y := hnone hout
    · have hdes0 := σ.mem_designations_some.mp hd
      have ho₀ : o₀.1 ∈ C := by
        rcases hdes0 with h | h
        · exact absurd h.1 hnac
        · exact hcomp ▸ h.2.2
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hkeep0) (hY o₀ ho₀)
      refine (prod_le_mul_pow_inComponentChildren _ (fun o => hA0 _ o) ho₀ (fun o hne ho => ?_)
        (fun o _ => hA1 _ o)).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hc0 _))
      · refine sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _) (σ.sum_occFactor _ _ _ _)
          fun w hw => ?_
        have hw' : labelWindow false 0 (v.1 : ℕ) w ≠ 0 := by
          unfold occFactor at hw
          rwa [if_neg hnac, if_pos (hcomp.symm ▸ ho), if_neg hv,
            if_neg (fun h => hne (Option.some_injective _ h).symm)] at hw
        exact hside o ho w ((labelWindow_ne_zero_iff _ _ _ _).mp hw').1
      · refine sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _) (σ.sum_occFactor _ _ _ _)
          fun w hw => ?_
        have hw' : labelWindow false (σ.target S v) 1 w ≠ 0 := by
          unfold occFactor at hw
          rwa [if_neg hnac, if_pos (hcomp.symm ▸ ho₀), if_neg hv, if_pos rfl] at hw
        obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hw'
        exact hdes o₀ ho₀ w h1 (by omega)
  have hDpos : 0 < (D.card : ℝ) := by exact_mod_cast (σ.designations_nonempty S v p).card_pos
  rw [hform]
  calc keep * ((D.card : ℝ)⁻¹ * ∑ d ∈ D, T d) = (D.card : ℝ)⁻¹ * ∑ d ∈ D, keep * T d := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (D.card : ℝ)⁻¹ * ∑ d ∈ D, Y :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hDpos.le)
    _ = Y := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp

/-- **The chain bound inside a cyclic component**: at a setting with width one everywhere and
minimum `0` off `C`, a derivation from a rule `S` of `C` has, at every label with the bit off and
count `k`, decoration sum at most `M_S · c_C · f_C ^ k`, where `c_C` is the largest subtree mass,
`f_C` the forced-stay factor at `c_C`, and `M_S` the largest exit-rule-walk mass from `S`. Here `P`
is proper. -/
theorem decorationMass_le_spine (hPp : G.IsProperLaw P) {C : Finset V} (hC : C ∈ cycComponents G)
    (hwid : ∀ D, σ.width D = 1) (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {S : V}
    (τ : G.Derivation S) (hS : S ∈ C) (v : σ.Label) (hv : v.2 = false) :
    σ.decorationMass P τ v ≤ largestExitRuleWalkMass G C P (largestSubtreeMass G P C) S *
      largestSubtreeMass G P C *
        forcedStayFactor G C P (largestSubtreeMass G P C) ^ (v.1 : ℕ) := by
  set c := largestSubtreeMass G P C with hc
  set f := forcedStayFactor G C P c with hf
  have hc0 : 0 ≤ c := largestSubtreeMass_nonneg hPp.1 C
  have hc1 : c ≤ 1 := largestSubtreeMass_le_one hPp C
  have hf0 : 0 ≤ f := forcedStayFactor_nonneg hPp hc0 hc1
  have hf1 : f ≤ 1 := forcedStayFactor_le_one hPp hc0 hc1
  have hM0 : ∀ S, 0 ≤ largestExitRuleWalkMass G C P c S := largestExitRuleWalkMass_nonneg hPp hc0
      hc1
  have hM1 : ∀ S, largestExitRuleWalkMass G C P c S ≤ 1 := largestExitRuleWalkMass_le_one hPp hc0
      hc1
  have hle_c : ∀ (S : V) (k : ℕ), largestExitRuleWalkMass G C P c S * c * f ^ k ≤ c := by
    intro S k
    calc largestExitRuleWalkMass G C P c S * c * f ^ k ≤ 1 * c * 1 := by
          gcongr
          · exact hM1 S
          · exact pow_le_one₀ hf0 hf1
      _ = c := by ring
  induction τ generalizing v with
  | @node S p ch ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
    by_cases hv0 : (v.1 : ℕ) = 0
    · have hv' : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hv0) hv
      rw [hv0, pow_zero, mul_one, hv', decorationMass_eq_prob_of_entries_spent hPp _
        (entries_spent_of_mem hC hwid hother hS)]
      exact prob_le_largestExitRuleWalkMass_mul hC hPp _ hS
    · have hside : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → ∀ w : σ.Label, w.2 = false →
          σ.decorationMass P (ch o.1 o.2) w ≤ c := fun o ho w hw =>
        (ih o.1 o.2 ho w hw).trans (hle_c _ _)
      have hmult : ∀ o : Σ U, Fin (G.mult S p U), G.mult S p o.1 ≠ 0 := fun o h0 => by
        have := o.2.isLt
        omega
      have hMS0 : 0 ≤ largestExitRuleWalkMass G C P c S * c * f ^ (v.1 : ℕ) := by
        have := hM0 S
        positivity
      by_cases hg : HasExit G S
      · refine decorationMass_node_le_of_count_ne_zero hPp hC hS hv0 p ch hc0
          (fun o => largestExitRuleWalkMass G C P c o.1 * c * f ^ ((v.1 : ℕ) - 1)) hside ?_ ?_ ?_
        · intro o ho w hw hwt
          have h := ih o.1 o.2 ho w hw
          unfold target at hwt
          rw [if_pos hg] at hwt
          rwa [hwt] at h
        · intro o ho
          rw [keepRow_keptSet_of_isCyclicExitRule ⟨hnac, hg⟩ hv0]
          have hseg := stayRow_mul_largestExitRuleWalkMass_le hPp hc0 hc1 hS ⟨hnac, hg⟩ p (hmult o)
          have hk : f ^ (v.1 : ℕ) = f * f ^ ((v.1 : ℕ) - 1) := by
            rw [← pow_succ']
            congr 1
            omega
          calc stayRow G P S p * (largestExitRuleWalkMass G C P c o.1 * c * f ^ ((v.1 : ℕ) - 1) *
                c ^ (inComponentChildren G C S p - 1))
              = (stayRow G P S p * c ^ (inComponentChildren G C S p - 1) *
                  largestExitRuleWalkMass G C P c o.1) * (c * f ^ ((v.1 : ℕ) - 1)) := by ring
            _ ≤ f * (c * f ^ ((v.1 : ℕ) - 1)) :=
                mul_le_mul_of_nonneg_right hseg (by positivity)
            _ = 1 * c * f ^ (v.1 : ℕ) := by rw [hk]; ring
            _ ≤ largestExitRuleWalkMass G C P c S * c * f ^ (v.1 : ℕ) := by
                gcongr
                exact one_le_largestExitRuleWalkMass hPp hc0 hc1 hS ⟨hnac, hg⟩
        · intro hall
          rw [keepRow_keptSet_of_isCyclicExitRule ⟨hnac, hg⟩ hv0]
          have hns : ¬ IsStay G S p := by
            rintro ⟨U, hU, hpU⟩
            exact hall ⟨U, ⟨0, Nat.pos_of_ne_zero hpU⟩⟩ (hcomp ▸ hU)
          unfold stayRow
          rw [keepRow_of_not_mem (by simpa using hns)]
          exact hMS0
      · refine decorationMass_node_le_of_count_ne_zero hPp hC hS hv0 p ch hc0
          (fun o => largestExitRuleWalkMass G C P c o.1 * c * f ^ (v.1 : ℕ)) hside ?_ ?_ ?_
        · intro o ho w hw hwt
          have h := ih o.1 o.2 ho w hw
          unfold target at hwt
          rw [if_neg hg] at hwt
          rwa [hwt] at h
        · intro o ho
          rw [keepRow_keptSet_of_isExitFree hPp ⟨hnac, hg⟩]
          have hstep := mul_largestExitRuleWalkMass_le_of_isExitFree hPp hc0 hc1 hS ⟨hnac, hg⟩ p
            (hmult o)
          calc P S p * (largestExitRuleWalkMass G C P c o.1 * c * f ^ (v.1 : ℕ) *
                c ^ (inComponentChildren G C S p - 1))
              = (P S p * c ^ (inComponentChildren G C S p - 1) *
                  largestExitRuleWalkMass G C P c o.1) * (c * f ^ (v.1 : ℕ)) := by ring
            _ ≤ largestExitRuleWalkMass G C P c S * (c * f ^ (v.1 : ℕ)) :=
                mul_le_mul_of_nonneg_right hstep (by positivity)
            _ = largestExitRuleWalkMass G C P c S * c * f ^ (v.1 : ℕ) := by ring
        · intro hall
          have hstay : IsStay G S p := by
            by_contra h
            exact hg ⟨p, h⟩
          obtain ⟨U, hU, hpU⟩ := hstay
          exact absurd (hcomp ▸ hU) (hall ⟨U, ⟨0, Nat.pos_of_ne_zero hpU⟩⟩)

/-- **The bound on a derivation that enters the component from outside**: at a setting with minimum
`m` on `C`, width one everywhere and minimum `0` off `C`, a derivation from a rule outside `C`
having a node in `C` has, at the spent unlabelled label `(0, false)`, decoration sum at most
`c_C · f_C ^ m`, where `c_C` is the largest subtree mass of `C` and `f_C` the forced-stay factor of
`C` at `c_C`. Here `P` is proper. -/
theorem decorationMass_le_of_enters (hPp : G.IsProperLaw P) {C : Finset V}
    (hC : C ∈ cycComponents G) {m : ℕ} (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {T : V} (τ : G.Derivation T)
    (hT : T ∉ C) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤
      largestSubtreeMass G P C * forcedStayFactor G C P (largestSubtreeMass G P C) ^ m := by
  classical
  set c := largestSubtreeMass G P C with hc
  set f := forcedStayFactor G C P c with hf
  have hc0 : 0 ≤ c := largestSubtreeMass_nonneg hPp.1 C
  have hc1 : c ≤ 1 := largestSubtreeMass_le_one hPp C
  have hf0 : 0 ≤ f := forcedStayFactor_nonneg hPp hc0 hc1
  have hB0 : 0 ≤ c * f ^ m := by positivity
  induction τ with
  | @node T p ch ih =>
    obtain ⟨n, hn⟩ := hent
    cases n with
    | root => exact absurd hn hT
    | child U i n' =>
      have hj : (¬ IsAcyclicComponent G T ∧
          (((0 : Fin (σ.bound + 1)), false) : σ.Label).1.val = 0) ∨
          (IsAcyclicComponent G T ∧ (((0 : Fin (σ.bound + 1)), false) : σ.Label).2 = false) := by
        by_cases h : IsAcyclicComponent G T
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
      rw [decorationMass_node_of_spent hPp hj p ch]
      set A : (Σ S, Fin (G.mult T p S)) → ℝ := fun o => ∑ w : σ.Label,
        (if o.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T then
          (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
        else σ.entryFactor o.1 w) * σ.decorationMass P (ch o.1 o.2) w with hA
      have hA0 : ∀ o, 0 ≤ A o := fun o => Finset.sum_nonneg fun w _ => mul_nonneg
        (by split_ifs <;> first | exact zero_le_one | exact le_rfl |
          exact labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hPp.1 _ _)
      have hA1 : ∀ o, A o ≤ 1 := fun o =>
        sum_spentFactor_mul_le o _ fun w _ => decorationMass_le_one hPp _ _
      set o₁ : Σ S, Fin (G.mult T p S) := ⟨U, i⟩
      have hAo₁ : A o₁ ≤ c * f ^ m := by
        refine sum_spentFactor_mul_le o₁ _ fun w hw => ?_
        by_cases hin : o₁.1 ∈ component G T ∧ ¬ IsAcyclicComponent G T
        · rw [if_pos hin] at hw
          have hw' : w = ((0 : Fin (σ.bound + 1)), false) := by
            by_contra h
            exact hw (if_neg h)
          have hUC : U ∉ C := fun hUC => hT (by
            have h1 := component_eq_of_mem G hin.1
            rw [(component_eq_and_not_isAcyclicComponent hC hUC).1] at h1
            exact h1 ▸ mem_component_self G T)
          rw [hw']
          exact ih U i hUC ⟨n', hn⟩
        · rw [if_neg hin] at hw
          obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hw
          rw [entryWidth_eq_one hwid] at h3
          by_cases hUC : U ∈ C
          · rw [entryMin_of_mem hC hmin hUC] at h2 h3
            have hw1 : (w.1 : ℕ) = m := by omega
            calc σ.decorationMass P (ch U i) w
                ≤ largestExitRuleWalkMass G C P c U * c * f ^ (w.1 : ℕ) :=
                  decorationMass_le_spine hPp hC hwid hother (ch U i) hUC w h1
              _ ≤ 1 * c * f ^ m := by
                  rw [hw1]
                  gcongr
                  exact largestExitRuleWalkMass_le_one hPp hc0 hc1 U
              _ = c * f ^ m := by ring
          · rw [entryMin_of_not_mem hC hother hUC] at h2 h3
            have hw' : w = ((0 : Fin (σ.bound + 1)), false) :=
              Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1
            rw [hw']
            exact ih U i hUC ⟨n', hn⟩
      calc P T p * ∏ o, A o ≤ 1 * A o₁ := by
            refine mul_le_mul (PoweredComponent.apply_le_one hPp p) ?_
              (Finset.prod_nonneg fun o _ => hA0 o) zero_le_one
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ o₁)]
            exact mul_le_of_le_one_right (hA0 o₁)
              (Finset.prod_le_one (fun o _ => hA0 o) fun o _ => hA1 o)
        _ ≤ c * f ^ m := by rw [one_mul]; exact hAo₁

/-- **The heaviest mass falls geometrically in the minimum**: at a setting with minimum `m` on a
cyclic component `C`, width one on every cyclic component, minimum `0` on every other cyclic
component and the switch off, for a proper subcritical law `P`, every derivation from `s` having a
node in `C` has forced mass at most `c_C · f_C ^ m`, where `c_C` is the largest subtree mass of `C`
and `f_C` the forced-stay factor of `C` at `c_C`. -/
theorem forcedLaw_singleton_le_spine {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) {C : Finset V} (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) (hsw : σ.switch = false)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C *
      forcedStayFactor G C P (largestSubtreeMass G P C) ^ m) := by
  set c := largestSubtreeMass G P C with hc
  set f := forcedStayFactor G C P c with hf
  have hc0 : 0 ≤ c := largestSubtreeMass_nonneg hPp.1 C
  have hc1 : c ≤ 1 := largestSubtreeMass_le_one hPp C
  have hB : ∀ v, σ.startLaw s v ≠ 0 → σ.decorationMass P τ v ≤ c * f ^ m := by
    intro v hv
    unfold startLaw at hv
    by_cases hs : IsAcyclicComponent G s
    · rw [if_pos hs, hsw] at hv
      obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hv
      have hv' : v = ((0 : Fin (σ.bound + 1)), false) :=
        Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1
      have hsC : s ∉ C := fun h => (component_eq_and_not_isAcyclicComponent hC h).2 hs
      rw [hv']
      exact decorationMass_le_of_enters hPp hC hmin hwid hother τ hsC hent
    · rw [if_neg hs] at hv
      unfold entryFactor at hv
      obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hv
      rw [entryWidth_eq_one hwid] at h3
      by_cases hsC : s ∈ C
      · rw [entryMin_of_mem hC hmin hsC] at h2 h3
        have hw1 : (v.1 : ℕ) = m := by omega
        calc σ.decorationMass P τ v
            ≤ largestExitRuleWalkMass G C P c s * c * f ^ (v.1 : ℕ) :=
              decorationMass_le_spine hPp hC hwid hother τ hsC v h1
          _ ≤ 1 * c * f ^ m := by
              rw [hw1]
              have hf0 : 0 ≤ f := forcedStayFactor_nonneg hPp hc0 hc1
              gcongr
              exact largestExitRuleWalkMass_le_one hPp hc0 hc1 s
          _ = c * f ^ m := by ring
      · rw [entryMin_of_not_mem hC hother hsC] at h2 h3
        have hv' : v = ((0 : Fin (σ.bound + 1)), false) :=
          Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1
        rw [hv']
        exact decorationMass_le_of_enters hPp hC hmin hwid hother τ hsC hent
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub]
  calc ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
        ENNReal.ofReal (σ.decorationMass P τ v)
      ≤ ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) * ENNReal.ofReal (c * f ^ m) :=
        Finset.sum_le_sum fun v _ => by
          by_cases h : σ.startLaw s v = 0
          · rw [h, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB v h)) _
    _ = ENNReal.ofReal (c * f ^ m) := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun v _ =>
          σ.startLaw_nonneg s v, σ.sum_startLaw, ENNReal.ofReal_one, one_mul]

end DecoratedSkeleton

end Laps

end PricedGrammars
