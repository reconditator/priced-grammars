/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStayRounds
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsAtomBound
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSpineBound
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# The heaviest forced mass at every width of a component, and at every setting

Fix a grammar `G`, a cyclic component `C`, a proper law `P` and a setting `σ` of the decorated
skeleton with minimum `m` on `C`. `PricedGrammars.Sweep.Laps.LapsSpineBound` and
`PricedGrammars.Sweep.Laps.ForcedStayRounds` bound the forced mass of the derivations entering `C`
by `c_C · f_C ^ m` and `c_C · f_round ^ (m / g_C)`, with `c_C` the largest subtree mass of `C`,
`f_C` its forced-stay factor, `f_round` its round factor and `g_C` the number of its exit rules,
when every width is one, every other minimum is `0` and the switch is off. Here the same two bounds
are proved at every width of `C` and either position of the switch, as long as no other component
reachable from `C` is forced; and at every setting whatever, with the largest subtree mass `c_C`
replaced by the largest mass a derivation from a rule of `C` has at that setting once the forced
stays in `C` are done (`Laps.DecoratedSkeleton.largestSpentMass`).

The width enters through the entry alone: a derivation entering `C` draws its count uniformly from
`m, …, m + W − 1`, so its forced mass is at most the average of the bounds at these counts, each at
most the bound at `m`.

## Main definitions

* `Laps.DecoratedSkeleton.largestSpentMass σ P C` — the largest spent mass: the supremum of the
  decoration sums at the label `(0, false)` over the derivations from the rules of `C`.

## Main results

All results are for a proper law `P`; those on the forced law need `P` subcritical too.

* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_rounds_of_below`,
  `Laps.DecoratedSkeleton.forcedLaw_singleton_le_spine_of_below` — minimum `m` and any width on `C`,
  minimum `0` and width one on every other cyclic component reachable from `C`: every derivation
  having a node in `C` has forced mass at most `c_C · f_round ^ (m / g_C)`, and at most
  `c_C · f_C ^ m`. `Laps.DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay_of_below` is the
  rate per forced stay, when `f_round > 0`.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_spent_rounds`,
  `Laps.DecoratedSkeleton.forcedLaw_singleton_le_spent_spine` — the same two bounds at every
  setting, with the largest spent mass in place of `c_C`, in front and as the price of a side
  reference.
* `Laps.DecoratedSkeleton.exists_lt_one_forall_forcedLaw_singleton_le` — for a strictly positive
  `P`, one number below one serves every setting: both bounds hold with it at every minimum, width
  and switch.
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_average_rounds` — at every setting, the average
  over the counts `m, …, m + W − 1` of the per-round bound.
* `Laps.DecoratedSkeleton.exists_lt_one_forall_largestSpentMass_le`,
  `Laps.DecoratedSkeleton.largestSpentMass_lt_one` — the largest spent mass of a cyclic component is
  below one at every setting, by one bound for all settings, for a strictly positive `P`;
  `Laps.DecoratedSkeleton.largestSpentMass_eq_largestSubtreeMass` — it is `c_C` when every other
  cyclic component reachable from `C` has minimum `0` and width one.
* `Laps.DecoratedSkeleton.decorationMass_le_forcedStayRun_of_spent_le` — the chain bound by
  forced-stay runs at every setting;
  `Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_entryAverage_le` — any bound on the entry
  averages at the rules of `C` bounds the forced mass of every derivation entering `C`, at every
  setting.
* `Laps.largestForcedStayRunMass_le_forcedStayFactor_pow` — a run with `k` forced stays weighs at
  most `f_C ^ k`.

## Modeling decisions

* **What is averaged.** A derivation can enter `C` several times, each time with its own draw. The
  bound follows one entry only: the decoration sum of the derivation is at most the entry average of
  the decoration sums of the subtree at that entry, every other factor being at most one.
* **Components below, elsewhere, and the switch.** After the forced stays in `C`, a derivation can
  enter components reachable from `C`; their ranges change its mass, and the largest spent mass
  records this. The ranges of the components `C` does not reach, and the reach bit set by the
  switch, act only at nodes outside the subtrees rooted in `C`, whose factors are at most one.
  "Reachable from `C`" is `Condensation.ReachByStep` from some rule of `C` to some rule of the
  component.
* **`σ.largestSpentMass P C` reads the setting.** It does not read the range of `C` itself when no
  other cyclic component reachable from `C` is forced (it is then `c_C`). JUNK VALUE `0` when `C` is
  empty.
* The setting's rows name the law of the labelled derivations; nothing here edits a row or a law.

## Scope

The bounds are on point masses, not on events, and are not claimed tight. They fall geometrically in
`m` only when the factor is below one, which `Laps.roundFactor_lt_one_iff` and
`Laps.forcedStayFactor_lt_one_iff` characterise at a price below one. The bounds with `c_C` need the
hypothesis on the other components reachable from `C`: on one grammar they fail when such a
component has minimum one, or width two (`Laps.ForcedBelowWitness.lt_forcedLaw_of_forced_below`, in
`PricedGrammars.Witness.ForcedBelowComponentWitness`). No inequality between the largest spent mass
and `c_C` is stated.

## Tags

forced law, width, round, forced stay, forced-stay factor, round factor, entry, decoration sum
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {C : Finset V}

/-! ### Runs against the forced-stay factor -/

/-- A forced-stay run with `k` forced stays weighs at most the forced-stay factor to the power `k`,
so the largest forced-stay-run mass does too. Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem largestForcedStayRunMass_le_forcedStayFactor_pow {P : G.ProdFun} {c : ℝ}
    (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) (S : V) :
    largestForcedStayRunMass G C P c k S ≤ forcedStayFactor G C P c ^ k := by
  refine Real.iSup_le (fun x => ?_) (pow_nonneg (forcedStayFactor_nonneg hP hc0 hc1) k)
  refine (mul_le_of_le_one_left (x.chain.mass_nonneg hP hc0 hc1)
    (x.walk.mass_nonneg_and_le_one hP hc0 hc1).2).trans ?_
  refine (Finset.prod_le_prod (fun i _ => (x.chain.segs i).mass_nonneg hP hc0 hc1) fun i _ =>
    (x.chain.segs i).mass_le_forcedStayFactor hP hc0 hc1).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-! ### The largest spent mass of a component -/

/-- **The largest spent mass** of `C` at the setting `σ` under rows `P`: the supremum, over the
rules `R ∈ C` and the derivations `τ` from `R`, of the decoration sum of `τ` at the spent label
`(0, false)`, the mass `τ` has once the forced stays in `C` are done. JUNK VALUE `0` when `C` is
empty (and a rule with no derivation contributes `0`, as does one whose decoration sums are
unbounded, excluded for a proper law, `Laps.DecoratedSkeleton.decorationMass_le_one`). -/
def largestSpentMass (σ : DecoratedSkeleton G) (P : G.ProdFun) (C : Finset V) : ℝ :=
  ⨆ R : C, ⨆ τ : G.Derivation (R : V), σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false)

theorem largestSpentMass_nonneg (hP : ∀ R (p : G.Production R), 0 ≤ P R p) (C : Finset V) :
    0 ≤ σ.largestSpentMass P C := by
  exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun τ => decorationMass_nonneg hP τ _

theorem largestSpentMass_le_one (hPp : G.IsProperLaw P) (C : Finset V) :
    σ.largestSpentMass P C ≤ 1 := by
  exact Real.iSup_le (fun _ => Real.iSup_le (fun τ => decorationMass_le_one hPp τ _) zero_le_one)
    zero_le_one

/-- Every derivation from a rule of `C` has, at the spent label, decoration sum at most the largest
spent mass. Here `P` is proper. -/
theorem decorationMass_le_largestSpentMass (hPp : G.IsProperLaw P) {R : V} (hR : R ∈ C)
    (τ : G.Derivation R) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤ σ.largestSpentMass P C := by
  have hin : ∀ S : V, BddAbove (Set.range fun τ : G.Derivation S =>
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false)) :=
    fun S => ⟨1, by rintro _ ⟨τ, rfl⟩; exact decorationMass_le_one hPp τ _⟩
  have hout : BddAbove (Set.range fun S : C => ⨆ τ : G.Derivation (S : V),
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false)) :=
    ⟨1, by
      rintro _ ⟨S, rfl⟩
      exact Real.iSup_le (fun τ => decorationMass_le_one hPp τ _) zero_le_one⟩
  exact (le_ciSup (hin R) τ).trans
    (le_ciSup (f := fun S : C => ⨆ τ : G.Derivation (S : V),
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false)) hout ⟨R, hR⟩)

/-- **One bound below one for the largest spent mass at every setting**: for a proper, strictly
positive law and a cyclic component `C`, some `c` with `0 ≤ c < 1` is at least the largest spent
mass of `C` at every setting of the grammar. -/
theorem exists_lt_one_forall_largestSpentMass_le (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hC : C ∈ cycComponents G) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ σ : DecoratedSkeleton G, σ.largestSpentMass P C ≤ c := by
  classical
  obtain ⟨θ, hθ1, hθ, -⟩ := exists_bound_of_lt_one
    (fun e : Σ S : V, G.Production S => P e.1 e.2) (fun e : Σ S : V, G.Production S => P e.1 e.2)
  have key : ∀ (σ : DecoratedSkeleton G) {R : V} (τ : G.Derivation R), R ∈ C →
      σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤ θ := by
    intro σ R τ hR
    induction τ with
    | @node R p ch ih =>
      obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hR
      obtain ⟨q, j, hj, hqj⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hR
      rcases (PoweredComponent.apply_le_one hPp p).lt_or_eq with hlt | heq
      · refine le_trans ?_ (hθ ⟨R, p⟩ hlt)
        have hkeep := keepRow_of_spent (σ := σ) hPp
          (Or.inl ⟨hnac, rfl⟩ : (¬ IsAcyclicComponent G R ∧
            (((0 : Fin (σ.bound + 1)), false) : σ.Label).1.val = 0) ∨ _) p
        rw [decorationMass.eq_1, ← hkeep, keepRow_keptSet_eq_sum_rows]
        exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_right (rows_nonneg hPp.1 _ _)
          (Finset.prod_le_one (fun o _ => decorationMass_nonneg hPp.1 _ _)
            fun o _ => decorationMass_le_one hPp _ _)
      · have honly : q = p := by
          by_contra hq
          have hsum := hPp.2 R
          have hpair : P R q + P R p ≤ ∑ r, P R r := by
            rw [← Finset.sum_pair hq]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun r _ _ => hPp.1 R r
          have := hPpos R q
          linarith
        subst honly
        refine (decorationMass_node_zero_le hPp hnac q ch
          (o := ⟨j, ⟨0, Nat.pos_of_ne_zero hqj⟩⟩) (hcomp ▸ hj)).trans ?_
        rw [heq, one_mul]
        exact ih j _ hj
  exact ⟨max θ 0, le_max_right θ 0, max_lt hθ1 zero_lt_one, fun σ => Real.iSup_le (fun R =>
    Real.iSup_le (fun τ => (key σ τ R.2).trans (le_max_left θ 0)) (le_max_right θ 0))
    (le_max_right θ 0)⟩

/-- **The largest spent mass of a cyclic component is below one**, at every setting, for a proper,
strictly positive law. -/
theorem largestSpentMass_lt_one (hPp : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hC : C ∈ cycComponents G) : σ.largestSpentMass P C < 1 := by
  obtain ⟨c, -, hc1, hc⟩ := exists_lt_one_forall_largestSpentMass_le hPp hPpos hC
  exact (hc σ).trans_lt hc1

/-- **When no other component below `C` is forced, the largest spent mass is the largest subtree
mass**: if every other cyclic component reachable from `C` has minimum `0` and width one, then
`σ.largestSpentMass P C = largestSubtreeMass G P C`. Here `P` is proper; the range of `C` itself,
the ranges of the components `C` does not reach and the switch are arbitrary. -/
theorem largestSpentMass_eq_largestSubtreeMass (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1) :
    σ.largestSpentMass P C = largestSubtreeMass G P C := by
  refine iSup_congr fun R => iSup_congr fun τ =>
    decorationMass_eq_prob_of_entries_spent hPp τ fun S' U hRS' hS'U hU => ?_
  have hUC : U ∉ C := fun hUC => hU (by
    have hS'C : S' ∈ C := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hRS' with h | h
      · exact h ▸ R.2
      · obtain ⟨T, -, rfl⟩ := (mem_cycComponents G C).1 hC
        exact mem_component_of_reach_of_reach G R.2 hUC h (Relation.TransGen.single hS'U)
    rw [(component_eq_and_not_isAcyclicComponent hC hS'C).1]
    exact hUC)
  unfold entryMin entryWidth
  by_cases hac : IsAcyclicComponent G U
  · rw [dif_pos hac, dif_pos hac]
    exact ⟨rfl, rfl⟩
  · rw [dif_neg hac, dif_neg hac]
    refine hbelow _ (fun heq => hUC ?_)
      ⟨R, R.2, U, mem_component_self G U, Relation.TransGen.tail' hRS' hS'U⟩
    have h : component G U = C := congrArg Subtype.val heq
    exact h ▸ mem_component_self G U

/-! ### The chain bound at every setting -/

/-- At the spent label, a derivation from a rule `S` of `C` has decoration sum at most the largest
exit-rule-walk mass from `S` times `c`, for every bound `0 ≤ c ≤ 1` on the decoration sums from the
rules of `C` at the spent label. Here `C` is a cyclic component and `P` is proper; the setting is
arbitrary. -/
theorem decorationMass_spent_le_largestExitRuleWalkMass_mul (hPp : G.IsProperLaw P)
    (hC : C ∈ cycComponents G) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ U ∈ C, ∀ τ' : G.Derivation U,
      σ.decorationMass P τ' ((0 : Fin (σ.bound + 1)), false) ≤ c)
    {S : V} (τ : G.Derivation S) (hS : S ∈ C) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤ largestExitRuleWalkMass G C P c S * c
        := by
  classical
  induction τ with
  | @node S p ch ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
    by_cases hg : HasExit G S
    · exact (hc S hS _).trans
        (le_mul_of_one_le_left hc0 (one_le_largestExitRuleWalkMass hPp hc0 hc1 hS ⟨hnac, hg⟩))
    · obtain ⟨T, hT, hpT⟩ : IsStay G S p := by
        by_contra h
        exact hg ⟨p, h⟩
      rw [hcomp] at hT
      rw [decorationMass_node_of_spent hPp (Or.inl ⟨hnac, rfl⟩) p ch]
      set A : (Σ U, Fin (G.mult S p U)) → ℝ := fun o => ∑ w : σ.Label,
        (if o.1 ∈ component G S ∧ ¬ IsAcyclicComponent G S then
          (if w = ((0 : Fin (σ.bound + 1)), false) then (1 : ℝ) else 0)
        else σ.entryFactor o.1 w) * σ.decorationMass P (ch o.1 o.2) w with hA
      have hA0 : ∀ o, 0 ≤ A o := fun o => Finset.sum_nonneg fun w _ => mul_nonneg
        (by split_ifs <;> first | exact zero_le_one | exact le_rfl |
          exact labelWindow_nonneg _ _ _ _) (decorationMass_nonneg hPp.1 _ _)
      have hA1 : ∀ o, A o ≤ 1 := fun o =>
        sum_spentFactor_mul_le o _ fun w _ => decorationMass_le_one hPp _ _
      have hAC : ∀ o, o.1 ∈ C → ∀ {B : ℝ},
          σ.decorationMass P (ch o.1 o.2) ((0 : Fin (σ.bound + 1)), false) ≤ B → A o ≤ B := by
        intro o ho B hB
        refine sum_spentFactor_mul_le o _ fun w hw => ?_
        rw [if_pos ⟨hcomp.symm ▸ ho, hnac⟩] at hw
        have hw' : w = ((0 : Fin (σ.bound + 1)), false) := by
          by_contra h
          exact hw (if_neg h)
        rw [hw']
        exact hB
      set o₀ : Σ U, Fin (G.mult S p U) := ⟨T, ⟨0, Nat.pos_of_ne_zero hpT⟩⟩ with ho₀
      have hprod : ∏ o, A o ≤ largestExitRuleWalkMass G C P c T * c *
          c ^ (inComponentChildren G C S p - 1) :=
        (prod_le_mul_pow_inComponentChildren A hA0 (o₀ := o₀) hT
          (fun o _ ho => hAC o ho (hc o.1 ho _)) fun o _ => hA1 o).trans
          (mul_le_mul_of_nonneg_right (hAC o₀ hT (ih T _ hT)) (pow_nonneg hc0 _))
      calc P S p * ∏ o, A o
          ≤ P S p * (largestExitRuleWalkMass G C P c T * c *
              c ^ (inComponentChildren G C S p - 1)) :=
            mul_le_mul_of_nonneg_left hprod (hPp.1 S p)
        _ = P S p * c ^ (inComponentChildren G C S p - 1) * largestExitRuleWalkMass G C P c T * c
            := by
            ring
        _ ≤ largestExitRuleWalkMass G C P c S * c :=
            mul_le_mul_of_nonneg_right
              (mul_largestExitRuleWalkMass_le_of_isExitFree hPp hc0 hc1 hS ⟨hnac, hg⟩ p hpT) hc0

/-- **The chain bound by forced-stay runs, at every setting**: a derivation from a rule `S` of `C`
has, at every label with the bit off and count `k`, decoration sum at most the largest
forced-stay-run mass from `S` with `k` forced stays times `c`, side references priced at `c`, for
every bound `0 ≤ c ≤ 1` on the decoration sums from the rules of `C` at the spent label. Here `C` is
a cyclic component and `P` is proper. -/
theorem decorationMass_le_forcedStayRun_of_spent_le (hPp : G.IsProperLaw P)
    (hC : C ∈ cycComponents G) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc : ∀ U ∈ C, ∀ τ' : G.Derivation U,
      σ.decorationMass P τ' ((0 : Fin (σ.bound + 1)), false) ≤ c)
    {S : V} (τ : G.Derivation S) (hS : S ∈ C) (v : σ.Label) (hv : v.2 = false) :
    σ.decorationMass P τ v ≤ largestForcedStayRunMass G C P c (v.1 : ℕ) S * c := by
  have hM0 : ∀ k S, 0 ≤ largestForcedStayRunMass G C P c k S :=
    largestForcedStayRunMass_nonneg hPp hc0 hc1
  have hle_c : ∀ (k : ℕ) (S : V), largestForcedStayRunMass G C P c k S * c ≤ c := fun k S =>
    mul_le_of_le_one_left hc0 (largestForcedStayRunMass_le_one hPp hc0 hc1 k S)
  induction τ generalizing v with
  | @node S p ch ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
    by_cases hv0 : (v.1 : ℕ) = 0
    · have hv' : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hv0) hv
      rw [hv0, hv']
      exact (decorationMass_spent_le_largestExitRuleWalkMass_mul hPp hC hc0 hc1 hc _ hS).trans
        (mul_le_mul_of_nonneg_right
          (largestExitRuleWalkMass_le_largestForcedStayRunMass_zero hPp hc0 hc1 S) hc0)
    · have hside : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → ∀ w : σ.Label, w.2 = false →
          σ.decorationMass P (ch o.1 o.2) w ≤ c := fun o ho w hw =>
        (ih o.1 o.2 ho w hw).trans (hle_c _ _)
      have hmult : ∀ o : Σ U, Fin (G.mult S p U), G.mult S p o.1 ≠ 0 := fun o h0 => by
        have := o.2.isLt
        omega
      by_cases hg : HasExit G S
      · refine decorationMass_node_le_of_count_ne_zero hPp hC hS hv0 p ch hc0
          (fun o => largestForcedStayRunMass G C P c ((v.1 : ℕ) - 1) o.1 * c) hside ?_ ?_ ?_
        · intro o ho w hw hwt
          have h := ih o.1 o.2 ho w hw
          unfold target at hwt
          rw [if_pos hg] at hwt
          rwa [hwt] at h
        · intro o ho
          rw [keepRow_keptSet_of_isCyclicExitRule ⟨hnac, hg⟩ hv0]
          have hseg := stayRow_mul_largestForcedStayRunMass_le hPp hc0 hc1 ((v.1 : ℕ) - 1) hS
            ⟨hnac, hg⟩ p (hmult o)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)] at hseg
          calc stayRow G P S p * (largestForcedStayRunMass G C P c ((v.1 : ℕ) - 1) o.1 * c *
                c ^ (inComponentChildren G C S p - 1))
              = (stayRow G P S p * c ^ (inComponentChildren G C S p - 1) *
                  largestForcedStayRunMass G C P c ((v.1 : ℕ) - 1) o.1) * c := by ring
            _ ≤ largestForcedStayRunMass G C P c (v.1 : ℕ) S * c :=
                mul_le_mul_of_nonneg_right hseg hc0
        · intro hall
          rw [keepRow_keptSet_of_isCyclicExitRule ⟨hnac, hg⟩ hv0]
          have hns : ¬ IsStay G S p := by
            rintro ⟨U, hU, hpU⟩
            exact hall ⟨U, ⟨0, Nat.pos_of_ne_zero hpU⟩⟩ (hcomp ▸ hU)
          unfold stayRow
          rw [keepRow_of_not_mem (by simpa using hns)]
          exact mul_nonneg (hM0 _ _) hc0
      · refine decorationMass_node_le_of_count_ne_zero hPp hC hS hv0 p ch hc0
          (fun o => largestForcedStayRunMass G C P c (v.1 : ℕ) o.1 * c) hside ?_ ?_ ?_
        · intro o ho w hw hwt
          have h := ih o.1 o.2 ho w hw
          unfold target at hwt
          rw [if_neg hg] at hwt
          rwa [hwt] at h
        · intro o ho
          rw [keepRow_keptSet_of_isExitFree hPp ⟨hnac, hg⟩]
          have hstep := mul_largestForcedStayRunMass_le_of_isExitFree hPp hc0 hc1 (v.1 : ℕ) hS
            ⟨hnac, hg⟩ p (hmult o)
          calc P S p * (largestForcedStayRunMass G C P c (v.1 : ℕ) o.1 * c *
                c ^ (inComponentChildren G C S p - 1))
              = (P S p * c ^ (inComponentChildren G C S p - 1) *
                  largestForcedStayRunMass G C P c (v.1 : ℕ) o.1) * c := by ring
            _ ≤ largestForcedStayRunMass G C P c (v.1 : ℕ) S * c :=
                mul_le_mul_of_nonneg_right hstep hc0
        · intro hall
          obtain ⟨U, hU, hpU⟩ : IsStay G S p := by
            by_contra h
            exact hg ⟨p, h⟩
          exact absurd (hcomp ▸ hU) (hall ⟨U, ⟨0, Nat.pos_of_ne_zero hpU⟩⟩)

/-! ### Entering the component, at every setting -/

/-- The entry average, at a rule of `C`, of a function of the count is its average over the window
`{m, …, m + W − 1}` of the cyclic component `C`, `m` the minimum and `W` the width of `C`. -/
theorem sum_entryFactor_mul_count (hC : C ∈ cycComponents G) {U : V} (hU : U ∈ C) (g : ℕ → ℝ) :
    ∑ w : σ.Label, σ.entryFactor U w * g (w.1 : ℕ) =
      (σ.width ⟨C, hC⟩ : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (σ.width ⟨C, hC⟩), g (σ.minimum ⟨C, hC⟩ + i) := by
  obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hU
  have hD : cycComponentOf G hnac = ⟨C, hC⟩ := Subtype.ext hcomp
  have hW : σ.entryWidth U = σ.width ⟨C, hC⟩ := by
    unfold entryWidth
    rw [dif_neg hnac, hD]
  have hle := σ.minimum_add_width_le ⟨C, hC⟩
  unfold entryFactor
  rw [entryMin_of_mem hC rfl hU, hW]
  set m := σ.minimum ⟨C, hC⟩
  set W := σ.width ⟨C, hC⟩
  rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (σ.bound + 1), ∑ b : Bool, labelWindow false m W (k, b) * g (k : ℕ) =
      if m ≤ (k : ℕ) ∧ (k : ℕ) < m + W then (W : ℝ)⁻¹ * g (k : ℕ) else 0 := by
    intro k
    simp [labelWindow, ite_mul]
  rw [Finset.sum_congr rfl fun k _ => hinner k,
    Fin.sum_univ_eq_sum_range (fun k => if m ≤ k ∧ k < m + W then (W : ℝ)⁻¹ * g k else 0),
    ← Finset.sum_filter]
  have hfilter : (Finset.range (σ.bound + 1)).filter (fun k => m ≤ k ∧ k < m + W) =
      Finset.Ico m (m + W) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]

/-- **A derivation entering the component from outside, at every setting and every label**: if the
entry average of the decoration sums of every derivation from a rule of `C` is at most `B`, then a
derivation from a rule outside `C` having a node in `C` has, at every label, decoration sum at most
`B`. Here `C` is a cyclic component and `P` is proper. -/
theorem decorationMass_le_of_enters_of_entryAverage_le (hPp : G.IsProperLaw P)
    (hC : C ∈ cycComponents G) {B : ℝ}
    (hB : ∀ U ∈ C, ∀ τ' : G.Derivation U,
      ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P τ' w ≤ B)
    {T : V} (τ : G.Derivation T) (hT : T ∉ C) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C)
    (v : σ.Label) : σ.decorationMass P τ v ≤ B := by
  induction τ generalizing v with
  | @node T p ch ih =>
    obtain ⟨n, hn⟩ := hent
    cases n with
    | root => exact absurd hn hT
    | child U i n' =>
      set o₁ : Σ S, Fin (G.mult T p S) := ⟨U, i⟩ with ho₁
      have hfac : ∀ d : Option (Σ S, Fin (G.mult T p S)),
          ∑ w : σ.Label, σ.occFactor T v d o₁ w * σ.decorationMass P (ch U i) w ≤ B := by
        intro d
        by_cases hUC : U ∈ C
        · obtain ⟨hcompU, hnacU⟩ := component_eq_and_not_isAcyclicComponent hC hUC
          have hTU : U ∉ component G T := fun h => hT (by
            have h1 := component_eq_of_mem G h
            rw [hcompU] at h1
            exact h1 ▸ mem_component_self G T)
          have hocc : ∀ w, σ.occFactor T v d o₁ w = σ.entryFactor U w := by
            intro w
            unfold occFactor
            by_cases hacT : IsAcyclicComponent G T
            · rw [if_pos hacT, if_neg fun h => hnacU h.2]
            · rw [if_neg hacT, if_neg hTU]
          simp_rw [hocc]
          exact hB U hUC (ch U i)
        · exact sum_mul_le_of_ne_zero _ _ (σ.occFactor_nonneg _ _ _ _) (σ.sum_occFactor _ _ _ _)
            fun w _ => ih U i hUC ⟨n', hn⟩ w
      have h0 : ∀ d o, 0 ≤ ∑ w : σ.Label,
          σ.occFactor T v d o w * σ.decorationMass P (ch o.1 o.2) w := fun d o =>
        sum_occFactor_mul_nonneg hPp v ch d o
      have hprod : ∀ d, ∏ o, ∑ w : σ.Label,
          σ.occFactor T v d o w * σ.decorationMass P (ch o.1 o.2) w ≤ B := fun d =>
        (prod_le_apply_of_le_one _ (h0 d) (fun o => sum_occFactor_mul_le_one hPp v ch d o)
          o₁).trans (hfac d)
      rw [decorationMass_node_eq_keepRow_mul]
      have hcard : (0 : ℝ) < ((σ.designations T v p).card : ℝ) := by
        exact_mod_cast (σ.designations_nonempty T v p).card_pos
      refine (mul_le_of_le_one_left (mul_nonneg (inv_nonneg.mpr hcard.le)
        (Finset.sum_nonneg fun d _ => Finset.prod_nonneg fun o _ => h0 d o))
        (keepRow_keptSet_le_one hPp v p)).trans ?_
      rw [inv_mul_le_iff₀ hcard]
      refine (Finset.sum_le_sum fun d _ => hprod d).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]

/-- **The forced mass of an entering derivation, at every setting**: if the entry average of the
decoration sums of every derivation from a rule of `C` is at most `B`, then every derivation from
`s` having a node in `C` has forced mass at most `B`. Here `C` is a cyclic component and `P` is
proper and subcritical; every minimum, every width and the switch are arbitrary. -/
theorem forcedLaw_singleton_le_of_entryAverage_le {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {B : ℝ}
    (hB : ∀ U ∈ C, ∀ τ' : G.Derivation U,
      ∑ w : σ.Label, σ.entryFactor U w * σ.decorationMass P τ' w ≤ B)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal B := by
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub]
  simp_rw [← ENNReal.ofReal_mul (σ.startLaw_nonneg s _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ =>
    mul_nonneg (σ.startLaw_nonneg s v) (decorationMass_nonneg hPp.1 τ v)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hsC : s ∈ C
  · have hs : ∀ v, σ.startLaw s v = σ.entryFactor s v := fun v => by
      unfold startLaw
      rw [if_neg (component_eq_and_not_isAcyclicComponent hC hsC).2]
    simp_rw [hs]
    exact hB s hsC τ
  · exact sum_mul_le_of_ne_zero _ _ (σ.startLaw_nonneg s) (σ.sum_startLaw s) fun v _ =>
      decorationMass_le_of_enters_of_entryAverage_le hPp hC hB τ hsC hent v

/-! ### The heaviest forced mass, at every setting -/

/-- Every derivation from `s` having a node in `C` has forced mass at most the average, over the
counts of the range of `C`, of the per-round bound at each count, at any `c ≤ 1` at least the
largest spent mass of `C` at the setting. Here `C` is a cyclic component, `P` is proper and
subcritical, and the setting is arbitrary. -/
theorem forcedLaw_singleton_le_average_rounds_of_le {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {c : ℝ}
    (hc : σ.largestSpentMass P C ≤ c) (hc1 : c ≤ 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal ((σ.width ⟨C, hC⟩ : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (σ.width ⟨C, hC⟩), c *
        roundFactor G C P c ^ ((σ.minimum ⟨C, hC⟩ + i) / exitRuleCount G C)) := by
  have hc0 := (largestSpentMass_nonneg (σ := σ) hPp.1 C).trans hc
  refine forcedLaw_singleton_le_of_entryAverage_le hPp hPsub hC (fun U hU τ' => ?_) τ hent
  rw [← sum_entryFactor_mul_count hC hU (fun k => c * roundFactor G C P c ^ (k / exitRuleCount G
      C))]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw : σ.entryFactor U w = 0
  · rw [hw, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (labelWindow_nonneg _ _ _ _)
    rw [mul_comm]
    exact (decorationMass_le_forcedStayRun_of_spent_le hPp hC hc0 hc1
      (fun _ hU' τ'' => (decorationMass_le_largestSpentMass hPp hU' τ'').trans hc) τ' hU w
      ((labelWindow_ne_zero_iff _ _ _ _).mp hw).1).trans (mul_le_mul_of_nonneg_right
        (largestForcedStayRunMass_le_roundFactor_pow hPp hc0 hc1 _ U) hc0)

/-- Every derivation from `s` having a node in `C` has forced mass at most `c · f_round ^ (m / g_C)`
(floor division), `m` the minimum of `C`, `f_round` the round factor of `C` at `c` and
`g_C = exitRuleCount G C`, at any `c ≤ 1` at least the largest spent mass of `C` at the setting.
Here `C` is a cyclic component, `P` is proper and subcritical, and the setting is arbitrary. -/
theorem forcedLaw_singleton_le_rounds_of_spent_le {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {c : ℝ}
    (hc : σ.largestSpentMass P C ≤ c) (hc1 : c ≤ 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
      (c * roundFactor G C P c ^ (σ.minimum ⟨C, hC⟩ / exitRuleCount G C)) := by
  have hc0 := (largestSpentMass_nonneg (σ := σ) hPp.1 C).trans hc
  refine (forcedLaw_singleton_le_average_rounds_of_le hPp hPsub hC hc hc1 τ hent).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hW : (0 : ℝ) < (σ.width ⟨C, hC⟩ : ℝ) := by exact_mod_cast σ.width_pos ⟨C, hC⟩
  rw [inv_mul_le_iff₀ hW]
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (roundFactor_nonneg hPp hc0 hc1) (roundFactor_le_one hPp hc0 hc1)
    (Nat.div_le_div_right (Nat.le_add_right (σ.minimum ⟨C, hC⟩) i))) hc0).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Every derivation from `s` having a node in `C` has forced mass at most `c · f_C ^ m`, `m` the
minimum of `C` and `f_C` the forced-stay factor of `C` at `c`, at any `c ≤ 1` at least the largest
spent mass of `C` at the setting. Here `C` is a cyclic component, `P` is proper and subcritical, and
the setting is arbitrary. -/
theorem forcedLaw_singleton_le_spine_of_spent_le {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {c : ℝ}
    (hc : σ.largestSpentMass P C ≤ c) (hc1 : c ≤ 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
      (c * forcedStayFactor G C P c ^ σ.minimum ⟨C, hC⟩) := by
  have hc0 := (largestSpentMass_nonneg (σ := σ) hPp.1 C).trans hc
  refine forcedLaw_singleton_le_of_entryAverage_le hPp hPsub hC (fun U hU τ' => ?_) τ hent
  refine sum_mul_le_of_ne_zero _ _ (fun w => labelWindow_nonneg _ _ _ _)
    (sum_labelWindow _ (σ.entryWidth_pos U) (σ.entryMin_add_entryWidth_le U)) fun w hw => ?_
  obtain ⟨h1, h2, -⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hw
  rw [entryMin_of_mem hC rfl hU] at h2
  rw [mul_comm]
  exact (decorationMass_le_forcedStayRun_of_spent_le hPp hC hc0 hc1
    (fun _ hU' τ'' => (decorationMass_le_largestSpentMass hPp hU' τ'').trans hc) τ' hU w h1).trans
    (mul_le_mul_of_nonneg_right ((largestForcedStayRunMass_le_forcedStayFactor_pow hPp hc0 hc1 _
        U).trans
      (pow_le_pow_of_le_one (forcedStayFactor_nonneg hPp hc0 hc1)
        (forcedStayFactor_le_one hPp hc0 hc1) h2)) hc0)

/-- **The heaviest mass is at most the average over the drawn counts of the per-round bound**: at
every setting, for a proper subcritical law `P`, every derivation from `s` having a node in the
cyclic component `C` has forced mass at most the average, over the counts `ℓ = m, …, m + W − 1` of
the range of `C`, of `c · f_round ^ (ℓ / g_C)`, where `c` is the largest spent mass of `C` at the
setting, `f_round` the round factor of `C` at `c` and `g_C = exitRuleCount G C` (floor division). -/
theorem forcedLaw_singleton_le_average_rounds {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal ((σ.width ⟨C, hC⟩ : ℝ)⁻¹ *
      ∑ i ∈ Finset.range (σ.width ⟨C, hC⟩), σ.largestSpentMass P C *
        roundFactor G C P (σ.largestSpentMass P C) ^
          ((σ.minimum ⟨C, hC⟩ + i) / exitRuleCount G C)) := by
  exact forcedLaw_singleton_le_average_rounds_of_le hPp hPsub hC le_rfl
    (largestSpentMass_le_one hPp C) τ hent

/-- **The heaviest mass falls geometrically per round of the exit rules, at every setting**: for a
proper subcritical law `P`, every derivation from `s` having a node in the cyclic component `C` has
forced mass at most `c · f_round ^ (m / g_C)`, where `m` is the minimum of `C`, `c` the largest
spent mass of `C` at the setting, `f_round` the round factor of `C` at `c` and
`g_C = exitRuleCount G C` (floor division). Every minimum, every width and the switch are arbitrary.
-/
theorem forcedLaw_singleton_le_spent_rounds {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (σ.largestSpentMass P C *
      roundFactor G C P (σ.largestSpentMass P C) ^ (σ.minimum ⟨C, hC⟩ / exitRuleCount G C)) := by
  exact forcedLaw_singleton_le_rounds_of_spent_le hPp hPsub hC le_rfl
    (largestSpentMass_le_one hPp C) τ hent

/-- **The heaviest mass falls geometrically in the minimum, at every setting**: for a proper
subcritical law `P`, every derivation from `s` having a node in the cyclic component `C` has forced
mass at most `c · f_C ^ m`, where `m` is the minimum of `C`, `c` the largest spent mass of `C` at
the setting and `f_C` the forced-stay factor of `C` at `c`. Every minimum, every width and the
switch are arbitrary. -/
theorem forcedLaw_singleton_le_spent_spine {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (σ.largestSpentMass P C *
      forcedStayFactor G C P (σ.largestSpentMass P C) ^ σ.minimum ⟨C, hC⟩) := by
  exact forcedLaw_singleton_le_spine_of_spent_le hPp hPsub hC le_rfl
    (largestSpentMass_le_one hPp C) τ hent

/-- **The heaviest mass falls geometrically in the minimum, uniformly over the settings**: for a
proper, strictly positive, subcritical law `P` and a cyclic component `C`, one number `c` with
`0 ≤ c < 1` serves every setting: every derivation from `s` having a node in `C` has forced mass at
most `c · f_round ^ (m / g_C)` and at most `c · f_C ^ m`, where `m` is the minimum of `C` at the
setting and `f_round`, `f_C` are the round factor and the forced-stay factor of `C` at `c`. By
`Laps.roundFactor_lt_one_iff`, `f_round < 1` exactly when every round of `C` is lossy. -/
theorem exists_lt_one_forall_forcedLaw_singleton_le {s : V} (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (σ : DecoratedSkeleton G) (τ : G.Derivation s),
      (∃ n : DerivationNodes.Node τ, n.rule ∈ C) →
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
          (c * forcedStayFactor G C P c ^ σ.minimum ⟨C, hC⟩) ∧
        σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal
          (c * roundFactor G C P c ^ (σ.minimum ⟨C, hC⟩ / exitRuleCount G C)) := by
  obtain ⟨c, hc0, hc1, hc⟩ := exists_lt_one_forall_largestSpentMass_le hPp hPpos hC
  exact ⟨c, hc0, hc1, fun σ τ hent =>
    ⟨forcedLaw_singleton_le_spine_of_spent_le hPp hPsub hC (hc σ) hc1.le τ hent,
      forcedLaw_singleton_le_rounds_of_spent_le hPp hPsub hC (hc σ) hc1.le τ hent⟩⟩

/-! ### Every width of the component, nothing forced below it -/

/-- **The heaviest mass falls geometrically per round of the exit rules, at every width**: at a
setting with minimum `m` and any width on a cyclic component `C`, where every other cyclic component
reachable from `C` has minimum `0` and width one, for a proper subcritical law `P`, every derivation
from `s` having a node in `C` has forced mass at most `c_C · f_round ^ (m / g_C)`, where `c_C` is
the largest subtree mass of `C`, `f_round` the round factor of `C` at `c_C` and
`g_C = exitRuleCount G C` (floor division). The ranges of the components `C` does not reach and the
switch are arbitrary. -/
theorem forcedLaw_singleton_le_rounds_of_below {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C *
      roundFactor G C P (largestSubtreeMass G P C) ^ (m / exitRuleCount G C)) := by
  have h := forcedLaw_singleton_le_spent_rounds (σ := σ) hPp hPsub hC τ hent
  rwa [largestSpentMass_eq_largestSubtreeMass hPp hC hbelow, hmin] at h

/-- **The heaviest mass falls geometrically in the minimum, at every width**: at a setting with
minimum `m` and any width on a cyclic component `C`, where every other cyclic component reachable
from `C` has minimum `0` and width one, for a proper subcritical law `P`, every derivation from `s`
having a node in `C` has forced mass at most `c_C · f_C ^ m`, where `c_C` is the largest subtree
mass of `C` and `f_C` the forced-stay factor of `C` at `c_C`. -/
theorem forcedLaw_singleton_le_spine_of_below {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C *
      forcedStayFactor G C P (largestSubtreeMass G P C) ^ m) := by
  have h := forcedLaw_singleton_le_spent_spine (σ := σ) hPp hPsub hC τ hent
  rwa [largestSpentMass_eq_largestSubtreeMass hPp hC hbelow, hmin] at h

/-- **The heaviest mass falls geometrically per forced stay, at every width**: at a setting with
minimum `m` and any width on a cyclic component `C`, where every other cyclic component reachable
from `C` has minimum `0` and width one, for a proper subcritical law `P`, when the round factor
`f_round` of `C` at its largest subtree mass `c_C` is positive, every derivation from `s` having a
node in `C` has forced mass at most `(c_C / f_round) · (f_round ^ (1 / g_C)) ^ m`, with
`g_C = exitRuleCount G C`. -/
theorem forcedLaw_singleton_le_perForcedStay_of_below {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m)
    (hbelow : ∀ D : G.CycComponent, D ≠ ⟨C, hC⟩ →
      (∃ S ∈ C, ∃ U ∈ D.1, ReachByStep G S U) → σ.minimum D = 0 ∧ σ.width D = 1)
    (hf : 0 < roundFactor G C P (largestSubtreeMass G P C))
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C /
      roundFactor G C P (largestSubtreeMass G P C) *
        (roundFactor G C P (largestSubtreeMass G P C) ^ (1 / (exitRuleCount G C : ℝ))) ^ m) := by
  exact (forcedLaw_singleton_le_rounds_of_below hPp hPsub hC hmin hbelow τ hent).trans
    (ENNReal.ofReal_le_ofReal (mul_pow_div_le_div_mul_rpow_pow hf
      (roundFactor_le_one hPp (largestSubtreeMass_nonneg hPp.1 C)
        (largestSubtreeMass_le_one hPp C)) (largestSubtreeMass_nonneg hPp.1 C) m _))

end DecoratedSkeleton

end Laps

end PricedGrammars
