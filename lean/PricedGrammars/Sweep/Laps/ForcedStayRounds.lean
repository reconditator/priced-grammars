/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSpineBound
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Rounds of the exit rules: bounds on the forced masses per round and per forced stay

Fix a grammar `G`, a set `C` of rules (in practice a cyclic component) and a law `P`, with side
references priced at `c`. A segment of `C` (`Laps.Segment`) is a forced stay at an exit rule and the
walk from its continuation down to the next exit rule, its *arrival exit rule*. A *round* of `C` is
`g_C = exitRuleCount G C` consecutive segments, each starting at the exit rule the previous
segment's walk arrives at; the *round factor* `f_round` is the supremum of the products of the
segment masses over the rounds. When the forced-stay factor `f_C` is one because some exit rule's
only stay leads straight to another exit rule, the round factor can still be below one, and the
heaviest forced mass then falls geometrically per round of the exit rules, hence per forced stay.

The per-round bound follows the chain (the forced path) of a derivation entering `C` under the
forced law at minimum `m` and width one: from a rule of `C` at count `k` the decoration sum is at
most the largest mass of a *forced-stay run* (an exit-rule walk followed by `k` chained segments)
times `c_C`; a run's `k` segments contain `k / g_C` disjoint rounds, and every other segment weighs
at most one.

## Main definitions

* `Laps.ExitRuleWalk.arrival`, `Laps.Segment.arrival` — the exit rule a walk arrives at.
* `Laps.SegmentChain` — `k` segments, each after the first starting at the arrival exit rule
  of the previous one; `SegmentChain.mass` (the product of the segment masses),
  `SegmentChain.IsLossy` (some segment is lossy), `SegmentChain.slice`, `SegmentChain.cons`.
* `Laps.Round` — a chain of `exitRuleCount G C` segments.
* `Laps.roundFactor` — the supremum of the round masses.
* `Laps.ForcedStayRun`, `Laps.largestForcedStayRunMass` — an exit-rule walk followed by a
  chain of `k` segments from its arrival exit rule, and the supremum of their masses.

## Main results

All bounds are for a proper law `P` and `0 ≤ c ≤ 1`.

* `Laps.SegmentChain.mass_le_one`, `Laps.roundFactor_nonneg`,
  `Laps.roundFactor_le_one`, `Laps.Round.mass_le_roundFactor`;
  `Laps.roundFactor_le_forcedStayFactor_pow` — `f_round ≤ f_C ^ g_C`.
* `Laps.roundFactor_lt_one_iff` — for `0 ≤ c < 1`: `f_round < 1` exactly when every
  round contains a lossy segment (a production of conditional probability below one or a side
  reference); `Laps.Segment.exists_lt_one_forall_isLossy_mass_le` — one bound below one
  for the masses of all lossy segments.
* `Laps.roundFactor_lt_one_iff_not_isNoChoice` — for a strictly positive law, a cyclic component `C`
  of a productive grammar and `0 ≤ c < 1`: `f_round < 1` exactly when `C` has choice, that is when
  `Laps.IsNoChoice` fails. Its halves: `Laps.Round.isLossy_of_not_isNoChoice` — on a cyclic
  component with choice and an exit rule every round is lossy, at a strictly positive law;
  `Laps.roundFactor_eq_one_of_isNoChoice` — on a cyclic component without choice of a productive
  grammar the round factor is one at every `c`.
* `Laps.SegmentChain.mass_le_roundFactor_pow_div` — a chain of `k` segments weighs at
  most `f_round ^ (k / g_C)` (floor division).
* `Laps.DecoratedSkeleton.decorationMass_le_forcedStayRun` — width one everywhere and minimum `0`
  off `C`: from a rule `S` of `C` at a label with the bit off and count `k`, the decoration sum is
  at most the largest forced-stay-run mass from `S` with `k` forced stays times `c_C`.
* `Laps.DecoratedSkeleton.decorationMass_le_of_enters_of_le`,
  `Laps.DecoratedSkeleton.forcedLaw_singleton_le_of_le` — any bound `B` on the decoration sums from
  the rules of `C` at count `m` with the bit off bounds the decoration sum at `(0, false)` of every
  derivation entering `C` from a rule outside it, and the forced mass of every derivation having a
  node in `C` (minimum `m` on `C`, width one everywhere, minimum `0` elsewhere; for the forced law
  also the switch off and `P` subcritical).
* `Laps.DecoratedSkeleton.forcedLaw_singleton_le_rounds` — the headline, in the same setting:
  every derivation having a node in `C` has forced mass at most
  `c_C · f_round ^ (m / g_C)`, `c_C` the largest subtree mass and `f_round` the round factor at
  `c_C`.
* `Laps.mul_pow_div_le_div_mul_rpow_pow` — for `0 < f ≤ 1`, `0 ≤ c` and every `g`:
  `c · f ^ (m / g) ≤ (c / f) · (f ^ (1 / g)) ^ m`;
  `Laps.DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay` — hence, when `f_round > 0`, the
  forced mass is at most `(c_C / f_round) · (f_round ^ (1 / g_C)) ^ m`.

## Modeling decisions

* **Chaining at arrival exit rules.** Segment `i + 1` of a chain starts at the exit rule segment
  `i`'s walk arrives at (`SegmentChain.chain`); a forced-stay run's first segment starts at the
  arrival exit rule of its leading walk. These are exactly the successive forced stays along the
  forced path (the chain) of a derivation at width one.
* **`g_C` is the number of exit rules of `C`** (`exitRuleCount`), also on a component with several
  cycles: a round is `g_C` consecutive segments whichever exit rules they visit, so a round need not
  visit every exit rule, and may visit one exit rule several times. On a component that is a single
  cycle, `g_C` consecutive segments make one turn of its exit rules (a reading, not proved here).
* **Junk values.** `roundFactor` is `0` when `C` has no round (a real `iSup` over an empty type);
  when `exitRuleCount G C = 0` there is exactly one round, the empty chain, of mass `1`, so
  `roundFactor = 1` and the per-round bound reads `c_C`. `largestForcedStayRunMass` is `0` when
  there is no run. In `mul_pow_div_le_div_mul_rpow_pow` at `g = 0` Lean reads `m / 0 = 0` and
  `1 / (0 : ℝ) = 0`, and the inequality holds as stated.
* **Rounds as chains.** `Round G C` is the abbreviation `SegmentChain G C (exitRuleCount G C)`, so
  its mass and lossiness are `SegmentChain.mass` and `SegmentChain.IsLossy`.
* The setting's rows name the law of the labelled derivations; a generator draws from their
  draw law, and their door share vector is not formed. Nothing here edits a row; `stayRow` names a
  conditional probability of `P`.

## Scope

The per-round bound is stated under the hypotheses of the per-segment one
(`Laps.DecoratedSkeleton.forcedLaw_singleton_le_spine`): width one on every cyclic component,
minimum `0` on every other cyclic component, the switch off, a proper subcritical base.
`PricedGrammars.Sweep.Laps.ForcedStayRoundsAnyWidth` proves it at every width of `C`, with the
switch in either position and with no condition on a component that `C` does not reach, and treats
every other setting. The bound does not use strict positivity or admissibility. It is on a point
mass, not on an event, and is not claimed tight. It falls geometrically only when `f_round < 1`,
which `roundFactor_lt_one_iff_not_isNoChoice` characterises at a strictly positive law of a
productive grammar. That `f_round < 1` can hold where the forced-stay factor is one is not shown
here; `RoundFactorWitness.forcedStayFactor_eq_one_and_roundFactor_lt_one`, in
`PricedGrammars.Witness.RoundFactorWitness`, shows it on one grammar. The per-forced-stay form needs
`f_round > 0`.

## Tags

round, exit rule, segment, forced-stay factor, round factor, forced law, chain
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {C : Finset V}

/-! ### Arrival exit rules -/

namespace ExitRuleWalk

/-- **The arrival exit rule** of an exit-rule walk: the exit rule of `C` at which it stops. -/
def arrival : ∀ {S : V}, ExitRuleWalk G C S → V
  | S, .arrive _ _ => S
  | _, .step _ _ _ _ w => w.arrival

end ExitRuleWalk

/-- **The arrival exit rule** of a segment: the exit rule its walk arrives at. -/
def Segment.arrival (s : Segment G C) : V := s.walk.arrival

/-! ### Chains of segments and rounds -/

/-- **A chain of `k` segments** of `C`: segments `0, …, k − 1`, each after the first starting at
the exit rule the previous segment's walk arrives at. -/
structure SegmentChain (G : Skeleton V) (C : Finset V) (k : ℕ) where
  /-- The segments, in order. -/
  segs : Fin k → Segment G C
  /-- Each segment after the first starts at the arrival exit rule of the previous one. -/
  chain : ∀ (i : ℕ) (h : i + 1 < k),
    (segs ⟨i + 1, h⟩).exitRule = (segs ⟨i, Nat.lt_of_succ_lt h⟩).arrival

/-- **A round** of `C`: a chain of `exitRuleCount G C` segments. -/
abbrev Round (G : Skeleton V) (C : Finset V) : Type := SegmentChain G C (exitRuleCount G C)

namespace SegmentChain

variable {k : ℕ}

/-- **The mass** of a chain of segments: the product of its segments' masses. -/
def mass (ch : SegmentChain G C k) (P : G.ProdFun) (c : ℝ) : ℝ := ∏ i, (ch.segs i).mass P c

/-- **A lossy chain**: one of its segments is lossy. -/
def IsLossy (ch : SegmentChain G C k) (P : G.ProdFun) : Prop := ∃ i, (ch.segs i).IsLossy P

/-- **The sub-chain** of `l` consecutive segments starting at position `a`. -/
def slice (ch : SegmentChain G C k) (a l : ℕ) (h : a + l ≤ k) : SegmentChain G C l where
  segs t := ch.segs ⟨a + t, by omega⟩
  chain i hi := ch.chain (a + i) (by omega)

/-- **A chain with one more segment in front**: `s`, then `ch`, where `ch` starts at the exit rule
`s` arrives at. -/
def cons (s : Segment G C) (ch : SegmentChain G C k)
    (h : ∀ hk : 0 < k, (ch.segs ⟨0, hk⟩).exitRule = s.arrival) : SegmentChain G C (k + 1) where
  segs := Fin.cons s ch.segs
  chain i hi := by
    rcases i with _ | i
    · exact h (by omega)
    · exact ch.chain i (by omega)

variable {P : G.ProdFun} {c : ℝ}

theorem mass_cons (s : Segment G C) (ch : SegmentChain G C k)
    (h : ∀ hk : 0 < k, (ch.segs ⟨0, hk⟩).exitRule = s.arrival) :
    (cons s ch h).mass P c = s.mass P c * ch.mass P c := by
  simp only [mass, cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem mass_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ch : SegmentChain G C k) : 0 ≤ ch.mass P c :=
  Finset.prod_nonneg fun i _ => (ch.segs i).mass_nonneg hP hc0 hc1

/-- **A chain of segments has mass at most one.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ch : SegmentChain G C k) : ch.mass P c ≤ 1 :=
  Finset.prod_le_one (fun i _ => (ch.segs i).mass_nonneg hP hc0 hc1)
    fun i _ => (ch.segs i).mass_le_one hP hc0 hc1

/-- A chain that is not lossy has mass one. Here `P` is proper. -/
theorem mass_eq_one_of_not_isLossy (hP : G.IsProperLaw P) (ch : SegmentChain G C k)
    (h : ¬ ch.IsLossy P) : ch.mass P c = 1 := by
  exact Finset.prod_eq_one fun i _ =>
    (ch.segs i).mass_eq_one_of_not_isLossy hP fun hi => h ⟨i, hi⟩

/-- The mass of a chain as a product over `range k` of a function on `ℕ`. -/
theorem mass_eq_prod_range (ch : SegmentChain G C k) :
    ch.mass P c = ∏ i ∈ Finset.range k,
      if h : i < k then (ch.segs ⟨i, h⟩).mass P c else 1 := by
  rw [mass, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => by simp

end SegmentChain

/-- **The round factor** of `C` under rows `P`, pricing side references at `c`: the supremum of
the masses of the rounds of `C`. JUNK VALUES: `0` when `C` has no round, and `0` if the masses
were unbounded (excluded for a proper law and `0 ≤ c ≤ 1`, `SegmentChain.mass_le_one`). -/
def roundFactor (G : Skeleton V) (C : Finset V) (P : G.ProdFun) (c : ℝ) : ℝ :=
  ⨆ r : Round G C, r.mass P c

section RoundFactor

variable {P : G.ProdFun} {c : ℝ}

theorem bddAbove_range_round_mass (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    BddAbove (Set.range fun r : Round G C => r.mass P c) :=
  ⟨1, by rintro _ ⟨r, rfl⟩; exact r.mass_le_one hP hc0 hc1⟩

/-- **The mass of a round is at most the round factor.** Here `P` is proper and the price `c` of a
side reference satisfies `0 ≤ c ≤ 1`. -/
theorem Round.mass_le_roundFactor (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (r : Round G C) : r.mass P c ≤ roundFactor G C P c :=
  le_ciSup (bddAbove_range_round_mass hP hc0 hc1) r

/-- **The round factor is nonnegative.** Here `P` is proper and the price `c` of a side reference
satisfies `0 ≤ c ≤ 1`. -/
theorem roundFactor_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ roundFactor G C P c :=
  Real.iSup_nonneg fun r => r.mass_nonneg hP hc0 hc1

/-- **The round factor is at most one.** Here `P` is proper and the price `c` of a side reference
satisfies `0 ≤ c ≤ 1`. -/
theorem roundFactor_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    roundFactor G C P c ≤ 1 :=
  Real.iSup_le (fun r => r.mass_le_one hP hc0 hc1) zero_le_one

/-- **The round factor is at most the forced-stay factor to the power `g_C`.** A round is
`exitRuleCount G C` segments, each of mass at most `forcedStayFactor G C P c`. Here `P` is proper
and the price `c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem roundFactor_le_forcedStayFactor_pow (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    roundFactor G C P c ≤ forcedStayFactor G C P c ^ exitRuleCount G C := by
  have h0 := forcedStayFactor_nonneg (C := C) hP hc0 hc1
  refine Real.iSup_le (fun r => ?_) (pow_nonneg h0 _)
  refine (Finset.prod_le_prod (fun i _ => (r.segs i).mass_nonneg hP hc0 hc1) fun i _ =>
    (r.segs i).mass_le_forcedStayFactor hP hc0 hc1).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For `0 ≤ c < 1` a common bound below one holds for the masses of all lossy segments. Here `P` is
proper. -/
theorem Segment.exists_lt_one_forall_isLossy_mass_le (hP : G.IsProperLaw P) (hc0 : 0 ≤ c)
    (hc1 : c < 1) : ∃ θ < 1, ∀ s : Segment G C, s.IsLossy P → s.mass P c ≤ θ := by
  obtain ⟨θ, hθ1, hf, hg⟩ := exists_bound_of_lt_one
    (fun e : Σ S : V, G.Production S => P e.1 e.2 * c ^ (inComponentChildren G C e.1 e.2 - 1))
    (fun e : Σ S : V, G.Production S => stayRow G P e.1 e.2 * c ^ (inComponentChildren G C e.1 e.2
        - 1))
  refine ⟨θ, hθ1, fun s h => ?_⟩
  have hx0 := stayRow_nonneg hP.1 s.exitRule s.stay
  have hx1 := stayRow_le_one hP.1 s.exitRule s.stay
  have hfac := stepFactor_mem hc0 hc1.le hx0 hx1 (inComponentChildren G C s.exitRule s.stay)
  have hw := s.walk.mass_nonneg_and_le_one hP hc0 hc1.le
  change stayRow G P s.exitRule s.stay * c ^ (inComponentChildren G C s.exitRule s.stay - 1) *
    s.walk.mass P c ≤ θ
  rcases h with h | h | h
  · exact (mul_le_of_le_one_right hfac.1 hw.2).trans
      (hg ⟨s.exitRule, s.stay⟩ (stepFactor_lt_one hc0 hc1 hx0 hx1 (Or.inl h)))
  · exact (mul_le_of_le_one_right hfac.1 hw.2).trans
      (hg ⟨s.exitRule, s.stay⟩ (stepFactor_lt_one hc0 hc1 hx0 hx1 (Or.inr h)))
  · exact (mul_le_of_le_one_left hw.1 hfac.2).trans
      (s.walk.mass_le_of_isLossy hP hc0 hc1 (fun S q => hf ⟨S, q⟩) h)

/-- **The round factor is below one exactly when every round is lossy**: for a proper law and
`0 ≤ c < 1`, `roundFactor G C P c < 1` if and only if every round of `C` contains a segment with a
production of conditional probability below one or a side reference. -/
theorem roundFactor_lt_one_iff (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    roundFactor G C P c < 1 ↔ ∀ r : Round G C, r.IsLossy P := by
  constructor
  · intro h r
    by_contra hr
    have := (r.mass_le_roundFactor hP hc0 hc1.le).trans_lt h
    rw [r.mass_eq_one_of_not_isLossy hP hr] at this
    exact lt_irrefl _ this
  · intro h
    obtain ⟨θ, hθ1, hθ⟩ := Segment.exists_lt_one_forall_isLossy_mass_le (C := C) hP hc0 hc1
    rcases isEmpty_or_nonempty (Round G C) with hE | hE
    · rw [roundFactor, Real.iSup_of_isEmpty]
      exact zero_lt_one
    refine lt_of_le_of_lt (ciSup_le fun r => ?_) hθ1
    obtain ⟨i, hi⟩ := h r
    rw [SegmentChain.mass, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right ((r.segs i).mass_nonneg hP hc0 hc1.le)
      (Finset.prod_le_one (fun j _ => (r.segs j).mass_nonneg hP hc0 hc1.le)
        fun j _ => (r.segs j).mass_le_one hP hc0 hc1.le)).trans (hθ _ hi)

/-- **A chain of `k` segments weighs at most the round factor to the number of complete rounds it
contains**, `k / exitRuleCount G C` (floor division): its first `(k / g) · g` segments form `k / g`
rounds, and every remaining segment weighs at most one. Here `P` is proper and the price `c` of a
side reference satisfies `0 ≤ c ≤ 1`. -/
theorem SegmentChain.mass_le_roundFactor_pow_div (hP : G.IsProperLaw P) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) {k : ℕ} (ch : SegmentChain G C k) :
    ch.mass P c ≤ roundFactor G C P c ^ (k / exitRuleCount G C) := by
  set g := exitRuleCount G C with hg
  set n := k / g with hn
  set a : ℕ → ℝ := fun i => if h : i < k then (ch.segs ⟨i, h⟩).mass P c else 1 with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => by
    simp only [ha]; split_ifs
    · exact Segment.mass_nonneg hP hc0 hc1 _
    · exact zero_le_one
  have ha1 : ∀ i, a i ≤ 1 := fun i => by
    simp only [ha]; split_ifs
    · exact Segment.mass_le_one hP hc0 hc1 _
    · exact le_rfl
  have hng : n * g ≤ k := Nat.div_mul_le_self k g
  have hblock : ∀ j, ∏ i ∈ Finset.range (j * g), a i =
      ∏ x ∈ Finset.range j, ∏ t ∈ Finset.range g, a (x * g + t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Finset.prod_range_add, ih, Finset.prod_range_succ]
  rw [SegmentChain.mass_eq_prod_range]
  calc ∏ i ∈ Finset.range k, a i
      = (∏ i ∈ Finset.range (n * g), a i) * ∏ x ∈ Finset.range (k - n * g), a (n * g + x) := by
        rw [← Finset.prod_range_add, Nat.add_sub_cancel' hng]
    _ ≤ ∏ i ∈ Finset.range (n * g), a i :=
        mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => ha0 i)
          (Finset.prod_le_one (fun i _ => ha0 _) fun i _ => ha1 _)
    _ = ∏ x ∈ Finset.range n, ∏ t ∈ Finset.range g, a (x * g + t) := hblock n
    _ ≤ ∏ _x ∈ Finset.range n, roundFactor G C P c := by
        refine Finset.prod_le_prod (fun x _ => Finset.prod_nonneg fun t _ => ha0 _)
          fun x hx => ?_
        have hx' : (x + 1) * g ≤ k :=
          le_trans (Nat.mul_le_mul_right g (Finset.mem_range.mp hx)) hng
        have hxg : x * g + g ≤ k := by rw [← Nat.succ_mul]; exact hx'
        have heq : ∏ t ∈ Finset.range g, a (x * g + t) =
            (ch.slice (x * g) g hxg).mass P c := by
          rw [SegmentChain.mass_eq_prod_range]
          refine Finset.prod_congr rfl fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          simp only [ha, SegmentChain.slice, dif_pos ht', dif_pos (show x * g + t < k by omega)]
        rw [heq]
        exact Round.mass_le_roundFactor hP hc0 hc1 (ch.slice (x * g) g hxg)
    _ = roundFactor G C P c ^ n := by simp

end RoundFactor

/-! ### Rounds of a component with choice -/

section Choice

variable {P : G.ProdFun} {c : ℝ}

/-- A rule of a cyclic component whose stays are all one production `q`, with at most one
in-component child, has exactly one stay, with exactly one in-component child, and references no
other rule of the component than that child. -/
theorem existsUnique_isStay_and_eq_child (hC : C ∈ cycComponents G) {S T : V} (hS : S ∈ C)
    (hT : T ∈ C) {q : G.Production S} (hqT : G.mult S q T ≠ 0)
    (honly : ∀ r : G.Production S, IsStay G S r → r = q) (hq : inComponentChildren G C S q ≤ 1) :
    ((∃! p : G.Production S, IsStay G S p) ∧
      ∀ p : G.Production S, IsStay G S p → inComponentChildren G C S p = 1) ∧
    ∀ U ∈ C, Refs G S U → U = T := by
  have hle : ∀ U ∈ C, G.mult S q U ≤ inComponentChildren G C S q := fun U hU =>
    Finset.single_le_sum (f := fun U => G.mult S q U) (fun _ _ => Nat.zero_le _) hU
  refine ⟨⟨⟨q, isStay_of_mult_ne_zero hC hS hqT hT, honly⟩, fun p hp => ?_⟩, ?_⟩
  · obtain rfl := honly p hp
    have := hle T hT
    omega
  · rintro U hU ⟨r, hr⟩
    obtain rfl := honly r (isStay_of_mult_ne_zero hC hS hr hU)
    by_contra hne
    have hsum := Finset.sum_le_sum_of_subset (f := fun U => G.mult S r U)
      (Finset.insert_subset hU (Finset.singleton_subset_iff.2 hT))
    rw [Finset.sum_pair hne] at hsum
    have : G.mult S r U + G.mult S r T ≤ 1 := hsum.trans hq
    omega

/-- An exit-rule walk of `C` arrives at an exit rule of `C`. -/
theorem ExitRuleWalk.arrival_mem_and_isCyclicExitRule :
    ∀ {S : V} (w : ExitRuleWalk G C S), w.arrival ∈ C ∧ IsCyclicExitRule G w.arrival
  | _, .arrive hS hg => ⟨hS, hg⟩
  | _, .step _ _ _ _ w => w.arrival_mem_and_isCyclicExitRule

/-- **The rules a walk without loss passes have no choice.** For an exit-rule walk of a cyclic
component `C` that is not lossy there is a set `K` of rules, the ones it passes before its arrival,
such that its first rule is in `K` or is the arrival, every rule of `K` has exactly one stay, with
one in-component child, and every rule of `C` that a rule of `K` references is in `K` or is the
arrival. Here `P` is proper and strictly positive. -/
theorem ExitRuleWalk.exists_closed_of_not_isLossy (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hC : C ∈ cycComponents G) : ∀ {S : V} (w : ExitRuleWalk G C S), ¬ w.IsLossy P →
      ∃ K : Set V, S ∈ insert w.arrival K ∧ ∀ U ∈ K,
        ((∃! p : G.Production U, IsStay G U p) ∧
          ∀ p : G.Production U, IsStay G U p → inComponentChildren G C U p = 1) ∧
        ∀ T ∈ C, Refs G U T → T ∈ insert w.arrival K
  | S, .arrive _ _, _ => ⟨∅, Set.mem_insert _ _, fun _ h => h.elim⟩
  | S, .step (T := T) hS _ q hT w, h => by
      classical
      simp only [IsLossy, not_or, not_lt] at h
      obtain ⟨K, hTK, hK⟩ := exists_closed_of_not_isLossy hP hPpos hC w h.2.2
      have honly : ∀ r : G.Production S, r = q := fun r => by
        by_contra hr
        have hpair : P S r + P S q ≤ ∑ p, P S p := by
          rw [← Finset.sum_pair hr]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun p _ _ => hP.1 S p
        linarith [h.1, hPpos S r, hP.2 S]
      obtain ⟨h1, h2⟩ := existsUnique_isStay_and_eq_child hC hS w.mem hT (fun r _ => honly r) h.2.1
      have hsub : insert w.arrival K ⊆ insert w.arrival (insert S K) :=
        Set.insert_subset_insert (Set.subset_insert _ _)
      refine ⟨insert S K, Set.mem_insert_of_mem _ (Set.mem_insert _ _), ?_⟩
      rintro U (rfl | hU)
      · exact ⟨h1, fun U' hU' hr => h2 U' hU' hr ▸ hsub hTK⟩
      · exact ⟨(hK U hU).1, fun U' hU' hr => hsub ((hK U hU).2 U' hU' hr)⟩

/-- **The rules a segment without loss passes have no choice.** As
`Laps.ExitRuleWalk.exists_closed_of_not_isLossy`, for a segment that is not lossy; the exit rule at
which it starts is in `K`. -/
theorem Segment.exists_closed_of_not_isLossy (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hC : C ∈ cycComponents G) (s : Segment G C) (h : ¬ s.IsLossy P) :
    ∃ K : Set V, s.exitRule ∈ K ∧ ∀ U ∈ K,
      ((∃! p : G.Production U, IsStay G U p) ∧
        ∀ p : G.Production U, IsStay G U p → inComponentChildren G C U p = 1) ∧
      ∀ T ∈ C, Refs G U T → T ∈ insert s.arrival K := by
  classical
  simp only [IsLossy, not_or, not_lt] at h
  obtain ⟨K, hTK, hK⟩ := s.walk.exists_closed_of_not_isLossy hP hPpos hC h.2.2
  have hstay := s.isStay hC
  have honly : ∀ r : G.Production s.exitRule, IsStay G s.exitRule r → r = s.stay := fun r hr => by
    by_contra hne
    have hsum := sum_keepRow (P s.exitRule)
      (A := Finset.univ.filter fun q => IsStay G s.exitRule q)
      ⟨s.stay, Finset.mem_filter.2 ⟨Finset.mem_univ _, hstay⟩⟩
    have hrpos : 0 < stayRow G P s.exitRule r :=
      keepRow_pos (hPpos s.exitRule) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
    have hpair : stayRow G P s.exitRule r + stayRow G P s.exitRule s.stay ≤
        ∑ p, stayRow G P s.exitRule p := by
      rw [← Finset.sum_pair hne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => stayRow_nonneg hP.1 _ p
    have hsum' : ∑ p, stayRow G P s.exitRule p = 1 := by
      unfold stayRow
      convert hsum
    linarith [h.1]
  obtain ⟨h1, h2⟩ :=
    existsUnique_isStay_and_eq_child hC s.exitRule_mem s.child_mem s.mult_ne_zero honly h.2.1
  have hsub : insert s.arrival K ⊆ insert s.arrival (insert s.exitRule K) :=
    Set.insert_subset_insert (Set.subset_insert _ _)
  refine ⟨insert s.exitRule K, Set.mem_insert _ _, ?_⟩
  rintro U (rfl | hU)
  · exact ⟨h1, fun U' hU' hr => h2 U' hU' hr ▸ hsub hTK⟩
  · exact ⟨(hK U hU).1, fun U' hU' hr => hsub ((hK U hU).2 U' hU' hr)⟩

/-- **On a component with choice every round is lossy.** Let `C` be a cyclic component with an exit
rule that is not without choice (`Laps.IsNoChoice`), and `P` proper and strictly positive. Then
every round of `C` contains a lossy segment. A round without loss comes back to an exit rule, and
the rules passed between the two visits, one stay with one in-component child at each, are closed
under the references inside `C`, so they are all of `C`. -/
theorem Round.isLossy_of_not_isNoChoice (hP : G.IsProperLaw P) (hPpos : G.IsPositiveLaw P)
    (hC : C ∈ cycComponents G) (hexit : ∃ g ∈ C, IsCyclicExitRule G g) (hnc : ¬ IsNoChoice G C)
    (r : Round G C) : r.IsLossy P := by
  classical
  by_contra hr
  refine hnc ?_
  have hseg : ∀ i, ¬ (r.segs i).IsLossy P := fun i hi => hr ⟨i, hi⟩
  choose K hK0 hK using fun i => (r.segs i).exists_closed_of_not_isLossy hP hPpos hC (hseg i)
  set E := C.filter fun R => IsCyclicExitRule G R with hE
  have hg : exitRuleCount G C = E.card := by
    unfold exitRuleCount
    convert rfl
  have hg0 : 0 < exitRuleCount G C := by
    obtain ⟨g, hgC, hgE⟩ := hexit
    rw [hg]
    exact Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨hgC, hgE⟩⟩
  -- the exit rules at which the segments start, and the last arrival
  set e : ℕ → V := fun n => if h : n < exitRuleCount G C then (r.segs ⟨n, h⟩).exitRule
    else (r.segs ⟨exitRuleCount G C - 1, by omega⟩).arrival with he
  have hsucc : ∀ (n : ℕ) (h : n < exitRuleCount G C), (r.segs ⟨n, h⟩).arrival = e (n + 1) := by
    intro n h
    by_cases h' : n + 1 < exitRuleCount G C
    · simp only [he, dif_pos h', r.chain n h']
    · obtain rfl : n = exitRuleCount G C - 1 := by omega
      simp only [he, dif_neg h']
  have harr : ∀ s : Segment G C, s.arrival ∈ E := fun s =>
    Finset.mem_filter.2 (s.walk.arrival_mem_and_isCyclicExitRule)
  have hmem : ∀ n ∈ Finset.range (exitRuleCount G C + 1), e n ∈ E := by
    intro n _
    by_cases h : n < exitRuleCount G C
    · simp only [he, dif_pos h]
      exact Finset.mem_filter.2 ⟨(r.segs _).exitRule_mem, (r.segs _).isCyclicExitRule⟩
    · simp only [he, dif_neg h]
      exact harr _
  obtain ⟨i, j, hij, hj, hev⟩ : ∃ i j, i < j ∧ j ≤ exitRuleCount G C ∧ e i = e j := by
    obtain ⟨a, ha, b, hb, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Finset.card_range, hg]; exact Nat.lt_succ_self _) hmem
    rw [Finset.mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact ⟨a, b, h', by omega, h⟩
    · exact ⟨b, a, h', by omega, h.symm⟩
  -- the rules passed between the two visits
  set W : Set V := {U | ∃ (n : ℕ) (h : n < exitRuleCount G C), i ≤ n ∧ n < j ∧ U ∈ K ⟨n, h⟩} with hW
  have hstart : ∀ n, i ≤ n → n < j → e n ∈ W := fun n h1 h2 => by
    have h : n < exitRuleCount G C := by omega
    refine ⟨n, h, h1, h2, ?_⟩
    simp only [he, dif_pos h]
    exact hK0 _
  have hclosed : ∀ U ∈ W, ∀ T ∈ C, Refs G U T → T ∈ W := by
    rintro U ⟨n, h, h1, h2, hU⟩ T hT hUT
    rcases (hK ⟨n, h⟩ U hU).2 T hT hUT with h3 | h3
    · rw [h3, hsucc n h]
      rcases Nat.lt_or_ge (n + 1) j with h4 | h4
      · exact hstart _ (by omega) h4
      · obtain rfl : n + 1 = j := by omega
        exact hev ▸ hstart i le_rfl hij
    · exact ⟨n, h, h1, h2, h3⟩
  have hi : e i ∈ C := (Finset.mem_filter.1 (hmem i (Finset.mem_range.2 (by omega)))).1
  have hall : ∀ R ∈ C, R ∈ W := by
    intro R hR
    by_cases hne : e i = R
    · exact hne ▸ hstart i le_rfl hij
    obtain ⟨R₀, -, rfl⟩ := (mem_cycComponents G C).1 hC
    have key : ∀ T, ReachByStep G T R → T ∈ component G R₀ → T ∈ W → R ∈ W := by
      intro T h
      induction h using Relation.TransGen.head_induction_on with
      | single h => exact fun _ hT => hclosed _ hT R hR h
      | head h h' ih =>
        intro hTC hT
        have hU := mem_component_of_reach_of_reach G hTC hR (Relation.TransGen.single h) h'
        exact ih hU (hclosed _ hT _ hU h)
    exact key _ (reach_of_mem_component_of_ne G hi hR hne) hi (hstart i le_rfl hij)
  intro R hR
  obtain ⟨n, h, -, -, hU⟩ := hall R hR
  exact (hK ⟨n, h⟩ R hU).1

/-- **On a component without choice the round factor is one.** Here `P` is proper, `C` is a cyclic
component of a productive grammar, and `c` is any price of a side reference. -/
theorem roundFactor_eq_one_of_isNoChoice (hG : G.Productive) (hP : G.IsProperLaw P)
    (hC : C ∈ cycComponents G) (hnc : IsNoChoice G C) (c : ℝ) : roundFactor G C P c = 1 := by
  have hround : Nonempty (Round G C) := by
    have hseg : ∀ R ∈ C, IsCyclicExitRule G R → ∃ s : Segment G C, s.exitRule = R := by
      intro R hR hg
      obtain ⟨p, j, hj, hpj⟩ := PoweredComponent.exists_stay_of_mem_cycComponents hC hR
      obtain ⟨w⟩ := ExitRuleWalk.nonempty_of_isProductive hC (hG j) hj
      exact ⟨⟨R, hR, hg, p, j, hpj, w⟩, rfl⟩
    have hchain : ∀ (k : ℕ) (R : V), R ∈ C → IsCyclicExitRule G R →
        ∃ ch : SegmentChain G C k, ∀ hk : 0 < k, (ch.segs ⟨0, hk⟩).exitRule = R := by
      intro k
      induction k with
      | zero => exact fun _ _ _ => ⟨⟨fun i => i.elim0, fun _ h => absurd h (by omega)⟩, by simp⟩
      | succ k ih =>
        intro R hR hg
        obtain ⟨s, rfl⟩ := hseg R hR hg
        have ha := s.walk.arrival_mem_and_isCyclicExitRule
        obtain ⟨ch, hch⟩ := ih s.arrival ha.1 ha.2
        exact ⟨.cons s ch hch, fun _ => rfl⟩
    obtain ⟨s⟩ := nonempty_segment hG hC
    obtain ⟨ch, -⟩ := hchain (exitRuleCount G C) _ s.exitRule_mem s.isCyclicExitRule
    exact ⟨ch⟩
  have hmass : ∀ r : Round G C, r.mass P c = 1 := fun r =>
    Finset.prod_eq_one fun i _ => (r.segs i).mass_eq_one_of_isNoChoice hP hC hnc c
  simp only [roundFactor, hmass, ciSup_const]

/-- **The round factor is below one exactly on a component with choice.** Let `C` be a cyclic
component of a productive grammar, `P` proper and strictly positive, and `0 ≤ c < 1` the price of a
side reference. Then `roundFactor G C P c < 1` if and only if `C` is not without choice
(`Laps.IsNoChoice`: every rule of `C` has exactly one stay, with one in-component child). -/
theorem roundFactor_lt_one_iff_not_isNoChoice (hG : G.Productive) (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hC : C ∈ cycComponents G) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    roundFactor G C P c < 1 ↔ ¬ IsNoChoice G C := by
  refine ⟨fun h hnc => ?_, fun hnc => (roundFactor_lt_one_iff hP hc0 hc1).2 fun r => ?_⟩
  · exact h.ne (roundFactor_eq_one_of_isNoChoice hG hP hC hnc c)
  · obtain ⟨s⟩ := nonempty_segment hG hC
    exact r.isLossy_of_not_isNoChoice hP hPpos hC ⟨_, s.exitRule_mem, s.isCyclicExitRule⟩ hnc

end Choice

/-! ### Forced-stay runs -/

/-- **A forced-stay run** of `C` from `S` with `k` forced stays: an exit-rule walk from `S` to its
arrival exit rule, then a chain of `k` segments, the first starting at that exit rule. -/
structure ForcedStayRun (G : Skeleton V) (C : Finset V) (S : V) (k : ℕ) where
  /-- The walk from `S` down to the first exit rule. -/
  walk : ExitRuleWalk G C S
  /-- The `k` forced stays and the walks between them. -/
  chain : SegmentChain G C k
  /-- The first segment starts at the exit rule the walk arrives at. -/
  start : ∀ hk : 0 < k, (chain.segs ⟨0, hk⟩).exitRule = walk.arrival

namespace ForcedStayRun

variable {S : V} {k : ℕ} {P : G.ProdFun} {c : ℝ}

/-- **The mass** of a forced-stay run: the mass of its walk times the mass of its chain. -/
def mass (x : ForcedStayRun G C S k) (P : G.ProdFun) (c : ℝ) : ℝ :=
  x.walk.mass P c * x.chain.mass P c

theorem mass_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x : ForcedStayRun G C S k) : 0 ≤ x.mass P c :=
  mul_nonneg (x.walk.mass_nonneg_and_le_one hP hc0 hc1).1 (x.chain.mass_nonneg hP hc0 hc1)

/-- **A forced-stay run has mass at most one.** Here `P` is proper and the price `c` of a side
reference satisfies `0 ≤ c ≤ 1`. -/
theorem mass_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (x : ForcedStayRun G C S k) : x.mass P c ≤ 1 :=
  mul_le_one₀ (x.walk.mass_nonneg_and_le_one hP hc0 hc1).2 (x.chain.mass_nonneg hP hc0 hc1)
    (x.chain.mass_le_one hP hc0 hc1)

end ForcedStayRun

/-- **The largest forced-stay-run mass** from `S` with `k` forced stays: the supremum of the masses
of the forced-stay runs of `C` from `S` with `k` forced stays, side references priced at `c`. JUNK
VALUES: `0` when there is no such run, and `0` if the masses were unbounded (excluded for a proper
law and `0 ≤ c ≤ 1`, `ForcedStayRun.mass_le_one`). -/
def largestForcedStayRunMass (G : Skeleton V) (C : Finset V) (P : G.ProdFun) (c : ℝ) (k : ℕ)
    (S : V) : ℝ :=
  ⨆ x : ForcedStayRun G C S k, x.mass P c

section RunMass

variable {P : G.ProdFun} {c : ℝ}

theorem bddAbove_range_forcedStayRun_mass (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) (S : V) : BddAbove (Set.range fun x : ForcedStayRun G C S k => x.mass P c) :=
  ⟨1, by rintro _ ⟨x, rfl⟩; exact x.mass_le_one hP hc0 hc1⟩

theorem largestForcedStayRunMass_nonneg (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) (S : V) : 0 ≤ largestForcedStayRunMass G C P c k S :=
  Real.iSup_nonneg fun x => x.mass_nonneg hP hc0 hc1

theorem largestForcedStayRunMass_le_one (hP : G.IsProperLaw P) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (k : ℕ) (S : V) : largestForcedStayRunMass G C P c k S ≤ 1 :=
  Real.iSup_le (fun x => x.mass_le_one hP hc0 hc1) zero_le_one

/-- A forced-stay run with `k` forced stays weighs at most the round factor to
`k / exitRuleCount G C`, so the largest forced-stay-run mass does too (floor division). Here `P` is
proper and the price `c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem largestForcedStayRunMass_le_roundFactor_pow (hP : G.IsProperLaw P) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (k : ℕ) (S : V) :
    largestForcedStayRunMass G C P c k S ≤ roundFactor G C P c ^ (k / exitRuleCount G C) :=
  Real.iSup_le (fun x => (mul_le_of_le_one_left (x.chain.mass_nonneg hP hc0 hc1)
      (x.walk.mass_nonneg_and_le_one hP hc0 hc1).2).trans
      (x.chain.mass_le_roundFactor_pow_div hP hc0 hc1))
    (pow_nonneg (roundFactor_nonneg hP hc0 hc1) _)

/-- With no forced stay left, the largest exit-rule-walk mass is at most the largest forced-stay-run
mass. Here `P` is proper and the price `c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem largestExitRuleWalkMass_le_largestForcedStayRunMass_zero (hP : G.IsProperLaw P) (hc0 : 0
    ≤ c)
    (hc1 : c ≤ 1) (S : V) :
    largestExitRuleWalkMass G C P c S ≤ largestForcedStayRunMass G C P c 0 S :=
  Real.iSup_le (fun w => le_of_eq_of_le (by simp [ForcedStayRun.mass, SegmentChain.mass])
      (le_ciSup (bddAbove_range_forcedStayRun_mass hP hc0 hc1 0 S)
        ⟨w, ⟨Fin.elim0, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun h => absurd h
          (Nat.lt_irrefl 0)⟩))
    (largestForcedStayRunMass_nonneg hP hc0 hc1 0 S)

/-- One step through an exit-free rule of `C` to one of its children does not raise the largest
forced-stay-run mass. Here `P` is proper and the price `c` of a side reference satisfies
`0 ≤ c ≤ 1`. -/
theorem mul_largestForcedStayRunMass_le_of_isExitFree (hP : G.IsProperLaw P) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (k : ℕ) {S : V} (hS : S ∈ C) (hf : IsExitFree G S) (q : G.Production S) {T : V}
    (hT : G.mult S q T ≠ 0) :
    P S q * c ^ (inComponentChildren G C S q - 1) * largestForcedStayRunMass G C P c k T ≤
      largestForcedStayRunMass G C P c k S := by
  unfold largestForcedStayRunMass
  rw [Real.mul_iSup_of_nonneg (mul_nonneg (hP.1 S q) (pow_nonneg hc0 _))]
  refine Real.iSup_le (fun x => le_of_eq_of_le ?_
    (le_ciSup (bddAbove_range_forcedStayRun_mass hP hc0 hc1 k S)
      ⟨ExitRuleWalk.step hS hf q hT x.walk, x.chain, x.start⟩))
    (largestForcedStayRunMass_nonneg hP hc0 hc1 k S)
  simp only [ForcedStayRun.mass, ExitRuleWalk.mass]
  ring

/-- A forced stay at an exit rule of `C`, followed by the heaviest forced-stay run from its
continuation, weighs at most the largest forced-stay-run mass from the exit rule with one more
forced stay. Here `P` is proper and the price `c` of a side reference satisfies `0 ≤ c ≤ 1`. -/
theorem stayRow_mul_largestForcedStayRunMass_le (hP : G.IsProperLaw P) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (k : ℕ) {S : V} (hS : S ∈ C) (hg : IsCyclicExitRule G S) (p : G.Production S) {T :
        V}
    (hT : G.mult S p T ≠ 0) :
    stayRow G P S p * c ^ (inComponentChildren G C S p - 1) * largestForcedStayRunMass G C P c k T ≤
      largestForcedStayRunMass G C P c (k + 1) S := by
  unfold largestForcedStayRunMass
  rw [Real.mul_iSup_of_nonneg (mul_nonneg (stayRow_nonneg hP.1 S p) (pow_nonneg hc0 _))]
  refine Real.iSup_le (fun x => le_of_eq_of_le ?_
    (le_ciSup (bddAbove_range_forcedStayRun_mass hP hc0 hc1 (k + 1) S)
      ⟨ExitRuleWalk.arrive hS hg, SegmentChain.cons ⟨S, hS, hg, p, T, hT, x.walk⟩ x.chain x.start,
        fun _ => rfl⟩))
    (largestForcedStayRunMass_nonneg hP hc0 hc1 (k + 1) S)
  have hcons := SegmentChain.mass_cons (P := P) (c := c) ⟨S, hS, hg, p, T, hT, x.walk⟩ x.chain
    x.start
  simp only [ForcedStayRun.mass]
  rw [hcons]
  simp only [ExitRuleWalk.mass, Segment.mass]
  ring

end RunMass

/-! ### The forced law, round by round -/

namespace DecoratedSkeleton

variable {σ : DecoratedSkeleton G} {P : G.ProdFun}

/-- **The chain bound by forced-stay runs**: at a setting with width one everywhere and minimum `0`
off `C`, a derivation from a rule `S` of `C` has, at every label with the bit off and count `k`,
decoration sum at most the largest forced-stay-run mass from `S` with `k` forced stays times `c_C`,
the largest subtree mass, with side references priced at `c_C`. Here `P` is proper and `C` is a
cyclic component. -/
theorem decorationMass_le_forcedStayRun (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    (hwid : ∀ D, σ.width D = 1) (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {S : V}
    (τ : G.Derivation S) (hS : S ∈ C) (v : σ.Label) (hv : v.2 = false) :
    σ.decorationMass P τ v ≤
      largestForcedStayRunMass G C P (largestSubtreeMass G P C) (v.1 : ℕ) S *
        largestSubtreeMass G P C := by
  set c := largestSubtreeMass G P C with hc
  have hc0 : 0 ≤ c := largestSubtreeMass_nonneg hPp.1 C
  have hc1 : c ≤ 1 := largestSubtreeMass_le_one hPp C
  have hM0 : ∀ k S, 0 ≤ largestForcedStayRunMass G C P c k S :=
    largestForcedStayRunMass_nonneg hPp hc0 hc1
  have hle_c : ∀ (k : ℕ) (S : V), largestForcedStayRunMass G C P c k S * c ≤ c := fun k S =>
    mul_le_of_le_one_left hc0 (largestForcedStayRunMass_le_one hPp hc0 hc1 k S)
  induction τ generalizing v with
  | @node S p ch ih =>
    obtain ⟨hcomp, hnac⟩ := component_eq_and_not_isAcyclicComponent hC hS
    by_cases hv0 : (v.1 : ℕ) = 0
    · have hv' : v = ((0 : Fin (σ.bound + 1)), false) := Prod.ext (Fin.ext hv0) hv
      rw [hv0, hv', decorationMass_eq_prob_of_entries_spent hPp _
        (entries_spent_of_mem hC hwid hother hS)]
      exact (prob_le_largestExitRuleWalkMass_mul hC hPp _ hS).trans (mul_le_mul_of_nonneg_right
        (largestExitRuleWalkMass_le_largestForcedStayRunMass_zero hPp hc0 hc1 S) hc0)
    · have hside : ∀ o : Σ U, Fin (G.mult S p U), o.1 ∈ C → ∀ w : σ.Label, w.2 = false →
          σ.decorationMass P (ch o.1 o.2) w ≤ c := fun o ho w hw =>
        (ih o.1 o.2 ho w hw).trans (hle_c _ _)
      have hmult : ∀ o : Σ U, Fin (G.mult S p U), G.mult S p o.1 ≠ 0 := fun o h0 => by
        have := o.2.isLt
        omega
      have hMS0 : 0 ≤ largestForcedStayRunMass G C P c (v.1 : ℕ) S * c :=
        mul_nonneg (hM0 _ _) hc0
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
          exact hMS0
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
          have hstay : IsStay G S p := by
            by_contra h
            exact hg ⟨p, h⟩
          obtain ⟨U, hU, hpU⟩ := hstay
          exact absurd (hcomp ▸ hU) (hall ⟨U, ⟨0, Nat.pos_of_ne_zero hpU⟩⟩)

/-- **A derivation entering the component from outside, under any bound at the entry**: at a setting
with minimum `m` on `C`, width one everywhere and minimum `0` off `C`, if every derivation from a
rule of `C` has decoration sum at most `B` at every label with the bit off and count `m`, then a
derivation from a rule outside `C` having a node in `C` has, at `(0, false)`, decoration sum at most
`B`. Here `P` is proper. -/
theorem decorationMass_le_of_enters_of_le (hPp : G.IsProperLaw P) (hC : C ∈ cycComponents G)
    {m : ℕ} (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) {B : ℝ}
    (hB : ∀ U ∈ C, ∀ (τ' : G.Derivation U) (w : σ.Label), w.2 = false → (w.1 : ℕ) = m →
      σ.decorationMass P τ' w ≤ B)
    {T : V} (τ : G.Derivation T) (hT : T ∉ C) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.decorationMass P τ ((0 : Fin (σ.bound + 1)), false) ≤ B := by
  classical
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
      have hAo₁ : A o₁ ≤ B := by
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
            exact hB U hUC (ch U i) w h1 (by omega)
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
        _ ≤ B := by rw [one_mul]; exact hAo₁

/-- **The forced mass of an entering derivation, under any bound at the entry**: at a setting
with minimum `m` on a cyclic component `C`, width one everywhere, minimum `0` off `C` and the switch
off, for a proper subcritical law `P`, if every derivation from a rule of `C` has decoration sum
at most `B` at every label with the bit off and count `m`, then every derivation from `s` having
a node in `C` has forced mass at most `B`. -/
theorem forcedLaw_singleton_le_of_le {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) (hsw : σ.switch = false) {B : ℝ}
    (hB : ∀ U ∈ C, ∀ (τ' : G.Derivation U) (w : σ.Label), w.2 = false → (w.1 : ℕ) = m →
      σ.decorationMass P τ' w ≤ B)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal B := by
  have hB' : ∀ v, σ.startLaw s v ≠ 0 → σ.decorationMass P τ v ≤ B := by
    intro v hv
    unfold startLaw at hv
    by_cases hs : IsAcyclicComponent G s
    · rw [if_pos hs, hsw] at hv
      obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hv
      have hv' : v = ((0 : Fin (σ.bound + 1)), false) :=
        Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1
      have hsC : s ∉ C := fun h => (component_eq_and_not_isAcyclicComponent hC h).2 hs
      rw [hv']
      exact decorationMass_le_of_enters_of_le hPp hC hmin hwid hother hB τ hsC hent
    · rw [if_neg hs] at hv
      unfold entryFactor at hv
      obtain ⟨h1, h2, h3⟩ := (labelWindow_ne_zero_iff _ _ _ _).mp hv
      rw [entryWidth_eq_one hwid] at h3
      by_cases hsC : s ∈ C
      · rw [entryMin_of_mem hC hmin hsC] at h2 h3
        exact hB s hsC τ v h1 (by omega)
      · rw [entryMin_of_not_mem hC hother hsC] at h2 h3
        have hv' : v = ((0 : Fin (σ.bound + 1)), false) :=
          Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega)) h1
        rw [hv']
        exact decorationMass_le_of_enters_of_le hPp hC hmin hwid hother hB τ hsC hent
  rw [forcedLaw_singleton_eq_decorationMass hPp hPsub]
  calc ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
        ENNReal.ofReal (σ.decorationMass P τ v)
      ≤ ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) * ENNReal.ofReal B :=
        Finset.sum_le_sum fun v _ => by
          by_cases h : σ.startLaw s v = 0
          · rw [h, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hB' v h)) _
    _ = ENNReal.ofReal B := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun v _ =>
          σ.startLaw_nonneg s v, σ.sum_startLaw, ENNReal.ofReal_one, one_mul]

/-- **The heaviest mass falls geometrically per round of the exit rules**: at a setting with minimum
`m` on a cyclic component `C`, width one on every cyclic component, minimum `0` on every other
cyclic component and the switch off, for a proper subcritical law `P`, every derivation from `s`
having a node in `C` has forced mass at most `c_C · f_round ^ (m / g_C)`, where `c_C` is the largest
subtree mass of `C`, `f_round` the round factor of `C` at `c_C` and `g_C = exitRuleCount G C` (floor
division). -/
theorem forcedLaw_singleton_le_rounds {s : V} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) (hsw : σ.switch = false)
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C *
      roundFactor G C P (largestSubtreeMass G P C) ^ (m / exitRuleCount G C)) := by
  have hc0 := largestSubtreeMass_nonneg hPp.1 C
  have hc1 := largestSubtreeMass_le_one hPp C
  refine forcedLaw_singleton_le_of_le hPp hPsub hC hmin hwid hother hsw
    (fun U hU τ' w hw hwm => ?_) τ hent
  rw [mul_comm, ← hwm]
  exact (decorationMass_le_forcedStayRun hPp hC hwid hother τ' hU w hw).trans
    (mul_le_mul_of_nonneg_right
      (largestForcedStayRunMass_le_roundFactor_pow hPp hc0 hc1 _ U) hc0)

end DecoratedSkeleton

/-! ### The rate per forced stay -/

/-- **From a rate per round to a rate per forced stay**: for `0 < f ≤ 1` and `0 ≤ c`,
`c · f ^ (m / g) ≤ (c / f) · (f ^ (1 / g)) ^ m` (floor division on the left, a real power on the
right), for every `g`. -/
theorem mul_pow_div_le_div_mul_rpow_pow {f c : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1) (hc : 0 ≤ c)
    (m g : ℕ) : c * f ^ (m / g) ≤ c / f * (f ^ (1 / (g : ℝ))) ^ m := by
  have hfloor : (m : ℝ) / g - 1 ≤ ((m / g : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp
    · have hlt : m < (m / g + 1) * g := by
        rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hg
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg
      rw [sub_le_iff_le_add, div_le_iff₀ hgr]
      exact_mod_cast hlt.le
  have hpow : f ^ (m / g) ≤ f ^ ((m : ℝ) / g - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hf0 hf1 hfloor
  have hrhs : (f ^ (1 / (g : ℝ))) ^ m / f = f ^ ((m : ℝ) / g - 1) := by
    rw [Real.rpow_sub hf0, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hf0.le]
    congr 2
    ring
  calc c * f ^ (m / g) ≤ c * f ^ ((m : ℝ) / g - 1) := mul_le_mul_of_nonneg_left hpow hc
    _ = c / f * (f ^ (1 / (g : ℝ))) ^ m := by rw [← hrhs]; ring

/-- **The heaviest mass falls geometrically per forced stay**: at a setting with minimum `m` on a
cyclic component `C`, width one on every cyclic component, minimum `0` on every other cyclic
component and the switch off, for a proper subcritical law `P`, when the round factor `f_round` of
`C` at its largest subtree mass `c_C` is positive, every derivation from `s` having a node in `C`
has forced mass at most `(c_C / f_round) · (f_round ^ (1 / g_C)) ^ m`, with
`g_C = exitRuleCount G C`. -/
theorem DecoratedSkeleton.forcedLaw_singleton_le_perForcedStay {σ : DecoratedSkeleton G} {P :
    G.ProdFun} {s : V}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (hC : C ∈ cycComponents G) {m : ℕ}
    (hmin : σ.minimum ⟨C, hC⟩ = m) (hwid : ∀ D, σ.width D = 1)
    (hother : ∀ D, D ≠ ⟨C, hC⟩ → σ.minimum D = 0) (hsw : σ.switch = false)
    (hf : 0 < roundFactor G C P (largestSubtreeMass G P C))
    (τ : G.Derivation s) (hent : ∃ n : DerivationNodes.Node τ, n.rule ∈ C) :
    σ.forcedLaw P hPp s {τ} ≤ ENNReal.ofReal (largestSubtreeMass G P C /
      roundFactor G C P (largestSubtreeMass G P C) *
        (roundFactor G C P (largestSubtreeMass G P C) ^ (1 / (exitRuleCount G C : ℝ))) ^ m) :=
  (σ.forcedLaw_singleton_le_rounds hPp hPsub hC hmin hwid hother hsw τ hent).trans
    (ENNReal.ofReal_le_ofReal (mul_pow_div_le_div_mul_rpow_pow hf
      (roundFactor_le_one hPp (largestSubtreeMass_nonneg hPp.1 C)
        (largestSubtreeMass_le_one hPp C))
      (largestSubtreeMass_nonneg hPp.1 C) m (exitRuleCount G C)))

end Laps

end PricedGrammars
