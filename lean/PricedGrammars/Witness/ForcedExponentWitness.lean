/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.ForcedStaySegments
public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ComponentLocality
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.NonnegMatrix.SingletonBlockRadius
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Collision.PoweredSystemReal
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSpentRows

/-!
# Witness: forcing a cyclic component raises the exponent of the law

On the grammar `S → ⟨S⟩⟨A⟩ | b`, `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t` (rules `S = 0`, `A = 1`, `T = 2`)
take rows `P` equal to `(1/2, 1/2)` at `S`, `(3/10, 3/10, 2/5)` at `A` and `1` at `T`, and the Laps
setting with minimum `L` on the cyclic component `{A}`, minimum `0` elsewhere, width one and the
switch off. Its forced law (`Laps.DecoratedSkeleton.forcedLaw`) makes every entry into `A` take at
least `L` of `A`'s two stays before it may exit, each forced step renormalised to the stays. This
file computes the powered sums of that law exactly and reads off its law-level critical order
(`StageClock.lawCriticalOrder`): at `L = 1` forcing raises the exponent above the base's, and the
exponent tends to `1` as `L` grows.

## Main definitions

* `ForcedExponentWitness.skeleton` — the grammar; `ForcedExponentWitness.setting` — the setting
  at minimum `L`.
* `ForcedExponentWitness.spineProduction`, `ForcedExponentWitness.stopProduction` — the two
  productions of `S`.
* `ForcedExponentWitness.spinePowered` — the powered sum of the forced point masses from `S` over
  the derivations using `S → ⟨S⟩⟨A⟩` exactly `k` times.
* `ForcedExponentWitness.crit` — the real function
  `φ_L(β) = (1/2)^β · r(β)^L · (2/5)^β + 2 (3/10)^β`, `r(β) = 2 (1/2)^β`.

## Main results

The results on the witness below take a proper law `P` with the three rows above; its subcriticality
is proved (`ForcedExponentWitness.isSubcriticalLaw`), not assumed.

* `ForcedExponentWitness.forced_powered` — at every minimum `L` and every real order `β`, the
  powered sum `Σ_τ μ_L{τ}^β` of the forced law over the derivations from `A` is `r(β)^L` times the
  powered sum `Skeleton.poweredSum P β A`, with `r(β) = (s₁^β + s₂^β)/(s₁ + s₂)^β` for the
  stays `s₁ = s₂ = 3/10`; and `r(β) > 1` at every `β < 1`.
* `ForcedExponentWitness.tsum_forcedLaw_zero_ne_top_iff` — from `S`, the forced powered sum at
  order `β` is finite exactly when `φ_L(β) < 1`, at every `L` and every real `β`.
* `ForcedExponentWitness.forced_values` — the critical order of the base law from `S` lies in
  `[0.8294, 0.8295)`, that of the forced law at `L = 1` in `[0.8508, 0.8509)`.
* `ForcedExponentWitness.forced_exponent` — at `L = 1` the forced law's critical order is strictly
  above the base's.
* `ForcedExponentWitness.forced_limit` — the forced law's critical order tends to `1` as
  `L → ∞`.
* General facts used on the way: `PricedGrammars.DerivationLaw.Collision.PoweredSystemReal`'s
  `Skeleton.tsum_ofReal_rpow_of_node` (the powered sum of a node-multiplicative mass over the
  derivations from a rule, every grammar and order),
  `PricedGrammars.Classical.Order.MonomialBounds`'s `ENNReal.eq_top_of_eq_mul_add`,
  `ENNReal.ofReal_ite_rpow` (positive order), `Real.rpow_div_natCast_pow`,
  `Real.le_rpow_div_natCast_of_pow_le`, `Real.rpow_div_natCast_le_of_pow_le` (positive base).

## Modeling decisions

* **The grammar is a literal.** Rules are `Fin 3`; productions are numbered in the order written
  (`A`'s stays are `0` and `1`, its exit `2`); terminals are not modelled; the cost field is zero.
* **The rows are an argument.** The statements read the three rows of `P`; nothing here edits a
  row or a law. The forced law is the `Laps.DecoratedSkeleton.forcedLaw`, the base law
  `Skeleton.derivationMeasure`; at `L = 0` the setting is unforced and the two coincide
  (`Laps.DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced`), which is how the base's
  exponent is computed.
* **Orders and conventions.** Powered sums are in `ℝ≥0∞` with `ENNReal.rpow`
  (`0^β = ⊤` for `β < 0`, `0^0 = 1`); at `β ≤ 0` both sides of the powered identity are `⊤`. The
  exponent of a law is `StageClock.lawCriticalOrder`, in `EReal`.
* **Exact powered sums from `S`.** Splitting the derivations from `S` by the number of uses of
  `S → ⟨S⟩⟨A⟩` turns the forced powered sum at `β > 0` into a geometric series in
  `(1/2)^β · Σ_α μ_L{α}^β`; this is an identity, not a bound.
* **Certified decimals.** A bound `u ≤ x^{p/q}` is proved from the integer-power comparison
  `u^q ≤ x^p` (and the reverse); the decimal endpoints are written as `k / 10000`.

## Scope

This is one grammar at one row assignment and one family of settings (width one, minimum on `A`
only). The values are truncation intervals of the critical orders, not their exact roots; that
the critical order increases with `L` is not stated, only its limit. Nothing here says which
settings a search over settings installs on this grammar, or what happens at other rows. The
general facts listed above are stated in general; everything else is about the witness.

## Tags

forced law, decorated skeleton, powered sum, critical order, witness
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Filter

/-! ### Real and extended-real facts -/

namespace PricedGrammars

namespace ForcedExponentWitness

open Skeleton Condensation Laps

/-- **The witness grammar** `S → ⟨S⟩⟨A⟩ | b`, `A → ⟨A⟩ | ⟨A⟩⟨T⟩ | a`, `T → t`: rules `S = 0`,
`A = 1`, `T = 2`, productions numbered in the order written. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production R := Fin (![2, 3, 1] R)
  eFin _ := inferInstance
  nonempty R := by fin_cases R <;> exact ⟨⟨0, by decide⟩⟩
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ (S = 0 ∨ S = 1)) ∨ (R = 1 ∧ p.val ≤ 1 ∧ S = 1) ∨
      (R = 1 ∧ p.val = 1 ∧ S = 2) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The setting at minimum `L`**: minimum `L` on the component containing `A`, `0` on every other
component, width one everywhere, switch off. -/
def setting (L : ℕ) : DecoratedSkeleton skeleton :=
  ⟨fun C => if (1 : Fin 3) ∈ C.1 then L else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

theorem refs_one {U : Fin 3} (h : Refs skeleton 1 U) : U = 1 ∨ U = 2 := by
  obtain ⟨p, hp⟩ := h
  fin_cases U <;> simp_all

theorem not_refs_two (U : Fin 3) : ¬ Refs skeleton 2 U := by
  rintro ⟨p, hp⟩
  fin_cases U <;> simp_all

theorem reach_one {U : Fin 3} (h : Condensation.ReachByStep skeleton 1 U) : U = 1 ∨ U = 2 := by
  induction h with
  | single h => exact refs_one h
  | tail _ h ih =>
    rcases ih with rfl | rfl
    · exact refs_one h
    · exact absurd h (not_refs_two _)

theorem not_reach_two (U : Fin 3) : ¬ Condensation.ReachByStep skeleton 2 U := fun h => by
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
  exact not_refs_two b hb

theorem component_one : component skeleton 1 = {1} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | ⟨h1, h2⟩
  · exact h
  · rcases reach_one h1 with h | rfl
    · exact h
    · exact absurd h2 (not_reach_two _)

theorem component_two : component skeleton 2 = {2} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | ⟨h1, -⟩
  · exact h
  · exact absurd h1 (not_reach_two _)

theorem one_not_mem_component_zero : (1 : Fin 3) ∉ component skeleton 0 := by
  intro h
  rcases (mem_component_iff _ _ _).1 h with h | ⟨-, h2⟩
  · revert h; decide
  · rcases reach_one h2 with h | h <;> revert h <;> decide

theorem component_zero : component skeleton 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | ⟨-, h2⟩
  · exact h
  · fin_cases S
    · rfl
    · rcases reach_one h2 with h | h <;> revert h <;> decide
    · exact absurd h2 (not_reach_two _)

theorem not_isAcyclicComponent_zero : ¬ IsAcyclicComponent skeleton 0 :=
  fun h => h.2 ⟨⟨0, by decide⟩, by simp⟩

theorem not_isAcyclicComponent_one : ¬ IsAcyclicComponent skeleton 1 :=
  fun h => h.2 ⟨⟨0, by decide⟩, by simp⟩

theorem isAcyclicComponent_two : IsAcyclicComponent skeleton 2 := ⟨component_two, not_refs_two 2⟩

theorem mem_cycComponents_one : ({1} : Finset (Fin 3)) ∈ cycComponents skeleton :=
  (mem_cycComponents _ _).2 ⟨1, not_isAcyclicComponent_one, component_one⟩

theorem isStay_one_iff (q : skeleton.Production 1) : IsStay skeleton 1 q ↔ q.val ≤ 1 := by
  rw [IsStay, component_one]
  fin_cases q <;> simp

theorem isCyclicExitRule_one : IsCyclicExitRule skeleton 1 :=
  ⟨not_isAcyclicComponent_one, ⟨⟨2, by decide⟩, fun h => by simpa using (isStay_one_iff _).1 h⟩⟩

theorem reflTransGen_ne_zero {U S : Fin 3} (hU : U ≠ 0)
    (h : Relation.ReflTransGen (Refs skeleton) U S) : S = 1 ∨ S = 2 := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · fin_cases S <;> simp_all
  · fin_cases U
    · exact absurd rfl hU
    · exact reach_one h
    · exact absurd h (not_reach_two _)

/-! ### The setting -/

variable (L : ℕ)

theorem entryMin_one : (setting L).entryMin 1 = L := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg not_isAcyclicComponent_one]
  simp [setting, cycComponentOf, mem_component_self]

theorem entryMin_of_ne_one {U : Fin 3} (hU : U ≠ 1) : (setting L).entryMin U = 0 := by
  unfold DecoratedSkeleton.entryMin
  split_ifs with h
  · rfl
  · have h1 : (1 : Fin 3) ∉ component skeleton U := by
      fin_cases U
      · exact one_not_mem_component_zero
      · exact absurd rfl hU
      · change (1 : Fin 3) ∉ component skeleton 2
        rw [component_two]; decide
    simp [setting, cycComponentOf, h1]

theorem lt_bound : L < (setting L).bound + 1 := by
  have h := (setting L).minimum_add_width_le (cycComponentOf skeleton not_isAcyclicComponent_one)
  have hm : (setting L).minimum (cycComponentOf skeleton not_isAcyclicComponent_one) = L := by
    simp [setting, cycComponentOf, mem_component_self]
  have hw : (setting L).width (cycComponentOf skeleton not_isAcyclicComponent_one) = 1 := rfl
  omega

theorem target_one (v : (setting L).Label) : (setting L).target 1 v = (v.1 : ℕ) - 1 := by
  unfold DecoratedSkeleton.target
  rw [if_pos isCyclicExitRule_one.2]

/-! ### The rows -/

variable {P : skeleton.ProdFun}

theorem mem_stays_iff (q : skeleton.Production 1) :
    q ∈ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (skeleton.Production 1)) ↔ q.val ≤ 1 := by
  fin_cases q <;> decide

theorem stayRow_one (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (q : skeleton.Production 1) : stayRow skeleton P 1 q = if q.val ≤ 1 then 1 / 2 else 0 := by
  classical
  have hf : (Finset.univ.filter fun q => IsStay skeleton 1 q) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext q
    rw [Finset.mem_filter, isStay_one_iff, mem_stays_iff]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  unfold stayRow keepRow
  rw [hf, Finset.sum_pair (by decide), hA, hA]
  rw [hA q]
  by_cases hq : q.val ≤ 1
  · rw [if_pos ((mem_stays_iff q).2 hq)]
    simp only [hq, if_true]
    norm_num
  · rw [if_neg (mt (mem_stays_iff q).1 hq), if_neg hq]

/-- **The law is subcritical**: a proper law on the witness grammar with rows `(1/2, 1/2)` at `S`
and `(3/10, 3/10, 2/5)` at `A` is subcritical. -/
theorem isSubcriticalLaw (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5) :
    skeleton.IsSubcriticalLaw P := by
  have hM : ∀ i j, 0 ≤ skeleton.meanMatrix P i j := skeleton.meanMatrix_nonneg hPp.1
  refine skeleton.spectralRadius_meanMatrix_lt_one_of_forall_blockOn_component hPp.1 fun x => ?_
  rcases Fin.fin3_cases x with rfl | rfl | rfl
  · rw [component_zero, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      Skeleton.meanMatrix_apply]
    have hS' : ∀ e : Fin 2, P 0 e = 1 / 2 := hS
    change ENNReal.ofReal (∑ p : Fin 2, P 0 p * _) < 1
    simp [hS']
  · rw [component_one, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      Skeleton.meanMatrix_apply]
    have hA' : ∀ e : Fin 3, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5 := hA
    change ENNReal.ofReal (∑ p : Fin 3, P 1 p * _) < 1
    simp [Fin.sum_univ_three, hA']
    norm_num
  · rw [component_two, Finset.coe_singleton, Matrix.spectralRadius_blockOn_singleton hM,
      Skeleton.meanMatrix_apply]
    simp

/-! ### Decoration sums at the witness setting -/

theorem decorationMass_spent (hPp : skeleton.IsProperLaw P) {U : Fin 3} (hU : U ≠ 0)
    (t : skeleton.Derivation U) :
    (setting L).decorationMass P t ((0 : Fin ((setting L).bound + 1)), false) = t.prob P := by
  refine (DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent hPp t fun S U' hS hSU hU' => ?_)
  refine ⟨entryMin_of_ne_one L ?_, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl) U'⟩
  rintro rfl
  rcases reflTransGen_ne_zero hU hS with rfl | rfl
  · exact hU' (mem_component_self _ _)
  · exact not_refs_two _ hSU

theorem decorationMass_node_one
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    {ℓ : ℕ} (hℓ : ℓ + 1 < (setting L).bound + 1)
    (p : skeleton.Production 1) (ch : ∀ S, Fin (skeleton.mult 1 p S) → skeleton.Derivation S) :
    (setting L).decorationMass P (Derivation.node p ch) (⟨ℓ + 1, hℓ⟩, false) =
      (if p.val ≤ 1 then 1 / 2 else 0) * ∏ o : Σ S, Fin (skeleton.mult 1 p S),
        (setting L).decorationMass P (ch o.1 o.2)
          (if o.1 = 1 then (⟨ℓ, by omega⟩, false) else (⟨0, by omega⟩, false)) := by
  rw [DecoratedSkeleton.decorationMass_node_of_labelFactor_eq _ p ch
      (fun o w => if o.1 ∈ ({1} : Finset (Fin 3)) then
        labelWindow false ((setting L).target 1 (⟨ℓ + 1, hℓ⟩, false)) 1 w
        else (setting L).entryFactor o.1 w)
      (DecoratedSkeleton.labelFactor_eq_prod_of_inComponentChildren_le_one mem_cycComponents_one
        (Finset.mem_singleton_self 1) _ p
        (by fin_cases p <;> decide)),
    DecoratedSkeleton.keepRow_keptSet_of_isCyclicExitRule isCyclicExitRule_one (by simp) p,
        stayRow_one hA]
  refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
  by_cases ho : o.1 = 1
  · have hm : o.1 ∈ ({1} : Finset (Fin 3)) := by simp [ho]
    simp only [if_true, ho]
    have ht : (setting L).target 1 (⟨ℓ + 1, hℓ⟩, false) = ℓ := by rw [target_one]; simp
    rw [ht]
    exact DecoratedSkeleton.sum_labelWindow_one_mul _ _
  · have hm : o.1 ∉ ({1} : Finset (Fin 3)) := by simp [ho]
    simp only [hm, if_false, ho]
    unfold DecoratedSkeleton.entryFactor
    rw [entryMin_of_ne_one L ho, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl)]
    exact DecoratedSkeleton.sum_labelWindow_one_mul _ _

theorem decorationMass_node_zero (hPp : skeleton.IsProperLaw P) (p : skeleton.Production 0)
    (ch : ∀ S, Fin (skeleton.mult 0 p S) → skeleton.Derivation S) :
    (setting L).decorationMass P (Derivation.node p ch) (⟨0, by omega⟩, false) =
      P 0 p * ∏ o : Σ S, Fin (skeleton.mult 0 p S),
        (setting L).decorationMass P (ch o.1 o.2)
          (if o.1 = 1 then (⟨L, lt_bound L⟩, false) else (⟨0, by omega⟩, false)) := by
  rw [DecoratedSkeleton.decorationMass_node_of_spent hPp (Or.inl ⟨not_isAcyclicComponent_zero,
      rfl⟩)]
  refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
  by_cases h0 : o.1 = 0
  · have hm : o.1 ∈ component skeleton 0 ∧ ¬ IsAcyclicComponent skeleton 0 :=
      ⟨by rw [component_zero, h0]; simp, not_isAcyclicComponent_zero⟩
    have h1 : o.1 ≠ 1 := by rw [h0]; decide
    simp only [hm, not_false_eq_true, and_self, if_true, h1, if_false]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rfl
  · have hm : ¬ (o.1 ∈ component skeleton 0 ∧ ¬ IsAcyclicComponent skeleton 0) :=
      fun h => h0 (by rw [component_zero] at h; simpa using h.1)
    simp only [hm, if_false]
    unfold DecoratedSkeleton.entryFactor
    rw [DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl)]
    by_cases h1 : o.1 = 1
    · rw [if_pos h1, show (setting L).entryMin o.1 = L by rw [h1]; exact entryMin_one L]
      exact DecoratedSkeleton.sum_labelWindow_one_mul _ _
    · rw [if_neg h1, entryMin_of_ne_one L h1]
      exact DecoratedSkeleton.sum_labelWindow_one_mul _ _

/-! ### Forced point masses -/

theorem forcedLaw_one (hPp : skeleton.IsProperLaw P) (hsub : skeleton.IsSubcriticalLaw P)
    (α : skeleton.Derivation 1) :
    (setting L).forcedLaw P hPp 1 {α} =
      ENNReal.ofReal ((setting L).decorationMass P α (⟨L, lt_bound L⟩, false)) := by
  rw [← DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hsub
      not_isAcyclicComponent_one]
  unfold DecoratedSkeleton.entryFactor
  rw [entryMin_one, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl),
    DecoratedSkeleton.sum_labelWindow_one_mul (lt_bound L)]

theorem forcedLaw_zero (hPp : skeleton.IsProperLaw P) (hsub : skeleton.IsSubcriticalLaw P)
    (τ : skeleton.Derivation 0) :
    (setting L).forcedLaw P hPp 0 {τ} =
      ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) := by
  rw [← DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hsub
      not_isAcyclicComponent_zero]
  unfold DecoratedSkeleton.entryFactor
  rw [entryMin_of_ne_one L (by decide), DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl),
    DecoratedSkeleton.sum_labelWindow_one_mul]

/-! ### Powered sums -/

theorem poweredSum_two (hPp : skeleton.IsProperLaw P)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) (β : ℝ) : skeleton.poweredSum P β 2 = 1 := by
  rw [poweredSum_eq, tsum_ofReal_rpow_of_node (fun τ => τ.prob P)
    (fun U x => x.prob P) (P 2) (hPp.1 2) (fun U x => Derivation.prob_nonneg hPp.1 x)
    (fun p ch => Derivation.prob_node P p ch) β]
  have hT' : ∀ e : Fin 1, P 2 e = 1 := hT
  change ∑ p : Fin 1, _ = 1
  simp [hT']

theorem poweredSum_one_eq (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) (β : ℝ) :
    skeleton.poweredSum P β 1 = ENNReal.ofReal (3 / 10) ^ β * skeleton.poweredSum P β 1 +
      ENNReal.ofReal (3 / 10) ^ β * skeleton.poweredSum P β 1 + ENNReal.ofReal (2 / 5) ^ β := by
  conv_lhs => rw [poweredSum_eq, tsum_ofReal_rpow_of_node (fun τ => τ.prob P)
    (fun U x => x.prob P) (P 1) (hPp.1 1) (fun U x => Derivation.prob_nonneg hPp.1 x)
    (fun p ch => Derivation.prob_node P p ch) β]
  have hA' : ∀ e : Fin 3, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5 := hA
  change ∑ p : Fin 3, _ = _
  simp [Fin.sum_univ_three, Fin.prod_univ_three, hA', ← poweredSum_eq, poweredSum_two hPp hT β]

variable (L : ℕ)

theorem tsum_forced_succ (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) {ℓ : ℕ} (hℓ : ℓ + 1 < (setting L).bound + 1)
    (β : ℝ) :
    ∑' α : skeleton.Derivation 1,
        ENNReal.ofReal ((setting L).decorationMass P α (⟨ℓ + 1, hℓ⟩, false)) ^ β =
      ENNReal.ofReal (1 / 2) ^ β * ∑' α : skeleton.Derivation 1,
          ENNReal.ofReal ((setting L).decorationMass P α (⟨ℓ, by omega⟩, false)) ^ β +
        ENNReal.ofReal (1 / 2) ^ β * ∑' α : skeleton.Derivation 1,
          ENNReal.ofReal ((setting L).decorationMass P α (⟨ℓ, by omega⟩, false)) ^ β +
        ENNReal.ofReal 0 ^ β := by
  rw [tsum_ofReal_rpow_of_node
    (fun α => (setting L).decorationMass P α (⟨ℓ + 1, hℓ⟩, false))
    (fun U x => (setting L).decorationMass P x
      (if U = 1 then (⟨ℓ, by omega⟩, false) else (⟨0, by omega⟩, false)))
    (fun p => if p.val ≤ 1 then 1 / 2 else 0)
    (fun p => by
        split_ifs <;> norm_num) (fun U x => DecoratedSkeleton.decorationMass_nonneg hPp.1 _ _)
    (fun p ch => decorationMass_node_one L hA hℓ p ch) β]
  have h2 : ∑' x : skeleton.Derivation 2,
      ENNReal.ofReal ((setting L).decorationMass P x (0, false)) ^ β = 1 := by
    simp_rw [decorationMass_spent L hPp (by decide : (2 : Fin 3) ≠ 0)]
    exact poweredSum_two hPp hT β
  change ∑ p : Fin 3, _ = _
  simp [Fin.sum_univ_three, Fin.prod_univ_three, h2]

theorem ofReal_half_rpow_ne_zero (β : ℝ) : ENNReal.ofReal (1 / 2) ^ β ≠ 0 := by
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
  exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) β)).ne'

theorem poweredSum_one_eq_top (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) {β : ℝ}
    (hβ : 1 ≤ ENNReal.ofReal (3 / 10) ^ β + ENNReal.ofReal (3 / 10) ^ β) :
    skeleton.poweredSum P β 1 = ⊤ := by
  refine ENNReal.eq_top_of_eq_mul_add
    (a := ENNReal.ofReal (3 / 10) ^ β + ENNReal.ofReal (3 / 10) ^ β)
    (c := ENNReal.ofReal (2 / 5) ^ β) ?_ hβ ?_
  · rw [add_mul]; exact poweredSum_one_eq hPp hA hT β
  · rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by norm_num) β)).ne'

theorem tsum_forced_of_pos (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) {β : ℝ} (hβ : 0 < β) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < (setting L).bound + 1), ∑' α : skeleton.Derivation 1,
        ENNReal.ofReal ((setting L).decorationMass P α (⟨ℓ, hℓ⟩, false)) ^ β =
      (ENNReal.ofReal (1 / 2) ^ β + ENNReal.ofReal (1 / 2) ^ β) ^ ℓ *
        skeleton.poweredSum P β 1 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ
    rw [pow_zero, one_mul, poweredSum_eq]
    exact tsum_congr fun α => by rw [← decorationMass_spent L hPp (by decide) α]; rfl
  | succ ℓ ih =>
    intro hℓ
    rw [tsum_forced_succ L hPp hA hT hℓ β, ih, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hβ,
      add_zero, pow_succ]
    ring

theorem tsum_forced_of_nonpos (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) {β : ℝ} (hβ : β ≤ 0) :
    ∀ (ℓ : ℕ) (hℓ : ℓ < (setting L).bound + 1), ∑' α : skeleton.Derivation 1,
        ENNReal.ofReal ((setting L).decorationMass P α (⟨ℓ, hℓ⟩, false)) ^ β = ⊤ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro hℓ
    have h1 : 1 ≤ ENNReal.ofReal (3 / 10) ^ β :=
      ENNReal.one_le_rpow_of_le_one (ENNReal.ofReal_le_one.2 (by norm_num)) hβ
    rw [← poweredSum_one_eq_top hPp hA hT (le_add_right h1), poweredSum_eq]
    exact tsum_congr fun α => by rw [← decorationMass_spent L hPp (by decide) α]; rfl
  | succ ℓ ih =>
    intro hℓ
    rw [tsum_forced_succ L hPp hA hT hℓ β, ih, ENNReal.mul_top (ofReal_half_rpow_ne_zero β)]
    simp

/-- The ratio `r(β) = (s₁^β + s₂^β)/(s₁ + s₂)^β` at `s₁ = s₂ = 3/10` is `2 (1/2)^β`. -/
theorem ratio_eq (β : ℝ) :
    ((3 / 10 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) / ((3 / 10 : ℝ) + 3 / 10) ^ β =
      (1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β := by
  have h : (1 / 2 : ℝ) ^ β = (3 / 10 : ℝ) ^ β / ((3 / 10 : ℝ) + 3 / 10) ^ β := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]; norm_num
  rw [h, add_div]

/-- **Forcing `A` to minimum `L` multiplies the powered sum at the entry by `r(β)^L`.** For the rows
`(1/2, 1/2)` at `S`, `(3/10, 3/10, 2/5)` at `A` and `1` at `T`, at every minimum `L` and every real
order `β`, the powered sum `Σ_τ μ{τ}^β` of the forced law from `A` is `r(β)^L` times the powered sum
of the rows from `A`, with `r(β) = (s₁^β + s₂^β)/(s₁ + s₂)^β` for the two stays `s₁ = s₂ = 3/10`;
and `r(β) > 1` at every `β < 1`. Here `P` is a proper law on the witness grammar, and the forced law
is that of the setting at minimum `L`. -/
theorem forced_powered (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) :
    (∀ (L : ℕ) (β : ℝ),
      ∑' τ : skeleton.Derivation 1, (setting L).forcedLaw P hPp 1 {τ} ^ β =
        ENNReal.ofReal ((((3 / 10 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) /
            ((3 / 10 : ℝ) + 3 / 10) ^ β) ^ L) *
          skeleton.poweredSum P β 1) ∧
    ∀ β : ℝ, β < 1 →
      1 < ((3 / 10 : ℝ) ^ β + (3 / 10 : ℝ) ^ β) / ((3 / 10 : ℝ) + 3 / 10) ^ β := by
  have hsub := isSubcriticalLaw hPp hS hA
  refine ⟨fun L β => ?_, fun β hβ => ?_⟩
  · simp_rw [forcedLaw_one L hPp hsub]
    rcases lt_or_ge 0 β with hβ | hβ
    · rw [tsum_forced_of_pos L hPp hA hT hβ, ratio_eq, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    · rw [tsum_forced_of_nonpos L hPp hA hT hβ,
        poweredSum_one_eq_top hPp hA hT (le_add_right
          (ENNReal.one_le_rpow_of_le_one (ENNReal.ofReal_le_one.2 (by norm_num)) hβ)),
        ENNReal.mul_top]
      rw [ratio_eq]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [ratio_eq]
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) hβ
    rw [Real.rpow_one] at h
    linarith

/-! ### The start rule -/

theorem fst_ne_zero_of_mem_uses {R : Fin 3} (τ : skeleton.Derivation R) (hR : R ≠ 0) :
    ∀ u ∈ τ.uses, u.1 ≠ 0 := by
  induction τ with
  | @node R p ch ih =>
    intro u hu
    rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum] at hu
    rcases hu with rfl | ⟨o, -, ho⟩
    · exact hR
    · refine ih o.1 o.2 (fun h0 => ?_) u ho
      have hm : skeleton.mult R p o.1 = 0 := by rw [h0]; simp [hR]
      exact (Fin.cast hm o.2).elim0

theorem useCount_eq_count {R : Fin 3} (q : Σ T : Fin 3, skeleton.Production T)
    (τ : skeleton.Derivation R) : Derivation.useCount q τ = Multiset.count q τ.uses := by
  unfold Derivation.useCount
  congr

theorem useCount_eq_zero {R : Fin 3} (τ : skeleton.Derivation R) (hR : R ≠ 0)
    (q : skeleton.Production 0) : Derivation.useCount ⟨0, q⟩ τ = 0 := by
  rw [useCount_eq_count]
  exact Multiset.count_eq_zero.2 fun h => fst_ne_zero_of_mem_uses τ hR _ h rfl

/-- The production `S → ⟨S⟩⟨A⟩`. -/
def spineProduction : skeleton.Production 0 := ⟨0, by decide⟩

/-- The production `S → b`. -/
def stopProduction : skeleton.Production 0 := ⟨1, by decide⟩

theorem production_zero_cases (p : skeleton.Production 0) : p = spineProduction ∨ p = stopProduction
    := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem useCount_stop (ch : ∀ S, Fin (skeleton.mult 0 stopProduction S) → skeleton.Derivation S) :
    Derivation.useCount ⟨0, spineProduction⟩ (Derivation.node stopProduction ch) = 0 := by
  rw [useCount_eq_count]
  refine Multiset.count_eq_zero.2 fun h => ?_
  rw [Derivation.uses_node, Multiset.mem_cons, Multiset.mem_sum] at h
  rcases h with h | ⟨o, -, -⟩
  · exact absurd (Sigma.mk.inj_iff.1 h).2 (by simp [spineProduction, stopProduction])
  · exact (Fin.cast (show skeleton.mult 0 stopProduction o.1 = 0 by simp [stopProduction])
        o.2).elim0

theorem useCount_spine (ch : ∀ S, Fin (skeleton.mult 0 spineProduction S) → skeleton.Derivation S) :
    Derivation.useCount ⟨0, spineProduction⟩ (Derivation.node spineProduction ch) =
      Derivation.useCount ⟨0, spineProduction⟩ (ch 0 ⟨0, by decide⟩) + 1 := by
  rw [useCount_eq_count, useCount_eq_count, Derivation.uses_node, Multiset.count_cons_self,
    Multiset.count_sum']
  congr 1
  rw [show (Finset.univ : Finset (Σ U, Fin (skeleton.mult 0 spineProduction U))) =
    {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩} by decide, Finset.sum_pair (by decide)]
  have hA0 : Multiset.count ⟨0, spineProduction⟩ (ch 1 ⟨0, by decide⟩).uses = 0 := by
    rw [← useCount_eq_count]; exact useCount_eq_zero _ (by decide) _
  change Multiset.count ⟨0, spineProduction⟩ (ch 0 ⟨0, by decide⟩).uses +
    Multiset.count ⟨0, spineProduction⟩ (ch 1 ⟨0, by decide⟩).uses = _
  rw [hA0, add_zero]

/-- The powered sum of the forced point masses from `S` over the derivations with `k` uses of
`S → ⟨S⟩⟨A⟩`. This reading is for `β > 0`: every other derivation enters as `0 ^ β`, which is `1` at
`β = 0` and `∞` at `β < 0`. -/
def spinePowered (P : skeleton.ProdFun) (β : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑' τ : skeleton.Derivation 0, ENNReal.ofReal
    (if Derivation.useCount ⟨0, spineProduction⟩ τ = k then
      (setting L).decorationMass P τ (⟨0, by omega⟩, false) else 0) ^ β

theorem spinePowered_zero (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2) {β : ℝ} (hβ : 0 < β) :
    spinePowered L P β 0 = ENNReal.ofReal (1 / 2) ^ β := by
  unfold spinePowered
  rw [tsum_ofReal_rpow_of_node _
    (fun U x => (setting L).decorationMass P x
      (if U = 1 then (⟨L, lt_bound L⟩, false) else (⟨0, by omega⟩, false)))
    (fun p => if p = stopProduction then 1 / 2 else 0) (fun p => by split_ifs <;> norm_num)
    (fun U x => DecoratedSkeleton.decorationMass_nonneg hPp.1 _ _) (fun p ch => ?_) β]
  · change ∑ p : Fin 2, _ = _
    simp [Fin.sum_univ_two, stopProduction, ENNReal.zero_rpow_of_pos hβ]
  · rw [decorationMass_node_zero L hPp p ch]
    rcases production_zero_cases p with rfl | rfl
    · rw [useCount_spine, if_neg (by omega), if_neg (by decide)]
      ring
    · rw [useCount_stop, if_pos rfl, if_pos rfl, hS]

theorem prod_occ_spine {M : Type*} [CommMonoid M]
    (f : (Σ U, Fin (skeleton.mult 0 spineProduction U)) → M) :
    ∏ o, f o = f ⟨0, ⟨0, by decide⟩⟩ * f ⟨1, ⟨0, by decide⟩⟩ := by
  rw [show (Finset.univ : Finset (Σ U, Fin (skeleton.mult 0 spineProduction U))) =
    {⟨0, ⟨0, by decide⟩⟩, ⟨1, ⟨0, by decide⟩⟩} by decide, Finset.prod_pair (by decide)]

theorem spinePowered_succ (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2) {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    spinePowered L P β (k + 1) = ENNReal.ofReal (1 / 2) ^ β * spinePowered L P β k *
      ∑' α : skeleton.Derivation 1,
        ENNReal.ofReal ((setting L).decorationMass P α (⟨L, lt_bound L⟩, false)) ^ β := by
  unfold spinePowered
  rw [tsum_ofReal_rpow_of_node _
    (fun U x => if U = 0 then
      (if Derivation.useCount ⟨0, spineProduction⟩ x = k then
        (setting L).decorationMass P x (⟨0, by omega⟩, false) else 0)
      else (setting L).decorationMass P x
        (if U = 1 then (⟨L, lt_bound L⟩, false) else (⟨0, by omega⟩, false)))
    (fun p => if p = spineProduction then 1 / 2 else 0) (fun p => by split_ifs <;> norm_num)
    (fun U x => by
      split_ifs <;> first | exact le_rfl | exact DecoratedSkeleton.decorationMass_nonneg hPp.1 _ _)
    (fun p ch => ?_) β]
  · change ∑ p : Fin 2, _ = _
    simp [Fin.sum_univ_two, Fin.prod_univ_three, spineProduction, ENNReal.zero_rpow_of_pos hβ]
    ring
  · rw [decorationMass_node_zero L hPp p ch]
    rcases production_zero_cases p with rfl | rfl
    · rw [useCount_spine, if_pos rfl, hS, prod_occ_spine, prod_occ_spine]
      simp only [Nat.add_right_cancel_iff]
      split_ifs <;> simp
    · rw [useCount_stop, if_neg (by omega), if_neg (by decide), zero_mul]

theorem tsum_start_of_pos (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2) {β : ℝ} (hβ : 0 < β) :
    ∑' τ : skeleton.Derivation 0,
        ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) ^ β =
      ENNReal.ofReal (1 / 2) ^ β * (1 - ENNReal.ofReal (1 / 2) ^ β *
        ∑' α : skeleton.Derivation 1,
          ENNReal.ofReal ((setting L).decorationMass P α (⟨L, lt_bound L⟩, false)) ^ β)⁻¹ := by
  set b := ENNReal.ofReal (1 / 2) ^ β * ∑' α : skeleton.Derivation 1,
    ENNReal.ofReal ((setting L).decorationMass P α (⟨L, lt_bound L⟩, false)) ^ β with hb
  have hk : ∀ k, spinePowered L P β k = ENNReal.ofReal (1 / 2) ^ β * b ^ k := by
    intro k
    induction k with
    | zero => rw [spinePowered_zero L hPp hS hβ, pow_zero, mul_one]
    | succ k ih => rw [spinePowered_succ L hPp hS hβ, ih, hb, pow_succ]; ring
  have hfib : ∀ τ : skeleton.Derivation 0,
      ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) ^ β =
        ∑' k : ℕ, ENNReal.ofReal (if Derivation.useCount ⟨0, spineProduction⟩ τ = k then
          (setting L).decorationMass P τ (⟨0, by omega⟩, false) else 0) ^ β := by
    intro τ
    simp_rw [ENNReal.ofReal_ite_rpow hβ, @eq_comm _ (Derivation.useCount ⟨0, spineProduction⟩ τ)]
    rw [tsum_ite_eq]
  rw [tsum_congr hfib, ENNReal.tsum_comm]
  change ∑' k, spinePowered L P β k = _
  simp_rw [hk]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem tsum_start_eq (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2) (β : ℝ) :
    ∑' τ : skeleton.Derivation 0,
        ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) ^ β =
      ENNReal.ofReal (1 / 2) ^ β * (∑' τ : skeleton.Derivation 0,
        ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) ^ β) *
        (∑' α : skeleton.Derivation 1,
          ENNReal.ofReal ((setting L).decorationMass P α (⟨L, lt_bound L⟩, false)) ^ β) +
        ENNReal.ofReal (1 / 2) ^ β := by
  conv_lhs => rw [tsum_ofReal_rpow_of_node _
    (fun U x => (setting L).decorationMass P x
      (if U = 1 then (⟨L, lt_bound L⟩, false) else (⟨0, by omega⟩, false)))
    (P 0) (hPp.1 0) (fun U x => DecoratedSkeleton.decorationMass_nonneg hPp.1 _ _)
    (fun p ch => decorationMass_node_zero L hPp p ch) β]
  have hS' : ∀ e : Fin 2, P 0 e = 1 / 2 := hS
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_three, hS']
  ring

theorem ofReal_selfLoop (β y : ℝ) (hy : 0 ≤ y) :
    ENNReal.ofReal (3 / 10) ^ β * ENNReal.ofReal y + ENNReal.ofReal (3 / 10) ^ β *
      ENNReal.ofReal y + ENNReal.ofReal (2 / 5) ^ β =
    ENNReal.ofReal ((3 / 10 : ℝ) ^ β * y + (3 / 10 : ℝ) ^ β * y + (2 / 5 : ℝ) ^ β) := by
  have h1 : 0 ≤ (3 / 10 : ℝ) ^ β := by positivity
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

theorem poweredSum_one_of_lt (hPp : skeleton.IsProperLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) {β : ℝ} (hβ : 0 ≤ β)
    (ha : 2 * (3 / 10 : ℝ) ^ β < 1) :
    skeleton.poweredSum P β 1 = ENNReal.ofReal ((2 / 5 : ℝ) ^ β / (1 - 2 * (3 / 10 : ℝ) ^ β)) := by
  set y := (2 / 5 : ℝ) ^ β / (1 - 2 * (3 / 10 : ℝ) ^ β) with hy
  have h1a : 0 < 1 - 2 * (3 / 10 : ℝ) ^ β := by linarith
  have hy0 : 0 ≤ y := div_nonneg (by positivity) h1a.le
  have hyeq : (3 / 10 : ℝ) ^ β * y + (3 / 10 : ℝ) ^ β * y + (2 / 5 : ℝ) ^ β = y := by
    have h : y * (1 - 2 * (3 / 10 : ℝ) ^ β) = (2 / 5 : ℝ) ^ β := div_mul_cancel₀ _ h1a.ne'
    linear_combination (-1 : ℝ) * h
  have hA' : ∀ e : Fin 3, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5 := hA
  have hT' : ∀ e : Fin 1, P 2 e = 1 := hT
  have hle : skeleton.poweredSum P β ≤ ![⊤, ENNReal.ofReal y, 1] := by
    refine BatchCollision.poweredSum_le_of_poweredStep_le P hPp hβ fun R => ?_
    rw [poweredStep_apply _ _ _ _]
    fin_cases R
    · exact le_top
    · change ∑ p : Fin 3, _ ≤ _
      simp [Fin.sum_univ_three, Fin.prod_univ_three, hA', ofReal_selfLoop β y hy0, hyeq]
    · change ∑ p : Fin 1, _ ≤ _
      simp [hT']
  have hfin : skeleton.poweredSum P β 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 1)
  set t := (skeleton.poweredSum P β 1).toReal with ht
  have hYt : skeleton.poweredSum P β 1 = ENNReal.ofReal t := (ENNReal.ofReal_toReal hfin).symm
  have heq := poweredSum_one_eq hPp hA hT β
  rw [hYt, ofReal_selfLoop β t ENNReal.toReal_nonneg,
    ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg (by positivity)] at heq
  rw [hYt]
  congr 1
  rw [hy, eq_div_iff h1a.ne']
  linarith

/-- **The finiteness criterion of the forced law from `S`** at the rows `(1/2, 1/2)`,
`(3/10, 3/10, 2/5)` and `1` is `φ_L(β) < 1`, with `φ_L(β)` the real function
`(1/2)^β · r(β)^L · (2/5)^β + 2 (3/10)^β` with `r(β) = 2 (1/2)^β`. -/
def crit (L : ℕ) (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ β * ((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L * (2 / 5 : ℝ) ^ β +
    2 * (3 / 10 : ℝ) ^ β

theorem crit_nonneg_first (L : ℕ) (β : ℝ) :
    0 ≤ (1 / 2 : ℝ) ^ β * ((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L * (2 / 5 : ℝ) ^ β := by
  positivity

/-- **The forced law from `S` has a finite powered sum exactly where `φ_L(β) < 1`.** Here `P` is the
proper law with the rows `(1/2, 1/2)` at `S`, `(3/10, 3/10, 2/5)` at `A` and `1` at `T`. -/
theorem tsum_forcedLaw_zero_ne_top_iff (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) (L : ℕ) (β : ℝ) :
    ∑' τ : skeleton.Derivation 0, (setting L).forcedLaw P hPp 0 {τ} ^ β ≠ ⊤ ↔
      crit L β < 1 := by
  have hsub := isSubcriticalLaw hPp hS hA
  simp_rw [forcedLaw_zero L hPp hsub]
  have hc0 := ofReal_half_rpow_ne_zero β
  have hct : ENNReal.ofReal (1 / 2) ^ β ≠ ⊤ := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num)]; exact ENNReal.ofReal_ne_top
  rcases le_or_gt β 0 with hβ | hβ
  · have hZ := tsum_start_eq L hPp hS β
    rw [tsum_forced_of_nonpos L hPp hA hT hβ L (lt_bound L)] at hZ
    set Z := ∑' τ : skeleton.Derivation 0,
      ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) ^ β
    have hZ0 : Z ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_mul, zero_add] at hZ
      exact hc0 hZ.symm
    have hZt : Z = ⊤ := by
      rw [hZ, ENNReal.mul_top (mul_ne_zero hc0 hZ0), top_add]
    have h3 : 1 ≤ (3 / 10 : ℝ) ^ β :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) hβ
    have := crit_nonneg_first L β
    constructor
    · intro h; exact absurd hZt h
    · intro h; unfold crit at h; linarith
  · rw [tsum_start_of_pos L hPp hS hβ, tsum_forced_of_pos L hPp hA hT hβ L (lt_bound L)]
    rcases lt_or_ge (2 * (3 / 10 : ℝ) ^ β) 1 with ha | ha
    · rw [poweredSum_one_of_lt hPp hA hT hβ.le ha]
      have h1a : 0 < 1 - 2 * (3 / 10 : ℝ) ^ β := by linarith
      rw [ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      have hh : 0 < (1 / 2 : ℝ) ^ β := by positivity
      rw [Ne, ENNReal.mul_eq_top, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, ENNReal.one_le_ofReal]
      simp only [(ENNReal.ofReal_pos.2 hh).ne', ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true,
        true_and, false_and, or_false, not_le]
      rw [show (1 / 2 : ℝ) ^ β * (((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L *
          ((2 / 5 : ℝ) ^ β / (1 - 2 * (3 / 10 : ℝ) ^ β))) =
          (1 / 2 : ℝ) ^ β * ((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L * (2 / 5 : ℝ) ^ β /
            (1 - 2 * (3 / 10 : ℝ) ^ β) by ring, div_lt_one h1a]
      unfold crit
      constructor <;> intro h <;> linarith
    · have hY := poweredSum_one_eq_top hPp hA hT (β := β) (by
        rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ENNReal.one_le_ofReal]
        linarith)
      have hr : (ENNReal.ofReal (1 / 2) ^ β + ENNReal.ofReal (1 / 2) ^ β) ^ L ≠ 0 :=
        pow_ne_zero _ (by simp)
      rw [hY, ENNReal.mul_top hr, ENNReal.mul_top hc0, tsub_eq_zero_of_le le_top, ENNReal.inv_zero,
        ENNReal.mul_top hc0]
      have := crit_nonneg_first L β
      constructor
      · intro h; exact absurd rfl h
      · intro h; unfold crit at h; linarith

/-! ### The critical orders -/

theorem crit_antitone (L : ℕ) : Antitone (crit L) := by
  intro β β' h
  have h2 : ∀ {x : ℝ}, 0 < x → x ≤ 1 → x ^ β' ≤ x ^ β := fun hx hx1 =>
    Real.rpow_le_rpow_of_exponent_ge hx hx1 h
  have ha : (1 / 2 : ℝ) ^ β' ≤ (1 / 2 : ℝ) ^ β := h2 (by norm_num) (by norm_num)
  have hb : (2 / 5 : ℝ) ^ β' ≤ (2 / 5 : ℝ) ^ β := h2 (by norm_num) (by norm_num)
  have hc : (3 / 10 : ℝ) ^ β' ≤ (3 / 10 : ℝ) ^ β := h2 (by norm_num) (by norm_num)
  have hpow : ((1 / 2 : ℝ) ^ β' + (1 / 2 : ℝ) ^ β') ^ L ≤ ((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L :=
    pow_le_pow_left₀ (by positivity) (by linarith) L
  unfold crit
  refine add_le_add (mul_le_mul (mul_le_mul ha hpow (by positivity) (by positivity)) hb
    (by positivity) (by positivity)) (by linarith)

theorem lawCriticalOrder_forced (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) (L : ℕ) :
    StageClock.lawCriticalOrder ((setting L).forcedLaw P hPp 0) =
      sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | crit L β < 1}) := by
  rw [StageClock.lawCriticalOrder_eq]
  congr 2
  ext β
  exact tsum_forcedLaw_zero_ne_top_iff P hPp hS hA hT L β

theorem le_sInf_crit {L : ℕ} {c : ℝ} (hc : 1 ≤ crit L c) :
    (c : EReal) ≤ sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | crit L β < 1}) := by
  refine le_sInf ?_
  rintro _ ⟨β, hβ, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h => ?_)
  have := crit_antitone L h.le
  exact absurd hβ (not_lt.2 (hc.trans this))

theorem sInf_crit_le {L : ℕ} {β : ℝ} (hβ : crit L β < 1) :
    sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | crit L β < 1}) ≤ (β : EReal) :=
  sInf_le ⟨β, hβ, rfl⟩

theorem lawCriticalOrder_base (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) :
    StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) =
      sInf ((fun β : ℝ => (β : EReal)) '' {β : ℝ | crit 0 β < 1}) := by
  rw [← lawCriticalOrder_forced P hPp hS hA hT 0,
    DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced (fun C => by simp [setting])
      (fun _ => rfl) rfl hPp (isSubcriticalLaw hPp hS hA)]

/-! ### Certified powers -/

theorem crit_zero (β : ℝ) : crit 0 β = (1 / 5 : ℝ) ^ β + 2 * (3 / 10 : ℝ) ^ β := by
  unfold crit
  rw [pow_zero, mul_one, ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

theorem crit_one (β : ℝ) : crit 1 β = 2 * (1 / 10 : ℝ) ^ β + 2 * (3 / 10 : ℝ) ^ β := by
  unfold crit
  rw [pow_one, show (1 / 10 : ℝ) = 1 / 2 * (1 / 2) * (2 / 5) by norm_num,
    Real.mul_rpow (by norm_num) (by norm_num), Real.mul_rpow (by norm_num) (by norm_num)]
  ring

set_option exponentiation.threshold 30000 in
theorem one_le_crit_zero : 1 ≤ crit 0 (8294 / 10000) := by
  rw [crit_zero, show (8294 / 10000 : ℝ) = ((4147 : ℕ) : ℝ) / ((5000 : ℕ) : ℝ) by norm_num]
  have h1 := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 5) (u := 26319296 / 10 ^ 8)
    (by norm_num) (by norm_num) 4147 (by norm_num : (5000 : ℕ) ≠ 0) (by norm_num)
  have h2 := Real.le_rpow_div_natCast_of_pow_le (x := 3 / 10) (u := 36840402 / 10 ^ 8)
    (by norm_num) (by norm_num) 4147 (by norm_num : (5000 : ℕ) ≠ 0) (by norm_num)
  linarith

set_option exponentiation.threshold 30000 in
theorem crit_zero_lt_one : crit 0 (16589 / 20000) < 1 := by
  rw [crit_zero, show (16589 / 20000 : ℝ) = ((16589 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ) by norm_num]
  have h1 := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 5) (u := 263172 / 10 ^ 6)
    (by norm_num) (by norm_num) 16589 (by norm_num : (20000 : ℕ) ≠ 0) (by norm_num)
  have h2 := Real.rpow_div_natCast_le_of_pow_le (x := 3 / 10) (u := 368382 / 10 ^ 6)
    (by norm_num) (by norm_num) 16589 (by norm_num : (20000 : ℕ) ≠ 0) (by norm_num)
  linarith

set_option exponentiation.threshold 30000 in
theorem one_le_crit_one : 1 ≤ crit 1 (8508 / 10000) := by
  rw [crit_one, show (8508 / 10000 : ℝ) = ((2127 : ℕ) : ℝ) / ((2500 : ℕ) : ℝ) by norm_num]
  have h1 := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 10) (u := 140993 / 10 ^ 6)
    (by norm_num) (by norm_num) 2127 (by norm_num : (2500 : ℕ) ≠ 0) (by norm_num)
  have h2 := Real.le_rpow_div_natCast_of_pow_le (x := 3 / 10) (u := 359033 / 10 ^ 6)
    (by norm_num) (by norm_num) 2127 (by norm_num : (2500 : ℕ) ≠ 0) (by norm_num)
  linarith

set_option exponentiation.threshold 30000 in
theorem crit_one_lt_one : crit 1 (17017 / 20000) < 1 := by
  rw [crit_one, show (17017 / 20000 : ℝ) = ((17017 : ℕ) : ℝ) / ((20000 : ℕ) : ℝ) by norm_num]
  have h1 := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 10) (u := 140978 / 10 ^ 6)
    (by norm_num) (by norm_num) 17017 (by norm_num : (20000 : ℕ) ≠ 0) (by norm_num)
  have h2 := Real.rpow_div_natCast_le_of_pow_le (x := 3 / 10) (u := 359012 / 10 ^ 6)
    (by norm_num) (by norm_num) 17017 (by norm_num : (20000 : ℕ) ≠ 0) (by norm_num)
  linarith

/-! ### The exponents -/

/-- **The two exponents' values.** For the rows `(1/2, 1/2)`, `(3/10, 3/10, 2/5)`, `1`, the
law-level critical order of the base law from `S` lies in `[0.8294, 0.8295)`, and that of the forced
law at minimum `1` on `A` in `[0.8508, 0.8509)`. Here `P` is a proper law on the witness grammar,
and the forced law is that of the setting at minimum `1`. -/
theorem forced_values (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) :
    (((8294 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) ∧
      StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) <
        ((8295 / 10000 : ℝ) : EReal)) ∧
    (((8508 / 10000 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) ∧
      StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) <
        ((8509 / 10000 : ℝ) : EReal)) := by
  rw [lawCriticalOrder_base P hPp hS hA hT, lawCriticalOrder_forced P hPp hS hA hT 1]
  exact ⟨⟨le_sInf_crit one_le_crit_zero,
      (sInf_crit_le crit_zero_lt_one).trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))⟩,
    ⟨le_sInf_crit one_le_crit_one,
      (sInf_crit_le crit_one_lt_one).trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))⟩⟩

/-- **The forced law's exponent exceeds the base's**: on the witness grammar, at the law with rows
`(1/2, 1/2)` at `S`, `(3/10, 3/10, 2/5)` at `A` and `1` at `T`, and at minimum `1` on `A`, the
law-level critical order of the forced law from `S` is strictly above that of the base law. -/
theorem forced_exponent (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) :
    StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) <
      StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) := by
  obtain ⟨⟨-, h1⟩, ⟨h2, -⟩⟩ := forced_values P hPp hS hA hT
  exact h1.trans_le ((EReal.coe_le_coe_iff.2 (by norm_num)).trans h2)

theorem crit_one_lt (L : ℕ) : crit L 1 < 1 := by
  unfold crit
  norm_num

theorem eventually_one_le_crit {β : ℝ} (hβ : β < 1) : ∀ᶠ L : ℕ in atTop, 1 ≤ crit L β := by
  have hr : 1 < (1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) hβ
    rw [Real.rpow_one] at h
    linarith
  have hm : 0 < (1 / 2 : ℝ) ^ β * (2 / 5 : ℝ) ^ β := by positivity
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop
    ((1 / 2 : ℝ) ^ β * (2 / 5 : ℝ) ^ β)⁻¹] with L hL
  have h3 : 0 ≤ 2 * (3 / 10 : ℝ) ^ β := by positivity
  have h4 : 1 ≤ (1 / 2 : ℝ) ^ β * (2 / 5 : ℝ) ^ β *
      ((1 / 2 : ℝ) ^ β + (1 / 2 : ℝ) ^ β) ^ L := by
    rw [← inv_mul_le_iff₀ hm, mul_one]; exact hL
  unfold crit
  nlinarith

/-- **The exponent tends to one**: as the minimum `L` forced on `A` grows, the law-level critical
order of the forced law from `S` tends to `1`. Here `P` is the proper law with the rows `(1/2, 1/2)`
at `S`, `(3/10, 3/10, 2/5)` at `A` and `1` at `T`. -/
theorem forced_limit (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val ≤ 1 then 3 / 10 else 2 / 5)
    (hT : ∀ e : skeleton.Production 2, P 2 e = 1) :
    Tendsto (fun L : ℕ =>
        StageClock.lawCriticalOrder ((setting L).forcedLaw P hPp 0))
      atTop (𝓝 (1 : EReal)) := by
  simp_rw [lawCriticalOrder_forced P hPp hS hA hT]
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun L =>
    ((sInf_crit_le (crit_one_lt L)).trans_lt (by simpa using ha))⟩
  obtain ⟨β, haβ, hβ1⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  filter_upwards [eventually_one_le_crit (EReal.coe_lt_coe_iff.1 hβ1)] with L hL
  exact haβ.trans_le (le_sInf_crit hL)

end ForcedExponentWitness

end PricedGrammars
