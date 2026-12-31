/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Laps.LapsDecorationSum
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.DerivationLaw.Collision.PoweredSystemFloor
import PricedGrammars.DerivationLaw.Collision.PoweredSystemReal
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Sweep.Laps.CyclicComponentSubtreeMass
import PricedGrammars.Sweep.Laps.LapsEntryCutLaw
import PricedGrammars.Sweep.Laps.LapsSpentRows
import PricedGrammars.Sweep.Laps.LapsSubcritical

/-!
# Witness: forcing a cyclic component lowers the exponent of the law

On the grammar `S → ⟨S⟩⟨A⟩ | b`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` (rules `S = 0`, `A = 1`, `B = 2`)
take the law `P` with rows `(1/2, 1/2)` at `S` and at `A` and `(1/10, 9/10)` at `B`, and the Laps
setting with minimum one on the cyclic component `{A, B}`, minimum `0` elsewhere, width one and the
switch off. `A` hesitates between its stay and its exit; `B` nearly always exits. Under the base law
an entry at `A` starts with the even choice; the forced law makes the entry stay once at `A` and
hands the end to `B`, whose choice is nearly settled. The mass at each entry is more concentrated,
and the critical order of the whole law from `S` (`StageClock.lawCriticalOrder`) falls from at least
`0.6` to at most `0.54`.

So forcing can move the exponent of a law in either direction:
`PricedGrammars.Witness.ForcedExponentWitness` is a grammar on which it rises.

## Main definitions

* `ForcedExponentFallWitness.skeleton`, `ForcedExponentFallWitness.law` — the grammar and its law;
  `ForcedExponentFallWitness.setting` — the setting at minimum `L`.
* `ForcedExponentFallWitness.sumA`, `ForcedExponentFallWitness.sumB` — the closed forms of the
  powered sums from `A` and from `B` at a positive order.
* `ForcedExponentFallWitness.spineProduction`, `ForcedExponentFallWitness.stopProduction`,
  `ForcedExponentFallWitness.spinePowered` — the two productions of `S`, and the powered sum over
  the derivations using `S → ⟨S⟩⟨A⟩` exactly `k` times.

## Main results

* `ForcedExponentFallWitness.forced_exponent_lt` — the critical order of the forced law from `S` at
  minimum one is strictly below that of the base law.
* `ForcedExponentFallWitness.exponent_fall_witness` — the same and the values below, for every
  proper law with the three rows.
* `ForcedExponentFallWitness.forced_values` — the base's critical order lies in `[0.60, 0.61]`, the
  forced law's in `[0.53, 0.54]`.
* `ForcedExponentFallWitness.tsum_derivationMeasure_ne_top_iff`,
  `ForcedExponentFallWitness.tsum_forcedLaw_one_ne_top_iff` — the two criteria at a positive order
  `β`: the powered sum from `S` is finite exactly when `(1/2)^β` times the powered sum from `A`
  (base law), from `B` (forced law at minimum one), is below one.
* `ForcedExponentFallWitness.poweredSum_eq_ofReal` — the powered sums from `A` and from `B`.
* `ForcedExponentFallWitness.le_lawCriticalOrder`, `ForcedExponentFallWitness.lawCriticalOrder_le` —
  for any probability measure an order with an infinite powered sum is at most the critical order;
  for any measure one with a finite powered sum is at least it.

## Modeling decisions

* **The law is a literal**, proper, strictly positive and subcritical; the surcharges are zero and
  play no part.
* **Why the entry decides.** At minimum one the first use of `A` after an entry is the stay
  `A → a⟨B⟩`, with probability one, so an entry costs what a derivation from `B` costs.
* **Certified decimals.** A bound `u ≤ x^{p/q}` is proved from the integer-power comparison
  `u^q ≤ x^p`, and the reverse likewise; the decimal endpoints are written as `k / 100`.

## Scope

One grammar at one law and one setting beside the base. The values are intervals, not the exact
roots, and the critical order at larger minimums is not computed.

## Tags

witness, forced law, decorated skeleton, powered sum, critical order
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace ForcedExponentFallWitness

open Skeleton Condensation Laps

/-- **The witness grammar** `S → ⟨S⟩⟨A⟩ | b`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y`: rules `S = 0`,
`A = 1`, `B = 2`, productions numbered in the order written. -/
abbrev skeleton : Skeleton (Fin 3) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if (R = 0 ∧ p.val = 0 ∧ (S = 0 ∨ S = 1)) ∨ (R = 1 ∧ p.val = 0 ∧ S = 2) ∨
      (R = 2 ∧ p.val = 0 ∧ S = 1) then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- **The law of the witness**: both productions of `S` and of `A` have probability `1/2`,
`B → b⟨A⟩` has `1/10` and `B → y` has `9/10`. -/
def law : skeleton.ProdFun := fun R (p : Fin 2) => if R = 2 then ![1 / 10, 9 / 10] p else 1 / 2

theorem law_zero (e : skeleton.Production 0) : law 0 e = 1 / 2 := if_neg (by decide)

theorem law_one (e : skeleton.Production 1) : law 1 e = 1 / 2 := if_neg (by decide)

theorem law_two (e : Fin 2) : law 2 e = ![1 / 10, 9 / 10] e := if_pos rfl

theorem isPositiveLaw_law : skeleton.IsPositiveLaw law := by
  intro R (p : Fin 2)
  change 0 < (if R = 2 then (![1 / 10, 9 / 10] : Fin 2 → ℝ) p else 1 / 2)
  split_ifs
  · fin_cases p <;> norm_num
  · norm_num

theorem isProperLaw_law : skeleton.IsProperLaw law := by
  refine ⟨fun R p => (isPositiveLaw_law R p).le, fun R => ?_⟩
  change ∑ p : Fin 2, (if R = 2 then (![1 / 10, 9 / 10] : Fin 2 → ℝ) p else 1 / 2) = 1
  split_ifs
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; norm_num

/-- **The setting at minimum `L`**: minimum `L` on the component containing `A`, `0` on every other
component, width one everywhere, switch off. -/
def setting (L : ℕ) : DecoratedSkeleton skeleton :=
  ⟨fun C => if (1 : Fin 3) ∈ C.1 then L else 0, fun _ => 1, fun _ => Nat.one_pos, false⟩

theorem refs_ne_zero {R U : Fin 3} (hR : R ≠ 0) (h : Refs skeleton R U) : U ≠ 0 := by
  obtain ⟨p, hp⟩ := h
  rintro rfl
  exact hp (if_neg (by rintro (h | h | h) <;> simp_all))

theorem reach_ne_zero {R U : Fin 3} (hR : R ≠ 0) (h : ReachByStep skeleton R U) : U ≠ 0 := by
  induction h with
  | single h => exact refs_ne_zero hR h
  | tail _ h ih => exact refs_ne_zero ih h

theorem refs_one_two : Refs skeleton 1 2 := ⟨(0 : Fin 2), by decide⟩

theorem refs_two_one : Refs skeleton 2 1 := ⟨(0 : Fin 2), by decide⟩

theorem component_zero : component skeleton 0 = {0} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_component_self _ _, fun S hS => ?_⟩
  rcases (mem_component_iff _ _ _).1 hS with h | ⟨-, h2⟩
  · exact h
  · by_contra h
    exact reach_ne_zero h h2 rfl

theorem component_one : component skeleton 1 = {1, 2} := by
  ext S
  rw [mem_component_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · decide
    · have := reach_ne_zero (by decide) h
      clear h
      revert S
      decide
  · intro hS
    obtain rfl | rfl : S = 1 ∨ S = 2 := by simpa using hS
    · exact Or.inl rfl
    · exact Or.inr ⟨.single refs_one_two, .single refs_two_one⟩

theorem not_isAcyclicComponent_zero : ¬ IsAcyclicComponent skeleton 0 :=
  fun h => h.2 ⟨(0 : Fin 2), by decide⟩

theorem not_isAcyclicComponent_one : ¬ IsAcyclicComponent skeleton 1 := fun h => by
  have h1 := h.1
  rw [component_one] at h1
  exact absurd h1 (by decide)

theorem mem_cycComponents_one : ({1, 2} : Finset (Fin 3)) ∈ cycComponents skeleton :=
  (mem_cycComponents _ _).2 ⟨1, not_isAcyclicComponent_one, component_one⟩

theorem isStay_one_iff (q : skeleton.Production 1) : IsStay skeleton 1 q ↔ q = (0 : Fin 2) := by
  rw [IsStay, component_one]
  change Fin 2 at q
  fin_cases q <;> decide

theorem isCyclicExitRule_one : IsCyclicExitRule skeleton 1 :=
  ⟨not_isAcyclicComponent_one, ⟨(1 : Fin 2), fun h =>
    absurd ((isStay_one_iff _).1 h) (by change (1 : Fin 2) ≠ 0; decide)⟩⟩

theorem isSubcriticalLaw_law : skeleton.IsSubcriticalLaw law := by
  refine isSubcriticalLaw_of_meanMatrix_mulVec_lt isProperLaw_law.1 (d := ![4, 2, 2])
    (fun R => by fin_cases R <;> norm_num) fun R => ?_
  rw [Skeleton.mulVec_meanMatrix_apply]
  change ∑ p : Fin 2, _ < _
  fin_cases R <;> simp [Fin.sum_univ_two, Fin.sum_univ_three, law] <;> norm_num

/-! ### The setting -/

variable (L : ℕ)

theorem entryMin_one : (setting L).entryMin 1 = L := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg not_isAcyclicComponent_one]
  simp [setting, cycComponentOf, mem_component_self]

theorem entryMin_zero : (setting L).entryMin 0 = 0 := by
  unfold DecoratedSkeleton.entryMin
  rw [dif_neg not_isAcyclicComponent_zero]
  simp [setting, cycComponentOf, component_zero]

theorem lt_bound : L < (setting L).bound + 1 := by
  have h := (setting L).minimum_add_width_le (cycComponentOf skeleton not_isAcyclicComponent_one)
  have hm : (setting L).minimum (cycComponentOf skeleton not_isAcyclicComponent_one) = L := by
    simp [setting, cycComponentOf, mem_component_self]
  have hw : (setting L).width (cycComponentOf skeleton not_isAcyclicComponent_one) = 1 := rfl
  omega

/-! ### Decoration sums at the witness setting -/

variable {P : skeleton.ProdFun}

theorem decorationMass_spent (hPp : skeleton.IsProperLaw P) {U : Fin 3} (hU : U ≠ 0)
    (t : skeleton.Derivation U) :
    (setting L).decorationMass P t ((0 : Fin ((setting L).bound + 1)), false) = t.prob P := by
  refine (DecoratedSkeleton.decorationMass_eq_prob_of_entries_spent hPp t
    fun S U' hS hSU hU' => absurd ?_ hU')
  have hS0 : S ≠ 0 := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hS with rfl | h
    · exact hU
    · exact reach_ne_zero hU h
  have hU0 := refs_ne_zero hS0 hSU
  have h1 : ∀ T : Fin 3, T ≠ 0 → T ∈ component skeleton 1 := by
    rw [component_one]
    decide
  rw [component_eq_of_mem _ (h1 S hS0)]
  exact h1 U' hU0

/-- **One forced stay at `A`**: at count one, the production `A → a⟨B⟩` passes the probability of
the derivation from `B`, and `A → x` has mass zero. Here `P` is proper and strictly positive. -/
theorem decorationMass_node_one (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (p : skeleton.Production 1) (ch : ∀ S, Fin (skeleton.mult 1 p S) → skeleton.Derivation S) :
    (setting 1).decorationMass P (Derivation.node p ch) (⟨1, lt_bound 1⟩, false) =
      (if p = (0 : Fin 2) then 1 else 0) * ∏ o : Σ S, Fin (skeleton.mult 1 p S),
        (ch o.1 o.2).prob P := by
  classical
  have hstay : stayRow skeleton P 1 p = if p = (0 : Fin 2) then 1 else 0 := by
    have hf : (Finset.univ.filter fun q => IsStay skeleton 1 q) =
        ({(0 : Fin 2)} : Finset (skeleton.Production 1)) := by
      ext q
      rw [Finset.mem_filter, isStay_one_iff, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    unfold stayRow
    rw [hf]
    unfold keepRow
    rw [Finset.sum_singleton]
    by_cases hp : p = (0 : Fin 2)
    · subst hp
      rw [if_pos (Finset.mem_singleton_self _), if_neg (hPpos 1 _).ne', if_pos rfl,
        div_self (hPpos 1 _).ne']
    · rw [if_neg (mt Finset.mem_singleton.1 hp), if_neg hp]
  rw [DecoratedSkeleton.decorationMass_node_of_labelFactor_eq _ p ch
      (fun o w => if o.1 ∈ ({1, 2} : Finset (Fin 3)) then
        labelWindow false ((setting 1).target 1 (⟨1, lt_bound 1⟩, false)) 1 w
        else (setting 1).entryFactor o.1 w)
      (DecoratedSkeleton.labelFactor_eq_prod_of_inComponentChildren_le_one mem_cycComponents_one
        (Finset.mem_insert_self 1 _) _ p
        (by change Fin 2 at p; fin_cases p <;> decide)),
    DecoratedSkeleton.keepRow_keptSet_of_isCyclicExitRule isCyclicExitRule_one (by simp) p, hstay]
  refine congrArg _ (Finset.prod_congr rfl fun o _ => ?_)
  have ho : o.1 ≠ 0 := refs_ne_zero (by decide) ⟨p, o.2.pos.ne'⟩
  have hm : o.1 ∈ ({1, 2} : Finset (Fin 3)) := by
    revert ho
    generalize o.1 = T
    revert T
    decide
  have ht : (setting 1).target 1 (⟨1, lt_bound 1⟩, false) = 0 := by
    unfold DecoratedSkeleton.target
    rw [if_pos isCyclicExitRule_one.2]
    simp
  simp only [hm, if_true, ht]
  rw [DecoratedSkeleton.sum_labelWindow_one_mul (Nat.succ_pos _)]
  exact decorationMass_spent 1 hPp ho _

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
    · refine (Fin.cast (?_ : skeleton.mult 0 p o.1 = 0) o.2).elim0
      exact if_neg (by rintro (h | h | h) <;> simp_all)

/-! ### Forced point masses -/

theorem forcedLaw_zero (hPp : skeleton.IsProperLaw P) (hsub : skeleton.IsSubcriticalLaw P)
    (τ : skeleton.Derivation 0) :
    (setting L).forcedLaw P hPp 0 {τ} =
      ENNReal.ofReal ((setting L).decorationMass P τ (⟨0, by omega⟩, false)) := by
  rw [← DecoratedSkeleton.ofReal_sum_entryFactor_mul_decorationMass hPp hsub
      not_isAcyclicComponent_zero]
  unfold DecoratedSkeleton.entryFactor
  rw [entryMin_zero, DecoratedSkeleton.entryWidth_eq_one (fun _ => rfl),
    DecoratedSkeleton.sum_labelWindow_one_mul]

/-! ### Powered sums from `A` and `B` -/

theorem poweredSum_one_eq (β : ℝ) :
    skeleton.poweredSum law β 1 =
      ENNReal.ofReal (1 / 2) ^ β * skeleton.poweredSum law β 2 + ENNReal.ofReal (1 / 2) ^ β := by
  conv_lhs => rw [poweredSum_eq, tsum_ofReal_rpow_of_node (fun τ => τ.prob law)
    (fun U x => x.prob law) (law 1) (isProperLaw_law.1 1)
    (fun U x => Derivation.prob_nonneg isProperLaw_law.1 x)
    (fun p ch => Derivation.prob_node law p ch) β]
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_three, law, ← poweredSum_eq]

theorem poweredSum_two_eq (β : ℝ) :
    skeleton.poweredSum law β 2 =
      ENNReal.ofReal (1 / 10) ^ β * skeleton.poweredSum law β 1 + ENNReal.ofReal (9 / 10) ^ β := by
  conv_lhs => rw [poweredSum_eq, tsum_ofReal_rpow_of_node (fun τ => τ.prob law)
    (fun U x => x.prob law) (law 2) (isProperLaw_law.1 2)
    (fun U x => Derivation.prob_nonneg isProperLaw_law.1 x)
    (fun p ch => Derivation.prob_node law p ch) β]
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_three, law, ← poweredSum_eq]

/-- `(1/2)^β (1 + (9/10)^β) / (1 − (1/2)^β (1/10)^β)`, the closed form of the powered sum from `A`
at a positive order (`poweredSum_eq_ofReal`); at `β = 0` the denominator vanishes and the value is
`0`. -/
def sumA (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ β * (1 + (9 / 10 : ℝ) ^ β) / (1 - (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β)

/-- `((9/10)^β + (1/2)^β (1/10)^β) / (1 − (1/2)^β (1/10)^β)`, the closed form of the powered sum
from `B` at a positive order (`poweredSum_eq_ofReal`); at `β = 0` the denominator vanishes and the
value is `0`. -/
def sumB (β : ℝ) : ℝ :=
  ((9 / 10 : ℝ) ^ β + (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β) /
    (1 - (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β)

theorem mul_rpow_lt_one {β : ℝ} (hβ : 0 < β) : (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β < 1 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hβ

/-- **The powered sums from `A` and from `B`** at a positive order. -/
theorem poweredSum_eq_ofReal {β : ℝ} (hβ : 0 < β) :
    skeleton.poweredSum law β 1 = ENNReal.ofReal (sumA β) ∧
      skeleton.poweredSum law β 2 = ENNReal.ofReal (sumB β) := by
  have hd : 0 < 1 - (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β := by linarith [mul_rpow_lt_one hβ]
  have ha : 0 < (1 / 2 : ℝ) ^ β := by positivity
  have he : 0 < (1 / 10 : ℝ) ^ β := by positivity
  have hf : 0 < (9 / 10 : ℝ) ^ β := by positivity
  have hA0 : 0 ≤ sumA β := div_nonneg (by positivity) hd.le
  have hB0 : 0 ≤ sumB β := div_nonneg (by positivity) hd.le
  have hra : ENNReal.ofReal (1 / 2) ^ β = ENNReal.ofReal ((1 / 2 : ℝ) ^ β) :=
    ENNReal.ofReal_rpow_of_pos (by norm_num)
  have hre : ENNReal.ofReal (1 / 10) ^ β = ENNReal.ofReal ((1 / 10 : ℝ) ^ β) :=
    ENNReal.ofReal_rpow_of_pos (by norm_num)
  have hrf : ENNReal.ofReal (9 / 10) ^ β = ENNReal.ofReal ((9 / 10 : ℝ) ^ β) :=
    ENNReal.ofReal_rpow_of_pos (by norm_num)
  have hlin : ∀ {a y c : ℝ}, 0 ≤ a → 0 ≤ y → 0 ≤ c → ENNReal.ofReal a * ENNReal.ofReal y +
      ENNReal.ofReal c = ENNReal.ofReal (a * y + c) := fun ha hy hc => by
    rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha hy) hc]
  have hle : skeleton.poweredSum law β ≤
      ![⊤, ENNReal.ofReal (sumA β), ENNReal.ofReal (sumB β)] := by
    refine BatchCollision.poweredSum_le_of_poweredStep_le law isProperLaw_law hβ.le fun R => ?_
    rw [poweredStep_apply _ _ _ _]
    fin_cases R
    · exact le_top
    · change ∑ p : Fin 2, _ ≤ _
      have : ENNReal.ofReal (1 / 2) ^ β * ENNReal.ofReal (sumB β) + ENNReal.ofReal (1 / 2) ^ β =
          ENNReal.ofReal (sumA β) := by
        rw [hra, hlin ha.le hB0 ha.le]
        congr 1
        unfold sumA sumB
        rw [mul_div_assoc', div_add' _ _ _ hd.ne']
        congr 1
        ring
      simpa [Fin.sum_univ_two, Fin.prod_univ_three, law] using this.le
    · change ∑ p : Fin 2, _ ≤ _
      have : ENNReal.ofReal (1 / 10) ^ β * ENNReal.ofReal (sumA β) +
          ENNReal.ofReal (9 / 10) ^ β = ENNReal.ofReal (sumB β) := by
        rw [hre, hrf, hlin he.le hA0 hf.le]
        congr 1
        unfold sumA sumB
        rw [mul_div_assoc', div_add' _ _ _ hd.ne']
        congr 1
        ring
      simpa [Fin.sum_univ_two, Fin.prod_univ_three, law] using this.le
  have hf1 : skeleton.poweredSum law β 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 1)
  have hf2 : skeleton.poweredSum law β 2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle 2)
  have h1 := poweredSum_one_eq β
  have h2 := poweredSum_two_eq β
  rw [← ENNReal.ofReal_toReal hf1, ← ENNReal.ofReal_toReal hf2] at h1 h2 ⊢
  set u := (skeleton.poweredSum law β 1).toReal with hu
  set w := (skeleton.poweredSum law β 2).toReal with hw
  have hu0 : 0 ≤ u := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  rw [hra, hlin ha.le hw0 ha.le, ENNReal.ofReal_eq_ofReal_iff hu0 (by positivity)] at h1
  rw [hre, hrf, hlin he.le hu0 hf.le, ENNReal.ofReal_eq_ofReal_iff hw0 (by positivity)] at h2
  constructor
  · congr 1
    unfold sumA
    rw [eq_div_iff hd.ne']
    linear_combination h1 + (1 / 2 : ℝ) ^ β * h2
  · congr 1
    unfold sumB
    rw [eq_div_iff hd.ne']
    linear_combination h2 + (1 / 10 : ℝ) ^ β * h1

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

/-! ### The critical orders -/

/-- **An order with an infinite powered sum is at most the critical order** of a probability law. -/
theorem le_lawCriticalOrder {T : Type*} [MeasurableSpace T] {μ : Measure T}
    [IsProbabilityMeasure μ] {c : ℝ} (hc : ∑' τ, μ {τ} ^ c = ⊤) :
    (c : EReal) ≤ StageClock.lawCriticalOrder μ := by
  rw [StageClock.lawCriticalOrder_eq]
  refine le_sInf ?_
  rintro _ ⟨β, hβ, rfl⟩
  refine EReal.coe_le_coe_iff.2 (le_of_not_gt fun h => hβ ?_)
  rw [← top_le_iff, ← hc]
  exact ENNReal.tsum_le_tsum fun τ => ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one h.le

/-- **An order with a finite powered sum is at least the critical order**, for any measure. -/
theorem lawCriticalOrder_le {T : Type*} [MeasurableSpace T] {μ : Measure T} {c : ℝ}
    (hc : ∑' τ, μ {τ} ^ c ≠ ⊤) : StageClock.lawCriticalOrder μ ≤ (c : EReal) := by
  rw [StageClock.lawCriticalOrder_eq]
  exact sInf_le ⟨c, hc, rfl⟩

/-- At a positive order `β` and minimum `L`, when the powered sum at the entry into `A` is a real
number `y`, the powered sum of the forced law from `S` is finite exactly when `(1/2)^β y` is below
one. -/
theorem tsum_forcedLaw_ne_top_iff {β : ℝ} (hβ : 0 < β) {y : ℝ}
    (h : ∑' α : skeleton.Derivation 1,
      ENNReal.ofReal ((setting L).decorationMass law α (⟨L, lt_bound L⟩, false)) ^ β =
        ENNReal.ofReal y) :
    ∑' τ, (setting L).forcedLaw law isProperLaw_law 0 {τ} ^ β ≠ ⊤ ↔ (1 / 2 : ℝ) ^ β * y < 1 := by
  simp_rw [forcedLaw_zero L isProperLaw_law isSubcriticalLaw_law]
  have hh : 0 < (1 / 2 : ℝ) ^ β := by positivity
  rw [tsum_start_of_pos L isProperLaw_law law_zero hβ, h, ENNReal.ofReal_rpow_of_pos (by norm_num),
    ← ENNReal.ofReal_mul hh.le, Ne, ENNReal.mul_eq_top, ENNReal.inv_eq_top, tsub_eq_zero_iff_le,
    ENNReal.one_le_ofReal]
  simp only [(ENNReal.ofReal_pos.2 hh).ne', ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true,
    true_and, false_and, or_false, not_le]

/-- **The base law from `S`** has a finite powered sum at a positive order exactly when
`(1/2)^β` times the powered sum from `A` is below one. -/
theorem tsum_derivationMeasure_ne_top_iff {β : ℝ} (hβ : 0 < β) :
    ∑' τ, skeleton.derivationMeasure law isProperLaw_law 0 {τ} ^ β ≠ ⊤ ↔
      (1 / 2 : ℝ) ^ β * sumA β < 1 := by
  rw [← DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced (σ := setting 0)
    (fun C => by simp [setting]) (fun _ => rfl) rfl isProperLaw_law isSubcriticalLaw_law]
  refine tsum_forcedLaw_ne_top_iff 0 hβ ?_
  rw [← (poweredSum_eq_ofReal hβ).1, poweredSum_eq]
  exact tsum_congr fun α => by
    rw [← decorationMass_spent 0 isProperLaw_law (by decide) α]
    rfl

/-- **The forced law from `S` at minimum one** has a finite powered sum at a positive order exactly
when `(1/2)^β` times the powered sum from `B` is below one: the first use of `A` after an entry is
the stay, so the entry costs what a derivation from `B` costs. -/
theorem tsum_forcedLaw_one_ne_top_iff {β : ℝ} (hβ : 0 < β) :
    ∑' τ, (setting 1).forcedLaw law isProperLaw_law 0 {τ} ^ β ≠ ⊤ ↔
      (1 / 2 : ℝ) ^ β * sumB β < 1 := by
  refine tsum_forcedLaw_ne_top_iff 1 hβ ?_
  rw [← (poweredSum_eq_ofReal hβ).2, poweredSum_eq, tsum_ofReal_rpow_of_node
    (fun α => (setting 1).decorationMass law α (⟨1, lt_bound 1⟩, false))
    (fun U x => x.prob law) (fun p => if p = (0 : Fin 2) then 1 else 0)
    (fun p => by split_ifs <;> norm_num)
    (fun U x => Derivation.prob_nonneg isProperLaw_law.1 x)
    (fun p ch => decorationMass_node_one isProperLaw_law isPositiveLaw_law p ch) β]
  change ∑ p : Fin 2, _ = _
  simp [Fin.sum_univ_two, Fin.prod_univ_three, ENNReal.zero_rpow_of_pos hβ]

/-! ### Certified powers -/

theorem mul_sumA_lt_one_iff {β : ℝ} (hβ : 0 < β) : (1 / 2 : ℝ) ^ β * sumA β < 1 ↔
    (1 / 2 : ℝ) ^ β * ((1 / 2 : ℝ) ^ β * (1 + (9 / 10 : ℝ) ^ β)) +
      (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β < 1 := by
  have hd : 0 < 1 - (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β := by linarith [mul_rpow_lt_one hβ]
  unfold sumA
  rw [mul_div_assoc', div_lt_one hd, lt_sub_iff_add_lt]

theorem mul_sumB_lt_one_iff {β : ℝ} (hβ : 0 < β) : (1 / 2 : ℝ) ^ β * sumB β < 1 ↔
    (1 / 2 : ℝ) ^ β * ((9 / 10 : ℝ) ^ β + (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β) +
      (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β < 1 := by
  have hd : 0 < 1 - (1 / 2 : ℝ) ^ β * (1 / 10 : ℝ) ^ β := by linarith [mul_rpow_lt_one hβ]
  unfold sumB
  rw [mul_div_assoc', div_lt_one hd, lt_sub_iff_add_lt]

theorem one_le_mul_sumA : 1 ≤ (1 / 2 : ℝ) ^ (60 / 100 : ℝ) * sumA (60 / 100) := by
  rw [← not_lt, mul_sumA_lt_one_iff (by norm_num), not_lt,
    show (60 / 100 : ℝ) = ((3 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num]
  have ha := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 2) (u := 6597 / 10 ^ 4)
    (by norm_num) (by norm_num) 3 (by norm_num : (5 : ℕ) ≠ 0) (by norm_num)
  have he := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 10) (u := 2511 / 10 ^ 4)
    (by norm_num) (by norm_num) 3 (by norm_num : (5 : ℕ) ≠ 0) (by norm_num)
  have hf := Real.le_rpow_div_natCast_of_pow_le (x := 9 / 10) (u := 9387 / 10 ^ 4)
    (by norm_num) (by norm_num) 3 (by norm_num : (5 : ℕ) ≠ 0) (by norm_num)
  calc (1 : ℝ) ≤ 6597 / 10 ^ 4 * (6597 / 10 ^ 4 * (1 + 9387 / 10 ^ 4)) +
        6597 / 10 ^ 4 * (2511 / 10 ^ 4) := by norm_num
    _ ≤ _ := by gcongr

theorem mul_sumA_lt_one : (1 / 2 : ℝ) ^ (61 / 100 : ℝ) * sumA (61 / 100) < 1 := by
  rw [mul_sumA_lt_one_iff (by norm_num),
    show (61 / 100 : ℝ) = ((61 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  have ha := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 2) (u := 6553 / 10 ^ 4)
    (by norm_num) (by norm_num) 61 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  have he := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 10) (u := 2456 / 10 ^ 4)
    (by norm_num) (by norm_num) 61 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  have hf := Real.rpow_div_natCast_le_of_pow_le (x := 9 / 10) (u := 9378 / 10 ^ 4)
    (by norm_num) (by norm_num) 61 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  refine lt_of_le_of_lt (b := 6553 / 10 ^ 4 * (6553 / 10 ^ 4 * (1 + 9378 / 10 ^ 4)) +
        6553 / 10 ^ 4 * (2456 / 10 ^ 4)) (by gcongr) (by norm_num)

theorem one_le_mul_sumB : 1 ≤ (1 / 2 : ℝ) ^ (53 / 100 : ℝ) * sumB (53 / 100) := by
  rw [← not_lt, mul_sumB_lt_one_iff (by norm_num), not_lt,
    show (53 / 100 : ℝ) = ((53 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num]
  have ha := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 2) (u := 69255 / 10 ^ 5)
    (by norm_num) (by norm_num) 53 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  have he := Real.le_rpow_div_natCast_of_pow_le (x := 1 / 10) (u := 29512 / 10 ^ 5)
    (by norm_num) (by norm_num) 53 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  have hf := Real.le_rpow_div_natCast_of_pow_le (x := 9 / 10) (u := 94568 / 10 ^ 5)
    (by norm_num) (by norm_num) 53 (by norm_num : (100 : ℕ) ≠ 0) (by norm_num)
  calc (1 : ℝ) ≤ 69255 / 10 ^ 5 * (94568 / 10 ^ 5 + 69255 / 10 ^ 5 * (29512 / 10 ^ 5)) +
        69255 / 10 ^ 5 * (29512 / 10 ^ 5) := by norm_num
    _ ≤ _ := by gcongr

theorem mul_sumB_lt_one : (1 / 2 : ℝ) ^ (54 / 100 : ℝ) * sumB (54 / 100) < 1 := by
  rw [mul_sumB_lt_one_iff (by norm_num),
    show (54 / 100 : ℝ) = ((27 : ℕ) : ℝ) / ((50 : ℕ) : ℝ) by norm_num]
  have ha := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 2) (u := 6879 / 10 ^ 4)
    (by norm_num) (by norm_num) 27 (by norm_num : (50 : ℕ) ≠ 0) (by norm_num)
  have he := Real.rpow_div_natCast_le_of_pow_le (x := 1 / 10) (u := 2885 / 10 ^ 4)
    (by norm_num) (by norm_num) 27 (by norm_num : (50 : ℕ) ≠ 0) (by norm_num)
  have hf := Real.rpow_div_natCast_le_of_pow_le (x := 9 / 10) (u := 9448 / 10 ^ 4)
    (by norm_num) (by norm_num) 27 (by norm_num : (50 : ℕ) ≠ 0) (by norm_num)
  refine lt_of_le_of_lt (b := 6879 / 10 ^ 4 * (9448 / 10 ^ 4 + 6879 / 10 ^ 4 * (2885 / 10 ^ 4)) +
        6879 / 10 ^ 4 * (2885 / 10 ^ 4)) (by gcongr) (by norm_num)

/-! ### The exponents -/

/-- **The two exponents' values**: on `S → ⟨S⟩⟨A⟩ | b`, `A → a⟨B⟩ | x`, `B → b⟨A⟩ | y` at the law
with rows `(1/2, 1/2)`, `(1/2, 1/2)` and `(1/10, 9/10)`, the critical order of the base law from `S`
lies in `[0.60, 0.61]`, and that of the forced law at minimum one on `{A, B}` in
`[0.53, 0.54]`. -/
theorem forced_values :
    (((60 / 100 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder (skeleton.derivationMeasure law isProperLaw_law 0) ∧
      StageClock.lawCriticalOrder (skeleton.derivationMeasure law isProperLaw_law 0) ≤
        ((61 / 100 : ℝ) : EReal)) ∧
    (((53 / 100 : ℝ) : EReal) ≤
        StageClock.lawCriticalOrder ((setting 1).forcedLaw law isProperLaw_law 0) ∧
      StageClock.lawCriticalOrder ((setting 1).forcedLaw law isProperLaw_law 0) ≤
        ((54 / 100 : ℝ) : EReal)) := by
  have hF := (setting 1).isProbabilityMeasure_forcedLaw isProperLaw_law 0
    (DecoratedSkeleton.isSubcriticalLaw_rows isProperLaw_law isSubcriticalLaw_law)
  have hB : IsProbabilityMeasure (skeleton.derivationMeasure law isProperLaw_law 0) := by
    rw [← DecoratedSkeleton.forcedLaw_eq_derivationMeasure_of_unforced (σ := setting 0)
      (fun C => by simp [setting]) (fun _ => rfl) rfl isProperLaw_law isSubcriticalLaw_law]
    exact (setting 0).isProbabilityMeasure_forcedLaw isProperLaw_law 0
      (DecoratedSkeleton.isSubcriticalLaw_rows isProperLaw_law isSubcriticalLaw_law)
  refine ⟨⟨le_lawCriticalOrder ?_, lawCriticalOrder_le ?_⟩, le_lawCriticalOrder ?_,
    lawCriticalOrder_le ?_⟩
  · by_contra h
    exact absurd ((tsum_derivationMeasure_ne_top_iff (by norm_num)).1 h)
      (not_lt.2 one_le_mul_sumA)
  · exact (tsum_derivationMeasure_ne_top_iff (by norm_num)).2 mul_sumA_lt_one
  · by_contra h
    exact absurd ((tsum_forcedLaw_one_ne_top_iff (by norm_num)).1 h) (not_lt.2 one_le_mul_sumB)
  · exact (tsum_forcedLaw_one_ne_top_iff (by norm_num)).2 mul_sumB_lt_one

/-- **Forcing a component can lower the exponent**: on the witness grammar the critical order of the
forced law from `S`, at minimum one and width one on `{A, B}`, is strictly below that of the base
law. -/
theorem forced_exponent_lt :
    StageClock.lawCriticalOrder ((setting 1).forcedLaw law isProperLaw_law 0) <
      StageClock.lawCriticalOrder (skeleton.derivationMeasure law isProperLaw_law 0) :=
  (forced_values.2.2.trans_lt (EReal.coe_lt_coe_iff.2 (by norm_num))).trans_le forced_values.1.1

/-- The rows `(1/2, 1/2)` at `S` and at `A` and `(1/10, 9/10)` at `B` determine the law: a `P` with
these rows is `law`. -/
theorem eq_law {P : skeleton.ProdFun} (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = 1 / 2)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val = 0 then 1 / 10 else 9 / 10) :
    P = law := by
  funext R (p : Fin 2)
  obtain rfl | rfl | rfl : R = 0 ∨ R = 1 ∨ R = 2 := by revert R; decide
  · rw [hS, law_zero]
  · rw [hA, law_one]
  · rw [hB, law_two]
    fin_cases p <;> simp

/-- **Forcing a component can lower the exponent, for the law given by its rows**: a proper law `P`
with rows `(1/2, 1/2)` at `S` and at `A` and `(1/10, 9/10)` at `B` has base critical order from `S`
in `[0.60, 0.61]` and forced critical order, at minimum one on `{A, B}`, in `[0.53, 0.54]`; so the
second is strictly below the first. -/
theorem exponent_fall_witness (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P)
    (hS : ∀ e : skeleton.Production 0, P 0 e = 1 / 2)
    (hA : ∀ e : skeleton.Production 1, P 1 e = 1 / 2)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val = 0 then 1 / 10 else 9 / 10) :
    StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) <
        StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) ∧
      (((60 / 100 : ℝ) : EReal) ≤
          StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) ∧
        StageClock.lawCriticalOrder (skeleton.derivationMeasure P hPp 0) ≤
          ((61 / 100 : ℝ) : EReal)) ∧
      (((53 / 100 : ℝ) : EReal) ≤
          StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) ∧
        StageClock.lawCriticalOrder ((setting 1).forcedLaw P hPp 0) ≤
          ((54 / 100 : ℝ) : EReal)) := by
  obtain rfl := eq_law hS hA hB
  exact ⟨forced_exponent_lt, forced_values⟩

end ForcedExponentFallWitness

end PricedGrammars
