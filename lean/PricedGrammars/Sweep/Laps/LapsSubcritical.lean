/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Estimation.ShareEM
public import PricedGrammars.StructureChange.GrammarOps
public import PricedGrammars.Sweep.Laps.DecoratedLaw
public import PricedGrammars.Sweep.StageDrawRepeats
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.DerivationLaw.Census.ComponentPressureMaximum
import PricedGrammars.DerivationLaw.Moments.UnitChargeExpectedSize
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.StructureChange.ConstrainedForgetBijection
import PricedGrammars.StructureChange.ReplicatingLaw
import PricedGrammars.Sweep.LawPoweredSumOrder

/-!
# The decorated skeleton's rows and the forced law: subcriticality, finite expected size, the
  door share vector, and the powered sums against the decorated law

Fix a grammar `G`, a proper subcritical law `P` of `G` (rows summing to one, spectral radius of
the mean matrix below one) and a setting `σ` of the decorated skeleton (a minimum and a
positive width per cyclic component, and a switch). The module establishes three things about the
decorated skeleton's rows (`Laps.DecoratedSkeleton.rows`) and the forced law
(`Laps.DecoratedSkeleton.forcedLaw`) they name.

* **Subcriticality and size.** The decorated skeleton's rows are subcritical on the replicating
  duplication, their restriction to the decorated skeleton
  (`Laps.DecoratedSkeleton.maskedRows`) is subcritical there, and the forced law has finite expected
  size.
* **Powered sums.** The forced law `μ = σ.forcedLaw P hPp s` gives a derivation `τ` from `s` the
  start-weighted likelihood, under `σ.rows P` on the decorated skeleton `σ.replicate`, of the
  labelled derivations that forget to `τ`. Its decorated law is the mixture over the start labels
  `v`, with weights `w_v = σ.startLaw s v`, of the derivation laws from `⟨s, v⟩`; its powered
  sum of order `β` is `Ỹ_β = Σ_v w_v^β · Y_β(⟨s, v⟩)`, `Y_β` the powered sum
  `Skeleton.poweredSum` of the rows. Forgetting labels merges atoms, and for `β ≤ 1` merging
  only lowers a powered sum, which bounds the counting function and the critical order of `μ`.
* **The door share vector prices the forced law.** The decorated skeleton is the replicating
  duplication masked to the allowed productions. Its door share vector
  `Laps.DecoratedSkeleton.installedShares` is the share vector the chart at the lifted charge reads
  off the masked rows, and its pricing output is the masked rows (`chart_installedShares`). The
  derivation law of that pricing output, read back in `G` by forgetting the mask and then the
  labels, and averaged over the start label, is the forced law. Underneath is a statement about any
  grammar and any kept set: a law that vanishes off the kept productions has, on the derivations of
  `G`, the same derivation law as its restriction to the masked skeleton, read back through
  `Skeleton.maskForget`.

## Main results

Subcriticality and expected size (proper subcritical `P`, every setting):

* `Laps.DecoratedSkeleton.isSubcriticalLaw_rows` — the decorated skeleton's rows are subcritical on
  the replicating duplication.
* `Laps.DecoratedSkeleton.isSubcriticalLaw_maskedRows` — the same rows on the decorated
  skeleton are subcritical.
* `Laps.DecoratedSkeleton.lintegral_nodeCount_forcedLaw_lt_top` — the expected number of nodes under
  the forced law from every start is finite.
* `Laps.DecoratedSkeleton.rank_child_le` — along an allowed production a child copy never ranks
  above its parent, and ranks strictly below it at a forced stay or at a node carrying the reach
  bit.
* `Laps.DecoratedSkeleton.keepRow_keptSet_of_isExitFree` — for a proper `P`, at an exit-free rule
  the restricted row is `P`'s row.

Powered sums against the decorated law (proper subcritical `P`, every setting):

* The subadditivity `(Σ' i, f i)^β ≤ Σ' i, f i^β` in `ℝ≥0∞` for `0 < β ≤ 1` is
  `ENNReal.rpow_tsum_le_tsum_rpow` (module `Occupancy`).
* `Laps.DecoratedSkeleton.tsum_forcedLaw_rpow_le` — for `0 < β ≤ 1`: `Σ_τ μ{τ}^β ≤ Ỹ_β`.
* `Laps.DecoratedSkeleton.lawCountingFunction_forcedLaw_le` — the counting ceiling of the forced
  law: `ν_μ(x) ≤ x^β Ỹ_β` for every `x > 0` and `0 < β ≤ 1`.
* `Laps.DecoratedSkeleton.log_lawCountingFunction_forcedLaw_div_le` — the exponent at a horizon:
  `ln ν_μ(x) / ln x ≤ β + ln Ỹ_β / ln x` for every `x ≥ 1`, `0 < β ≤ 1`, when `Ỹ_β < ⊤`.
* `Laps.DecoratedSkeleton.lawCriticalOrder_forcedLaw_le` — the law-level critical order of the
  forced law is at most the largest rows' critical order `Skeleton.criticalOrder` over the
  start labels of positive weight.

The door share vector and the forced law:

* A derivation of the masked skeleton that reads back to `τ` has, under the rows read at the kept
  productions, the probability of `τ` (`Skeleton.prob_restrict_of_maskForget`, proved in
  `PricedGrammars.StructureChange.ConstrainedForgetBijection`).
* `Skeleton.derivationMeasure_eq_maskSub_preimage` — for a proper subcritical law `Q` of `G`
  vanishing off the kept set `A`, on a masked skeleton whose restricted rows are
  proper and subcritical, the derivation law of `Q` gives a set `B` the mass the masked derivation
  law gives the derivations reading back into `B`.
* `Laps.DecoratedSkeleton.forcedLaw_eq_sum_rowsMeasure_chart_installedShares` — for an admissible
  grammar at a charge `γ` and a proper, strictly positive, subcritical law `P`, the forced law of
  every set `A` of derivations from `s` is the start-weighted sum of the masses the derivation law
  of the pricing output at the door share vector gives the skeleton derivations reading back into
  `A`.

## Modeling decisions

* **A rank on the copies.** A copy `⟨R, (ℓ, b)⟩` is ranked by `(K + 2) · closureSize R + ℓ + [b] +
  1`, with `K` the largest count (`Laps.DecoratedSkeleton.bound`) and `closureSize R` the number of
  rules reachable from `R` (`Condensation.closureSize`). A child outside its parent's component lies
  strictly below it and so ranks lower whatever its label; a child inside the component carries a
  count at most its parent's with the bit off, strictly lower at a forced stay.
* **The supersolution.** From a supersolution `x` of the base law's operator at the unit charge
  (`1 + M_P x ≤ x`, `Skeleton.isSubcriticalLaw_iff_exists_one_add_mulVec_le`), the vector
  `c ^ rank · x` with `c` one more than the largest child sum of `x` is a supersolution of the
  operator of the labelled rows. Where every production is kept the labelled row sums back to `P`'s
  row and the rank never rises; where the row is restricted (a forced stay, the reach bit) every
  child ranks strictly lower, which pays for the renormalisation.
* **Every copy.** The duplication carries copies no derivation from a canonical start reaches (a
  nonzero count on an acyclic rule, the bit on a cyclic one); the statements cover them.
* **Sizes and powered sums in `ℝ≥0∞`.** The expected size is `∫⁻ |τ|`; forgetting the labels keeps
  the number of nodes. Powered sums use the real power on `ℝ≥0∞`. The counting function is
  `StageClock.lawCountingFunction` read in `ℝ≥0∞`; at a real horizon the exponent is the bare
  quotient `ln ν / ln x`, which reads `0` at `x = 1` and where `ν = 0` (the real logarithm
  of `0` and of `1` is `0`); the decorated powered sum enters the logarithm through its real value.
* **Critical orders.** The critical order of the forced law is `StageClock.lawCriticalOrder` (in
  `EReal`); the decorated side is the supremum, over the start labels `v` with `w_v ≠ 0`, of
  `Skeleton.criticalOrder` of `σ.rows P` on `σ.replicate` from `⟨s, v⟩`. The comparison runs
  in three ranges of orders: above `1` every finite law qualifies
  (`StageClock.lawCriticalOrder_le_one`), on `(0, 1]` the powered-sum domination applies, and at
  orders `≤ 0` one decoration of every derivation bounds its forced mass from below.
* **Reading back.** A skeleton derivation is read in `G` by `Skeleton.maskForget` (into the
  replicating duplication) followed by `ReplicatingAnnotation.eraseValues`; the reading is
  option-valued and the set is stated through the preimage of `some`, so no measurable structure
  on the option type is used. On a skeleton every reading is defined.
* **Pricing coordinates.** The skeleton's law is the pricing output at the door share vector, which
  a generator does not form (it draws from the draw law of the rows,
  `Laps.DecoratedSkeleton.forced_drawLaw_theory`); the
  masked rows, the decorated skeleton's rows, the forced law and the start weights only name it, as
  `Laps.DecoratedSkeleton` objects.

## Scope

The subcriticality, size and powered-sum results need a proper subcritical base law `P`; strict
positivity of `P` is not used, and no admissibility of the grammar is assumed. The forced law is
identified with the read-back of the skeleton's pricing output; nothing here identifies it with the
derivation law of a row assignment of `G` itself, or bounds its expected size quantitatively. The
rank is a proof device and is not exported as a definition.

The powered-sum results are one-sided upper bounds on the forced law by its decorated law: no lower
bound on `Σ_τ μ{τ}^β`, no equality of critical orders, and nothing at orders `β > 1` beyond the
bound `≤ 1` on the critical order. The horizon exponent is stated under `Ỹ_β < ⊤`; where
`Ỹ_β = ⊤` no claim is made.

The general measure identity takes properness and subcriticality of the restricted rows as
hypotheses rather than deriving them. The forced-law identity is stated for an admissible grammar
(preconditioned, productive, charge positive on every active production) and a proper, strictly
positive, subcritical law; strict positivity is used only by the chart identity.

## Tags

decorated skeleton, subcritical, supersolution, rank, forced law, expected size, powered sum,
counting function, critical order, door share vector, mask, forgetting labels
-/

@[expose] public section
section RankSubcriticality

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Laps

open Skeleton Condensation ReplicatingDuplication ReplicatingAnnotation

namespace DecoratedSkeleton

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} {σ : DecoratedSkeleton G}

/-- **Children never rank higher.** Rank a copy `⟨R, (ℓ, b)⟩` by
`(K + 2) · closureSize R + ℓ + [b] + 1`, with `K` the largest count and `closureSize R` the number
of rules reachable from `R`. Along an allowed production every child copy ranks at most its parent,
and strictly below it when the parent is a forced stay (a cyclic rule with an exit and a nonzero
count) or an acyclic rule carrying the reach bit. -/
theorem rank_child_le {R : V} {j : σ.Label} {e : σ.replicate.Production ⟨R, j⟩}
    (he : σ.Allowed ⟨R, j⟩ e) {z : Σ _ : V, σ.Label}
    (hz : σ.replicate.mult ⟨R, j⟩ e z ≠ 0) :
    (σ.bound + 2) * closureSize G z.1 + (z.2.1 : ℕ) + (if z.2.2 then 1 else 0) + 1 ≤
        (σ.bound + 2) * closureSize G R + (j.1 : ℕ) + (if j.2 then 1 else 0) + 1 ∧
      ((¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R) ∨ (IsAcyclicComponent G R ∧ j.2
          = true) →
        (σ.bound + 2) * closureSize G z.1 + (z.2.1 : ℕ) + (if z.2.2 then 1 else 0) + 1 <
          (σ.bound + 2) * closureSize G R + (j.1 : ℕ) + (if j.2 then 1 else 0) + 1) := by
  obtain ⟨S, k⟩ := z
  obtain ⟨p, c⟩ := e
  have hne : (Finset.univ.filter fun i : Fin (G.mult R p S) => c ⟨S, i⟩ = k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hz ((congrArg Finset.card h).trans Finset.card_empty)
  obtain ⟨i, hi⟩ := hne
  rw [Finset.mem_filter] at hi
  have href : Refs G R S := ⟨p, fun h => (Fin.elim0 (h ▸ i))⟩
  have hreach : Condensation.ReachByStep G R S := Relation.TransGen.single href
  have hle : closureSize G S ≤ closureSize G R :=
    Finset.card_le_card (downClosure_subset_of_reach hreach)
  have hkb := σ.count_le_bound k
  have hjb := σ.count_le_bound j
  by_cases hS : S ∈ component G R
  · have hcyc : ¬ IsAcyclicComponent G R := by
      intro hac
      rw [hac.1, Finset.mem_singleton] at hS
      subst hS
      exact hac.2 href
    obtain ⟨hcnt, hbit⟩ := count_le_of_allowed (o := ⟨S, i⟩) he hcyc hS
    simp only at hcnt hbit
    rw [hi.2] at hcnt hbit
    simp only [hbit, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_⟩
    · have := Nat.mul_le_mul_left (σ.bound + 2) hle
      split_ifs <;> omega
    · rintro (⟨-, hj, hex⟩ | ⟨hac, -⟩)
      · have hlt := count_lt_of_allowed_of_isCyclicExitRule (o := ⟨S, i⟩) he ⟨hcyc, hex⟩ hj hS
        simp only at hlt
        rw [hi.2] at hlt
        have := Nat.mul_le_mul_left (σ.bound + 2) hle
        split_ifs <;> omega
      · exact absurd hac hcyc
  · have hlt : closureSize G S < closureSize G R := closureSize_lt_of_strictlyBelow G ⟨hreach, hS⟩
    have : (σ.bound + 2) * closureSize G S + (σ.bound + 2) ≤ (σ.bound + 2) * closureSize G R := by
      have := Nat.mul_le_mul_left (σ.bound + 2) hlt
      rw [Nat.mul_succ] at this
      exact this
    have hlt' : (σ.bound + 2) * closureSize G S + (k.1 : ℕ) + (if k.2 then 1 else 0) + 1 <
        (σ.bound + 2) * closureSize G R + (j.1 : ℕ) + (if j.2 then 1 else 0) + 1 := by
      split_ifs <;> omega
    exact ⟨hlt'.le, fun _ => hlt'⟩

/-- Away from a forced stay and from a node of an acyclic component carrying the reach bit, every
production is kept. -/
theorem keptSet_eq_univ {R : V} {j : σ.Label}
    (h : ¬ ((¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R) ∨
      (IsAcyclicComponent G R ∧ j.2 = true))) : σ.keptSet R j = Finset.univ := by
  rw [not_or] at h
  rw [keptSet_eq_ite_keptCandidates]
  unfold keptCandidates
  rw [if_neg h.1, if_neg h.2]
  split_ifs <;> rfl

/-- A multiplicity-weighted sum over the child copies of `c ^ ρ · x` is at most `c ^ n` times the
base sum, when every child copy has `ρ` at most `n`, `c ≥ 1` and `x` is nonnegative. -/
theorem sum_mult_mul_pow_le {R : V} {j : σ.Label} (e : σ.replicate.Production ⟨R, j⟩) {x : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S) {c : ℝ} (hc : 1 ≤ c) (ρ : (Σ _ : V, σ.Label) → ℕ) (n : ℕ)
    (h : ∀ z, σ.replicate.mult ⟨R, j⟩ e z ≠ 0 → ρ z ≤ n) :
    ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1) ≤
      c ^ n * ∑ S, (G.mult R e.1 S : ℝ) * x S := by
  obtain ⟨p, c'⟩ := e
  calc ∑ z, (σ.replicate.mult ⟨R, j⟩ ⟨p, c'⟩ z : ℝ) * (c ^ ρ z * x z.1)
      ≤ ∑ z, (σ.replicate.mult ⟨R, j⟩ ⟨p, c'⟩ z : ℝ) * (c ^ n * x z.1) := by
        refine Finset.sum_le_sum fun z _ => ?_
        by_cases hz : σ.replicate.mult ⟨R, j⟩ ⟨p, c'⟩ z = 0
        · rw [hz]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (h z hz)) (hx0 _)
    _ = c ^ n * ∑ S, (G.mult R p S : ℝ) * x S := by
        rw [← ReplicatingLaw.sum_replicateGraph_mult_mul (Φ := fun _ => σ.Label) j p c' x,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

/-- **The decorated skeleton's rows are subcritical** whenever the base law is a proper subcritical
law: at every setting, every copy (reachable or not), by a supersolution of the operator of the
labelled rows, built from one of the base law's operator and a rank on the copies. -/
theorem isSubcriticalLaw_rows {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) : σ.replicate.IsSubcriticalLaw (σ.rows P) := by
  obtain ⟨x, hx0, hx⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hPp.1).mp hPsub
  have hterm : ∀ R (p : G.Production R), 0 ≤ ∑ S, (G.mult R p S : ℝ) * x S := fun R p =>
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx0 S)
  have hMx : ∀ R, (G.meanMatrix P).mulVec x R =
      ∑ p : G.Production R, P R p * ∑ S, (G.mult R p S : ℝ) * x S := fun R => by
      simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun S _ => by ring
  have hx1 : ∀ R, 1 ≤ x R := fun R => by
    have := hx R
    have h0 : 0 ≤ (G.meanMatrix P).mulVec x R := by
      rw [hMx R]
      exact Finset.sum_nonneg fun p _ => mul_nonneg (hPp.1 R p) (hterm R p)
    linarith
  set B : ℝ := ∑ R, ∑ p : G.Production R, ∑ S, (G.mult R p S : ℝ) * x S with hBdef
  have hB : ∀ R (p : G.Production R), ∑ S, (G.mult R p S : ℝ) * x S ≤ B := fun R p =>
    (Finset.single_le_sum (f := fun p => ∑ S, (G.mult R p S : ℝ) * x S)
      (fun p _ => hterm R p) (Finset.mem_univ p)).trans
      (Finset.single_le_sum (f := fun R => ∑ p : G.Production R, ∑ S, (G.mult R p S : ℝ) * x S)
        (fun R _ => Finset.sum_nonneg fun p _ => hterm R p) (Finset.mem_univ R))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun R _ => Finset.sum_nonneg fun p _ => hterm R p
  set c : ℝ := B + 1 with hcdef
  have hc : 1 ≤ c := by linarith
  set ρ : (Σ _ : V, σ.Label) → ℕ := fun z =>
    (σ.bound + 2) * closureSize G z.1 + (z.2.1 : ℕ) + (if z.2.2 then 1 else 0) + 1 with hρ
  refine (σ.replicate.isSubcriticalLaw_iff_exists_one_add_mulVec_le
    (rows_nonneg hPp.1)).mpr ⟨fun z => c ^ ρ z * x z.1,
      fun z => mul_nonneg (pow_nonneg (by linarith) _) (hx0 z.1), ?_⟩
  rintro ⟨R, j⟩
  have hexp : (σ.replicate.meanMatrix (σ.rows P)).mulVec (fun z => c ^ ρ z * x z.1) ⟨R, j⟩ =
      ∑ e, σ.rows P ⟨R, j⟩ e *
        ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1) := by
    simp only [Matrix.mulVec, dotProduct, meanMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => by ring
  change 1 + _ ≤ c ^ ρ ⟨R, j⟩ * x R
  rw [hexp]
  have hrows0 : ∀ e, 0 ≤ σ.rows P ⟨R, j⟩ e := rows_nonneg hPp.1 _
  by_cases hcond : (¬ IsAcyclicComponent G R ∧ (j.1 : ℕ) ≠ 0 ∧ HasExit G R) ∨
      (IsAcyclicComponent G R ∧ j.2 = true)
  · -- a forced stay or the reach bit: every child ranks strictly lower
    obtain ⟨n, hn⟩ : ∃ n, ρ ⟨R, j⟩ = n + 1 := ⟨ρ ⟨R, j⟩ - 1, by simp only [hρ]; omega⟩
    have hsum1 : ∑ e, σ.rows P ⟨R, j⟩ e ≤ 1 := by
      exact le_of_eq ((isProperLaw_rows hPp.1).2 _)
    have hstep : ∀ e, σ.rows P ⟨R, j⟩ e *
        ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1) ≤
          σ.rows P ⟨R, j⟩ e * (c ^ n * B) := by
      intro e
      by_cases he : σ.Allowed ⟨R, j⟩ e
      · refine mul_le_mul_of_nonneg_left ?_ (hrows0 e)
        refine (sum_mult_mul_pow_le e hx0 hc ρ n fun z hz => ?_).trans
          (mul_le_mul_of_nonneg_left (hB R e.1) (pow_nonneg (by linarith) _))
        have := (rank_child_le he hz).2 hcond
        simp only [hρ] at hn ⊢
        omega
      · rw [rows_eq_zero_of_not_allowed P he, zero_mul, zero_mul]
    calc 1 + ∑ e, σ.rows P ⟨R, j⟩ e *
          ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1)
        ≤ 1 + (∑ e, σ.rows P ⟨R, j⟩ e) * (c ^ n * B) := by
          rw [Finset.sum_mul]
          exact add_le_add le_rfl (Finset.sum_le_sum fun e _ => hstep e)
      _ ≤ 1 + c ^ n * B := by
          have : 0 ≤ c ^ n * B := mul_nonneg (pow_nonneg (by linarith) _) hB0
          nlinarith
      _ ≤ c ^ n * c := by
          have : 1 ≤ c ^ n := one_le_pow₀ hc
          rw [hcdef]
          nlinarith
      _ ≤ c ^ ρ ⟨R, j⟩ * x R := by
          rw [hn, pow_succ]
          have := hx1 R
          have : 0 ≤ c ^ n * c := mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
          nlinarith
  · -- every production kept: the rows are the base row times the label factors
    have hkept := keptSet_eq_univ hcond
    have hstep : ∀ e, σ.rows P ⟨R, j⟩ e *
        ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1) ≤
          σ.rows P ⟨R, j⟩ e * (c ^ ρ ⟨R, j⟩ * ∑ S, (G.mult R e.1 S : ℝ) * x S) := by
      intro e
      by_cases he : σ.Allowed ⟨R, j⟩ e
      · refine mul_le_mul_of_nonneg_left ?_ (hrows0 e)
        exact sum_mult_mul_pow_le e hx0 hc ρ _ fun z hz => (rank_child_le he hz).1
      · rw [rows_eq_zero_of_not_allowed P he, zero_mul, zero_mul]
    have hrowsum : ∑ e : σ.replicate.Production ⟨R, j⟩, σ.rows P ⟨R, j⟩ e *
        (c ^ ρ ⟨R, j⟩ * ∑ S, (G.mult R e.1 S : ℝ) * x S) =
          c ^ ρ ⟨R, j⟩ * (G.meanMatrix P).mulVec x R := by
      rw [hMx R, Finset.mul_sum]
      change ∑ e : (Σ p : G.Production R, ValueTuple G (fun _ => σ.Label) p), _ = _
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hkp : keepRow (P R) (σ.keptSet R j) p = P R p := by
        rw [hkept]
        exact keepRow_univ (hPp.2 R) p
      change ∑ i, keepRow (P R) (σ.keptSet R j) p * σ.labelFactor R j p i *
          (c ^ ρ ⟨R, j⟩ * ∑ S, (G.mult R p S : ℝ) * x S) = _
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_labelFactor, mul_one, hkp]
      ring
    calc 1 + ∑ e, σ.rows P ⟨R, j⟩ e *
          ∑ z, (σ.replicate.mult ⟨R, j⟩ e z : ℝ) * (c ^ ρ z * x z.1)
        ≤ 1 + c ^ ρ ⟨R, j⟩ * (G.meanMatrix P).mulVec x R := by
          rw [← hrowsum]
          exact add_le_add le_rfl (Finset.sum_le_sum fun e _ => hstep e)
      _ ≤ c ^ ρ ⟨R, j⟩ * x R := by
          have h1 : 1 ≤ c ^ ρ ⟨R, j⟩ := one_le_pow₀ hc
          have := hx R
          nlinarith

/-- **The decorated skeleton's rows on the skeleton are subcritical** whenever the base law is a
proper subcritical law: the masked rows extend by zero to the rows on the duplication. -/
theorem isSubcriticalLaw_maskedRows {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) : σ.skeleton.IsSubcriticalLaw (σ.maskedRows P) := by
  refine (σ.replicate.isSubcriticalLaw_maskExtend_iff (K := σ.allowedKept) _).mp ?_
  have h : σ.replicate.maskExtend σ.allowedKept (σ.maskedRows P) = σ.rows P := by
    funext x e
    unfold maskExtend
    split_ifs with he
    · rfl
    · exact (rows_eq_zero_of_not_allowed P fun h => he (σ.mem_allowedSet.mpr h)).symm
  rw [h]
  exact isSubcriticalLaw_rows hPp hPsub

/-- **The forced law has finite expected size** at every setting and every start, for a proper
subcritical base law: forgetting the labels keeps the number of nodes, and the labelled rows are
subcritical. -/
theorem lintegral_nodeCount_forcedLaw_lt_top {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) :
    ∫⁻ τ, (DerivationLaw.nodeCount τ : ℝ≥0∞) ∂(σ.forcedLaw P hPp s) < ⊤ := by
  have hsub := isSubcriticalLaw_rows (σ := σ) hPp hPsub
  have hcount : ∀ {y : Σ _ : V, σ.Label} (u : σ.replicate.Derivation y),
      DerivationLaw.nodeCount (eraseValues u : G.Derivation y.1) =
        DerivationLaw.nodeCount u := fun u => by
    rw [← Derivation.card_uses, ← Derivation.card_uses, ReplicatingLaw.uses_eraseValues,
      Multiset.card_map]
  unfold forcedLaw
  rw [lintegral_finsetSum_measure]
  refine ENNReal.sum_lt_top.mpr fun v _ => ?_
  rw [lintegral_smul_measure, lintegral_map Measurable.of_discrete Measurable.of_discrete]
  simp_rw [hcount]
  rw [lintegral_nodeCount_eq_expectedCharge_unitCharge _ _ hsub]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- At an exit-free rule the restricted row is the law's row, at every label. Here the law is
proper. -/
theorem keepRow_keptSet_of_isExitFree {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V}
    {σ : PricedGrammars.Laps.DecoratedSkeleton G} {P : G.ProdFun} (hPp : G.IsProperLaw P)
    {R : V} (hR : PricedGrammars.Laps.IsExitFree G R) (v : σ.Label)
    (p : G.Production R) :
    PricedGrammars.Laps.keepRow (P R) (σ.keptSet R v) p = P R p := by
  rw [keptSet_eq_univ]
  · exact keepRow_univ (hPp.2 R) p
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩)
    · exact hR.2 h
    · exact hR.1 h

end DecoratedSkeleton

end Laps

end PricedGrammars

end RankSubcriticality

noncomputable section ForcedPoweredSum

open scoped BigOperators ENNReal
open MeasureTheory


namespace PricedGrammars

namespace Laps

namespace DecoratedSkeleton

open Skeleton ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The forced law's powered sum is at most the decorated one** for `0 < β ≤ 1`: `Σ_τ μ{τ}^β ≤ Σ_v
w_v^β · Y_β(⟨s, v⟩)`. Here `P` is proper and subcritical. -/
theorem tsum_forcedLaw_rpow_le (σ : DecoratedSkeleton G) {P : G.ProdFun} (hPp : G.IsProperLaw P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∑' τ, (σ.forcedLaw P hPp s) {τ} ^ β ≤
      ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
        σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩ := by
  classical
  have hsub := isSubcriticalLaw_rows (σ := σ) hPp hPsub
  have hpt : ∀ τ : G.Derivation s, (σ.forcedLaw P hPp s) {τ} ^ β ≤
      ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
        ∑' u : σ.replicate.Derivation ⟨s, v⟩,
          (if (eraseValues u : G.Derivation s) = τ then
            ENNReal.ofReal (u.prob (σ.rows P)) ^ β else 0) := by
    intro τ
    rw [forcedLaw_singleton hPp hsub τ]
    refine (ProbabilityTheory.Occupancy.rpow_sum_le_sum_rpow _ _ hβ0 hβ1).trans
      (Finset.sum_le_sum fun v _ => ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hβ0.le]
    refine mul_le_mul_of_nonneg_left ((ENNReal.rpow_tsum_le_tsum_rpow _ hβ0 hβ1).trans
      (le_of_eq (tsum_congr fun u => ?_))) zero_le
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos hβ0]
  refine (ENNReal.tsum_le_tsum hpt).trans (le_of_eq ?_)
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm, poweredSum_eq]
  congr 1
  refine tsum_congr fun u => ?_
  simp only [eq_comm (a := (eraseValues u : G.Derivation s))]
  exact tsum_ite_eq _ _

/-- **The counting ceiling of the forced law**: for a proper subcritical `P`, every setting,
`0 < β ≤ 1` and `x > 0`, the derivations of forced mass at least `1/x` number at most
`x^β Σ_v w_v^β · Y_β(⟨s, v⟩)`. -/
theorem lawCountingFunction_forcedLaw_le (σ : DecoratedSkeleton G) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {x : ℝ} (hx : 0 < x) :
    (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x : ℝ≥0∞) ≤
      ENNReal.ofReal x ^ β * ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
        σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩ := by
  have := isProbabilityMeasure_forcedLaw (σ := σ) hPp s (isSubcriticalLaw_rows hPp hPsub)
  exact (ProbabilityTheory.Occupancy.nu_le_rpow_mul_tsum (σ.forcedLaw P hPp s) hx hβ0.le).trans
    (mul_le_mul_of_nonneg_left (tsum_forcedLaw_rpow_le σ hPp hPsub s hβ0 hβ1) zero_le)

/-- **The exponent of the forced law at a horizon**: for a proper subcritical `P`, every setting,
`0 < β ≤ 1`, `x ≥ 1` and a finite decorated powered sum `Ỹ_β`,
`ln ν_μ(x) / ln x ≤ β + ln Ỹ_β / ln x`. Here `μ` is the forced law from `s`, `ν_μ` is its counting
function, and `Ỹ_β = Σ_v w_v^β · Y_β(⟨s, v⟩)` sums, over the start labels `v` with start weights
`w_v`, the powered sums `Y_β` of the decorated skeleton's rows. -/
theorem log_lawCountingFunction_forcedLaw_div_le (σ : DecoratedSkeleton G) {P : G.ProdFun}
    (hPp : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (s : V) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) {x : ℝ} (hx : 1 ≤ x)
    (hY : ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
        σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩ ≠ ⊤) :
    Real.log (StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x) / Real.log x ≤
      β + Real.log (∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
        σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩).toReal / Real.log x := by
  set Y := ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) ^ β *
    σ.replicate.poweredSum (σ.rows P) β ⟨s, v⟩ with hYdef
  set N := StageClock.lawCountingFunction (σ.forcedLaw P hPp s) x with hN
  have := isProbabilityMeasure_forcedLaw (σ := σ) hPp s (isSubcriticalLaw_rows hPp hPsub)
  -- the decorated powered sum is at least one
  have hY1 : 1 ≤ Y := by
    calc (1 : ℝ≥0∞) = ∑' τ, (σ.forcedLaw P hPp s) {τ} :=
          (ProbabilityTheory.Occupancy.tsum_measure_singleton _).symm
      _ ≤ ∑' τ, (σ.forcedLaw P hPp s) {τ} ^ β := by
          refine ENNReal.tsum_le_tsum fun τ => ?_
          calc (σ.forcedLaw P hPp s) {τ} = (σ.forcedLaw P hPp s) {τ} ^ (1 : ℝ) :=
                (ENNReal.rpow_one _).symm
            _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_ge prob_le_one hβ1
      _ ≤ Y := tsum_forcedLaw_rpow_le σ hPp hPsub s hβ0 hβ1
  have hYr : 1 ≤ Y.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hY).2 hY1
  have hlogY : 0 ≤ Real.log Y.toReal := Real.log_nonneg hYr
  rcases hx.eq_or_lt with rfl | hx1
  · simp only [Real.log_one, div_zero, add_zero]
    exact hβ0.le
  have hL : 0 < Real.log x := Real.log_pos hx1
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
    positivity
  have hx0 : 0 < x := by linarith
  have hceil := lawCountingFunction_forcedLaw_le σ hPp hPsub s hβ0 hβ1 hx0
  rw [← hYdef, ← hN] at hceil
  have hR : ENNReal.ofReal x ^ β * Y ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hβ0.le ENNReal.ofReal_ne_top) hY
  have hreal : (N : ℝ) ≤ x ^ β * Y.toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top N) hR).2 hceil
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hx0.le] at this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hpos
  have hlog : Real.log N ≤ β * Real.log x + Real.log Y.toReal := by
    calc Real.log N ≤ Real.log (x ^ β * Y.toReal) := Real.log_le_log hNpos hreal
      _ = β * Real.log x + Real.log Y.toReal := by
          rw [Real.log_mul (Real.rpow_pos_of_pos hx0 β).ne' (by linarith),
            Real.log_rpow hx0]
  rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
  linarith

/-- **The critical order of the forced law is at most the decorated grammar's**: for a proper
subcritical `P` and every setting, the law-level critical order of the forced law is at most
the largest rows' critical order from `⟨s, v⟩` over the start labels `v` of positive weight. -/
theorem lawCriticalOrder_forcedLaw_le (σ : DecoratedSkeleton G) {P : G.ProdFun} (hPp : G.IsProperLaw
    P)
    (hPsub : G.IsSubcriticalLaw P) (s : V) :
    StageClock.lawCriticalOrder (σ.forcedLaw P hPp s) ≤
      ⨆ (v : σ.Label) (_ : σ.startLaw s v ≠ 0),
        σ.replicate.criticalOrder (σ.rows P) ⟨s, v⟩ := by
  classical
  set M := ⨆ (v : σ.Label) (_ : σ.startLaw s v ≠ 0),
    σ.replicate.criticalOrder (σ.rows P) ⟨s, v⟩ with hM
  have hsub := isSubcriticalLaw_rows (σ := σ) hPp hPsub
  have hrows := isProperLaw_rows (σ := σ) hPp.1
  have := isProbabilityMeasure_forcedLaw (σ := σ) hPp s hsub
  refine EReal.le_of_forall_lt_iff_le.1 fun b hb => ?_
  -- at every start label of positive weight the rows' powered sum is finite at order `b`
  have hfin : ∀ v : σ.Label, σ.startLaw s v ≠ 0 →
      σ.replicate.poweredSum (σ.rows P) b ⟨s, v⟩ ≠ ⊤ := by
    intro v hv
    have hlt : σ.replicate.criticalOrder (σ.rows P) ⟨s, v⟩ < b :=
      lt_of_le_of_lt (le_iSup₂ (f := fun v (_ : σ.startLaw s v ≠ 0) =>
        σ.replicate.criticalOrder (σ.rows P) ⟨s, v⟩) v hv) hb
    rw [criticalOrder_eq, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨k, hk, rfl⟩, hkb⟩ := hlt
    exact ne_top_of_le_ne_top hk
      (poweredSum_antitone_of_isProperLaw hrows _ (EReal.coe_lt_coe_iff.1 hkb).le)
  rcases lt_or_ge 1 b with h1 | h1
  · exact (StageClock.lawCriticalOrder_le_one _).trans (EReal.coe_le_coe_iff.2 h1.le)
  rw [StageClock.lawCriticalOrder_eq]
  refine sInf_le ⟨b, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rcases lt_or_ge 0 b with h0 | h0
  · -- orders in `(0, 1]`: the powered-sum domination
    refine ne_top_of_le_ne_top ?_ (tsum_forcedLaw_rpow_le σ hPp hPsub s h0 h1)
    refine ENNReal.sum_ne_top.2 fun v _ => ?_
    by_cases hv : σ.startLaw s v = 0
    · rw [hv, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos h0, zero_mul]
      exact ENNReal.zero_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h0.le ENNReal.ofReal_ne_top)
        (hfin v hv)
  · -- orders `≤ 0`: one decoration bounds every forced mass from below
    obtain ⟨v, -, hv⟩ : ∃ v ∈ (Finset.univ : Finset σ.Label), σ.startLaw s v ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [sum_startLaw]; exact one_ne_zero)
    set c := ENNReal.ofReal (σ.startLaw s v) with hc
    have hc0 : c ≠ 0 := by
      rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (startLaw_nonneg σ s v) (Ne.symm hv)
    let ψ : (τ : G.Derivation s) → DerivationNodes.Node τ → σ.Label := fun _ _ => v
    let g : G.Derivation s → σ.replicate.Derivation ⟨s, v⟩ :=
      fun τ => annotateWith (Φ := fun _ => σ.Label) τ (ψ τ) v
    have hg : Function.Injective g := fun τ₁ τ₂ h => by
      have := congrArg eraseValues h
      simpa only [g, eraseValues_annotateWith] using this
    have hlow : ∀ τ, c * ENNReal.ofReal ((g τ).prob (σ.rows P)) ≤
        (σ.forcedLaw P hPp s) {τ} := fun τ => by
      have := le_forcedLaw_singleton σ hPp hsub τ (Finset.univ : Finset Unit) (fun _ => v)
        (Set.injOn_of_injective (fun _ _ _ => rfl)) (fun _ => ψ τ)
      simpa only [Finset.univ_unique, Finset.sum_singleton] using this
    have hanti : ∀ {y z : ℝ≥0∞}, y ≤ z → z ^ b ≤ y ^ b := fun {y z} hyz => by
      have h2 := ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hyz (neg_nonneg.2 h0))
      rwa [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at h2
    have hbound : ∑' τ, (σ.forcedLaw P hPp s) {τ} ^ b ≤
        c ^ b * σ.replicate.poweredSum (σ.rows P) b ⟨s, v⟩ := by
      calc ∑' τ, (σ.forcedLaw P hPp s) {τ} ^ b
          ≤ ∑' τ, c ^ b * ENNReal.ofReal ((g τ).prob (σ.rows P)) ^ b := by
            refine ENNReal.tsum_le_tsum fun τ => ?_
            rw [← ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
            exact hanti (hlow τ)
        _ = c ^ b * ∑' τ, ENNReal.ofReal ((g τ).prob (σ.rows P)) ^ b := ENNReal.tsum_mul_left
        _ ≤ c ^ b * σ.replicate.poweredSum (σ.rows P) b ⟨s, v⟩ := by
            rw [poweredSum_eq]
            exact mul_le_mul_of_nonneg_left (ENNReal.tsum_comp_le_tsum_of_injective hg
              (fun u => ENNReal.ofReal (u.prob (σ.rows P)) ^ b)) zero_le
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_ne_zero hc0 ENNReal.ofReal_ne_top) (hfin v hv)) hbound

end DecoratedSkeleton

end Laps

end PricedGrammars

end ForcedPoweredSum

section InstalledSharesForcedLaw

open scoped BigOperators ENNReal
open MeasureTheory

namespace PricedGrammars

namespace Skeleton

section Restrict

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The derivation law of a law vanishing off a kept set, read on the masked skeleton**: for a
proper subcritical law `Q` of `G` that vanishes off `A`, on a masked skeleton whose
restricted rows are proper and subcritical, the derivation law of `Q` from `s` gives a set `B` the
mass the masked derivation law gives the derivations reading back into `B`. -/
theorem derivationMeasure_eq_maskSub_preimage [DecidableEq V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) (A : G.KeptSet)
    (hA : ∀ R p, p ∉ A R → Q R p = 0)
    (hQ' : (G.maskSub A).IsProperLaw (fun R (p : (G.maskSub A).Production R) => Q R p.1))
    (hsub' : (G.maskSub A).IsSubcriticalLaw (fun R (p : (G.maskSub A).Production R) => Q R p.1))
    {s : V}
    (B : Set (G.Derivation s)) :
    G.derivationMeasure Q hQ s B =
      (G.maskSub A).derivationMeasure (fun R (p : (G.maskSub A).Production R) => Q R p.1) hQ' s
        {t | ∃ τ ∈ B, G.maskForget A t = some τ} := by
  classical
  rw [SizeEquipartition.derivationMeasure_eq_tsum hQ hsub,
    SizeEquipartition.derivationMeasure_eq_tsum hQ' hsub']
  choose g hg using fun t : (G.maskSub A).Derivation s =>
    exists_maskForget_eq_some A t
  have hginj : Function.Injective g := fun t₁ t₂ h =>
    maskForget_injective A t₁ t₂ (hg t₁) (h ▸ hg t₂)
  set f : G.Derivation s → ℝ≥0∞ := B.indicator fun τ => ENNReal.ofReal (τ.prob Q) with hf
  have hterm : ∀ t, {t | ∃ τ ∈ B, G.maskForget A t = some τ}.indicator
      (fun t => ENNReal.ofReal
        (t.prob fun R (p : (G.maskSub A).Production R) => Q R p.1)) t = f (g t) := by
    intro t
    have hmem : t ∈ {t | ∃ τ ∈ B, G.maskForget A t = some τ} ↔ g t ∈ B := by
      refine ⟨fun ⟨τ, hτ, he⟩ => ?_, fun h => ⟨g t, h, hg t⟩⟩
      rw [hg t, Option.some.injEq] at he
      exact he ▸ hτ
    rw [hf, Set.indicator_apply, Set.indicator_apply,
      prob_restrict_of_maskForget Q A t (hg t)]
    exact if_congr hmem rfl rfl
  rw [tsum_congr hterm]
  refine (hginj.tsum_eq fun τ hτ => ?_).symm
  have hpos : τ.prob Q ≠ 0 := by
    intro h0
    apply hτ
    simp only [hf, Set.indicator]
    split_ifs <;> simp [h0]
  have huses : ∀ u ∈ τ.uses, u.2 ∈ A u.1 := by
    intro u hu
    by_contra hnot
    apply hpos
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨u, hu, hA u.1 u.2 hnot⟩)
  obtain ⟨t, ht⟩ := exists_maskForget_eq_of_uses A τ huses
  exact ⟨t, Option.some_injective _ ((hg t).symm.trans ht)⟩

end Restrict

end Skeleton

namespace Laps

namespace DecoratedSkeleton

open ReplicatingAnnotation

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **The door share vector produces the forced law**: for an admissible grammar at a charge `γ`,
and a proper, strictly positive, subcritical law `P`, the forced law of a setting gives every set
`A` of derivations from `s` the start-weighted sum, over the start labels `v`, of the mass that the
derivation law of the pricing output at the door share vector gives, from `⟨s, v⟩`, the skeleton
derivations whose reading in `G` (forgetting the mask, then the labels) lies in `A`. -/
theorem forcedLaw_eq_sum_rowsMeasure_chart_installedShares (G : Skeleton V) (s : V)
    (γ : G.ProdFun) (hadm : G.IsAdmissibleGrammar s γ) (P : G.ProdFun) (hPp : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (σ : DecoratedSkeleton G)
    (A : Set (G.Derivation s)) :
    σ.forcedLaw P hPp s A =
      ∑ v : σ.Label, ENNReal.ofReal (σ.startLaw s v) *
        σ.skeleton.rowsMeasure (σ.skeleton.chart (σ.liftedCharge γ) (σ.installedShares γ P))
          ⟨s, v⟩
          {u | ∃ τ ∈ A, (σ.replicate.maskForget σ.allowedKept u).map
            (fun w => (eraseValues w : G.Derivation s)) = some τ} := by
  rw [chart_installedShares hadm.charge_pos hPpos
    (isSubcriticalLaw_maskedRows hPp hPsub)]
  unfold forcedLaw
  erw [Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply Measurable.of_discrete
    MeasurableSet.of_discrete,
    σ.skeleton.rowsMeasure_of_isProperLaw (σ.maskedRows P) ⟨s, v⟩ (isProperLaw_maskedRows hPp.1)]
  congr 1
  refine (Skeleton.derivationMeasure_eq_maskSub_preimage (isProperLaw_rows hPp.1)
    (isSubcriticalLaw_rows hPp hPsub) σ.allowedKept
    (fun x e he => rows_eq_zero_of_not_allowed P fun h => he (σ.mem_allowedSet.mpr h))
    (isProperLaw_maskedRows hPp.1)
    (isSubcriticalLaw_maskedRows hPp hPsub) _).trans ?_
  congr 1
  ext u
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, hu⟩
    exact ⟨_, hw, w, hu, rfl⟩
  · rintro ⟨τ, hτ, w, hu, rfl⟩
    exact ⟨w, hτ, hu⟩

end DecoratedSkeleton

end Laps

end PricedGrammars

end InstalledSharesForcedLaw
