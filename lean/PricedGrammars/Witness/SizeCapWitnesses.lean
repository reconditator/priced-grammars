/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.TangentInterceptWitnesses
public import PricedGrammars.Sweep.Ramp.SizeCapContract
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Sweep.SizeCutDiscovery
import PricedGrammars.Sweep.StageCheckpoints
import PricedGrammars.Witness.TiedBranchSizeWitness

/-!
# Two size witnesses along the sweep at any ratio cap

A run draws in stages; a repeat measure `ℛ` (`RepeatMeasure`) reads its repeats and, at a ratio cap
`C` (`CappedRamp.RatioCap`), each stage law is chosen under a budget `δ` on the reading. The two
size floors below come from the sweep's contract `CappedRamp.IsBudgetedSweep C`, so that they hold
at every ratio cap and every repeat measure; this module proves the second, and the first is
`CappedRamp.exists_lintegral_nodeCount_ge_of_isBudgetedSweep`.

* **One derivation per size.** On a grammar with at most one derivation of each size from the start,
  `E U(n) ≤ 2√(nℓ)` when the stage laws in use have expected size at most `ℓ` (`SizeCutDiscovery`).
  The contract keeps the run's expected repeat fraction within `δ`, so the first `N_{j+1}` draws
  discover at least `(1 − δ)N_{j+1}` derivations in expectation; hence, at `δ < 1` on a clock with
  slack, some stage law used by the checkpoint `N_{j+1}` has expected size at least
  `(1 − δ)² N_{j+1}/4`.
* **A two-stay cyclic component outweighed by a one-stay one.** On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩ | ε`,
  `B → b₁⟨B⟩ | b₂⟨B⟩ | e₁ | e₂ | e₃` (`TiedBranchWitness.skeleton`) at a base with rows `(a, 1 − a)`
  at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, `b < a`, the base's mass of each size visiting `B`
  is at most `C (b/a)^n` times the mass of the size (`TiedBranchSize.measure_visits_le`); every
  stage law agrees with the base within each size (the contract's membership field), so it inherits
  the bound, and the size cut forces, at `δ ∈ (0, 4/5)` on a clock with slack, some stage law used
  by `N_{j+1}` to have expected size at least `(1 − 5δ/4)² N_{j+1}/4 − K`, one `K` for every ratio
  cap, repeat measure, tolerance and checkpoint.

## Main results

* The size floor for grammars with at most one derivation per size,
  `CappedRamp.exists_lintegral_nodeCount_ge_of_isBudgetedSweep`, is in
  `PricedGrammars.Sweep.Ramp.BudgetedSweepNodeCount`.
* `Skeleton.one_size_witness` (in `Sweep/SizeCutDiscovery`) collects the one-size facts: the
  pathwise bound, `E U(n) ≤ 2√(nℓ)` at every run, and the forced size along the sweep at every ratio
  cap over every repeat measure; this module keeps the two hand-built tied-branch witnesses.
* `CappedRamp.tiedBranch_budget_size` — on the tied-branch grammar (`TiedBranchWitness.skeleton`) at
  a base with rows `(a, b)`, `0 < b < a < 1`, at `δ ∈ (0, 4/5)` on a clock with slack: one constant
  `K` such that every sequence of stage laws meeting the contract, at every ratio cap, repeat
  measure and tolerance, has at every checkpoint a stage law of expected size at least
  `(1 − 5δ/4)² N_{j+1}/4 − K`.
* `CappedRamp.tied_branch_size_sweep_witness` — that witness collected with the unit base's
  rows, at most one derivation of each size avoiding `B`, the bound on `B`'s mass of each size,
  and the forced size along the sweep at every ratio cap over every repeat measure.

## Modeling decisions

* **Through the contract.** The size floors are stated for every sequence of stage laws meeting
  `CappedRamp.IsBudgetedSweep C` with the node count as the size; the sweep at `C` meets it by
  `Skeleton.ratioCap_isBudgetedSweep_of_derivations`. The fields read are the bound `δ` on
  the run's expected repeat fraction (through `StageClock.mul_le_integral_distinctCountUpto`)
  and, on the tied-branch grammar, the membership of each stage law in the family truncated at
  its frontier. Neither reads the cap, so the floors and their constants hold at every ratio cap.
* **Measure-free parts reused.** The size cut, Markov's bound, the forced-maximum lemma
  (`SizeCutDiscovery`), the grammar facts and the base's per-size bound (`TiedBranchSize`)
  are used by name.
* **The cap-free witness is not repeated.** The statements of `RampWitnesses` on the grammar
  `s → a | ⟨A⟩`, `A → ⟨A⟩ | b` (`SelfLoopTailWitness.skeleton`)
  (`RampWitnesses.exists_pricing_eq_of_isMember_two`,
  `RampWitnesses.exists_pricing_eq_truncatedProjection_two`) are about a member of the
  family truncated at `2` and the ramp truncated at `2`, objects with no cap; they hold as they
  stand alongside the sweep at every cap.
* **Laws named, not built.** Every stage law is named by an extremal property of the family of the
  base.

## Scope

* The statements of this module are about one witness grammar, at the bases stated (rows of the
  stated form with `b < a`).
* The floors are lower bounds on the largest expected size of the stage laws used by a
  checkpoint; nothing here bounds that size from above or identifies the law attaining it.
* The floors do not depend on the cap: they are read from the budget and the shape of the stage
  laws, so a smaller cap (and hence a frontier no higher) leaves them unchanged.

## Tags

witness, one derivation per size, two-stay cyclic component, budget, expected size, ratio cap,
repeat measure
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CappedRamp

open Skeleton DerivationLaw ClassInvariantLaw Occupancy StageClock
  SizeCutDiscovery

/-! ### A two-stay cyclic component outweighed by a one-stay one -/

section TiedBranch

open TiedBranchWitness TiedBranchSize

/-- **The budget forces linear size on the tied-branch witness, at every ratio cap and repeat
measure.** At every base with rows `(a, 1 − a)` at `A` and `(b/2, b/2, (1 − b)/3 ×3)` at `B`, `0 < b
< a < 1`, at `δ ∈ (0, 4/5)` on a clock with slack, there is one constant `K` such that every
sequence of stage laws meeting the contract at any ratio cap over any repeat measure, at any
tolerance, with the node count as the size, has at every checkpoint `N_{j+1}` a stage law used by
then of expected size at least `(1 − 5δ/4)² N_{j+1}/4 − K`. Here `P` is proper, strictly positive
and subcritical. -/
theorem tiedBranch_budget_size {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b < a) {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P)
    (hA : ∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a)
    (hB : ∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ45 : δ < 4 / 5) {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) :
    ∃ K : ℝ, ∀ (C : RatioCap.{0} (skeleton.Derivation 0))
      (R : RepeatMeasure (skeleton.Derivation 0)) (η : ℝ)
      (law : ℕ → ProbabilityMeasure (skeleton.Derivation 0)),
      IsBudgetedSweep C Pm nodeCount R δ η N law → ∀ j : ℕ, ∃ i < N (j + 1),
        ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - K) ≤
          ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(law (stageOf N i) : Measure (skeleton.Derivation 0)) := by
  classical
  obtain ⟨Cv, hC0, hratio⟩ := measure_visits_le ha0 ha1 hb0 hb1 hPp hPpos hPsub hA hB Pm hPm
  set ρ : ℝ := b / a with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hb0.le ha0.le
  have hρ1 : ρ < 1 := (div_lt_one ha0).2 hba
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (4 * (Cv + 1)) by positivity) hρ1
  have hCm : Cv * ρ ^ (m + 1) ≤ δ / 4 := by
    have h1 : ρ ^ (m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ m)
    have h2 : (Cv + 1) * ρ ^ m < δ / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Cv + 1))] at hm
      nlinarith
    have h3 : 0 ≤ ρ ^ m := pow_nonneg hρ0 m
    nlinarith [mul_le_mul_of_nonneg_left h1 hC0]
  set S : Set (skeleton.Derivation 0) := {τ | τ.visitCount 2 = 0} with hS
  have hinj : Set.InjOn nodeCount S := fun x hx y hy hxy => by
    rw [(two_le_nodeCount_and_eq_aDeriv x).2 hx, (two_le_nodeCount_and_eq_aDeriv y).2 hy, hxy]
  have hpos : ∀ τ ∈ S, 1 ≤ nodeCount τ := fun τ _ => one_le_nodeCount τ
  have hfin : {τ | τ ∉ S ∧ nodeCount τ ≤ m}.Finite :=
    ((Set.finite_coe_iff (s := {τ : skeleton.Derivation 0 |
      nodeCount τ ∈ Finset.range (m + 1)})).1
      (DerivationSizeCount.instFiniteDerivMem skeleton 0 (Finset.range (m + 1)) :)).subset
      fun τ h => Finset.mem_range.2 (Nat.lt_succ_of_le h.2)
  set K : ℝ := ({τ | τ ∉ S ∧ nodeCount τ ≤ m}.ncard : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨K / 2, fun _ R η law hsw j => ?_⟩
  have hNpos : 0 < N (j + 1) := hN.one_le (j + 1)
  refine exists_ofReal_le_of_forall_le hNpos _ fun ℓ hℓ hall => ?_
  have hrate := mul_le_integral_distinctCountUpto N law hNpos (hsw.repeatFraction_le j)
  have htail : ∀ i < N (j + 1),
      (law (stageOf N i) : Measure (skeleton.Derivation 0)) {τ | τ ∉ S ∧ m < nodeCount τ} ≤
        ENNReal.ofReal (δ / 4) := by
    intro i _
    have hmem := (ClassInvariantLaw.IsMember.of_truncatedSize
        (hsw.isMember (stageOf N i)))
    have hcls := (ClassInvariantLaw.IsMember.measure_class_inter_le hmem)
        {τ | 0 < τ.visitCount 2}
      (fun n => ENNReal.ofReal (Cv * ρ ^ n)) hratio
    have ht := ClassInvariantLaw.measure_tail_le _ nodeCount {τ | 0 < τ.visitCount 2} hC0 hρ0
      hρ1.le hcls m
    have hset : {τ : skeleton.Derivation 0 | τ ∉ S ∧ m < nodeCount τ} =
        {τ | τ ∈ {τ : skeleton.Derivation 0 | 0 < τ.visitCount 2} ∧ m < nodeCount τ} := by
      ext τ
      simp [hS, Nat.pos_iff_ne_zero]
    rw [hset]
    exact ht.trans (ENNReal.ofReal_le_ofReal hCm)
  set M : ℝ := ((N (j + 1) : ℕ) : ℝ) with hMdef
  have hM : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hNpos
  have hMℓ : 0 < M * ℓ := by
    have hℓ1 : 1 ≤ ℓ := ENNReal.one_le_ofReal.1
      ((one_le_lintegral_nodeCount _).trans (hall 0 hNpos))
    positivity
  have hx : 0 < Real.sqrt (M * ℓ) := Real.sqrt_pos.2 hMℓ
  have hU := integral_distinctCountUpto_le_sizeCut nodeCount S hinj hpos m hfin N law (N (j + 1))
    hx hℓ (by positivity : (0 : ℝ) ≤ δ / 4) hall htail
  rw [← hMdef, show M * ℓ / Real.sqrt (M * ℓ) = Real.sqrt (M * ℓ) from Real.div_sqrt] at hU
  set y := Real.sqrt (M * ℓ) with hy
  have hy2 : y ^ 2 = M * ℓ := Real.sq_sqrt hMℓ.le
  have hbound : (1 - 5 * δ / 4) * M - K ≤ 2 * y := by
    have := hrate.trans hU
    rw [← hK] at this
    nlinarith
  set c : ℝ := 1 - 5 * δ / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by rw [hc]; linarith
  have hcK : c * K ≤ K := by nlinarith
  by_cases hcase : c * M - K ≤ 0
  · have : c * (c * M) ≤ c * K := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    nlinarith
  · push Not at hcase
    have hsq : (c * M - K) ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hcase.le hbound 2
    have h4 : (c ^ 2 * M - 2 * c * K) * M ≤ (4 * ℓ) * M := by nlinarith
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    nlinarith

/-- **A non-rigid reach alone does not force sublinear size, at every ratio cap and repeat
measure.** On the three-rule grammar with the two-stay cyclic component at `B`: the unit base is
proper, strictly positive and subcritical, with rows `(1 − 1/√2, 1/√2)` at `A` and
`(b/2, b/2, (1 − b)/3 ×3)` at `B` for some `0 < b < 1 − 1/√2`; at most one derivation of each size
never visits `B`; and at every proper, strictly positive, subcritical base with rows `(a, b)`,
`0 < b < a < 1`, `P(|τ| = n, τ visits B) ≤ C (b/a)^n P(|τ| = n)`, and along the sweep
`CappedRamp.stageLaws C` at `δ ∈ (0, 4/5)`, `η > 0`, on a clock with slack, one constant `K` serves
every ratio cap `C` and every repeat measure: some stage law used by each checkpoint `N_{j+1}` has
expected size at least `(1 − 5δ/4)² N_{j+1}/4 − K`. -/
theorem tied_branch_size_sweep_witness :
    (skeleton.IsProperLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsPositiveLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      skeleton.IsSubcriticalLaw (skeleton.chart skeleton.unitCharge skeleton.equalShares) ∧
      (∀ e : skeleton.Production 1,
        skeleton.chart skeleton.unitCharge skeleton.equalShares 1 e =
          if e.val = 0 then 1 - 1 / Real.sqrt 2 else 1 / Real.sqrt 2) ∧
      ∃ b : ℝ, 0 < b ∧ b < 1 - 1 / Real.sqrt 2 ∧
        ∀ e : skeleton.Production 2,
          skeleton.chart skeleton.unitCharge skeleton.equalShares 2 e =
            if e.val ≤ 1 then b / 2 else (1 - b) / 3) ∧
    (∀ n : ℕ, Nat.card {τ : skeleton.Derivation 0 //
        nodeCount τ = n ∧ τ.visitCount 2 = 0} ≤ 1) ∧
    ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → b < a →
      ∀ (P : skeleton.ProdFun) (hPp : skeleton.IsProperLaw P),
        skeleton.IsPositiveLaw P → skeleton.IsSubcriticalLaw P →
        (∀ e : skeleton.Production 1, P 1 e = if e.val = 0 then a else 1 - a) →
        (∀ e : skeleton.Production 2, P 2 e = if e.val ≤ 1 then b / 2 else (1 - b) / 3) →
      ∀ Pm : ProbabilityMeasure (skeleton.Derivation 0),
        (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0 →
      (∃ C : ℝ, ∀ n : ℕ,
        (Pm : Measure (skeleton.Derivation 0))
            {τ | nodeCount τ = n ∧ 0 < τ.visitCount 2} ≤
          ENNReal.ofReal (C * (b / a) ^ n) *
            (Pm : Measure (skeleton.Derivation 0)) {τ | nodeCount τ = n}) ∧
      ∀ δ : ℝ, 0 < δ → δ < 4 / 5 → ∀ η : ℝ, 0 < η →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
        ∃ K : ℝ, ∀ C : RatioCap.{0} (skeleton.Derivation 0),
          ∀ R : RepeatMeasure (skeleton.Derivation 0),
          ∀ j : ℕ, ∃ i < N (j + 1),
            ENNReal.ofReal ((1 - 5 * δ / 4) ^ 2 * N (j + 1) / 4 - K) ≤
              ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(stageLaws C Pm nodeCount R δ η N (stageOf N i) :
                Measure (skeleton.Derivation 0)) := by
  obtain ⟨h1, h2, h3⟩ := tied_branch_size_witness
  refine ⟨h1, h2, fun a b ha0 ha1 hb0 hb1 hba P hPp hPpos hPsub hA hB Pm hPm =>
    ⟨(h3 a b ha0 ha1 hb0 hb1 hba P hPp hPpos hPsub hA hB Pm hPm).1,
      fun δ hδ hδ45 η hη N σ hN => ?_⟩⟩
  obtain ⟨K, hK⟩ :=
    tiedBranch_budget_size ha0 ha1 hb0 hb1 hba hPp hPpos hPsub hA hB Pm hPm hδ hδ45 hN
  exact ⟨K, fun C R => hK C R η _ (ratioCap_isBudgetedSweep_of_derivations skeleton_productive
    hPp hPpos hPsub C Pm hPm R not_isAcyclicBelow_zero hN hδ hη)⟩

end TiedBranch

end CappedRamp

end PricedGrammars
