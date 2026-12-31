/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Sweep.Ramp.SizeCapCertificate
public import PricedGrammars.Witness.EvenSizeTieWitness
public import PricedGrammars.Witness.RigidSeriesWitness
import PricedGrammars.DerivationLaw.Census.SelfLoopCensus
import PricedGrammars.DerivationLaw.Census.StratumRecursion
import PricedGrammars.Pricing.NaturalDomainInterior
import PricedGrammars.Sweep.Ramp.SizeCapCost
import PricedGrammars.Sweep.Ramp.SizeCapSizeFloor
import PricedGrammars.Sweep.Ramp.SizeCapWindowBound
import PricedGrammars.Sweep.StageCheckpoints

/-!
# Two grammars with a zero order-one gap: a cheap sweep and a dear one

A positive order-one gap makes the sweep's cost per new derivation logarithmic. A zero gap decides
nothing, and two grammars of the library show both sides.

On `S → ⟨A⟩ | ⟨B⟩`, `A → ⟨A⟩⟨T⟩ | e`, `T → t`, `B → ⟨B⟩ | ⟨B⟩ | f` (`EvenSizeTieWitness`) the rigid
component `A` has one derivation at every odd size and none at an even one. A derivation of `S`
through `A` has even size, so the odd sizes from `3` on hold only `B`'s derivations, `2^{n−2}` of
them at size `n`: the base is spread along the odd sizes, and the cost is logarithmic at every base,
the unit base, where the gap is zero, included.

On `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` (`RigidSeriesWitness`) at most `K²` derivations have size below
`K`. A stage that spends its budget must discover new derivations, and there are too few short ones:
the expected size grows at least as the square root of the count, at every base and at every budget.
Where the two stays have the same output it grows no faster: each size shares its mass evenly among
its derivations, and the sizes from `K + 1` to `2K` hold at least `K²` of them, enough for `K²`
draws. Both cyclic components are rigid here, so a rigid reach does not make the cost linear;
boundedly many derivations of each size do
(`Skeleton.ratioCap_stageLaws_size_linear_of_exactCount_le`).

## Main results

* `ZeroGapCostWitness.exists_spread` — on the first grammar, at every proper, strictly positive
  base: for every `X ≥ 1` some size `n ≤ a ln X + b` of positive mass has each derivation carrying
  at most `1/X` of it.
* `ZeroGapCostWitness.evenSizeTie_sweep_cost` — the first grammar's sweep: strength, relative
  entropy, frontier and expected size at most `C₀ ln n`, and `Θ(n ln n)` expected nodes, at every
  ratio cap at most the size bound, every repeat measure and every `δ ∈ (0, 1)`.
* `ZeroGapCostWitness.rigidSeries_size_floor` — the second grammar's sweep: the law of the draw of
  index `n`, the draw `n + 1` counted from one, has expected size at least
  `((1 − δ)/4)·√((1 − δ)(n + 1)/4)` for all large `n`, at every repeat measure, every `δ ∈ (0, 1)`
  and every ratio cap.
* `ZeroGapCostWitness.rigidSeries_tie_size_le` — the second grammar at equal stay outputs: the law
  of stage `j` has expected size at most `C₀·√(N_{j+1}/δ)`, for each tolerance one `C₀` for every
  ratio cap, repeat measure, budget and slack clock.

## Modeling decisions

* **Every base.** The rows are any proper, strictly positive ones; neither grammar has a branching
  component, so they are subcritical
  (`NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent`). The order-one gap is not
  read here: it is zero on the first grammar at the unit base
  (`EvenSizeTieWitness.orderOneGap_eq_zero`) and on the second at stay output `3/5` at both rules
  (`RigidSeriesWitness.orderOneGap_zero_eq`).
* **Laws named, not built.** The base is named by its rows and a probability measure equal to its
  derivation law; the laws are those of the sweep `CappedRamp.stageLaws`.
* **The sizes** are node counts (`DerivationLaw.nodeCount`), and an expected size is a lower
  integral in `[0, ∞]`.

## Scope

Two witness grammars. On the second the upper bound is stated at equal stay outputs only; at unequal
ones nothing is stated here beyond the floor. No criterion for the cost at a zero gap is stated
here; the general theorems used are `Skeleton.ratioCap_sweep_cost_of_spread`,
`Skeleton.ratioCap_stageLaws_size_floor_of_card_le` and
`Skeleton.ratioCap_stageLaws_size_le_of_window`.

## Tags

witness, order-one gap, spread base, repeat budget, expected size, square root, logarithmic cost
-/

@[expose] public section

open Filter MeasureTheory

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace ZeroGapCostWitness

open Skeleton Condensation DerivationLaw BlockLift StageClock Occupancy

section EvenSizeTie

open EvenSizeTieWitness

variable {P : skeleton.ProdFun}

/-- Every proper, strictly positive base of the even-size tie grammar is subcritical: no component
is branching, a production naming at most two rules, and not both of one component. -/
theorem evenSizeTie_isSubcriticalLaw (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) : skeleton.IsSubcriticalLaw P := by
  refine NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent skeleton_productive
    hPp hPpos ?_
  rintro x ⟨S, hS, p, hp⟩
  -- `T` names no rule and lies in no other component; a production names at most one rule but `T`
  have h1 : ∀ (S : Fin 4) (p : skeleton.Production S),
      ∑ U ∈ Finset.univ.erase (3 : Fin 4), skeleton.mult S p U ≤ 1 := by decide
  have h3 : ∀ (p : skeleton.Production 3) (U : Fin 4), skeleton.mult 3 p U = 0 := by decide
  by_cases hS3 : S = 3
  · subst hS3
    rw [stayMult, Finset.sum_eq_zero fun U _ => h3 p U] at hp
    omega
  · have hsub : component skeleton S ⊆ Finset.univ.erase (3 : Fin 4) := fun U hU =>
      Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ U⟩
    · exact absurd (hp.trans ((Finset.sum_le_sum_of_subset hsub).trans (h1 S p))) (by norm_num)
    · rcases (mem_component_iff skeleton S U).1 hU with h' | ⟨-, h'⟩
      · exact hS3 (h'.symm.trans h)
      · exact (reach_one h').1 h

/-- The strata of `S`: one node more than those of `A` and of `B`. Here the grammar is the even-size
tie grammar and the base is proper. -/
theorem evenSizeTie_strataSum_zero_succ (hPp : skeleton.IsProperLaw P) (β : ℝ) (m : ℕ) :
    skeleton.strataSum P 0 (m + 1) β =
      ENNReal.ofReal (P 0 toA) ^ β * skeleton.strataSum P 1 m β +
        ENNReal.ofReal (P 0 toB) ^ β * skeleton.strataSum P 2 m β := by
  have h2 : ∀ f : skeleton.Production 0 → ℝ≥0∞, ∑ p, f p = f toA + f toB :=
    fun f => Fin.sum_univ_two f
  rw [SelfLoopCensus.strataSum_root_split P hPp.1 β (by omega : 1 ≤ m + 1), h2,
    SelfLoopCensus.tsum_offspring_single mult_toA P β (m + 1 - 1),
    SelfLoopCensus.tsum_offspring_single mult_toB P β (m + 1 - 1), Nat.add_sub_cancel]

/-- `A` has no derivation of even size in the even-size tie grammar. -/
theorem evenSizeTie_strataSum_one_even (β : ℝ) (k : ℕ) : skeleton.strataSum P 1 (2 * k) β = 0 := by
  rw [strataSum_eq]
  refine ENNReal.tsum_eq_zero.2 fun τ => ?_
  obtain ⟨j, rfl⟩ := exists_eq_chainA τ
  refine if_neg fun h => ?_
  rw [nodeCount_chainA] at h
  omega

/-- The strata of `B` are geometric at every order. Here the grammar is the even-size tie grammar,
and the base is proper, strictly positive and subcritical. -/
theorem evenSizeTie_strataSum_two_eq (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) (β : ℝ) (n : ℕ) :
    skeleton.strataSum P 2 (n + 1) β =
      (ENNReal.ofReal (P 2 stayB) ^ β + ENNReal.ofReal (P 2 stayB') ^ β) ^ n *
        ENNReal.ofReal (P 2 exitB) ^ β := by
  have hcover : ∀ p : skeleton.Production 2, p ∈ ({stayB, stayB'} : Finset _) ∨
      p ∈ ({exitB} : Finset _) := fun p => by
    have h : p.val < 3 := p.isLt
    rcases (by omega : p.val = 0 ∨ p.val = 1 ∨ p.val = 2) with h0 | h0 | h0
    · exact Or.inl (Finset.mem_insert.2 (Or.inl (Fin.ext h0)))
    · exact Or.inl (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (Fin.ext h0))))
    · exact Or.inr (Finset.mem_singleton.2 (Fin.ext h0))
  rw [SelfLoopCensus.strataSum_eq P
    (Skeleton.isProperLaw_of_isDrawnRows (isDrawnRows_of_laws hPp hPpos hPsub)).1 β
    ({stayB, stayB'} : Finset _) ({exitB} : Finset _) (fun p hp => ?_)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact mult_exitB) hcover n,
    Finset.sum_pair (by decide), Finset.sum_singleton]
  rcases Finset.mem_insert.1 hp with h | h
  · rw [h]; exact mult_stayB
  · rw [Finset.mem_singleton.1 h]; exact mult_stayB'

/-- **The base is spread.** At every proper, strictly positive base of the even-size tie grammar
there are constants `a` and `b` such that for every `X ≥ 1` some size `n ≤ a ln X + b` has positive
mass and each of its derivations carries at most `1/X` of it: at an odd size from `3` on they all
pass through `B`, whose two stays share the mass of a size among `2^{n−2}` derivations.
-/
theorem exists_spread (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0) :
    ∃ a b : ℝ, ∀ X : ℝ, 1 ≤ X → ∃ n : ℕ,
      (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) ≠ 0 ∧
      (∀ τ, nodeCount τ = n → ENNReal.ofReal X * (Pm : Measure (skeleton.Derivation 0)) {τ} ≤
        (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n})) ∧
      (n : ℝ) ≤ a * Real.log X + b := by
  have hPsub := evenSizeTie_isSubcriticalLaw hPp hPpos
  set q₁ := P 2 stayB with hq₁
  set q₂ := P 2 stayB' with hq₂
  set e := P 0 toB * P 2 exitB with he
  have h1 : 0 < q₁ := hPpos _ _
  have h2 : 0 < q₂ := hPpos _ _
  have he0 : 0 < e := mul_pos (hPpos _ _) (hPpos _ _)
  set r := (q₁ + q₂) ^ 2 / (q₁ ^ 2 + q₂ ^ 2) with hr
  have hr1 : 1 < r := by
    rw [hr, one_lt_div (by positivity)]
    nlinarith [mul_pos h1 h2]
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hsing : ∀ τ : skeleton.Derivation 0,
      (Pm : Measure (skeleton.Derivation 0)) {τ} = ENNReal.ofReal (τ.prob P) := fun τ => by
    rw [hPm, RootConditioning.derivationMeasure_singleton skeleton hPp hPsub τ]
  have hclass : ∀ n, (Pm : Measure (skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) =
      skeleton.strataSum P 0 n 1 := fun n => by
    rw [strataSum_one_eq, ← Measure.tsum_indicator_apply_singleton _ _
      (Set.to_countable _).measurableSet]
    refine tsum_congr fun τ => ?_
    by_cases h : nodeCount τ = n
    · rw [if_pos h, Set.indicator_of_mem (show τ ∈ nodeCount ⁻¹' {n} from h), hsing]
    · rw [if_neg h, Set.indicator_of_notMem (show τ ∉ nodeCount ⁻¹' {n} from h)]
  -- the strata at the odd sizes
  have hodd : ∀ (β : ℝ) (k : ℕ), 0 ≤ β → skeleton.strataSum P 0 (2 * k + 3) β =
      ENNReal.ofReal ((q₁ ^ β + q₂ ^ β) ^ (2 * k + 1) * e ^ β) := fun β k hβ => by
    rw [show 2 * k + 3 = (2 * (k + 1)) + 1 by ring,
      evenSizeTie_strataSum_zero_succ hPp, evenSizeTie_strataSum_one_even,
      mul_zero, zero_add, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      evenSizeTie_strataSum_two_eq hPp hPpos hPsub, ← hq₁, ← hq₂, he,
      Real.mul_rpow (hPpos _ _).le (hPpos _ _).le, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hPpos _ _).le _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg h1.le hβ, ENNReal.ofReal_rpow_of_nonneg h2.le hβ,
      ENNReal.ofReal_rpow_of_nonneg (hPpos _ _).le hβ,
      ENNReal.ofReal_rpow_of_nonneg (hPpos _ _).le hβ]
    ring
  refine ⟨2 / Real.log r, 5, fun X hX => ?_⟩
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  set k : ℕ := ⌈Real.log X / Real.log r⌉₊ with hk
  have hXr : X ^ 2 ≤ r ^ (2 * k + 1) := by
    have h3 : Real.log X ≤ k * Real.log r := (div_le_iff₀ hlr).1 (Nat.le_ceil _)
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have hp1 := hodd 1 k zero_le_one
  simp only [Real.rpow_one] at hp1
  refine ⟨2 * k + 3, ?_, fun τ hτ => ?_, ?_⟩
  · rw [hclass, hp1]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · rw [hclass, hp1, hsing, ← ENNReal.ofReal_mul (by linarith)]
    have hτ0 : 0 ≤ τ.prob P := (RootConditioning.prob_pos hPpos τ).le
    have hsq : τ.prob P ^ 2 ≤ (q₁ ^ 2 + q₂ ^ 2) ^ (2 * k + 1) * e ^ 2 := by
      have h4 : ENNReal.ofReal (τ.prob P) ^ (2 : ℝ) ≤ skeleton.strataSum P 0 (2 * k + 3) 2 := by
        rw [strataSum_eq]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum τ)
        rw [if_pos hτ]
      rw [hodd 2 k zero_le_two, ENNReal.ofReal_rpow_of_nonneg hτ0 zero_le_two,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
      simpa only [Real.rpow_two] using h4
    refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (X * τ.prob P) ^ 2 = X ^ 2 * τ.prob P ^ 2 := by ring
      _ ≤ r ^ (2 * k + 1) * ((q₁ ^ 2 + q₂ ^ 2) ^ (2 * k + 1) * e ^ 2) := by gcongr
      _ = ((q₁ + q₂) ^ (2 * k + 1) * e) ^ 2 := by
          rw [← mul_assoc, ← mul_pow, hr, div_mul_cancel₀ _ (by positivity)]
          generalize q₁ + q₂ = u
          ring
  · have h5 : (k : ℝ) ≤ Real.log X / Real.log r + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith

/-- **A logarithmic cost at every base, also where the order-one gap is zero**
(`EvenSizeTieWitness.orderOneGap_eq_zero`). On the even-size tie grammar `S → ⟨A⟩ | ⟨B⟩`,
`A → ⟨A⟩⟨T⟩ | e`, `T → t`, `B → ⟨B⟩ | ⟨B⟩ | f` at every proper, strictly positive base, at every
ratio cap at most the size bound, every repeat measure, `δ ∈ (0, 1)` and `η > 0`, there are
constants `c, C₀ > 0` such that, on every slack clock of slack `σ`, every stage law used by the
draws below `n` has least strength at its frontier, relative entropy from the base, frontier and
expected size at most `C₀ ln n` for all large `n`, and the first `n` draws apply between `c·n ln n`
and `C₀·n ln n` productions in expectation, for at least `(1 − δ)(n − σ)/e` expected distinct
derivations. -/
theorem evenSizeTie_sweep_cost (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (Pm : ProbabilityMeasure (skeleton.Derivation 0))
    (hPm : (Pm : Measure (skeleton.Derivation 0)) = skeleton.derivationMeasure P hPp 0)
    (C : CappedRamp.RatioCap.{0} (skeleton.Derivation 0))
    (R : RepeatMeasure (skeleton.Derivation 0))
    (hC : ∀ {ι : Type} (F : DrawFamily (skeleton.Derivation 0) ι) (m : ℕ) (lam : ℝ≥0) (J : ℕ),
      C.cap Pm nodeCount R F m lam J ≤ CappedRamp.sizeRatioBound Pm nodeCount R F m lam J)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      ∀ᶠ n : ℕ in atTop, ∀ i < n,
        Ramp.leastStrength Pm nodeCount
            (CappedRamp.truncationLevel C Pm nodeCount R δ η
              (earlierStages N (CappedRamp.stageLaws C Pm nodeCount R δ η N)
                (stageOf N i))
              (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i))) R
            (earlierStages N (CappedRamp.stageLaws C Pm nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) δ ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        InformationTheory.discreteRelEntropy
            (CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N i) :
              Measure (skeleton.Derivation 0))
            (Pm : Measure (skeleton.Derivation 0)) ≤
          ENNReal.ofReal (C₀ * Real.log n) ∧
        (CappedRamp.truncationLevel C Pm nodeCount R δ η
            (earlierStages N (CappedRamp.stageLaws C Pm nodeCount R δ η N)
              (stageOf N i))
            (stageDrawCount N (N (stageOf N i + 1)) (stageOf N i)) : ℝ) ≤ C₀ * Real.log n ∧
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞)
            ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N i) :
              Measure (skeleton.Derivation 0)) ≤
          ENNReal.ofReal (C₀ * Real.log n)) ∧
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ →
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (c * n * Real.log n) ≤
            ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm nodeCount R δ η N) ∧
          ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range n,
              (nodeCount (ω i) : ℝ)) ∂sweepMeasure N
              (CappedRamp.stageLaws C Pm nodeCount R δ η N) ≤
            ENNReal.ofReal (C₀ * n * Real.log n)) ∧
      ∀ n : ℕ, N 1 ≤ n → (1 - δ) * ((n : ℝ) - σ) / Real.exp 1 ≤
        ∫ ω, ProbabilityTheory.Occupancy.distinctCountUpto n ω ∂sweepMeasure N
          (CappedRamp.stageLaws C Pm nodeCount R δ η N) :=
  Skeleton.ratioCap_sweep_cost_of_spread skeleton_productive hPp hPpos
    (evenSizeTie_isSubcriticalLaw hPp hPpos) Pm hPm C R hC (exists_spread hPp hPpos Pm hPm)
    hδ hδ1 hη

end EvenSizeTie

section RigidSeries

open RigidSeriesWitness

/-- The rigid-series grammar is productive. -/
theorem rigidSeries_productive : RigidSeriesWitness.skeleton.Productive := by
  have h1 : RigidSeriesWitness.skeleton.IsProductive 1 :=
    .step (1 : Fin 2) fun S h => absurd (by fin_cases S <;> decide) h
  intro R
  fin_cases R
  · exact .step (1 : Fin 2) fun S h => by
      fin_cases S
      · exact absurd (by decide) h
      · exact h1
  · exact h1

/-- Every proper, strictly positive base of the rigid-series grammar is subcritical: a production
names at most one rule. -/
theorem rigidSeries_isSubcriticalLaw {P : RigidSeriesWitness.skeleton.ProdFun}
    (hPp : RigidSeriesWitness.skeleton.IsProperLaw P)
    (hPpos : RigidSeriesWitness.skeleton.IsPositiveLaw P) :
    RigidSeriesWitness.skeleton.IsSubcriticalLaw P := by
  refine NaturalDomain.isSubcriticalLaw_of_forall_not_isBranchingComponent rigidSeries_productive
    hPp hPpos ?_
  rintro x ⟨S, hS, p, hp⟩
  have h1 : ∀ (S : Fin 2) (p : Fin 2),
      ∑ U, RigidSeriesWitness.skeleton.mult S p U ≤ 1 := by decide
  exact absurd (hp.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (h1 S p)))
    (by norm_num)

/-- **At most `K²` derivations of the rigid-series grammar from `A` have size below `K`**: a
derivation is a pair of stay counts. -/
theorem rigidSeries_card_le (K : ℕ) :
    ((Nat.card {τ : RigidSeriesWitness.skeleton.Derivation 0 // nodeCount τ < K} : ℕ) : ℝ) ≤
      1 * (K : ℝ) ^ 2 := by
  have hinj : Function.Injective
      (fun τ : {τ : RigidSeriesWitness.skeleton.Derivation 0 // nodeCount τ < K} =>
        ((⟨(exists_eq_derivA τ.1).choose, by
            have h := (exists_eq_derivA τ.1).choose_spec.choose_spec
            have h2 := τ.2
            rw [h, nodeCount_derivA] at h2
            omega⟩, ⟨(exists_eq_derivA τ.1).choose_spec.choose, by
            have h := (exists_eq_derivA τ.1).choose_spec.choose_spec
            have h2 := τ.2
            rw [h, nodeCount_derivA] at h2
            omega⟩) : Fin K × Fin K)) := fun τ τ' h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine Subtype.ext ?_
    have e1 : (exists_eq_derivA τ.1).choose = (exists_eq_derivA τ'.1).choose :=
      congrArg Fin.val h1
    have e2 : (exists_eq_derivA τ.1).choose_spec.choose =
        (exists_eq_derivA τ'.1).choose_spec.choose := congrArg Fin.val h2
    exact ((exists_eq_derivA τ.1).choose_spec.choose_spec.trans (congrArg₂ derivA e1 e2)).trans
      (exists_eq_derivA τ'.1).choose_spec.choose_spec.symm
  have h := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod, Nat.card_fin] at h
  rw [one_mul, sq]
  exact_mod_cast h

/-- **A cost of at least the square root of the count at every base, also where the order-one gap is
zero** (`RigidSeriesWitness.orderOneGap_zero_eq`). On the rigid-series grammar `A → x⟨A⟩ | ⟨B⟩`,
`B → x⟨B⟩ | e` at every proper, strictly positive base, at every ratio cap, every repeat measure,
`δ ∈ (0, 1)`, `η > 0` and on every slack clock, the law of the draw of index `n` of the sweep has
expected size at least `((1 − δ)/4)·√((1 − δ)(n + 1)/4)` for all large `n`. -/
theorem rigidSeries_size_floor {P : RigidSeriesWitness.skeleton.ProdFun}
    (hPp : RigidSeriesWitness.skeleton.IsProperLaw P)
    (hPpos : RigidSeriesWitness.skeleton.IsPositiveLaw P)
    (Pm : ProbabilityMeasure (RigidSeriesWitness.skeleton.Derivation 0))
    (hPm : (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) =
      RigidSeriesWitness.skeleton.derivationMeasure P hPp 0)
    (C : CappedRamp.RatioCap.{0} (RigidSeriesWitness.skeleton.Derivation 0))
    (R : RepeatMeasure (RigidSeriesWitness.skeleton.Derivation 0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {η : ℝ} (hη : 0 < η) {N : ℕ → ℕ} {σ : ℝ}
    (hN : IsSlackCheckpoints N σ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 - δ) / 4 * √((1 - δ) * (n + 1) / 4)) ≤
      ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N (stageOf N n) :
        Measure (RigidSeriesWitness.skeleton.Derivation 0)) := by
  have hcyc : ¬ IsAcyclicBelow RigidSeriesWitness.skeleton 0 := fun h =>
    not_isAcyclicComponent 0 (h 0 ((Condensation.mem_downClosure _ _ _).2 (Or.inl rfl)))
  have h := Skeleton.ratioCap_stageLaws_size_floor_of_card_le rigidSeries_productive hPp hPpos
    (rigidSeries_isSubcriticalLaw hPp hPpos) C Pm hPm R hcyc one_pos two_ne_zero rigidSeries_card_le
    hδ hδ1 hη hN
  refine h.mono fun n hn => le_trans (le_of_eq ?_) hn
  rw [Real.sqrt_eq_rpow, mul_one, Nat.cast_ofNat]

/-- **At equal stay outputs a size's mass is shared evenly**: among the derivations from `A`, at
proper, strictly positive rows of the rigid-series grammar giving the two stays the same output,
size `n` holds `n − 1` derivations of the same mass. -/
theorem rigidSeries_tie_measure_nodeCount {P : RigidSeriesWitness.skeleton.ProdFun}
    (hPp : RigidSeriesWitness.skeleton.IsProperLaw P)
    (hPpos : RigidSeriesWitness.skeleton.IsPositiveLaw P)
    (htie : P (0 : Fin 2) (0 : Fin 2) = P (1 : Fin 2) (0 : Fin 2))
    (Pm : ProbabilityMeasure (RigidSeriesWitness.skeleton.Derivation 0))
    (hPm : (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) =
      RigidSeriesWitness.skeleton.derivationMeasure P hPp 0)
    (τ : RigidSeriesWitness.skeleton.Derivation 0) :
    (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) (nodeCount ⁻¹' {nodeCount τ}) =
      ((nodeCount τ - 1 : ℕ) : ℝ≥0∞) *
        (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) {τ} := by
  have hsing : ∀ τ' : RigidSeriesWitness.skeleton.Derivation 0, nodeCount τ' = nodeCount τ →
      (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) {τ'} =
        (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) {τ} := fun τ' h => by
    rw [hPm, RootConditioning.derivationMeasure_singleton _ hPp
      (rigidSeries_isSubcriticalLaw hPp hPpos),
      RootConditioning.derivationMeasure_singleton _ hPp (rigidSeries_isSubcriticalLaw hPp hPpos)]
    obtain ⟨k, m, rfl⟩ := exists_eq_derivA τ
    obtain ⟨k', m', rfl⟩ := exists_eq_derivA τ'
    rw [nodeCount_derivA, nodeCount_derivA] at h
    have hkm : k' + m' = k + m := by omega
    congr 1
    have key : ∀ i l : ℕ, (derivA i l).prob P =
        P (0 : Fin 2) (0 : Fin 2) ^ (i + l) * (P (0 : Fin 2) (1 : Fin 2) *
          P (1 : Fin 2) (1 : Fin 2)) := fun i l => by
      rw [prob_derivA, ← htie, pow_add]
      ring
    rw [key, key, hkm]
  set s := {τ' : RigidSeriesWitness.skeleton.Derivation 0 | nodeCount τ' = nodeCount τ} with hs
  have hfin : s.Finite := Set.finite_coe_iff.1
    (Skeleton.finite_fiber_nodeCount RigidSeriesWitness.skeleton (nodeCount τ))
  have h1 : (nodeCount ⁻¹' {nodeCount τ} : Set (RigidSeriesWitness.skeleton.Derivation 0)) = s :=
    rfl
  rw [h1, ← hfin.coe_toFinset, ← sum_measure_singleton,
    Finset.sum_congr rfl fun τ' h' => hsing τ' (hfin.mem_toFinset.1 h'), Finset.sum_const,
    nsmul_eq_mul, ← Set.ncard_eq_toFinset_card s hfin, ncard_setOf_nodeCount_eq]

/-- **At equal stay outputs the cost is of the order of the square root of the count.** On the
rigid-series grammar `A → x⟨A⟩ | ⟨B⟩`, `B → x⟨B⟩ | e` at proper, strictly positive rows giving the
two stays the same output, for every tolerance `η > 0` there is one constant `C₀` such that at every
ratio cap, every repeat measure, every `δ ∈ (0, 1)` and on every slack clock, of checkpoints `N_j`,
the law of stage `j` has expected size at most `C₀·√(N_{j+1}/δ)`: the `K` sizes from `K + 1` to `2K`
hold at least `K²` derivations, each size sharing its mass evenly. With `rigidSeries_size_floor` the
order is exact, so a cyclic part made of rigid components alone does not make the cost linear. -/
theorem rigidSeries_tie_size_le {P : RigidSeriesWitness.skeleton.ProdFun}
    (hPp : RigidSeriesWitness.skeleton.IsProperLaw P)
    (hPpos : RigidSeriesWitness.skeleton.IsPositiveLaw P)
    (htie : P (0 : Fin 2) (0 : Fin 2) = P (1 : Fin 2) (0 : Fin 2))
    (Pm : ProbabilityMeasure (RigidSeriesWitness.skeleton.Derivation 0))
    (hPm : (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) =
      RigidSeriesWitness.skeleton.derivationMeasure P hPp 0) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (C : CappedRamp.RatioCap.{0} (RigidSeriesWitness.skeleton.Derivation 0))
        (R : RepeatMeasure (RigidSeriesWitness.skeleton.Derivation 0)) (δ : ℝ), 0 < δ → δ < 1 →
      ∀ (N : ℕ → ℕ) (σ : ℝ), IsSlackCheckpoints N σ → ∀ j : ℕ,
        ∫⁻ τ, (nodeCount τ : ℝ≥0∞) ∂(CappedRamp.stageLaws C Pm nodeCount R δ η N j :
            Measure (RigidSeriesWitness.skeleton.Derivation 0)) ≤
          ENNReal.ofReal (C₀ * √(N (j + 1) / δ)) := by
  have hPsub := rigidSeries_isSubcriticalLaw hPp hPpos
  have hP : ∀ τ, (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) {τ} ≠ 0 := fun τ =>
    hPm ▸ RigidSeriesWitness.skeleton.derivationMeasure_singleton_ne_zero hPp hPpos hPsub τ
  have hclass := rigidSeries_tie_measure_nodeCount hPp hPpos htie Pm hPm
  have hwin : ∀ X : ℝ, 1 ≤ X → ∃ S : Finset ℕ, S.Nonempty ∧
      (∀ n ∈ S, (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) (nodeCount ⁻¹' {n}) ≠ 0 ∧
        (n : ℝ) ≤ 4 * √X) ∧
      ∀ τ, nodeCount τ ∈ S → ENNReal.ofReal X *
        (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0)) {τ} ≤ S.card *
          (Pm : Measure (RigidSeriesWitness.skeleton.Derivation 0))
            (nodeCount ⁻¹' {nodeCount τ}) := by
    intro X hX
    have hX1 : 1 ≤ √X := Real.one_le_sqrt.2 hX
    set K : ℕ := ⌈√X⌉₊ with hK
    have hKX : √X ≤ K := Nat.le_ceil _
    have hK1 : 1 ≤ K := by exact_mod_cast hX1.trans hKX
    have hK2 : (K : ℝ) ≤ 2 * √X := (Nat.ceil_lt_add_one (Real.sqrt_nonneg X)).le.trans (by linarith)
    have hXK : X ≤ (K : ℝ) * K := by
      calc X = √X * √X := (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ K * K := mul_self_le_mul_self (Real.sqrt_nonneg X) hKX
    refine ⟨Finset.Icc (K + 1) (2 * K), ⟨K + 1, Finset.mem_Icc.2 (by omega)⟩, fun n hn => ?_,
      fun τ hτ => ?_⟩
    · obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
      refine ⟨fun h0 => ?_, ?_⟩
      · have hmem : derivA (n - 2) 0 ∈
            (nodeCount ⁻¹' {n} : Set (RigidSeriesWitness.skeleton.Derivation 0)) := by
          rw [Set.mem_preimage, nodeCount_derivA, Set.mem_singleton_iff]
          omega
        exact hP _ (measure_mono_null (Set.singleton_subset_iff.2 hmem) h0)
      · have h2 : (n : ℝ) ≤ 2 * K := by exact_mod_cast hn2
        linarith
    · obtain ⟨hn1, -⟩ := Finset.mem_Icc.1 hτ
      rw [hclass τ, Nat.card_Icc, show 2 * K + 1 - (K + 1) = K by omega, ← mul_assoc]
      gcongr
      calc ENNReal.ofReal X ≤ ENNReal.ofReal ((K : ℝ) * K) := ENNReal.ofReal_le_ofReal hXK
        _ = (K : ℝ≥0∞) * K := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
        _ ≤ (K : ℝ≥0∞) * ((nodeCount τ - 1 : ℕ) : ℝ≥0∞) := by
            gcongr
            omega
  obtain ⟨C₀, hC₀, h⟩ := Skeleton.ratioCap_stageLaws_size_le_of_window rigidSeries_productive hPp
    hPpos hPsub Pm hPm (g := fun X => 4 * √X) hwin hη
  refine ⟨C₀ * 5, by positivity, fun C R δ hδ hδ1 N σ hN j =>
      (h C R δ hδ hδ1 N σ hN j).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hN1 : (1 : ℝ) ≤ N (j + 1) := by exact_mod_cast hN.one_le (j + 1)
  have h1 : 1 ≤ √((N (j + 1) : ℝ) / δ) :=
    Real.one_le_sqrt.2 ((one_le_div hδ).2 (hδ1.le.trans hN1))
  rw [mul_assoc]
  gcongr
  linarith

end RigidSeries

end ZeroGapCostWitness

end PricedGrammars
