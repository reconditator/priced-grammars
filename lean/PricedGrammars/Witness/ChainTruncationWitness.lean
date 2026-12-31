/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.ClassInvariantLaws
public import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
public import PricedGrammars.Sweep.StageDrawRepeats
import PricedGrammars.DerivationLaw.Census.RigidDiscoveryExponent
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# One derivation per size: logarithmic discovery in the truncated size family

The grammar `S → a⟨S⟩ | b` has exactly one derivation of each size `n ≥ 1`: the stay `a⟨S⟩`
taken `n − 1` times, then the exit `b`. Its one cyclic component `{S}` is reachable and rigid, so
the discovery exponent of every strictly positive subcritical base is `0`. The number of distinct
derivations among any draws is at most the largest size drawn.

A law of the size family truncated at a level `J ≥ 1` agrees with the base from size `J` on
up to one factor, so its mass at size `n ≥ J` is at most `r^{n − J}`, `r` the base's probability of
the stay `a⟨S⟩`: the mass at size `J` is at most one and the base's masses fall by `r` per size.
Such a law, drawn `M` times, gives at most `J + ln M / ln(1/r) + 1/(1 − r)` distinct derivations in
expectation: at most one per size below `J`, and a geometric tail beyond. Nothing in this
module reads the budgeted sweep: that its stage laws are such members, and the truncation-level
floor `(1 − δ − e⁻¹)·N_{j+1} − C·ln N_{j+1}` that would follow, are not stated here.

It is the object `SizeCapChainWitness` reads to bound the discovery of the budgeted sweep on a
grammar with one derivation per size.

## Main definitions

* `ChainTruncationWitness.skeleton` — the grammar `S → a⟨S⟩ | b` (`S = 0`; production `0` is
  `a⟨S⟩`, production `1` is `b`).
* `ChainTruncationWitness.chainDeriv k` — the derivation that takes the stay `k` times.

## Main results

* `ChainTruncationWitness.exactCount_eq` — one derivation of each size `n ≥ 1`.
* `ChainTruncationWitness.not_isAcyclicBelow_zero`, `cycComponents_eq`, `isRigid` — the one cyclic
  component is reachable and rigid.
* `ChainTruncationWitness.discoveryExponent_eq_zero` — the base's discovery exponent is `0`.
* `ChainTruncationWitness.distinctCountUpto_le_sup_nodeCount` — the distinct count is at most the
  largest size drawn.
* `ChainTruncationWitness.toReal_expectedDistinct_single_le` — a member of the family truncated
  at `J` discovers at most `J + ln M / ln(1/r) + 1/(1 − r)` derivations in `M` draws.

## Modeling decisions

* **The laws are named, not built.** A law of the truncated family is any member of it, named
  by membership; nothing here edits a probability or forms a law from another.
* **Constants per member and per base.** The logarithmic constant depends on the truncation level
  and on the base's probability of the stay.

## Scope

This module is a witness: a hand-built grammar with one derivation of each size, on which a
law of the truncated size family discovers at most logarithmically many derivations in the number
of draws; nothing here is a result about every admissible grammar.

One witness grammar. Not stated here: any bound on the truncation level of a stage law along
the budgeted sweep; nothing here computes a truncation level, exactly or by a floor.

## Tags

witness, cyclic component, one derivation per size, rigid component, truncation level, repeat
budget, distinct count, logarithmic discovery
-/

@[expose] public section

open MeasureTheory Filter

open scoped ENNReal NNReal Topology

namespace PricedGrammars

namespace ChainTruncationWitness

open Skeleton DerivationLaw Condensation ClassInvariantLaw RepeatPenalty Occupancy
  StageClock

/-- **The one-rule cyclic grammar** `S → a⟨S⟩ | b`: one rule `S = 0`, production `0` (`a⟨S⟩`)
references `S` once, production `1` (`b`) references nothing. -/
abbrev skeleton : Skeleton (Fin 1) where
  Production _ := Fin 2
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult _ p _ := if p.val = 0 then 1 else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-! ### The derivations -/

/-- **The derivation that takes the stay `k` times** and leaves by `b`. -/
def chainDeriv : ℕ → skeleton.Derivation 0
  | 0 => childlessDeriv (1 : Fin 2) (fun _ => rfl)
  | k + 1 => singleChildDeriv (S := 0) (0 : Fin 2)
      (fun U hU => absurd (Subsingleton.elim U 0) hU) (chainDeriv k)

/-- **The grammar `S → a⟨S⟩ | b` is productive and preconditioned at `S`**: every rule has a
complete derivation, and `S` reaches every rule. -/
theorem admissible : skeleton.Productive ∧ skeleton.IsPreconditioned 0 := by
  refine ⟨(absorbing_iff_productive skeleton).1 fun R => ?_, fun R => ?_⟩
  · fin_cases R
    exact ⟨chainDeriv 0⟩
  · fin_cases R
    exact (reach_iff_eq_or_reach skeleton).2 (Or.inl rfl)

/-- The derivation taking the stay `k` times has size `k + 1`. -/
theorem nodeCount_chainDeriv : ∀ k, nodeCount (chainDeriv k) = k + 1
  | 0 => nodeCount_childlessDeriv _ _
  | k + 1 => by
    rw [chainDeriv, nodeCount_singleChildDeriv _ _ (rfl : skeleton.mult 0 0 0 = 1),
      nodeCount_chainDeriv k]
    ring

/-- The likelihood of the derivation of `S → a⟨S⟩ | b` taking the stay `k` times: the stay's
probability to the `k`, times the exit's probability. -/
theorem prob_chainDeriv (Q : skeleton.ProdFun) : ∀ k, (chainDeriv k).prob Q = Q 0 0 ^ k * Q 0 1
  | 0 => by rw [chainDeriv, prob_childlessDeriv, pow_zero, one_mul]
  | k + 1 => by
    rw [chainDeriv, prob_singleChildDeriv _ _ _ (rfl : skeleton.mult 0 0 0 = 1), prob_chainDeriv Q
        k]
    ring

/-- **Every derivation of `S → a⟨S⟩ | b` takes the stay some number of times.** -/
theorem eq_chainDeriv (τ : skeleton.Derivation 0) : τ = chainDeriv (nodeCount τ - 1) := by
  induction hn : nodeCount τ using Nat.strong_induction_on generalizing τ with
  | _ n ih =>
    cases τ with
    | node p ch =>
      obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
      · rw [node_eq_singleChildDeriv (G := skeleton) (R := 0) (S := 0) (0 : Fin 2)
          (fun U hU => absurd (Subsingleton.elim U 0) hU) rfl ch] at hn ⊢
        rw [nodeCount_singleChildDeriv _ _ (rfl : skeleton.mult 0 0 0 = 1)] at hn
        have h1 := one_le_nodeCount (ch 0 ⟨0, by decide⟩)
        have hc := ih _ (by omega) (ch 0 ⟨0, by decide⟩) rfl
        rw [show n - 1 = (nodeCount (ch 0 ⟨0, by decide⟩) - 1) + 1 by omega]
        exact congrArg _ hc
      · rw [node_eq_childlessDeriv (G := skeleton) (R := 0) (1 : Fin 2) (fun _ => rfl) ch] at hn ⊢
        rw [nodeCount_childlessDeriv] at hn
        subst hn
        rfl

/-- **At most one derivation of `S → a⟨S⟩ | b` has each size.** -/
theorem nodeCount_injective :
    Function.Injective (nodeCount : skeleton.Derivation 0 → ℕ) := fun τ τ' h => by
  rw [eq_chainDeriv τ, eq_chainDeriv τ', h]

/-- **The derivations of `S → a⟨S⟩ | b` are the stay taken `k` times, `k = 0, 1, 2, …`, then the
exit.** -/
theorem bijective_chainDeriv : Function.Bijective chainDeriv := by
  refine ⟨fun k k' h => ?_, fun τ => ⟨nodeCount τ - 1, (eq_chainDeriv τ).symm⟩⟩
  have := congrArg nodeCount h
  rw [nodeCount_chainDeriv, nodeCount_chainDeriv] at this
  omega

/-- **`S → a⟨S⟩ | b` has one derivation of each size `n ≥ 1`, none of size `0`.** -/
theorem exactCount_eq (n : ℕ) :
    DerivationSizeCount.exactCount skeleton 0 n = if 1 ≤ n then 1 else 0 := by
  split_ifs with hn
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [← nodeCount_chainDeriv k]
    exact exactCount_eq_one_of_injective nodeCount_injective _
  · refine exactCount_eq_zero_of_forall_ne fun τ h => hn ?_
    rw [← h]
    exact one_le_nodeCount τ

/-! ### The cyclic component -/

/-- The component of `S` in `S → a⟨S⟩ | b` is cyclic: `S` references itself. -/
theorem not_isAcyclicComponent_zero : ¬ IsAcyclicComponent skeleton 0 := fun h => h.2 ⟨0, by decide⟩

/-- **In `S → a⟨S⟩ | b` the rule `S` reaches a cyclic component**: its own. -/
theorem not_isAcyclicBelow_zero : ¬ IsAcyclicBelow skeleton 0 := fun h =>
  not_isAcyclicComponent_zero (h 0 ((mem_downClosure skeleton 0 0).2 (Or.inl rfl)))

/-- **The one cyclic component of `S → a⟨S⟩ | b` is `{S}`.** -/
theorem cycComponents_eq : cycComponents skeleton = {{0}} := by
  have component_zero : component skeleton 0 = {0} := Finset.val_eq_singleton_iff.mp rfl
  ext C
  rw [mem_cycComponents, Finset.mem_singleton]
  constructor
  · rintro ⟨R, -, rfl⟩
    fin_cases R
    exact component_zero
  · rintro rfl
    exact ⟨0, not_isAcyclicComponent_zero, component_zero⟩

/-- **The cyclic component `{S}` of `S → a⟨S⟩ | b` is rigid**: linear, with exactly one stay
(`a⟨S⟩`), which references no rule outside the component. -/
theorem isRigid : IsRigid skeleton {0} := by
  have component_zero : component skeleton 0 = {0} := Finset.val_eq_singleton_iff.mp rfl
  have hstay : ∀ p : skeleton.Production 0, IsStay skeleton 0 p ↔ p = 0 := fun p => by
    constructor
    · rintro ⟨S, -, hS⟩
      fin_cases p
      · rfl
      · exact absurd rfl hS
    · rintro rfl
      exact ⟨0, mem_component_self skeleton 0, by decide⟩
  refine ⟨by rw [cycComponents_eq]; exact Finset.mem_singleton_self _, fun R hR => ?_,
    fun R hR => ?_, fun R hR p _ S hS => absurd (Finset.mem_singleton.2 (Subsingleton.elim S 0)) hS⟩
  · rw [Finset.mem_singleton.1 hR]
    refine ⟨not_isAcyclicComponent_zero, fun S hS p => ?_⟩
    rw [component_zero, Finset.mem_singleton] at hS
    subst hS
    rw [stayMult, component_zero, Finset.sum_singleton]
    fin_cases p <;> decide
  · rw [Finset.mem_singleton.1 hR]
    exact ⟨0, (hstay 0).2 rfl, fun p hp => (hstay p).1 hp⟩

/-- **The base's discovery exponent is `0`**: the census does not grow exponentially. Here the base
`P` on `S → a⟨S⟩ | b` is proper and subcritical. -/
theorem discoveryExponent_eq_zero {P : skeleton.ProdFun} (hPp : skeleton.IsProperLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) : skeleton.discoveryExponent P 0 = 0 := by
  refine RigidDiscoveryExponent.discoveryExponent_eq_zero hPp hPsub
    (PolynomialExpGrowth.expGrowthSup_le_zero_of_le_poly (C := 1) ENNReal.one_ne_top 0
      fun n => ?_)
  rw [exactCount_eq, pow_zero, mul_one]
  split_ifs <;> simp

/-- **The distinct count is at most the largest size drawn**: distinct derivations of `S → a⟨S⟩ | b`
have distinct sizes, all between `1` and the largest. -/
theorem distinctCountUpto_le_sup_nodeCount (n : ℕ) (ω : ℕ → skeleton.Derivation 0) :
    ProbabilityTheory.Occupancy.distinctCountUpto n ω ≤
      (((Finset.range n).sup fun i => nodeCount (ω i) : ℕ) : ℝ) := by
  set M := (Finset.range n).sup fun i => nodeCount (ω i) with hM
  have hsub : nodeCount '' Set.range (ProbabilityTheory.Occupancy.prefixSample n ω) ⊆
      ((Finset.Icc 1 M : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [Finset.coe_Icc, Set.mem_Icc]
    exact ⟨one_le_nodeCount _,
      Finset.le_sup (f := fun i => nodeCount (ω i)) (Finset.mem_range.2 i.isLt)⟩
  have hcard : (Set.range (ProbabilityTheory.Occupancy.prefixSample n ω)).ncard ≤ M := by
    rw [← Set.ncard_image_of_injective _ nodeCount_injective]
    calc (nodeCount '' Set.range (ProbabilityTheory.Occupancy.prefixSample n ω)).ncard
        ≤ ((Finset.Icc 1 M : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = M := by rw [Set.ncard_coe_finset, Nat.card_Icc]; omega
  change ((ProbabilityTheory.Occupancy.distinctCount (ProbabilityTheory.Occupancy.prefixSample n ω)
      : ℕ) : ℝ) ≤ M
  exact_mod_cast hcard

/-! ### The laws of the truncated family -/

section Laws

variable {P : skeleton.ProdFun}

/-- The two entries of the row of a proper, strictly positive assignment on `S → a⟨S⟩ | b`: both
positive, adding to one. -/
theorem rows_spec (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P) :
    0 < P 0 0 ∧ P 0 0 < 1 ∧ P 0 1 = 1 - P 0 0 := by
  have h := hPp.2 0
  rw [Fin.sum_univ_two] at h
  have h1 := hPpos 0 1
  exact ⟨hPpos 0 0, by linarith, by linarith⟩

/-- **The mass of a member of the family truncated at `J ≥ 1` at size `k + 1 ≥ J`** is at most
`r^{k + 1 − J}`, `r` the base's probability of the stay: within the saturated class the member is
the base up to one factor, and its mass at size `J` is at most one. Here the base `P` on
`S → a⟨S⟩ | b` is proper, strictly positive and subcritical, and the member is a probability law. -/
theorem measure_chainDeriv_le (hPp : skeleton.IsProperLaw P) (hPpos : skeleton.IsPositiveLaw P)
    (hPsub : skeleton.IsSubcriticalLaw P) {J : ℕ} (hJ : 1 ≤ J)
    {Q : Measure (skeleton.Derivation 0)} [IsProbabilityMeasure Q]
    (hQ : ClassInvariantLaw.IsMember (skeleton.derivationMeasure P hPp 0) (truncatedSize nodeCount
        J) Q) {k : ℕ}
    (hk : J ≤ k + 1) : Q {chainDeriv k} ≤ ENNReal.ofReal (P 0 0 ^ (k + 1 - J)) := by
  obtain ⟨hr0, -, h1⟩ := rows_spec hPp hPpos
  have hex : 0 ≤ P 0 1 := (hPpos 0 1).le
  obtain ⟨f, -, hconst, -, rfl⟩ :=
    (isMember_truncatedSize_iff _ nodeCount J Q).1 hQ
  have hmass : ∀ i, skeleton.derivationMeasure P hPp 0 {chainDeriv i} =
      ENNReal.ofReal (P 0 0 ^ i * P 0 1) := fun i => by
    rw [RootConditioning.derivationMeasure_singleton skeleton hPp hPsub, prob_chainDeriv]
  have hfk : f (nodeCount (chainDeriv k)) = f J := by
    rw [nodeCount_chainDeriv]
    exact hconst _ hk
  have hfJ : f (nodeCount (chainDeriv (J - 1))) = f J := by
    rw [nodeCount_chainDeriv, Nat.sub_add_cancel hJ]
  have hsplit : P 0 0 ^ k * P 0 1 = P 0 0 ^ (J - 1) * P 0 1 * P 0 0 ^ (k + 1 - J) := by
    rw [mul_right_comm, ← pow_add, show J - 1 + (k + 1 - J) = k by omega]
  have hle := prob_le_one (μ := ClassInvariantLaw.factorLaw (skeleton.derivationMeasure P hPp 0)
      nodeCount f)
    (s := {chainDeriv (J - 1)})
  rw [ClassInvariantLaw.factorLaw_singleton, hfJ, hmass] at hle
  rw [ClassInvariantLaw.factorLaw_singleton, hfk, hmass, hsplit,
    ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr0.le _) hex)]
  calc (ClassInvariantLaw.classNormalizer (skeleton.derivationMeasure P hPp 0) nodeCount f)⁻¹ *
        ((f J : ℝ≥0∞) * (ENNReal.ofReal (P 0 0 ^ (J - 1) * P 0 1) *
          ENNReal.ofReal (P 0 0 ^ (k + 1 - J))))
      = (ClassInvariantLaw.classNormalizer (skeleton.derivationMeasure P hPp 0) nodeCount f)⁻¹ *
          ((f J : ℝ≥0∞) * ENNReal.ofReal (P 0 0 ^ (J - 1) * P 0 1)) *
          ENNReal.ofReal (P 0 0 ^ (k + 1 - J)) := by ring
    _ ≤ 1 * ENNReal.ofReal (P 0 0 ^ (k + 1 - J)) := by gcongr
    _ = _ := one_mul _

/-- **A member of the family truncated at `J ≥ 1` discovers logarithmically**: `M ≥ 1` draws of it
carry at most `J + ln M / ln(1/r) + 1/(1 − r)` distinct derivations in expectation, `r` the base's
probability of the stay. Here the base `P` on `S → a⟨S⟩ | b` is proper, strictly positive and
subcritical, and the member `Q` is a probability law. -/
theorem toReal_expectedDistinct_single_le (hPp : skeleton.IsProperLaw P)
    (hPpos : skeleton.IsPositiveLaw P) (hPsub : skeleton.IsSubcriticalLaw P) {J : ℕ} (hJ : 1 ≤ J)
    {Q : Measure (skeleton.Derivation 0)} [IsProbabilityMeasure Q]
    (hQ : ClassInvariantLaw.IsMember (skeleton.derivationMeasure P hPp 0) (truncatedSize nodeCount
        J) Q) {M : ℕ}
    (hM : 1 ≤ M) :
    (DrawFamily.single Q M).expectedDistinct.toReal ≤
      J + Real.log M / Real.log (P 0 0)⁻¹ + (1 - P 0 0)⁻¹ := by
  obtain ⟨hr0, hr1, -⟩ := rows_spec hPp hPpos
  set r := P 0 0 with hr
  have hlr : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv₀ hr0 |>.2 hr1)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  set L : ℕ := ⌈Real.log M / Real.log r⁻¹⌉₊ with hL
  -- the cut: `M·r^L ≤ 1`
  have hcut : (M : ℝ) * r ^ L ≤ 1 := by
    have h1 : Real.log M / Real.log r⁻¹ ≤ L := Nat.le_ceil _
    rw [div_le_iff₀ hlr, Real.log_inv] at h1
    have h2 : Real.log ((M : ℝ) * r ^ L) ≤ 0 := by
      rw [Real.log_mul hMpos.ne' (pow_pos hr0 L).ne', Real.log_pow]
      linarith
    have h3 : (0 : ℝ) < M * r ^ L := by positivity
    have := Real.exp_le_exp.2 h2
    rwa [Real.exp_log h3, Real.exp_zero] at this
  -- the expected distinct count, summed over the derivations `chainDeriv k`
  set e := Equiv.ofBijective chainDeriv bijective_chainDeriv with he
  have hsum : (DrawFamily.single Q M).expectedDistinct =
      ∑' k, (1 - (1 - Q {chainDeriv k}) ^ M) := by
    rw [DrawFamily.expectedDistinct_eq]
    simp_rw [DrawFamily.missProb_single]
    exact (e.tsum_eq fun τ => 1 - (1 - Q {τ}) ^ M).symm
  have hterm1 : ∀ k, 1 - (1 - Q {chainDeriv k}) ^ M ≤ 1 := fun k => tsub_le_self
  have hterm2 : ∀ i, 1 - (1 - Q {chainDeriv (i + (J - 1))}) ^ M ≤
      (M : ℝ≥0∞) * ENNReal.ofReal r ^ i := fun i => by
    refine (DrawFamily.one_sub_one_sub_pow_le _ _).trans ?_
    gcongr
    refine (measure_chainDeriv_le hPp hPpos hPsub hJ hQ (by omega)).trans_eq ?_
    rw [show i + (J - 1) + 1 - J = i by omega, ENNReal.ofReal_pow hr0.le]
  have hgeo := ENNReal.tsum_le_of_le_one_of_le_geometric (s := fun i =>
    1 - (1 - Q {chainDeriv (i + (J - 1))}) ^ M) (fun i => hterm1 _) hterm2 L
  have hMr : (M : ℝ≥0∞) * ENNReal.ofReal r ^ L ≤ 1 := by
    rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
      (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_one.2 hcut
  have hinv : (1 - ENNReal.ofReal r)⁻¹ = ENNReal.ofReal (1 - r)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0.le,
      ENNReal.ofReal_inv_of_pos (by linarith)]
  have hbound : (DrawFamily.single Q M).expectedDistinct ≤
      ENNReal.ofReal (((J - 1 : ℕ) : ℝ) + L + (1 - r)⁻¹) := by
    rw [hsum, ← Summable.sum_add_tsum_nat_add' (f := fun k => 1 - (1 - Q {chainDeriv k}) ^ M)
      (k := J - 1) ENNReal.summable]
    calc ∑ k ∈ Finset.range (J - 1), (1 - (1 - Q {chainDeriv k}) ^ M) +
          ∑' i, (1 - (1 - Q {chainDeriv (i + (J - 1))}) ^ M)
        ≤ ((J - 1 : ℕ) : ℝ≥0∞) + (L + 1 * (1 - ENNReal.ofReal r)⁻¹) := by
          refine add_le_add ?_ (hgeo.trans ?_)
          · calc ∑ k ∈ Finset.range (J - 1), (1 - (1 - Q {chainDeriv k}) ^ M)
                ≤ ∑ _k ∈ Finset.range (J - 1), (1 : ℝ≥0∞) :=
                  Finset.sum_le_sum fun k _ => hterm1 k
              _ = ((J - 1 : ℕ) : ℝ≥0∞) := by simp
          · gcongr
      _ = ENNReal.ofReal (((J - 1 : ℕ) : ℝ) + L + (1 - r)⁻¹) := by
          have h1r : (0 : ℝ) ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
          rw [one_mul, hinv, ENNReal.ofReal_add (by positivity) h1r,
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast, add_assoc]
  have hreal := ENNReal.toReal_le_of_le_ofReal (by
    have h1r : (0 : ℝ) ≤ (1 - r)⁻¹ := inv_nonneg.2 (by linarith)
    positivity) hbound
  have hL1 : (L : ℝ) < Real.log M / Real.log r⁻¹ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlogM hlr.le)
  have hJ1 : ((J - 1 : ℕ) : ℝ) = J - 1 := by
    rw [Nat.cast_sub hJ, Nat.cast_one]
  rw [hJ1] at hreal
  linarith

end Laws

/-! ### Along the budgeted sweep -/

end ChainTruncationWitness

end PricedGrammars
