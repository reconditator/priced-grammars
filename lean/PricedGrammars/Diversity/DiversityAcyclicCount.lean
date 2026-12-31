/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PricedGrammars.DerivationLaw.Collision.PoweredSums
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.ChargedCertificate
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.Collision.DiversityLadderRows
import PricedGrammars.DerivationLaw.Entropy.DerivationEntropy
import PricedGrammars.DerivationLaw.Entropy.DiversityGlobal
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Diversity.DiversityAllExitMaximality
import PricedGrammars.Diversity.DiversityBaseClosedForm
import PricedGrammars.Diversity.DiversityComponentLedger
import PricedGrammars.Diversity.DiversityExitBalancing
import PricedGrammars.Diversity.DiversityFieldBounds
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Sweep.Ramp.RepeatMeasureCommon

/-!
# The Diversity base on acyclic parts: the Diversity export vector counts derivations, maximality
and its converse, the least collisions

Fix a productive skeleton. The Diversity export vector `eff_D` is the derivation diversity of the
Diversity base, the law priced at the Diversity charge and equal shares. This module reads the
Diversity export vector on the part of the skeleton from whose rules no cyclic component is
reachable, and says what fails off it.

* **The Diversity export vector counts derivations.** A rule referencing nothing exports its number
  of productions. At a rule `R` every rule below which has an acyclic component, the set of
  derivations is finite, the Diversity export vector is the walk count of the base solved
  charge, which is the number of derivations, and the base law is uniform on the derivations.
* **Maximality and its converse.** At such a rule `R`, pricing the same export vector at any share
  vector `m` does not raise the diversity of the cut law from `R`: `eff_m(R) ≤ |Der(R)|`, with
  equality exactly when `m ≡ 1` at every rule reachable from `R`. When a cyclic component is
  reachable from `R`, the derivations are infinite, the base law has finite entropy, no law on the
  derivations is uniform, and the min-entropy floor lies strictly below the Diversity export vector.
* **The least collisions.** On a finite set of outcomes the uniform law has the least collision
  index `Σ_τ Q(τ)²` and the largest expected number of distinct outcomes among `n` independent
  draws, `Σ_τ [1 − (1 − Q(τ))^n]`; on an acyclic-below part the Diversity base inherits both.

## Main results

The count (productive; from the third statement on, `R` is acyclic below):

* `Skeleton.diversityExportVector_eq_diversity_baseAssign` — the Diversity export vector is the
  diversity of the equal-share base assignment priced at the Diversity export vector itself.
* `Skeleton.diversityExportVector_eq_n_of_forall_mult_eq_zero` — a rule referencing nothing has
  `eff_D = n`.
* `Skeleton.diversityExportVector_eq_walkCount_of_isAcyclicBelow` — `eff_D(R) = N_walk,D(R)`.
* `Skeleton.prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow` — every derivation
  from `R` has base probability `1 / eff_D(R)`.
* `Skeleton.diversityExportVector_eq_natCard_of_isAcyclicBelow` — `eff_D(R) = |Der(R)|`.
* `Skeleton.diversityBase_rows_eq_card_div_of_isAcyclicBelow` — the base row at `p` is the
  fraction of derivations rooted at `p`.
* `Skeleton.diversityExportVector_acyclicBelow_count` — the package: finiteness, the walk
  count and the count of derivations, the base solved charge `n/|Der|`, the row fractions and the
  uniform law, at every rule of the down-closure.

Maximality and the converse:

* `Skeleton.exportMap_diversityExportVector_le_of_isAcyclicBelow` — at every share vector,
  `eff_m(R) ≤ eff_D(R)` on an acyclic-below part, with equality iff `m ≡ 1` on the down-closure.
* `Skeleton.diversity_acyclicBelow_maximality` — the count and uniformity of the base on an
  acyclic-below part, together with the maximality of the equal shares.
* `Skeleton.diversity_not_acyclicBelow_converse` — the converse when a cyclic component is
  reachable from `R`.

The least collisions:

* `Skeleton.diversity_acyclicBelow_leastCollision` — at a rule `s` acyclic below: the
  derivations from `s` are finite, the Diversity base law is uniform on them, no probability
  measure on them has a smaller collision probability, and none has a larger expected number of
  distinct derivations among `n` independent draws.

## Modeling decisions

* **Pricing coordinates only.** The base rows are the pricing output at the Diversity export vector
  and equal shares; the uniform law is read off them, never imposed. The laws compared in the
  maximality are the pricing outputs of the cut skeleton at the Diversity export vector and the
  share vector `m`. The share vector varies at every rule, below `R` as
  well as at `R`.
* **Acyclic below.** The hypothesis is `Condensation.IsAcyclicBelow`: every rule of the
  down-closure, the rule included, has an acyclic component. The statements are made at every rule
  of the down-closure, which is again acyclic below.
* **Induction up the condensation.** The maximality is proved up the condensation
  (`strictlyBelow_induction`): at an all-exit rule the log-diversity splits into the row score,
  bounded by the log of the count below, and a mismatch term over the rules strictly below,
  nonpositive by induction.
* **Laws on the derivations.** A law on the derivations is a probability measure on
  `G.Derivation s` (discrete measurable space); its point masses are read in `ℝ`. The Diversity
  base law is read through the point masses `τ.prob G.diversityBase.rows`.
* **Repetition in closed form.** The expected number of distinct outcomes among `n` independent
  draws from `Q` is written as `Σ_τ [1 − (1 − Q(τ))^n]`; the collision probability is `Σ_τ Q(τ)²`.
  Both are sums over a finite type. The two extremal facts on a finite type,
  `Occupancy.sum_inv_card_sq_le_tsum_toReal_measure_singleton_sq` and
  `Occupancy.tsum_one_sub_one_sub_toReal_pow_le`, are in `RepeatMeasureCommon`.

## Scope

Productive skeletons and the Diversity export vector. The count, the uniformity, the
maximality and the least-collision statements are claimed only at rules acyclic below; at rules
reaching a cyclic component only the converse facts above are claimed (the derivations are infinite
and no law on them is uniform). The collision comparison is among independent identically
distributed draws from one law; nothing is said about enumeration or about draws from several
laws. Both collision inequalities are non-strict; their cases of equality are not characterised.

## Tags

diversity, acyclic, walk count, derivation count, uniform law, maximality, equal shares,
min-entropy, collision probability, distinct draws
-/

@[expose] public section
section AcyclicCount

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Diversity export vector as the diversity of a law.** The Diversity export vector is the
diversity `DerivationLaw.diversity` of the equal-share base assignment priced at the Diversity
export vector itself. Here `G` is productive. -/
theorem diversityExportVector_eq_diversity_baseAssign (G : Skeleton V) (hG : G.Productive)
    (S : V) :
    G.diversityExportVector S =
      DerivationLaw.diversity G (Condensation.baseAssign G G.diversityExportVector) S := by
  have hL := G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
    G.isShareVector_equalShares
  rw [← G.diversityRows_equalShares_eq_baseAssign hG G.diversityExportVector_pos,
    ← BatchCollision.derivationDiversity_eq_diversity hL.1 hL.2.2.1, ← diversityBase_rows,
    derivationDiversity_diversityBase_rows]

/-- **A rule referencing nothing exports its number of productions**: `eff_D(R) = n_R`. Here `G` is
productive. -/
theorem diversityExportVector_eq_n_of_forall_mult_eq_zero (G : Skeleton V) (hG : G.Productive)
    {R : V} (hz : ∀ (p : G.Production R) (S : V), G.mult R p S = 0) :
    G.diversityExportVector R = G.n R := by
  rw [G.diversityExportVector_eq_diversity_baseAssign hG]
  exact (DerivationLaw.diversity_eq_walkCount_of_forall_mult_eq_zero G G.diversityExportVector
    G.diversityExportVector_pos hG hz).2

/-- **The Diversity export vector is the walk count on an acyclic-below part**: `eff_D(R) =
N_walk,D(R) = n_R / Γ̄_D(R)`. Here `G` is productive. -/
theorem diversityExportVector_eq_walkCount_of_isAcyclicBelow (G : Skeleton V) (hG :
    G.Productive)
    {R : V} (hR : Condensation.IsAcyclicBelow G R) :
    G.diversityExportVector R = Condensation.walkCount G G.diversityBase.solvedCharge R := by
  have h := DerivationLaw.diversity_eq_walkCount_of_acyclicBelow G G.diversityExportVector
    G.diversityExportVector_pos hG (G.diversityExportVector_eq_diversity_baseAssign hG)
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).1 hR)
    (Skeleton.self_mem_downClosure_singleton G R)
  rw [G.diversityExportVector_eq_diversity_baseAssign hG R, h.1, diversityBase_solvedCharge,
    G.diversityChargedLfp_equalShares_eq_baseChargedLfp hG
        G.diversityExportVector_pos]

/-- **The base law is uniform on an acyclic-below part**: every derivation from `R` has base
probability `P_D(τ)` with `P_D(τ) · eff_D(R) = 1`. Here `G` is productive. -/
theorem prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow (G : Skeleton V)
    (hG : G.Productive) {R : V} (hR : Condensation.IsAcyclicBelow G R)
    (τ : G.Derivation R) :
    τ.prob G.diversityBase.rows * G.diversityExportVector R = 1 := by
  rw [diversityBase_rows, G.diversityRows_equalShares_eq_baseAssign hG
      G.diversityExportVector_pos,
    EntropyLedger.prob_eq_treeProb, G.diversityExportVector_eq_diversity_baseAssign hG R]
  exact DerivationLaw.treeProb_mul_diversity_eq_one_of_acyclicBelow G G.diversityExportVector
    G.diversityExportVector_pos hG (G.diversityExportVector_eq_diversity_baseAssign hG)
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).1 hR) τ
    (Skeleton.self_mem_downClosure_singleton G R)

/-- **The Diversity export vector counts the derivations on an acyclic-below part**: `eff_D(R) =
|Der(R)|`. Here `G` is productive. -/
theorem diversityExportVector_eq_natCard_of_isAcyclicBelow (G : Skeleton V) (hG : G.Productive)
    {R : V} (hR : Condensation.IsAcyclicBelow G R) :
    G.diversityExportVector R = Nat.card (G.Derivation R) := by
  have : Nonempty V := ⟨R⟩
  have h := DerivationLaw.tsum_inv_diversity_eq_one_of_acyclicBelow G G.diversityExportVector
    G.diversityExportVector_pos hG (G.diversityExportVector_eq_diversity_baseAssign hG)
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).1 hR)
    (Skeleton.self_mem_downClosure_singleton G R)
  rw [tsum_const, nsmul_eq_mul, ← G.diversityExportVector_eq_diversity_baseAssign hG R] at h
  have hpos := G.diversityExportVector_pos R
  field_simp at h
  exact h.symm

/-- **The base row is the fraction of derivations rooted at the production** on an acyclic-below
part: `P_D(p|R) = |{τ ∈ Der(R) rooted at p}| / |Der(R)|`. Here `G` is productive. -/
theorem diversityBase_rows_eq_card_div_of_isAcyclicBelow (G : Skeleton V)
    (hG : G.Productive) {R : V} (hR : Condensation.IsAcyclicBelow G R)
    (p : G.Production R) :
    G.diversityBase.rows R p =
      (Nat.card {τ : G.Derivation R // ∃ ch, τ = .node p ch} : ℝ) /
        Nat.card (G.Derivation R) := by
  have hL := G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
    G.isShareVector_equalShares
  rw [← diversityBase_rows] at hL
  have hfin : Finite (G.Derivation R) := DerivationCount.finite_derivation_of_acyclicBelow
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).1 hR)
  have hN := G.diversityExportVector_eq_natCard_of_isAcyclicBelow hG hR
  have hpos := G.diversityExportVector_pos R
  set E : Set (G.Derivation R) := {σ : G.Derivation R | ∃ ch, σ = Derivation.node p ch}
    with hE
  have hμ := RootConditioning.measure_rootApplies G hL.1 hL.2.2.1 p
  rw [← hE, show E = id ⁻¹' E from rfl, ← MeasureTheory.tsum_measure_preimage_singleton
    (Set.to_countable E) fun _ _ => MeasurableSet.of_discrete] at hμ
  simp only [Set.preimage_id] at hμ
  have hterm : ∀ b : E, G.derivationMeasure G.diversityBase.rows hL.1 R {(b : G.Derivation R)} =
      ENNReal.ofReal (1 / G.diversityExportVector R) := fun b => by
    rw [RootConditioning.derivationMeasure_singleton G hL.1 hL.2.2.1, eq_one_div_of_mul_eq_one_left
      (G.prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow hG hR b)]
  rw [tsum_congr hterm, ENNReal.tsum_const, ENat.card_eq_coe_natCard, ENat.toENNReal_coe,
    ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hμ
  have hrow := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (hL.2.1 R p).le).1 hμ
  rw [← hrow, hN, mul_one_div]
  rfl

/-- **The count on an acyclic-below part.** At a rule `R` acyclic below: the derivations from `R`
are finite, and at every rule `T` of its down-closure the Diversity export vector is the walk count
of the base solved charge, which is the number of derivations from `T`, the base solved charge is
`n_T / |Der(T)|`, the base row at `p` is the fraction of derivations from `T` rooted at `p`, and the
base law from `T` is uniform. Here `G` is productive. -/
theorem diversityExportVector_acyclicBelow_count (G : Skeleton V) (hG : G.Productive)
    {R : V} (hR : Condensation.IsAcyclicBelow G R) :
    Finite (G.Derivation R) ∧
    ∀ T ∈ Condensation.downClosure G R,
      G.diversityExportVector T = Condensation.walkCount G G.diversityBase.solvedCharge T ∧
      Condensation.walkCount G G.diversityBase.solvedCharge T = Nat.card (G.Derivation T) ∧
      G.diversityBase.solvedCharge T = (G.n T : ℝ) / Nat.card (G.Derivation T) ∧
      (∀ p : G.Production T, G.diversityBase.rows T p =
        (Nat.card {τ : G.Derivation T // ∃ ch, τ = .node p ch} : ℝ) /
          Nat.card (G.Derivation T)) ∧
      ∀ τ : G.Derivation T, τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation T) := by
  refine ⟨DerivationCount.finite_derivation_of_acyclicBelow
    ((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).1 hR), fun T hT => ?_⟩
  have hT' : Condensation.IsAcyclicBelow G T := fun S hS =>
    hR S (Condensation.downClosure_subset_of_mem G hT hS)
  have hW := G.diversityExportVector_eq_walkCount_of_isAcyclicBelow hG hT'
  have hN := G.diversityExportVector_eq_natCard_of_isAcyclicBelow hG hT'
  have hpos := G.diversityExportVector_pos T
  have hwpos : 0 < G.diversityBase.solvedCharge T := by
    rw [diversityBase_solvedCharge]
    exact (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
        G.diversityExportVector_pos
      G.isShareVector_equalShares.1).2 T
  refine ⟨hW, hW ▸ hN, ?_, G.diversityBase_rows_eq_card_div_of_isAcyclicBelow hG hT',
    fun τ => ?_⟩
  · rw [← hN, hW, Condensation.walkCount]
    have hn : (G.n T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (G.n_ne_zero T)
    field_simp
  · rw [← hN]
    exact eq_one_div_of_mul_eq_one_left
      (G.prob_diversityBase_mul_diversityExportVector_of_isAcyclicBelow hG hT' τ)

end Skeleton

end PricedGrammars

end AcyclicCount

section AcyclicMaximality

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Maximality of the equal shares on an acyclic-below part.** At every share vector `m`, the
diversity of the law drawn from a rule `R` acyclic below, priced at the Diversity export vector, is
at most the Diversity export vector at `R`, with equality iff `m ≡ 1` at every rule of the
down-closure of `R`. Here `G` is productive. -/
theorem exportMap_diversityExportVector_le_of_isAcyclicBelow (G : Skeleton V) (hG : G.Productive)
    {m : G.ProdFun} (hm : G.IsShareVector m) (R : V)
    (hR : Condensation.IsAcyclicBelow G R) :
    G.exportMap m G.diversityExportVector R ≤ G.diversityExportVector R ∧
      (G.exportMap m G.diversityExportVector R = G.diversityExportVector R ↔
        ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, m T p = 1) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hL := G.diversityRows_isProperLaw_and_summable hG hpool hm
  revert hR
  refine Condensation.strictlyBelow_induction G (P := fun R => Condensation.IsAcyclicBelow G R →
    G.exportMap m G.diversityExportVector R ≤ G.diversityExportVector R ∧
      (G.exportMap m G.diversityExportVector R = G.diversityExportVector R ↔
        ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, m T p = 1)) ?_ R
  intro R ih hR
  have hRR : R ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  have hAE : Condensation.IsAllExit G R :=
    Skeleton.isExit_of_isAcyclicComponent G (hR R hRR)
  -- The split of the log-diversity at the all-exit rule `R`.
  have hg : ∀ p : G.Production R, G.stayGain G.diversityExportVector m R p = 0 := fun p => by
    rw [stayGain_apply, G.diversityProdCharge_eq_charge_of_isExit _ m (hAE p),
      div_self (Condensation.charge_pos G _ hpool R p).ne', Real.log_one]
  have hz : ∑ S ∈ Condensation.component G R, G.diversityMean G.diversityExportVector m R S *
      Real.log (G.exportMap m G.diversityExportVector S) = 0 :=
    Finset.sum_eq_zero fun S hS => by
      rw [diversityMean_apply, Finset.sum_eq_zero fun p _ => by
        rw [G.mult_eq_zero_of_isAllExit hAE p hS, Nat.cast_zero, mul_zero], zero_mul]
  have hsplit := G.log_exportMap_eq_split hG hpool hm R
  rw [hz,
    G.walkCount_diversityChargedLfp_eq_sum_mul_below hG hpool hm hAE] at hsplit
  simp only [hg, mul_zero, Finset.sum_const_zero, add_zero] at hsplit
  set A := Real.log (∑ p : G.Production R, m R p * Condensation.below G G.diversityExportVector R p)
      -
    ∑ p : G.Production R, G.diversityRows G.diversityExportVector m R p * Real.log (m R p) with hA
  set D := ∑ S ∈ (Condensation.component G R)ᶜ, G.diversityMean G.diversityExportVector m R S *
    (Real.log (G.exportMap m G.diversityExportVector S) - Real.log (G.diversityExportVector S)) with
        hD
  have hsplit' : Real.log (G.exportMap m G.diversityExportVector R) = A + D := hsplit
  -- The count below is the Diversity export vector at `R`.
  have hB : Real.log (∑ p : G.Production R, Condensation.below G G.diversityExportVector R p) =
      Real.log (G.diversityExportVector R) := by
    rw [← (G.walkCount_diversityChargedLfp_equalShares hG _ hpool).2 R hAE,
      ← diversityBase_solvedCharge, ← G.diversityExportVector_eq_walkCount_of_isAcyclicBelow
          hG
          hR]
  have hAle : A ≤ Real.log (G.diversityExportVector R) :=
    hB ▸ G.log_sum_mul_below_sub_le_of_isAllExit hG hpool hm hAE
  have hAeq : A = Real.log (G.diversityExportVector R) ↔ ∀ p : G.Production R, m R p = 1 :=
    hB ▸ G.log_sum_mul_below_sub_eq_iff_of_isAllExit hG hpool hm hAE
  -- A rule referenced from `R` lies strictly below `R`, and is acyclic below.
  have hbelow : ∀ S, (∃ p : G.Production R, G.mult R p S ≠ 0) →
      Condensation.StrictlyBelow G S R ∧ Condensation.IsAcyclicBelow G S ∧
        S ∈ Condensation.downClosure G R := fun S ⟨p, hp⟩ => by
    have hreach : Condensation.ReachByStep G R S := Relation.TransGen.single ⟨p, hp⟩
    have hS : S ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R S).2
      (Or.inr hreach)
    exact ⟨⟨hreach, fun hc => hp (G.mult_eq_zero_of_isAllExit hAE p hc)⟩,
      fun T hT => hR T (Condensation.downClosure_subset_of_mem G hS hT), hS⟩
  have hM0 : ∀ S, 0 ≤ G.diversityMean G.diversityExportVector m R S := fun S => by
    rw [diversityMean_apply]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hL.2.1 R p).le (Nat.cast_nonneg _)
  have hMex : ∀ S, G.diversityMean G.diversityExportVector m R S ≠ 0 →
      ∃ p : G.Production R, G.mult R p S ≠ 0 := fun S hS => by
    rw [diversityMean] at hS
    exact refs_of_meanMatrix_ne_zero hS
  have hterm : ∀ S ∈ (Condensation.component G R)ᶜ, G.diversityMean G.diversityExportVector m R S *
      (Real.log (G.exportMap m G.diversityExportVector S) - Real.log (G.diversityExportVector S))
          ≤ 0 :=
    fun S _ => by
      by_cases hM : G.diversityMean G.diversityExportVector m R S = 0
      · rw [hM, zero_mul]
      · obtain ⟨hSb, hSa, _⟩ := hbelow S (hMex S hM)
        have hle := ((ih S hSb) hSa).1
        exact mul_nonpos_of_nonneg_of_nonpos (hM0 S) (sub_nonpos.2
          (Real.log_le_log (G.exportMap_pos m _ S) hle))
  have hDle : D ≤ 0 := Finset.sum_nonpos hterm
  have hE := G.exportMap_pos m G.diversityExportVector R
  have hF := hpool R
  refine ⟨(Real.log_le_log_iff hE hF).1 (by rw [hsplit']; linarith), ?_⟩
  have hlogeq : G.exportMap m G.diversityExportVector R = G.diversityExportVector R ↔
      A = Real.log (G.diversityExportVector R) ∧ D = 0 := by
    constructor
    · intro h
      rw [h] at hsplit'
      refine ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact Real.log_injOn_pos hE hF (by rw [hsplit', h1, h2, add_zero])
  rw [hlogeq, hAeq, hD, Finset.sum_eq_zero_iff_of_nonpos hterm]
  constructor
  · rintro ⟨h1, h2⟩ T hT
    rcases (Condensation.mem_downClosure G R T).1 hT with rfl | hRT
    · exact h1
    · obtain ⟨S, ⟨p, hp⟩, hST⟩ := Relation.TransGen.head'_iff.1 hRT
      obtain ⟨hSb, hSa, _⟩ := hbelow S ⟨p, hp⟩
      have hSc : S ∈ (Condensation.component G R)ᶜ :=
        Finset.mem_compl.2 fun hc => hp (G.mult_eq_zero_of_isAllExit hAE p hc)
      have hMpos : G.diversityMean G.diversityExportVector m R S ≠ 0 := by
        rw [diversityMean]
        exact (meanMatrix_pos_of_pos_of_mult_ne_zero (fun q => (hL.2.1 R q).le) (hL.2.1 R p) hp).ne'
      have hlog := (mul_eq_zero.1 (h2 S hSc)).resolve_left hMpos
      have heq : G.exportMap m G.diversityExportVector S = G.diversityExportVector S :=
        Real.log_injOn_pos (G.exportMap_pos m _ S) (hpool S) (sub_eq_zero.1 hlog)
      refine ((ih S hSb) hSa).2.1 heq T ?_
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hST with h | h
      · exact (Condensation.mem_downClosure G S T).2 (Or.inl h)
      · exact (Condensation.mem_downClosure G S T).2 (Or.inr h)
  · intro h
    refine ⟨h R hRR, fun S _ => ?_⟩
    by_cases hM : G.diversityMean G.diversityExportVector m R S = 0
    · rw [hM, zero_mul]
    · obtain ⟨hSb, hSa, hSd⟩ := hbelow S (hMex S hM)
      have heq := ((ih S hSb) hSa).2.2 fun T hT =>
        h T (Condensation.downClosure_subset_of_mem G hSd hT)
      rw [heq, sub_self, mul_zero]

/-- **Diversity maximality on an acyclic-below part.** Let `R` be acyclic below. (a) The derivations
from `R` are finite; at every rule `T` of the down-closure of `R`, the Diversity export vector is
the walk count of the base solved charge, which is the number of derivations from `T`, the base
solved charge is `n_T / |Der(T)|`, and the base row at `p` is the fraction of derivations from `T`
rooted at `p`; the base law from `R` is uniform. (b) At every share vector `m`, the diversity of the
law drawn from `R` priced at the Diversity export vector is at most `|Der(R)|`, with equality iff `m
≡ 1` at every rule of the down-closure. Here `G` is productive. -/
theorem diversity_acyclicBelow_maximality (G : Skeleton V) (hG : G.Productive)
    (R : V) (hR : Condensation.IsAcyclicBelow G R) :
    Finite (G.Derivation R) ∧
    (∀ T ∈ Condensation.downClosure G R,
      G.diversityExportVector T = Condensation.walkCount G G.diversityBase.solvedCharge T ∧
      Condensation.walkCount G G.diversityBase.solvedCharge T = Nat.card (G.Derivation T) ∧
      G.diversityBase.solvedCharge T = (G.n T : ℝ) / Nat.card (G.Derivation T) ∧
      ∀ p : G.Production T, G.diversityBase.rows T p =
        (Nat.card {τ : G.Derivation T // ∃ ch, τ = .node p ch} : ℝ) /
          Nat.card (G.Derivation T)) ∧
    (∀ τ : G.Derivation R, τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation R)) ∧
    ∀ m : G.ProdFun, G.IsShareVector m →
      G.exportMap m G.diversityExportVector R ≤ Nat.card (G.Derivation R) ∧
      (G.exportMap m G.diversityExportVector R = Nat.card (G.Derivation R) ↔
        ∀ T ∈ Condensation.downClosure G R, ∀ p : G.Production T, m T p = 1) := by
  have hc := G.diversityExportVector_acyclicBelow_count hG hR
  have hRR : R ∈ Condensation.downClosure G R := (Condensation.mem_downClosure G R R).2 (Or.inl rfl)
  have hN := G.diversityExportVector_eq_natCard_of_isAcyclicBelow hG hR
  refine ⟨hc.1, fun T hT => ⟨(hc.2 T hT).1, (hc.2 T hT).2.1, (hc.2 T hT).2.2.1,
    (hc.2 T hT).2.2.2.1⟩, (hc.2 R hRR).2.2.2.2, fun m hm => ?_⟩
  rw [← hN]
  exact G.exportMap_diversityExportVector_le_of_isAcyclicBelow hG hm R hR

/-- **The converse when a cyclic component is reachable.** If some rule of the down-closure of `R`
has a cyclic component, the derivations from `R` are infinite, the entropy family of the Diversity
base from `R` is summable, no probability mass function on the derivations is constant, and the
min-entropy floor of the base lies strictly below the Diversity export vector at `R`. Here `G` is
productive. -/
theorem diversity_not_acyclicBelow_converse (G : Skeleton V) (hG : G.Productive)
    (R : V)
    (hR : ∃ T ∈ Condensation.downClosure G R, ¬ Condensation.IsAcyclicComponent G T) :
    Infinite (G.Derivation R) ∧
    Summable (fun τ : G.Derivation R => Real.negMulLog (τ.prob G.diversityBase.rows)) ∧
    (¬ ∃ q : PMF (G.Derivation R), ∀ τ τ', q τ = q τ') ∧
    G.maxDiversity G.diversityBase.rows R < ENNReal.ofReal (G.diversityExportVector R) := by
  have hpool : ∀ S, 0 < G.diversityExportVector S := G.diversityExportVector_pos
  have hm := G.isShareVector_equalShares
  have hL := G.diversityRows_isProperLaw_and_summable hG hpool hm
  rw [← diversityBase_rows] at hL
  have hinf : Infinite (G.Derivation R) :=
    DerivationCount.infinite_derivation_of_not_acyclicBelow
      ((absorbing_iff_productive G).2 hG) fun h => by
        obtain ⟨T, hT, hn⟩ := hR
        exact hn (((Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent G R).2 h) T hT)
  have hW := (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG hpool hm.1).1
  have hD : Skeleton.IsDrawnRows G G.diversityBase.rows :=
    Or.inr ⟨G.diversityCutPricing G.diversityExportVector G.equalShares hpool hm hW,
      (G.diversityCutPricing_drawnRows _ _ hpool hm hW).trans (diversityBase_rows G).symm⟩
  have h2 := BatchCollision.maxDiversity_le_renyiDiversity hD one_le_two R
  have h21 := BatchCollision.renyiDiversity_two_le_renyiDiversity_one hD R
  have h1 : G.renyiDiversity G.diversityBase.rows 1 R = ENNReal.ofReal (G.diversityExportVector R)
      := by
    rw [renyiDiversity_one, derivationDiversity_diversityBase_rows]
  refine ⟨hinf, hL.2.2.2 R, PMF.not_exists_pmf_forall_eq_of_infinite, ?_⟩
  rw [← h1]
  refine lt_of_le_of_ne (h2.trans h21) fun heq => ?_
  have h22 :
      G.renyiDiversity G.diversityBase.rows 2 R = G.renyiDiversity G.diversityBase.rows 1 R :=
    le_antisymm h21 (heq ▸ h2)
  have hfin := BatchCollision.finite_derivation_of_forall_prob_eq hD
    ((BatchCollision.renyiDiversity_two_eq_renyiDiversity_one_iff hD R).1 h22)
  exact not_finite (G.Derivation R)

end Skeleton

end PricedGrammars

end AcyclicMaximality

noncomputable section LeastCollision

open scoped BigOperators ENNReal

namespace PricedGrammars

open MeasureTheory

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **On an acyclic part the Diversity law has the least collisions and the fewest repeats.** For a
productive skeleton and a rule `s` that is acyclic below (no component reachable from it is cyclic,
its own included), the derivations from `s` are finitely many and the Diversity base law is uniform
on them; no probability measure on them has a smaller collision probability, and none has a larger
expected number of distinct derivations among `n` independent draws. -/
theorem diversity_acyclicBelow_leastCollision (G : Skeleton V) (hG : G.Productive)
    (s : V) (hacyc : Condensation.IsAcyclicBelow G s) :
    Finite (G.Derivation s) ∧
    (∀ τ : G.Derivation s,
      τ.prob G.diversityBase.rows = 1 / Nat.card (G.Derivation s)) ∧
    (∀ Q : ProbabilityMeasure (G.Derivation s),
      ∑' τ : G.Derivation s, τ.prob G.diversityBase.rows ^ 2 ≤
        ∑' τ : G.Derivation s, ((Q : Measure (G.Derivation s)) {τ}).toReal ^ 2) ∧
    ∀ (Q : ProbabilityMeasure (G.Derivation s)) (n : ℕ),
      ∑' τ : G.Derivation s, (1 - (1 - ((Q : Measure (G.Derivation s)) {τ}).toReal) ^ n) ≤
        ∑' τ : G.Derivation s, (1 - (1 - τ.prob G.diversityBase.rows) ^ n) := by
  obtain ⟨hfin, -, hunif, -⟩ := G.diversity_acyclicBelow_maximality hG s hacyc
  refine ⟨hfin, hunif, fun Q => ?_, fun Q n => ?_⟩
  · simp_rw [hunif]
    exact Occupancy.sum_inv_card_sq_le_tsum_toReal_measure_singleton_sq
      (Q : Measure (G.Derivation s))
  · simp_rw [hunif]
    exact Occupancy.tsum_one_sub_one_sub_toReal_pow_le (Q : Measure (G.Derivation s)) n

end Skeleton

end PricedGrammars

end LeastCollision
