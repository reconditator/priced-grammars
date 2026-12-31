/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.OwnRate
public import PricedGrammars.Witness.ResidueConstantsWitness
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalGeneration
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalOwnRate

/-!
# Witness: a deep generation whose limit law changes with the residue of the depth

On `A → ⟨B⟩ | a` at `(1/2, 1/2)` and `B → ⟨A⟩ | b` at `(1/8, 7/8)` a derivation is one chain on
which `A` and `B` alternate. From `A`, a derivation with a node at depth `n` has in generation `n`
one `A` when `n` is even and one `B` when `n` is odd. So the law of generation `n` given a node at
depth `n` is constant along each residue class modulo two, and has no limit along all depths.

## Main results

* `PricedGrammars.ResidueConstantsWitness.derivCensus_swapPair` — generation `n` of a derivation
  from `A` with a node at depth `n`.
* `PricedGrammars.ResidueConstantsWitness.ownRate_swapPair` — the own rate of `A` is `1/4`.
* `PricedGrammars.ResidueConstantsWitness.cond_generation_swapPair` — the law of generation `n`
  given a node at depth `n`, at every `n`, and that it has no limit.

## Modeling decisions

* The grammar and its law are `swapPair` and `swapPairLaw`; rule `0` is `A` and rule `1` is `B`.

## Scope

* One hand-built skeleton with one law; nothing here is a result about every grammar.

## Tags

periodic mean matrix, conditioned generation, limit law, witness
-/

@[expose] public section

open Filter Matrix PricedGrammars.Skeleton PricedGrammars.DepthTail
open scoped Matrix Topology

namespace PricedGrammars.ResidueConstantsWitness

/-- **A deep generation of the swapping pair is one rule.** In a derivation from `R` with a node at
depth `n`, generation `n` is one `R` when `n` is even and one of the other rule when `n` is odd. -/
theorem derivCensus_swapPair {R : Fin 2} (τ : swapPair.Derivation R) (n : ℕ)
    (h : n < DerivationLaw.height τ) :
    DerivationLaw.derivCensus τ n = Pi.single (if Even n then R else 1 - R) 1 := by
  rw [← DerivationLaw.derivCensus_ne_zero_iff_lt_height] at h
  induction τ generalizing n with
  | @node R p ch ih =>
    cases n with
    | zero =>
      rw [DerivationLaw.derivCensus_zero, if_pos Even.zero]
      ext S
      simp [DerivationLaw.single, Pi.single_apply]
    | succ n =>
      rw [DerivationLaw.derivCensus_node_succ_eq_sum] at h ⊢
      have hlt : ∀ c : Σ U : Fin 2, Fin (swapPair.mult R p U), c.1 = 1 - R ∧ c.2.val = 0 :=
        fun c => by
          have hc := c.2.2
          simp only [swapPair] at hc
          split_ifs at hc with h1
          · have h3 : ∀ U T : Fin 2, U ≠ T → U = 1 - T := by decide
            exact ⟨h3 c.1 R h1.2, by omega⟩
          · omega
      have hsub : Subsingleton (Σ U : Fin 2, Fin (swapPair.mult R p U)) := ⟨fun a b => by
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        have ha := hlt ⟨a1, a2⟩
        have hb := hlt ⟨b1, b2⟩
        obtain rfl : a1 = b1 := ha.1.trans hb.1.symm
        exact congrArg _ (Fin.ext (ha.2.trans hb.2.symm))⟩
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Fintype.sum_subsingleton _ c, ih c.1 c.2 n hc, (hlt c).1]
      by_cases he : Even n
      · rw [if_pos he, if_neg fun h1 => Nat.even_add_one.1 h1 he]
      · rw [if_neg he, if_pos (Nat.even_add_one.2 he), sub_sub_cancel]

/-- The own rate of `A` on the swapping pair at its law is `1/4`. -/
theorem ownRate_swapPair : ownRate (swapPair.meanMatrix swapPairLaw) 0 = 1 / 4 := by
  have hM := meanMatrix_swapPair
  have h0 : ∀ i j, 0 ≤ swapPair.meanMatrix swapPairLaw i j := fun i j => by
    rw [hM]
    fin_cases i <;> fin_cases j <;> norm_num
  have hself := Matrix.self_mem_reachFinset (swapPair.meanMatrix swapPairLaw) (0 : Fin 2)
  have h1 : (1 : Fin 2) ∈ (swapPair.meanMatrix swapPairLaw).reachFinset 0 :=
    mem_reachFinset_of_pow_pos h0 hself (n := 1) (by rw [pow_one, hM]; norm_num)
  have e : reachedMatrix (swapPair.meanMatrix swapPairLaw) 0 = swapPair.meanMatrix swapPairLaw := by
    ext R S
    refine rowsOn_apply_of_mem ?_ S
    fin_cases R
    exacts [hself, h1]
  rw [ownRate, e]
  exact (tendsto_depthTail_div_pow_swapPair isProperLaw_swapPairLaw).1

open scoped Classical in
/-- **No limit law along all depths.** Given a node at depth `n`, the law of generation `n` from
`A`, on the swapping pair at its law, is the point mass at one `A` for every even `n` and at one `B`
for every odd `n`. So its probabilities do not converge along all depths. -/
theorem cond_generation_swapPair (hQ : swapPair.IsProperLaw swapPairLaw) :
    let condMass : ℕ → (Fin 2 → ℕ) → ℝ := fun n j =>
      (∑' τ : swapPair.Derivation 0, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ n = j
        then DerivationLaw.derivMass (swapPair.rowsLaw swapPairLaw hQ) τ else 0).toReal /
      (∑' τ : swapPair.Derivation 0, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (swapPair.rowsLaw swapPairLaw hQ) τ else 0).toReal
    (∀ n j, condMass n j = if j = (if Even n then ![1, 0] else ![0, 1]) then 1 else 0) ∧
    ¬ ∃ ν : (Fin 2 → ℕ) → ℝ, ∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (ν j)) := by
  intro condMass
  have hσ1 : ownRate (swapPair.meanMatrix swapPairLaw) 0 < 1 := by
    rw [ownRate_swapPair]; norm_num
  have hσ : 0 < ownRate (swapPair.meanMatrix (swapPair.extinctionDualRows swapPairLaw)) 0 := by
    rw [ownRate_meanMatrix_extinctionDualRows hQ hσ1, ownRate_swapPair]; norm_num
  have hR := criticalHeight_eq_zero_of_ownRate_lt_one hQ hσ1
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  obtain ⟨H, hH, hP⟩ := exists_isLeadingPeriodMultiple hM0
  have hP' := (isLeadingPeriodMultiple_iff hM0 hσ hH).1 (hP 0)
  obtain ⟨κ, hκ, -⟩ := exists_isResidueTailFamily_of_criticalHeight_eq_zero hQ hR hσ hH hP'
  have hpos : ∀ n : ℕ, (∑' τ : swapPair.Derivation 0, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (swapPair.rowsLaw swapPairLaw hQ) τ else 0).toReal ≠ 0 := fun n => by
    rw [toReal_tsum_lt_height_eq_mul_one_sub hQ]
    exact (mul_pos (extinctionVector_pos_of_ownRate_pos hQ hσ)
      (one_sub_iterate_finishingSystem_pos hQ hR hσ hH hP' hκ n)).ne'
  have hv : ∀ n : ℕ, (Pi.single (if Even n then (0 : Fin 2) else 1 - 0) 1 : Fin 2 → ℕ) =
      if Even n then ![1, 0] else ![0, 1] := fun n => by
    ext S
    by_cases he : Even n <;> fin_cases S <;> simp [he]
  have h1 : ∀ n j, condMass n j = if j = (if Even n then ![1, 0] else ![0, 1]) then 1 else 0 := by
    intro n j
    by_cases hj : j = if Even n then ![1, 0] else ![0, 1]
    · rw [if_pos hj]
      refine (congrArg (· / _) (congrArg ENNReal.toReal (tsum_congr fun τ => ?_))).trans
        (div_self (hpos n))
      refine if_congr ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩ rfl rfl
      rw [derivCensus_swapPair τ n h, hv, hj]
    · rw [if_neg hj]
      refine (congrArg (· / _) (congrArg ENNReal.toReal (ENNReal.tsum_eq_zero.2 fun τ =>
        if_neg fun h => hj ?_))).trans (by rw [ENNReal.toReal_zero, zero_div])
      rw [← h.2, derivCensus_swapPair τ n h.1, hv]
  refine ⟨h1, fun ⟨ν, hν⟩ => ?_⟩
  have h2 := hν ![1, 0]
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have h3 := (h2.comp he).congr fun n => (h1 (2 * n) ![1, 0]).trans
    (by rw [if_pos (even_two_mul n), if_pos rfl])
  have h4 := (h2.comp ho).congr fun n => (h1 (2 * n + 1) ![1, 0]).trans
    (by rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n)), if_neg (by decide)])
  exact one_ne_zero ((tendsto_nhds_unique tendsto_const_nhds h3).trans
    (tendsto_nhds_unique tendsto_const_nhds h4).symm)

end PricedGrammars.ResidueConstantsWitness
