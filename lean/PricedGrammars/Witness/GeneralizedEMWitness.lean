/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Estimation.ShareEMWitnesses
public import PricedGrammars.Witness.CountConditionsTrapWitness
import Mathlib.Tactic.NormNum.RealSqrt
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Estimation.GeneralizedEMRounds
import PricedGrammars.Estimation.PlugInEfficiency
import PricedGrammars.Pricing.DrawnChartSafety

/-!
# Witnesses for checkable and partial rounds of expectation-maximisation in shares

Three labelled witnesses for the generalised rounds of
`PricedGrammars.Estimation.GeneralizedEMRounds`.

* **A damped round fails the check.** On `S → ⟨A,A⟩ | ⟨⟩ | ⟨A⟩`, `A → ⟨⟩ | ⟨⟩` at charges
  `(1, 50, 50; 1, 50)`, with every observation the set of derivations avoiding `⟨A,A⟩` and `b`, the
  second production of `A`, from `m = (1/2, 3/2, 1; 1/2, 3/2)` the damped round `(9/10)m + (1/10)m⁺`
  has a lower expected complete-data fit than `m` itself: the check rejects it. Share mixing is not
  row mixing.
* **A splice of two subcritical laws need not be subcritical.** On `S → ⟨A⟩⟨A⟩ | a`,
  `A → ⟨S⟩ | b`, the laws `(0.9, 0.1; 0.1, 0.9)` and `(0.1, 0.9; 0.9, 0.1)` are proper with mean
  matrices of radius `√0.18`; the splice taking `S`'s row from the first and `A`'s from the second
  is proper with radius `√1.62 ∈ (1.27, 1.28)`, so it is not subcritical and no share vector at
  any positive charge, on either arm, draws it.

* **A closed candidate that no pricing answers to.** On `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`
  (`CountConditionsTrap.refusalSkeleton`), with every observation exactly `S → a`, the guessed
  counts sit on `S → a` alone. The closed share vector `(1, 1; 2, 0)` is positive there, and yet its
  support is not productive and the pricing equation at the vector has no nonnegative solution: the
  candidates of a round need productive support, not only the support of the counts.

## Main definitions

* `GeneralizedEMWitness.spliceSkeleton` — the skeleton `S → ⟨A⟩⟨A⟩ | a`, `A → ⟨S⟩ | b`.
* `GeneralizedEMWitness.spliceFirst`, `GeneralizedEMWitness.spliceSecond`,
  `GeneralizedEMWitness.spliceRows` — the two laws and their splice.

## Main results

* `GeneralizedEMWitness.damped_round_fails_check` — the damped witness round has a strictly lower
  expected complete-data fit than its start, for all data whose observations are the named set.
* `GeneralizedEMWitness.splice_not_subcritical` — the properness, radii, bracket,
  non-subcriticality and the non-pricing clause of the splice witness.
* `GeneralizedEMWitness.closed_candidate_no_pricing` — a closed share vector positive on the
  support of the guessed counts, not gated and with no nonnegative solution of its pricing equation;
  `GeneralizedEMWitness.exists_corpus_terminal` — the one-derivation corpus it is read at.

## Modeling decisions

* The expected complete-data fit is read through its exponential, a product of real powers of the
  re-priced outputs at the posterior counts of the start, as in
  `Skeleton.prod_rpow_lt_of_arm_emLikelihood_lt`; the full skeleton is read (`cut = false`).
* Radii are `Matrix.realRadius` of the mean matrices; `≈ 1.27` is read as the bracket
  `(1.27, 1.28)`.

## Scope

These are labelled witnesses on three fixed skeletons at fixed numbers; nothing general is claimed
here. The damped witness fixes its charges; the splice witness's last clause and the closed
candidate hold at every positive charge on both arms.

## Tags

witness
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace GeneralizedEMWitness

open Skeleton ShareEMWitness

/-- **The damped round fails the check**: on the damped witness, at the charges `(1, 50, 50; 1,
50)`, with every observation the set of derivations avoiding `⟨A,A⟩` and `b`, the damped round
`(9/10)m + (1/10)m⁺` from `m = (1/2, 3/2, 1; 1/2, 3/2)` has a strictly lower expected complete-data
fit than `m`. -/
theorem damped_round_fails_check :
    ∀ d : dampedWitness.ObservationData 0,
      (∀ i, (d.obs i).carrier = {τ | τ.useCount ⟨0, (0 : Fin 3)⟩ = 0 ∧
        τ.useCount ⟨1, (1 : Fin 2)⟩ = 0}) →
      ∏ R, ∏ p : dampedWitness.Production R, (dampedWitness.cutIf false).repricedOutput
          dampedWitnessCharge
          ((9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep) R p ^
        dampedWitness.expectedCountsUnder (d.posteriorMix
          (cond false (dampedWitness.cutRepricedMeasure dampedWitnessCharge dampedWitnessShares 0)
            (dampedWitness.repricedMeasure dampedWitnessCharge dampedWitnessShares 0))) R p <
      ∏ R, ∏ p : dampedWitness.Production R, (dampedWitness.cutIf false).repricedOutput
          dampedWitnessCharge dampedWitnessShares R p ^
        dampedWitness.expectedCountsUnder (d.posteriorMix
          (cond false (dampedWitness.cutRepricedMeasure dampedWitnessCharge dampedWitnessShares 0)
            (dampedWitness.repricedMeasure dampedWitnessCharge dampedWitnessShares 0))) R p := by
  intro d hd
  have hadm := dampedWitness_isAdmissibleGrammar
  obtain ⟨s0, s1, s2, s3, s4⟩ := dampedWitnessShares_apply
  obtain ⟨t0, t1, t2, t3, t4⟩ := dampedWitnessStep_apply
  set mix : dampedWitness.ProdFun :=
    (9 / 10 : ℝ) • dampedWitnessShares + (1 / 10 : ℝ) • dampedWitnessStep with hmixdef
  have u0 : mix 0 (0 : Fin 3) = 9 / 20 := by
    rw [show mix 0 (0 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (0 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (0 : Fin 3) from rfl, s0, t0]; norm_num
  have u1 : mix 0 (1 : Fin 3) = 27 / 20 + 171 / 910 := by
    rw [show mix 0 (1 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (1 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (1 : Fin 3) from rfl, s1, t1]; norm_num
  have u2 : mix 0 (2 : Fin 3) = 9 / 10 + 102 / 910 := by
    rw [show mix 0 (2 : Fin 3) = 9 / 10 * dampedWitnessShares 0 (2 : Fin 3) +
      1 / 10 * dampedWitnessStep 0 (2 : Fin 3) from rfl, s2, t2]; norm_num
  have u3 : mix 1 (0 : Fin 2) = 13 / 20 := by
    rw [show mix 1 (0 : Fin 2) = 9 / 10 * dampedWitnessShares 1 (0 : Fin 2) +
      1 / 10 * dampedWitnessStep 1 (0 : Fin 2) from rfl, s3, t3]; norm_num
  have u4 : mix 1 (1 : Fin 2) = 27 / 20 := by
    rw [show mix 1 (1 : Fin 2) = 9 / 10 * dampedWitnessShares 1 (1 : Fin 2) +
      1 / 10 * dampedWitnessStep 1 (1 : Fin 2) from rfl, s4, t4]; norm_num
  have hm := dampedWitnessShares_isShareVector
  have hmix : dampedWitness.IsShareVector mix :=
    dampedWitness_isShareVector (by rw [u0]; norm_num) (by rw [u1]; norm_num)
      (by rw [u2]; norm_num) (by rw [u3]; norm_num) (by rw [u4]; norm_num)
      (by rw [u0, u1, u2]; norm_num) (by rw [u3, u4]; norm_num)
  have hgate : (dampedWitness.cutIf false).IsGatedClosedShare mix :=
    IsGatedClosedShare.of_pos (dampedWitness.cutIf_productive false hadm.productive)
      hmix.1 hmix.2
  have hfed : dampedWitness.IsFed dampedWitnessCharge d dampedWitnessShares :=
    dampedWitness.isFed_arm_of_isShareVector hadm false d hm
  obtain ⟨-, hfit, -, hfitmix, -⟩ := damped_round d hd dampedWitnessShares
  refine prod_rpow_lt_of_arm_emLikelihood_lt hadm false d hfed hgate ?_
  change dampedWitness.emLikelihood dampedWitnessCharge d mix <
    dampedWitness.emLikelihood dampedWitnessCharge d dampedWitnessShares
  rw [hfit, hfitmix]
  norm_num

/-- **Witness skeleton** `S → ⟨A⟩⟨A⟩ | a`, `A → ⟨S⟩ | b` on `Fin 2` (`S = 0`, `A = 1`): at each
rule production `true` is the reference production (`⟨A⟩⟨A⟩` at `S`, `⟨S⟩` at `A`) and `false`
the terminal one. -/
def spliceSkeleton : Skeleton (Fin 2) where
  Production _ := Bool
  eFin _ := inferInstance
  nonempty _ := inferInstance
  mult R p S := if p then (if R = 0 ∧ S = 1 then 2 else if R = 1 ∧ S = 0 then 1 else 0) else 0
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The law `(0.9, 0.1; 0.1, 0.9)` on `spliceSkeleton` (rows of `S` then `A`, the reference
production first). -/
noncomputable def spliceFirst : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) (9 / 10) (1 / 10)
    else cond (show Bool from p) (1 / 10) (9 / 10)

/-- The law `(0.1, 0.9; 0.9, 0.1)` on `spliceSkeleton`. -/
noncomputable def spliceSecond : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then cond (show Bool from p) (1 / 10) (9 / 10)
    else cond (show Bool from p) (9 / 10) (1 / 10)

/-- The splice of the two laws: `S`'s row from `spliceFirst`, `A`'s from `spliceSecond`. -/
noncomputable def spliceRows : spliceSkeleton.ProdFun :=
  fun R p => if R = 0 then spliceFirst R p else spliceSecond R p

/-- The mean matrix of a row assignment on `spliceSkeleton`: zero diagonal, `2·Q(S → ⟨A⟩⟨A⟩)`
from `S` to `A`, and `Q(A → ⟨S⟩)` from `A` to `S`. -/
theorem meanMatrix_spliceSkeleton (Q : spliceSkeleton.ProdFun) :
    spliceSkeleton.meanMatrix Q 0 0 = 0 ∧ spliceSkeleton.meanMatrix Q 1 1 = 0 ∧
      spliceSkeleton.meanMatrix Q 0 1 = Q 0 true * 2 ∧
      spliceSkeleton.meanMatrix Q 1 0 = Q 1 true * 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [meanMatrix_apply]
    exact (Fintype.sum_bool _).trans (by simp [spliceSkeleton])

/-- A row assignment on `spliceSkeleton` given by two nonnegative rows summing to one is a proper
law. -/
theorem isProperLaw_spliceSkeleton {Q : spliceSkeleton.ProdFun}
    (h0 : ∀ R (p : spliceSkeleton.Production R), 0 ≤ Q R p)
    (h1 : ∀ R : Fin 2, Q R true + Q R false = 1) : spliceSkeleton.IsProperLaw Q :=
  ⟨h0, fun R => (Fintype.sum_bool (Q R)).trans (h1 R)⟩

/-- The splice skeleton is admissible at every positive charge. -/
theorem spliceSkeleton_isAdmissibleGrammar {γ : spliceSkeleton.ProdFun}
    (hγ : spliceSkeleton.IsPositiveCharge γ) : spliceSkeleton.IsAdmissibleGrammar 0 γ where
  preconditioned R := by
    fin_cases R
    · exact CountFlow.UsedReaches.refl
    · exact CountFlow.UsedReaches.step CountFlow.UsedReaches.refl true trivial (by decide)
  productive R := by
    fin_cases R
    · exact IsProductive.step (R := 0) false fun S h => absurd rfl h
    · exact IsProductive.step (R := 1) false fun S h => absurd rfl h
  activeCharge := hγ.isActiveCharge 0

/-- **A splice of two subcritical laws need not be subcritical.** On `S → ⟨A⟩⟨A⟩ | a`,
`A → ⟨S⟩ | b`, the laws `(0.9, 0.1; 0.1, 0.9)` and `(0.1, 0.9; 0.9, 0.1)` are proper and
subcritical with mean-matrix radius `√0.18`; their splice is proper with radius
`√1.62 ∈ (1.27, 1.28)`, not subcritical, and drawn by no share vector at any positive charge on
either arm. -/
theorem splice_not_subcritical :
    spliceSkeleton.IsProperLaw spliceFirst ∧
    spliceSkeleton.IsProperLaw spliceSecond ∧
    spliceSkeleton.IsProperLaw spliceRows ∧
    spliceSkeleton.IsSubcriticalLaw spliceFirst ∧
    spliceSkeleton.IsSubcriticalLaw spliceSecond ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceFirst) = Real.sqrt (18 / 100) ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceSecond) = Real.sqrt (18 / 100) ∧
    Matrix.realRadius (spliceSkeleton.meanMatrix spliceRows) = Real.sqrt (162 / 100) ∧
    (1.27 : ℝ) < Real.sqrt (162 / 100) ∧ Real.sqrt (162 / 100) < 1.28 ∧
    ¬ spliceSkeleton.IsSubcriticalLaw spliceRows ∧
    ∀ (cut : Bool) (γ m : spliceSkeleton.ProdFun), spliceSkeleton.IsPositiveCharge γ →
      spliceSkeleton.IsShareVector m → spliceSkeleton.drawnChart cut γ m ≠ spliceRows := by
  have hP1 : spliceSkeleton.IsProperLaw spliceFirst :=
    isProperLaw_spliceSkeleton (fun R p => by
      fin_cases R <;> cases (show Bool from p) <;> norm_num [spliceFirst])
      fun R => by fin_cases R <;> norm_num [spliceFirst]
  have hP2 : spliceSkeleton.IsProperLaw spliceSecond :=
    isProperLaw_spliceSkeleton (fun R p => by
      fin_cases R <;> cases (show Bool from p) <;> norm_num [spliceSecond])
      fun R => by fin_cases R <;> norm_num [spliceSecond]
  have hP3 : spliceSkeleton.IsProperLaw spliceRows :=
    isProperLaw_spliceSkeleton (fun R p => by
      fin_cases R <;> cases (show Bool from p) <;> norm_num [spliceRows, spliceFirst, spliceSecond])
      fun R => by fin_cases R <;> norm_num [spliceRows, spliceFirst, spliceSecond]
  have hrad : ∀ Q : spliceSkeleton.ProdFun, 0 < Q 0 true → 0 < Q 1 true →
      Matrix.realRadius (spliceSkeleton.meanMatrix Q) = Real.sqrt (Q 0 true * 2 * (Q 1 true * 1))
      := by
    intro Q h0 h1
    obtain ⟨a, b, c, e⟩ := meanMatrix_spliceSkeleton Q
    rw [Matrix.realRadius_antidiag _ a b (by rw [c]; positivity) (by rw [e]; positivity), c, e]
  have r1 : Matrix.realRadius (spliceSkeleton.meanMatrix spliceFirst) = Real.sqrt (18 / 100) := by
    rw [hrad _ (by norm_num [spliceFirst]) (by norm_num [spliceFirst])]
    norm_num [spliceFirst]
  have r2 : Matrix.realRadius (spliceSkeleton.meanMatrix spliceSecond) = Real.sqrt (18 / 100) := by
    rw [hrad _ (by norm_num [spliceSecond]) (by norm_num [spliceSecond])]
    norm_num [spliceSecond]
  have r3 : Matrix.realRadius (spliceSkeleton.meanMatrix spliceRows) = Real.sqrt (162 / 100) := by
    rw [hrad _ (by norm_num [spliceRows, spliceFirst])
      (by norm_num [spliceRows, spliceSecond])]
    norm_num [spliceRows, spliceFirst, spliceSecond]
  have hlt : Real.sqrt (18 / 100) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hlo : (1.27 : ℝ) < Real.sqrt (162 / 100) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt (162 / 100) < 1.28 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnot : ¬ spliceSkeleton.IsSubcriticalLaw spliceRows := by
    intro h
    have h' := (Matrix.realRadius_lt_one_iff _).2 h
    rw [r3] at h'
    linarith
  refine ⟨hP1, hP2, hP3, (Matrix.realRadius_lt_one_iff _).1 (r1 ▸ hlt),
    (Matrix.realRadius_lt_one_iff _).1 (r2 ▸ hlt), r1, r2, r3, hlo, hhi, hnot, ?_⟩
  intro cut γ m hγ hm heq
  exact hnot (heq ▸ (drawnChart_safe (spliceSkeleton_isAdmissibleGrammar hγ) cut hm).2.2)

/-! ### A closed candidate that no pricing answers to -/

open CountConditionsTrap in
/-- The one-node derivation `S → a` as a corpus of `S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`: its total count is
one use of `S → a`. -/
theorem exists_corpus_terminal : ∃ c : refusalSkeleton.Corpus 0, ∃ _ : 0 < c.size,
    c.count = fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0 := by
  let leaf : refusalSkeleton.Derivation 0 := .node (false : Bool) fun _ k => k.elim0
  refine ⟨Corpus.unweighted ![leaf], Nat.one_pos, funext fun R => funext fun p => ?_⟩
  have h : leaf.uses = {(⟨0, (false : Bool)⟩ : Σ R, refusalSkeleton.Production R)} :=
    (Derivation.uses_node (G := refusalSkeleton) _ _).trans
      (congrArg (Multiset.cons _) (Finset.sum_eq_zero fun k _ => k.2.elim0))
  refine (count_unweighted_single leaf R p).trans ?_
  unfold Derivation.useCount
  rw [h]
  split_ifs with hq
  · obtain ⟨rfl, hp⟩ := hq
    obtain rfl : p = (false : Bool) := hp
    exact congrArg Nat.cast (@Multiset.count_singleton_self _ (_) _) |>.trans Nat.cast_one
  · refine congrArg Nat.cast ((@Multiset.count_eq_zero _ (_) _ _).2 fun hm => hq ?_)
      |>.trans Nat.cast_zero
    obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 (Multiset.mem_singleton.1 hm)
    exact ⟨rfl, eq_of_heq hp⟩

open CountConditionsTrap in
/-- **A closed share vector may contain the support of the guessed counts and have no pricing.** On
`S → ⟨A⟩ | a`, `A → b⟨A⟩ | c`, for the exact observations of any corpus whose production counts are
`1` on `S → a` and `0` elsewhere, on either arm and at every positive charge: under every fed share
vector `m` the posterior expected counts are positive at `S → a` only. The closed share vector
`(1, 1; 2, 0)` is positive there; but its support keeps `A` on the production `b⟨A⟩` alone, so it is
not gated, and the pricing equation at it has no nonnegative solution at all: at `A` it reads
`x = γ(b⟨A⟩) + x`. -/
theorem closed_candidate_no_pricing (c : refusalSkeleton.Corpus 0) (hc : 0 < c.size)
    (hcount : c.count = fun R p => if R = 0 ∧ (show Bool from p) = false then 1 else 0) :
    refusalSkeleton.IsClosedShare
        (fun R p => if R = 0 then 1 else if (show Bool from p) = true then 2 else 0) ∧
    ∀ (cut : Bool) (γ : refusalSkeleton.ProdFun), refusalSkeleton.IsPositiveCharge γ →
      (∀ m : refusalSkeleton.ProdFun,
        (if cut then refusalSkeleton.IsCutFed γ (ObservationData.ofCorpus c hc) m
          else refusalSkeleton.IsFed γ (ObservationData.ofCorpus c hc) m) →
        ∀ R (p : refusalSkeleton.Production R),
          0 < refusalSkeleton.expectedCountsUnder ((ObservationData.ofCorpus c hc).posteriorMix
              (cond cut (refusalSkeleton.cutRepricedMeasure γ m 0)
                (refusalSkeleton.repricedMeasure γ m 0))) R p ↔
            R = 0 ∧ (show Bool from p) = false) ∧
      ¬ (refusalSkeleton.cutIf cut).IsGatedClosedShare
          (fun R p => if R = 0 then 1 else if (show Bool from p) = true then 2 else 0) ∧
      ¬ ∃ x : Fin 2 → ℝ, (refusalSkeleton.cutIf cut).IsNonnegFixedPoint γ
          (fun R p => if R = 0 then 1 else if (show Bool from p) = true then 2 else 0) x := by
  have hmult : ∀ cut : Bool, (refusalSkeleton.cutIf cut).mult 1 (true : Bool) 1 = 1 := fun cut => by
    cases cut
    · rfl
    · exact Condensation.cutGraph_mult_of_mem refusalSkeleton _
        (Condensation.mem_component_self refusalSkeleton 1)
  refine ⟨⟨fun R p => ?_, fun R => ?_⟩, fun cut γ hγ => ⟨fun m hm R p => ?_, fun h => ?_, ?_⟩⟩
  · dsimp only
    split_ifs <;> norm_num
  · change ∑ p : Bool, _ = ((Fintype.card Bool : ℕ) : ℝ)
    fin_cases R <;> simp
  · have hadm := refusalSkeleton_isAdmissibleGrammar hγ
    obtain ⟨hgate, hobs⟩ := (refusalSkeleton.isFed_arm_iff cut γ _ m).1 hm
    obtain ⟨hQ, hsub, -, hEq⟩ :=
      refusalSkeleton.exists_rowsMeasure_repricedOutput_eq_derivationMeasure hadm cut hgate
    have hlaw : cond cut (refusalSkeleton.cutRepricedMeasure γ m 0)
        (refusalSkeleton.repricedMeasure γ m 0) = refusalSkeleton.derivationMeasure _ hQ 0 := by
      rw [← hEq]
      cases cut <;> rfl
    have := isProbabilityMeasure_derivationMeasure hQ hsub 0
    rw [hlaw, expectedCountsUnder_posteriorMix_ofCorpus c hc _ fun i => ?_]
    · rw [mul_pos_iff_of_pos_left (inv_pos.2 (c.totalWeight_pos hc)), hcount]
      beta_reduce
      split_ifs with h
      · exact iff_of_true one_pos h
      · exact iff_of_false (lt_irrefl _) h
    · have h := hobs i
      rw [hEq] at h
      exact h.ne'
  · have hno : ∀ R, ((refusalSkeleton.cutIf cut).maskSub ((refusalSkeleton.cutIf cut).supportOf _
        h.share.isKeptSet_supportMask)).IsProductive R → R ≠ 1 := by
      intro R hR
      induction hR with
      | @step R p hp ih =>
        rintro rfl
        obtain ⟨p, hpm⟩ := p
        have hpos := (mem_supportMask _ _ _).1 hpm
        rcases Bool.eq_false_or_eq_true (show Bool from p) with hp' | hp'
        · have hp'' : p = (true : Bool) := hp'
          subst hp''
          exact ih 1 (by change (refusalSkeleton.cutIf cut).mult 1 (true : Bool) 1 ≠ 0
                         rw [hmult]; exact one_ne_zero) rfl
        · have hp'' : p = (false : Bool) := hp'
          subst hp''
          exact absurd hpos (by simp)
    exact hno 1 (h.productive 1) rfl
  · rintro ⟨x, hx0, hx⟩
    have h1 := hx 1
    have hγ1 := hγ 1 (true : Bool)
    have hle : ∀ S, (refusalSkeleton.cutIf cut).mult 1 (true : Bool) S ≤
        refusalSkeleton.mult 1 (true : Bool) S := fun S => refusalSkeleton.cutIf_mult_le cut _ S
    have h0 : (refusalSkeleton.cutIf cut).mult 1 (true : Bool) 0 = 0 :=
      Nat.le_zero.1 ((hle 0).trans_eq (by simp))
    have hc : (refusalSkeleton.cutIf cut).prodCharge γ x (R := 1) (true : Bool) =
        γ 1 (true : Bool) + x 1 := by
      change γ 1 (true : Bool) + ∑ S, ((refusalSkeleton.cutIf cut).mult 1 (true : Bool) S : ℝ) *
        x S = _
      rw [Fin.sum_univ_two, h0, hmult]
      simp
    change ((Fintype.card Bool : ℕ) : ℝ) / (∑ p : Bool,
      (if (1 : Fin 2) = 0 then (1 : ℝ) else if p = true then 2 else 0) *
        ((refusalSkeleton.cutIf cut).prodCharge γ x (R := 1) p)⁻¹) = x 1 at h1
    rw [Fintype.sum_bool] at h1
    simp only [one_ne_zero, if_true, if_false, zero_mul, add_zero, Fintype.card_bool,
      Bool.false_eq_true] at h1
    rw [hc] at h1
    have hpos : 0 < γ 1 (true : Bool) + x 1 := add_pos_of_pos_of_nonneg hγ1 (hx0 1)
    have : ((2 : ℕ) : ℝ) / (2 * (γ 1 (true : Bool) + x 1)⁻¹) = γ 1 (true : Bool) + x 1 := by
      field_simp
      norm_num
    linarith [this.symm.trans h1]

end GeneralizedEMWitness

end PricedGrammars
