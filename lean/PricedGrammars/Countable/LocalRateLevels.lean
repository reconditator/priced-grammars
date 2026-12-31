/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Countable.LawClasses
import PricedGrammars.Classical.Computability.RefutableProjection
import PricedGrammars.Classical.Computability.RefutableUniversal
import PricedGrammars.Classical.NonnegKernel.ReturnMassAboveOne
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Countable.ComponentLocalExtinction
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Countable.EnumeratedComputablePricing
import PricedGrammars.Countable.EnumeratedTreeTotal
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LocalSurvivalIrreducible
import PricedGrammars.Countable.SupportSkeleton

/-!
# The level of the local rate and of local survival

The local rate at a rule exceeds one exactly when, for some `n`, the expected number of returns to
the rule in `n` generations exceeds one. Where every rule has finitely many productions and the rows
are computable these numbers are differences of consecutive partial sums of an expected charge, so a
machine that computes them in turn finds one above one if there is one. Where a rule may have
infinitely many productions the numbers are approached from below by cutting the rows at a stage,
and the same search finds one above one at some stage: "the local rate exceeds one" is recursively
enumerable. At a law with irreducible mean matrix under which every rule finishes with positive
probability this is local survival.

## Main results

* `EnumeratedPresentation.rePred_one_lt_localRate` — "the local rate at this rule exceeds one" is
  recursively enumerable.
* `EnumeratedPresentation.isPi_one_localRate_le_one`,
  `EnumeratedPresentation.isPi_one_forall_localRate_le_one` — "it is at most one", at one rule and
  at every rule, is `Π⁰₁`.
* `hasLocalSurvival_iff_one_lt_localRate_of_forall_extinctionVector_pos`,
  `localExtinctionProb_singleton_self_eq_one_iff_of_forall_extinctionVector_pos` — local survival
  read through the local rate at laws that finish with positive probability from every rule (the
  first at an irreducible mean matrix).
* `EnumeratedPresentation.rePred_hasLocalSurvival` — at laws that finish with positive probability
  from every rule, with irreducible mean matrix, local survival is recursively enumerable.
* `EnumeratedPresentation.rePred_localExtinctionProb_self_lt_one` — at laws that finish with
  positive probability from every rule, with no irreducibility, "the tree grown from this rule
  returns to it for ever with positive probability" is recursively enumerable.

## Modeling decisions

* **The rule is part of the parameter**, so one machine answers for every rule.
* **Enumerated presentations**: a rule may have infinitely many productions. A computable
  presentation is one of them (`ComputablePresentation.toEnumeratedPresentation`).

## Scope

* Local survival is read through the local rate, so a positive probability of finishing at every
  rule is assumed for it; it holds on productive skeletons at strictly positive laws. Local survival
  at a rule from any rule asks irreducibility besides. Both are needed: without either, local
  survival can be `Π⁰₂`-complete, as `PricedGrammars.Witness.CountableLocalSurvivalLevelWitness`
  shows. That the levels are attained is shown in
  `PricedGrammars.Witness.CountableLocalRateLevelWitness`.

## Tags

countable skeleton, local rate, local survival, recursively enumerable
-/

@[expose] public section

open Encodable ArithmeticalHierarchy
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- With finitely many productions at every rule and finite rows, every power of the mean matrix
has finite row sums. -/
theorem pow_smul_one_ne_top_of_forall_ne_top {V : Type*} {G : CountableSkeleton V}
    (hrow : G.HasFiniteProductions) {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R p, Q R p ≠ ⊤)
    (n : ℕ) (R : V) : (G.meanMatrix Q ^ n • fun _ ↦ (1 : ℝ≥0∞)) R ≠ ⊤ := by
  induction n generalizing R with
  | zero => simp
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul _ n _).2, meanMatrix_smul_apply]
    have := hrow R
    have : Fintype (G.Production R) := Fintype.ofFinite _
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun p _ ↦ ENNReal.mul_ne_top (hQ R p)
      (ENNReal.sum_ne_top.mpr fun S _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ih S))

/-- Local survival is a local rate above one at a law that finishes with positive probability from
every rule, with irreducible mean matrix; productions of probability zero are allowed. -/
theorem hasLocalSurvival_iff_one_lt_localRate_of_forall_extinctionVector_pos {V : Type*}
    {G : CountableSkeleton V} {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hirr : (G.meanMatrix Q.rows).IsIrreducible) (o : V) :
    G.HasLocalSurvival Q.rows o ↔ 1 < G.localRate Q.rows o := by
  have h := hasLocalSurvival_iff_one_lt_localRate (Q.productive_supportSkeleton hq)
    Q.isPositiveLaw_supportLaw (by rw [Q.meanMatrix_supportLaw]; exact hirr) o
  rwa [HasLocalSurvival, Q.localExtinctionProb_supportLaw, localRate, Q.meanMatrix_supportLaw] at h

/-- The tree grown from a rule meets it in only finitely many generations almost surely exactly when
its local rate is at most one, at a law that finishes with positive probability from every rule. -/
theorem localExtinctionProb_singleton_self_eq_one_iff_of_forall_extinctionVector_pos {V : Type*}
    {G : CountableSkeleton V} {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (o : V) : G.localExtinctionProb Q.rows {o} o = 1 ↔ G.localRate Q.rows o ≤ 1 := by
  have h := localExtinctionProb_singleton_self_eq_one_iff (Q.productive_supportSkeleton hq)
    Q.isPositiveLaw_supportLaw o
  rwa [Q.localExtinctionProb_supportLaw, localRate, Q.meanMatrix_supportLaw] at h

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

section Computable

variable (P : ComputablePresentation G)

include P

/-- **A return mass above one is found in finite time**, at computable rows with finite entries, on
a computable presentation: "for some `n`, the `n`-step return mass at this rule times the rule's row
sum exceeds one" is recursively enumerable, jointly in the parameter and the rule. -/
theorem ComputablePresentation.rePred_exists_one_lt_pow_mul_shareScale
    {Q : ∀ a R, (G a).Production R → ℝ≥0∞} (hQ : P.IsComputableRow Q)
    (hQt : ∀ a R p, Q a R p ≠ ⊤) :
    REPred fun x : α × V ↦ ∃ n, 1 < ((G x.1).meanMatrix (Q x.1) ^ n) x.2 x.2 *
      (G x.1).shareScale (Q x.1) x.2 := by
  classical
  let γ : ∀ (x : α × V) R, (G x.1).Production R → ℝ≥0 := fun x R _ ↦
    bif decide (encode R = encode x.2) then 1 else 0
  let P' : ComputablePresentation fun x : α × V ↦ G x.1 := P.comp Computable.fst
  have hQ' : P'.IsComputableRow fun x : α × V ↦ Q x.1 := by
    obtain ⟨c, hc, h⟩ := hQ
    exact ⟨fun x y ↦ c x.1 y, (hc.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂,
      fun x R p ↦ h x.1 R p⟩
  have hγ : P'.IsComputableRow fun x R p ↦ (γ x R p : ℝ≥0∞) := by
    refine ⟨fun x y ↦ bif decide (encode y.1 = encode x.2) then FracCode.ofNat 1 else
      FracCode.ofNat 0, (Computable.cond (Primrec.eq.decide.to_comp.comp
        (Computable.encode.comp (Computable.fst.comp Computable.snd))
        (Computable.encode.comp (Computable.snd.comp Computable.fst))) (Computable.const _)
          (Computable.const _)).to₂, fun x R p ↦ ?_⟩
    simp only [γ]
    cases decide (encode R = encode x.2) <;> simp
  obtain ⟨c, hc, hcv⟩ := P'.exists_computable_expectedCharge_partialSum hγ hQ'
  have hd : ∀ (x : α × V),
      (G x.1).chargePerNode (γ x) (Q x.1) =
        ({x.2} : Set V).indicator ((G x.1).shareScale (Q x.1)) := by
    intro x
    funext R
    rw [chargePerNode_apply]
    simp only [γ]
    rw [ENNReal.tsum_mul_right]
    by_cases h : R = x.2
    · subst h; simp [shareScale]
    · rw [Set.indicator_of_notMem (by simpa using h),
        decide_eq_false (fun h' ↦ h (encode_injective h'))]
      simp
  have hpow : ∀ (x : α × V) k, ((G x.1).meanMatrix (Q x.1) ^ k •
      (({x.2} : Set V).indicator ((G x.1).shareScale (Q x.1)) : V → ℝ≥0∞)) x.2 =
        ((G x.1).meanMatrix (Q x.1) ^ k) x.2 x.2 * (G x.1).shareScale (Q x.1) x.2 := by
    intro x k
    rw [NonnegKernel.smul_apply, tsum_eq_single x.2 fun S hS ↦ by
      rw [Set.indicator_of_notMem (by simpa using hS), mul_zero]]
    simp
  have hfin : ∀ (x : α × V) k, ((G x.1).meanMatrix (Q x.1) ^ k) x.2 x.2 *
      (G x.1).shareScale (Q x.1) x.2 ≠ ⊤ := fun x k ↦ by
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top (pow_smul_one_ne_top_of_forall_ne_top
      (P.hasFiniteProductions x.1) (hQt x.1) k x.2) ?_) ?_
    · rw [NonnegKernel.smul_apply]
      exact (mul_one _).symm.trans_le (ENNReal.le_tsum x.2)
    · have := P.hasFiniteProductions x.1 x.2
      have : Fintype ((G x.1).Production x.2) := Fintype.ofFinite _
      rw [shareScale, tsum_fintype]
      exact ENNReal.sum_ne_top.2 fun p _ ↦ hQt x.1 x.2 p
  have hS : ∀ (x : α × V) n, ENNReal.ofFracCode (c x (n, x.2)) =
      ∑ k ∈ Finset.range n, ((G x.1).meanMatrix (Q x.1) ^ k) x.2 x.2 *
        (G x.1).shareScale (Q x.1) x.2 := fun x n ↦ by
    rw [hcv x n x.2, hd, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hpow x k
  have hf : Computable₂ fun (x : α × V) (n : ℕ) ↦
      FracCode.blt (FracCode.add (c x (n, x.2)) (FracCode.ofNat 1)) (c x (n + 1, x.2)) :=
    (FracCode.primrec₂_blt.to_comp.comp (FracCode.primrec₂_add.to_comp.comp
      (hc.comp Computable.fst (Computable.snd.pair (Computable.snd.comp Computable.fst)))
      (Computable.const _)) (hc.comp Computable.fst ((Computable.succ.comp Computable.snd).pair
        (Computable.snd.comp Computable.fst)))).to₂
  refine (REPred.exists_of_computable₂ hf).of_eq fun x ↦ ?_
  refine exists_congr fun n ↦ ?_
  rw [FracCode.blt_iff, ENNReal.ofFracCode_add, hS, hS, Finset.sum_range_succ,
    ENNReal.ofFracCode_ofNat, Nat.cast_one]
  exact ENNReal.add_lt_add_iff_left (ENNReal.sum_ne_top.2 fun k _ ↦ hfin x k)

end Computable

section Enumerated

variable (E : EnumeratedPresentation G)

include E

/-- **"The local rate at this rule exceeds one" is recursively enumerable** on every enumerated
presentation, at a proper law with computable rows, jointly in the parameter and the rule. -/
theorem EnumeratedPresentation.rePred_one_lt_localRate {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    REPred fun x : α × V ↦ 1 < (G x.1).localRate (Q x.1).rows x.2 := by
  have h := E.cutPresentation.rePred_exists_one_lt_pow_mul_shareScale
    (E.isComputableRow_cutShares hQ) fun q R k ↦ by
      simp only [EnumeratedPresentation.cutShares]
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top
  have h' := isSigma_one_iff.1 ((isSigma_one_iff.2 h).comp
    (f := fun y : (α × V) × ℕ ↦ ((y.1.1, y.2), y.1.2))
    (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst)))
  refine (REPred.exists_of_prod (p := fun (x : α × V) (N : ℕ) ↦ ∃ n,
    1 < ((E.cutSkeleton (x.1, N)).meanMatrix
      (E.cutShares (fun a ↦ (Q a).rows) (x.1, N)) ^ n) x.2 x.2 *
        (E.cutSkeleton (x.1, N)).shareScale (E.cutShares (fun a ↦ (Q a).rows) (x.1, N)) x.2)
    h').of_eq fun x ↦ ?_
  obtain ⟨a, o⟩ := x
  refine Iff.trans ?_ (NonnegKernel.one_lt_convergenceNorm_iff _ o).symm
  rw [exists_comm]
  refine exists_congr fun n ↦ ?_
  have hs : ⨆ N, (E.cutSkeleton (a, N)).shareScale (E.cutShares (fun a ↦ (Q a).rows) (a, N)) o =
      1 := by
    refine Eq.trans ?_ ((Q a).tsum_rows o)
    refine Eq.trans (iSup_congr fun N ↦ ?_)
      (E.shareScale_eq_iSup_keptShares_keptSet (fun a ↦ (Q a).rows) a o).symm
    rw [E.shareScale_keptShares_keptSet (fun a ↦ (Q a).rows) (a, N) o, shareScale, tsum_fintype]
  have hm := E.monotone_keptShares_keptSet (fun a ↦ (Q a).rows) a
  rw [← mul_one (((G a).meanMatrix (Q a).rows ^ n) o o), ← hs,
    ← E.iSup_cutSkeleton_meanMatrix_pow (fun a ↦ (Q a).rows) a n o o,
    ENNReal.iSup_mul_iSup_of_monotone, lt_iSup_iff]
  · intro N N' hN
    simp only [EnumeratedPresentation.cutSkeleton_meanMatrix]
    exact NonnegKernel.pow_le_pow_of_le (fun R S ↦ ENNReal.tsum_le_tsum fun p ↦
      mul_le_mul' (hm.1 hN R p) le_rfl) n o o
  · intro N N' hN
    have h1 : ∀ N, (E.cutSkeleton (a, N)).shareScale (E.cutShares (fun a ↦ (Q a).rows) (a, N)) o =
        (G a).shareScale ((G a).keptShares (Q a).rows (E.keptSet a N)) o := fun N ↦ by
      rw [E.shareScale_keptShares_keptSet (fun a ↦ (Q a).rows) (a, N) o, shareScale, tsum_fintype]
    simp only [h1]
    exact ENNReal.tsum_le_tsum fun p ↦ hm.1 hN o p

/-- **"The local rate at this rule is at most one" is `Π⁰₁`**, jointly in the parameter and the
rule, on an enumerated presentation at proper laws with computable rows. -/
theorem EnumeratedPresentation.isPi_one_localRate_le_one {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 1 fun x : α × V ↦ (G x.1).localRate (Q x.1).rows x.2 ≤ 1 :=
  isPi_one_iff.2 ((E.rePred_one_lt_localRate hQ).of_eq fun _ ↦ not_le.symm)

/-- **"The local rate is at most one at every rule" is `Π⁰₁`** on an enumerated presentation at
proper laws with computable rows. -/
theorem EnumeratedPresentation.isPi_one_forall_localRate_le_one {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows) :
    IsPi 1 fun a ↦ ∀ R, (G a).localRate (Q a).rows R ≤ 1 :=
  (E.isPi_one_localRate_le_one hQ).forall

/-- **Local survival is recursively enumerable** on an enumerated presentation, at proper laws with
computable rows that finish with positive probability from every rule, with irreducible mean matrix.
-/
theorem EnumeratedPresentation.rePred_hasLocalSurvival {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    (hq : ∀ a R, 0 < (G a).extinctionVector (Q a).rows R)
    (hirr : ∀ a, ((G a).meanMatrix (Q a).rows).IsIrreducible) :
    REPred fun x : α × V ↦ (G x.1).HasLocalSurvival (Q x.1).rows x.2 :=
  (E.rePred_one_lt_localRate hQ).of_eq fun x ↦
    (hasLocalSurvival_iff_one_lt_localRate_of_forall_extinctionVector_pos (hq x.1) (hirr x.1)
      x.2).symm

/-- **Survival at a rule read from the rule itself is recursively enumerable** on an enumerated
presentation, at proper laws with computable rows that finish with positive probability from every
rule, with no irreducibility: the probability that the tree grown from the rule meets it in only
finitely many generations is below one. -/
theorem EnumeratedPresentation.rePred_localExtinctionProb_self_lt_one {Q : ∀ a, (G a).ProperLaw}
    (hQ : E.IsComputableRow fun a ↦ (Q a).rows)
    (hq : ∀ a R, 0 < (G a).extinctionVector (Q a).rows R) :
    REPred fun x : α × V ↦ (G x.1).localExtinctionProb (Q x.1).rows {x.2} x.2 < 1 :=
  (E.rePred_one_lt_localRate hQ).of_eq fun x ↦ by
    rw [← not_le,
      ← localExtinctionProb_singleton_self_eq_one_iff_of_forall_extinctionVector_pos (hq x.1),
      (localExtinctionProb_le_one _ _ _).lt_iff_ne]

end Enumerated

end CountableSkeleton

end PricedGrammars
