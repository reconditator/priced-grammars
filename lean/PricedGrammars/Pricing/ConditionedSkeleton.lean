/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedKeptLaw
public import PricedGrammars.Pricing.ConditionedSupportRestriction
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ConditionedKeptTransport
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The conditioned skeleton

Given a proper law `Q` on a skeleton and a start `s` that finishes with positive
probability (`q_s > 0`), the conditioned skeleton at `s` is the restriction along the support of
`Q` at `s` (`restrictToKept (supportMask Q) s`): the rules the start reaches along productions of
positive extinction-dual value `Q̂(p|R) > 0`, each with those productions
(`restrictToKept_supportMask_data`); its rows are the conditioned rows `keptConditionedRows`, which
are the extinction-dual rows there (`keptConditionedRows_supportMask_eq_extinctionDualRows`). This
file shows that the conditioned rows form a proper law on it, that every rule of it finishes with
positive probability, and that sums over its derivations are sums over the
derivations of the skeleton under the extinction-dual rows; and, for a nonnegative production
function `f` and a start that derives within its support, that sums over the derivations of the
restriction along the support of `f` are sums over the derivations of the skeleton. Under a
proper subcritical law every rule derives within its support, so there the restriction along the
support is formed at every start.

## Main results

* `Skeleton.extinctionDualRows_nonneg`, `Skeleton.sum_extinctionDualRows` — the
  extinction-dual rows are nonnegative, and sum to one at a rule with `q_R > 0`.
* `Skeleton.extinctionVector_pos_of_reach` — when `q_s > 0`, every rule the start reaches
  along productions of positive extinction-dual value has `q_R > 0`.
* `Skeleton.isProperLaw_precondition_extinctionDualRows` — when `q_s > 0` the conditioned rows
  are a proper law on the conditioned skeleton.
* `Skeleton.tsum_restrictToKept_keptConditionedRows` — when `q_s > 0`, any weight of the size
  times the likelihood sums to the same value over the derivations of the conditioned skeleton
  (under the conditioned rows) and of the skeleton (under the extinction-dual rows).
* `Skeleton.tsum_precondition_supportMask` — for a nonnegative production function `f` on a
  skeleton and a start `s` that derives within the support of `f`, any weight of the
  size times the likelihood sums to the same value over the derivations of the restriction along
  the support of `f` at `s` and of the skeleton; `Skeleton.tsum_prob_precondition_supportMask`
  and `Skeleton.derivationEntropy_precondition_supportMask` do the same for a function of the
  likelihood vanishing at zero and for the entropy.
* `Skeleton.prob_eq_zero_of_not_isMaskProductive_supportMask` — from a start that does not derive
  within the support of `f`, every derivation has likelihood zero under `f`;
  `Skeleton.tsum_eq_zero_of_not_isMaskProductive_supportMask`,
  `Skeleton.tsum_prob_eq_zero_of_not_isMaskProductive_supportMask` and
  `Skeleton.derivationEntropy_eq_zero_of_not_isMaskProductive_supportMask`: there the two sums and
  the entropy are zero, with nothing formed.
* `NamedLaw.isMaskProductive_supportMask_of_isSubcriticalLaw` — on a skeleton, under a
  proper subcritical law every rule derives within the support of the law.
* `Skeleton.extinctionVector_pos_of_mem_reachSet` — every rule of the conditioned skeleton
  finishes with positive probability.

## Modeling decisions

* **The conditioned skeleton is the restriction along the support of `Q`**, formed only under the
  proof that the start derives within the support (from `q_s > 0`,
  `extinctionVector_pos_iff_isMaskProductive`); this file adds no definition.
* **Dropped productions.** A production with `Q(p|R) = 0`, or referencing a rule with `q_S = 0`,
  has `Q̂(p|R) = 0` and is not a production of the conditioned skeleton; a rule with `q_R = 0` is
  not a rule of it.
* **Reach is read on the plain family**: `extinctionVector_pos_of_reach` reads reach along the
  productions of positive extinction-dual value (`CountFlow.UsedReaches`), with no skeleton formed.
* **The rows are an input.** `Q̂` is computed from `Q` by the definition; it is not computed as the
  pricing output of a charge and share vector, and this file reads it without editing it.

## Scope

The conditioned skeleton is formed only at `q_s > 0`; at `q_s = 0` nothing is formed and no claim
is made. The transfer of sums for a general `f` is stated at a start that derives within the
support of `f`, where the restriction along the support is formed; at any other start nothing is
formed, every derivation from it has likelihood zero under `f`
(`prob_eq_zero_of_not_isMaskProductive_supportMask`), and the sums and the entropy the transfer
statements equate are zero there (`tsum_eq_zero_of_not_isMaskProductive_supportMask`,
`tsum_prob_eq_zero_of_not_isMaskProductive_supportMask`,
`derivationEntropy_eq_zero_of_not_isMaskProductive_supportMask`).

## Tags

conditioned law, extinction dual, support mask, preconditioning, derivation correspondence
-/

@[expose] public section

open scoped BigOperators ENNReal
open PricedGrammars.DerivationLaw

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The extinction-dual rows of a proper law on a skeleton are nonnegative. -/
theorem extinctionDualRows_nonneg {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (R : V) (p : G.Production R) : 0 ≤ G.extinctionDualRows Q R p := by
  have hq : ∀ S, 0 ≤ G.extinctionVector Q S := fun S => (extinctionVector_mem_Icc hQ S).1
  rw [extinctionDualRows_apply]
  exact div_nonneg (mul_nonneg (hQ.1 R p) (Finset.prod_nonneg fun S _ => pow_nonneg (hq S) _))
    (hq R)

/-- At a rule that finishes with positive probability the extinction-dual row sums to one. Here `Q`
is proper. -/
theorem sum_extinctionDualRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q) {R : V}
    (hR : 0 < G.extinctionVector Q R) : ∑ p : G.Production R, G.extinctionDualRows Q R p = 1 := by
  simp only [extinctionDualRows_apply, ← Finset.sum_div, ← extinctionVector_eq_sum hQ]
  exact div_self hR.ne'

/-- A production of positive extinction-dual value starts at a rule that finishes with positive
probability. Here the law is proper. -/
theorem extinctionVector_pos_of_extinctionDualRows_pos {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} {p : G.Production R} (hp : 0 < G.extinctionDualRows Q R p) :
    0 < G.extinctionVector Q R := by
  refine lt_of_le_of_ne (extinctionVector_mem_Icc hQ R).1 fun h0 => ?_
  rw [extinctionDualRows_apply, ← h0, div_zero] at hp
  exact lt_irrefl 0 hp

/-- A production of positive extinction-dual value references only rules that finish with positive
probability. Here the law is proper. -/
theorem extinctionVector_pos_of_mult_ne_zero {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {R : V} {p : G.Production R} (hp : 0 < G.extinctionDualRows Q R p) {S :
        V}
    (hS : G.mult R p S ≠ 0) : 0 < G.extinctionVector Q S := by
  refine lt_of_le_of_ne (extinctionVector_mem_Icc hQ S).1 fun h0 => ?_
  have hprod : ∏ T, G.extinctionVector Q T ^ G.mult R p T = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ S) (by rw [← h0, zero_pow hS])
  rw [extinctionDualRows_apply, hprod, mul_zero, zero_div] at hp
  exact lt_irrefl 0 hp

/-- **Every rule reached along the support of the extinction-dual rows from a start that finishes
with positive probability finishes with positive probability.** Here `Q` is proper. -/
theorem extinctionVector_pos_of_reach {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    {s R : V} (hs : 0 < G.extinctionVector Q s)
    (h : CountFlow.UsedReaches G (fun T q => 0 < G.extinctionDualRows Q T q) s R) :
    0 < G.extinctionVector Q R := by
  induction h with
  | refl => exact hs
  | step _ p hp hm _ => exact extinctionVector_pos_of_mult_ne_zero hQ hp hm

/-- **The conditioned law is proper on the conditioned skeleton**: when the start finishes with
positive probability, the conditioned rows on the restriction along the support of `Q` at the start
— at every rule and production of the restriction the extinction-dual rows
(`keptConditionedRows_supportMask_eq_extinctionDualRows`) — are nonnegative and sum to one at every
rule. Here `Q` is a proper law. -/
theorem isProperLaw_precondition_extinctionDualRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s) :
    (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).IsProperLaw
      (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)) :=
  isProperLaw_keptConditionedRows hQ (fun _ p hp => (G.mem_supportMask Q p).1 hp) _

/-- A derivation of a skeleton of nonzero likelihood under a nonnegative production
function `f` applies only kept productive productions of the support of `f`. -/
theorem uses_mem_keptProductiveMask_supportMask {f : G.ProdFun}
    (hf : ∀ R (p : G.Production R), 0 ≤ f R p) {R : V} (τ : G.Derivation R)
    (hpos : τ.prob f ≠ 0) : ∀ u ∈ τ.uses, u.2 ∈ G.keptProductiveMask (G.supportMask f) u.1 := by
  refine (isMaskProductive_and_uses_mem_keptProductiveMask _ τ
    fun u hu => ?_).2
  refine (G.mem_supportMask f u.2).2 (lt_of_le_of_ne (hf _ _) fun h0 => hpos ?_)
  rw [Derivation.prob_eq]
  exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨u, hu, h0.symm⟩)

/-- **From a start that does not derive within the support, every derivation has likelihood
zero**: on a skeleton, under a nonnegative production function `f`, a derivation from a
start `s` that does not derive within the support of `f` has likelihood zero. -/
theorem prob_eq_zero_of_not_isMaskProductive_supportMask {f : G.ProdFun}
    (hf : ∀ R (p : G.Production R), 0 ≤ f R p) {s : V}
    (hs : ¬ G.IsMaskProductive (G.supportMask f) s) (τ : G.Derivation s) : τ.prob f = 0 := by
  by_contra hpos
  refine hs (isMaskProductive_and_uses_mem_keptProductiveMask _ τ
    fun u hu => ?_).1
  exact (G.mem_keptProductiveMask _).1 (uses_mem_keptProductiveMask_supportMask hf τ hpos u hu)
    |>.1

/-- **From a start that does not derive within the support, the weighted sums are zero**: on a
skeleton, under a nonnegative production function `f`, at a start `s` that does not
derive within the support of `f`, any weight of the size times the likelihood sums to zero over the
derivations from `s`. Nothing is formed. -/
theorem tsum_eq_zero_of_not_isMaskProductive_supportMask {f : G.ProdFun}
    (hf : ∀ R (p : G.Production R), 0 ≤ f R p) {s : V}
    (hs : ¬ G.IsMaskProductive (G.supportMask f) s) (φ : ℕ → ℝ≥0∞) :
    ∑' τ : G.Derivation s, φ (nodeCount τ) * ENNReal.ofReal (τ.prob f) = 0 := by
  simp only [prob_eq_zero_of_not_isMaskProductive_supportMask hf hs, ENNReal.ofReal_zero,
    mul_zero, tsum_zero]

/-- **From a start that does not derive within the support, sums of a function of the likelihood
are zero**: on a skeleton, under a nonnegative production function `f`, at a start `s`
that does not derive within the support of `f`, the sum of `F` of the likelihood over the
derivations from `s` is zero, for a real function `F` vanishing at zero. Nothing is formed. -/
theorem tsum_prob_eq_zero_of_not_isMaskProductive_supportMask {f : G.ProdFun}
    (hf : ∀ R (p : G.Production R), 0 ≤ f R p) {s : V}
    (hs : ¬ G.IsMaskProductive (G.supportMask f) s) (F : ℝ → ℝ) (hF : F 0 = 0) :
    ∑' τ : G.Derivation s, F (τ.prob f) = 0 := by
  simp only [prob_eq_zero_of_not_isMaskProductive_supportMask hf hs, hF, tsum_zero]

/-- **From a start that does not derive within the support, the entropy is zero**: on a
skeleton, under a nonnegative production function `f`, at a start `s` that does not
derive within the support of `f`, the entropy of `f` from `s` is zero (every derivation from `s`
has likelihood zero). Nothing is formed. -/
theorem derivationEntropy_eq_zero_of_not_isMaskProductive_supportMask
    {f : G.ProdFun} (hf : ∀ R (p : G.Production R), 0 ≤ f R p) {s : V}
    (hs : ¬ G.IsMaskProductive (G.supportMask f) s) : G.derivationEntropy f s = 0 := by
  rw [derivationEntropy_eq]
  exact tsum_prob_eq_zero_of_not_isMaskProductive_supportMask hf hs _ Real.negMulLog_zero

/-- **Sums over the derivations of the restriction along the support are sums over the derivations
of the skeleton**: for a nonnegative production function `f` on a skeleton and a start
`s` that derives within the support of `f`, any weight of the size times the likelihood under `f`
sums to the same value over the derivations from the start of the restriction along the support of
`f` at `s` and over the derivations of the skeleton from `s` (a derivation through a production
outside the support has likelihood zero). -/
theorem tsum_precondition_supportMask {f : G.ProdFun}
    (hf : ∀ R (p : G.Production R), 0 ≤ f R p) (s : V)
    (hs : G.IsMaskProductive (G.supportMask f) s) (φ : ℕ → ℝ≥0∞) :
    ∑' t : (G.restrictToKept (G.supportMask f) s hs).Derivation
        (G.keptStart (G.supportMask f) s hs),
      φ (nodeCount t) * ENNReal.ofReal (t.prob (G.keptProdFun (G.supportMask f) s hs f)) =
      ∑' τ : G.Derivation s, φ (nodeCount τ) * ENNReal.ofReal (τ.prob f) := by
  classical
  set c := G.restrictToKeptCoarsening (G.supportMask f) s hs with hc
  have hval : ∀ t : (G.restrictToKept (G.supportMask f) s hs).Derivation
      (G.keptStart (G.supportMask f) s hs),
      φ (nodeCount (c.forget _ t)) * ENNReal.ofReal ((c.forget _ t).prob f) =
        φ (nodeCount t) * ENNReal.ofReal (t.prob (G.keptProdFun (G.supportMask f) s hs f)) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c _ t
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine (G.injective_restrictToKeptCoarsening_forget _ s hs
      (G.keptStart (G.supportMask f) s hs)).tsum_eq
    (f := fun τ : G.Derivation s => φ (nodeCount τ) * ENNReal.ofReal (τ.prob f))
    fun (τ : G.Derivation s) hτ => ?_
  have hpos : τ.prob f ≠ 0 := by
    intro h0
    exact hτ (by simp only [h0, ENNReal.ofReal_zero, mul_zero])
  exact G.exists_restrictToKeptCoarsening_forget_eq _ s hs τ ((G.mem_keptReachSet _ hs).2 .refl)
    (uses_mem_keptProductiveMask_supportMask hf τ hpos)

/-- **Sums over the derivations of the conditioned skeleton are sums over the derivations of the
skeleton**: when the start finishes with positive probability, any weight of the size times the
likelihood under the conditioned rows, summed over the derivations from the start of the restriction
along the support of `Q`, is the same weight of the likelihood under the extinction-dual rows summed
over the derivations of `G` from `s` (a derivation through a production of extinction-dual value
zero has likelihood zero). Here `Q` is proper. -/
theorem tsum_restrictToKept_keptConditionedRows {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hs : 0 < G.extinctionVector Q s) (φ : ℕ → ℝ≥0∞) :
    ∑' t : (G.restrictToKept (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)).Derivation
        (G.keptStart (G.supportMask Q) s
          ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs)),
      φ (nodeCount t) * ENNReal.ofReal (t.prob (G.keptConditionedRows Q (G.supportMask Q) s
        ((extinctionVector_pos_iff_isMaskProductive hQ).1 hs))) =
      ∑' τ : G.Derivation s, φ (nodeCount τ) *
        ENNReal.ofReal (τ.prob (G.extinctionDualRows Q)) := by
  classical
  set hs' := (extinctionVector_pos_iff_isMaskProductive hQ).1 hs with hhs'
  set c := G.restrictToKeptCoarsening (G.supportMask Q) s hs' with hc
  have hrows : G.keptConditionedRows Q (G.supportMask Q) s hs' =
      G.keptProdFun (G.supportMask Q) s hs' (G.extinctionDualRows Q) :=
    funext fun R => funext fun p =>
      keptConditionedRows_supportMask_eq_extinctionDualRows hQ hs R p
  rw [hrows]
  have hval : ∀ t : (G.restrictToKept (G.supportMask Q) s hs').Derivation
      (G.keptStart (G.supportMask Q) s hs'),
      φ (nodeCount (c.forget _ t)) * ENNReal.ofReal ((c.forget _ t).prob (G.extinctionDualRows Q))
        = φ (nodeCount t) *
          ENNReal.ofReal (t.prob (G.keptProdFun (G.supportMask Q) s hs' (G.extinctionDualRows Q)))
            := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c _ t
    rw [← Derivation.card_uses, ← Derivation.card_uses, huses, Multiset.card_map,
      Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine (G.injective_restrictToKeptCoarsening_forget _ s hs'
      (G.keptStart (G.supportMask Q) s hs')).tsum_eq
    (f := fun τ : G.Derivation s => φ (nodeCount τ) *
      ENNReal.ofReal (τ.prob (G.extinctionDualRows Q))) fun (τ : G.Derivation s) hτ => ?_
  have hpos : τ.prob (G.extinctionDualRows Q) ≠ 0 := by
    intro h0
    exact hτ (by simp only [h0, ENNReal.ofReal_zero, mul_zero])
  have huse : ∀ u ∈ τ.uses, u.2 ∈ G.keptProductiveMask (G.supportMask Q) u.1 := by
    intro u hu
    refine (extinctionDualRows_pos_iff_mem_keptProductiveMask hQ u.2).1
      (lt_of_le_of_ne (extinctionDualRows_nonneg hQ _ _) fun h0 => hpos ?_)
    rw [Derivation.prob_eq]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨u, hu, h0.symm⟩)
  obtain ⟨τ', hτ'⟩ := G.exists_restrictToKeptCoarsening_forget_eq _ s hs' τ
    ((G.mem_keptReachSet _ hs').2 .refl) huse
  exact ⟨τ', hτ'⟩

open MeasureTheory in
/-- **Sums of a function of the likelihood transfer to the restriction along the support**: for a
nonnegative production function `f` on a skeleton, a start `s` that derives within the
support of `f`, and a real function `F` vanishing at zero, the sum of `F` of the likelihood over the
derivations from the start of the restriction along the support of `f` at `s` is the sum over the
derivations of the skeleton from `s` (a derivation through a production outside the support has
likelihood zero). -/
theorem tsum_prob_precondition_supportMask {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {f : G.ProdFun}
    (hf : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ f R p) (s : V)
    (hs : G.IsMaskProductive (G.supportMask f) s) (F : ℝ → ℝ) (hF : F (0 : ℝ) = (0 : ℝ)) :
    ∑' (t : (G.restrictToKept (G.supportMask f) s hs).Derivation
      (G.keptStart (G.supportMask f) s hs)),
      F (PricedGrammars.Skeleton.Derivation.prob (G.keptProdFun (G.supportMask f) s hs f) t) =
    ∑' (τ : G.Derivation s), F (PricedGrammars.Skeleton.Derivation.prob f τ) := by
  classical
  set c := G.restrictToKeptCoarsening (G.supportMask f) s hs with hc
  have hval : ∀ t : (G.restrictToKept (G.supportMask f) s hs).Derivation
      (G.keptStart (G.supportMask f) s hs),
      F ((c.forget _ t).prob f) = F (t.prob (G.keptProdFun (G.supportMask f) s hs f)) := by
    intro t
    have huses := GrammarCoarsening.Coarsening.uses_forget c _ t
    rw [Derivation.prob_eq, Derivation.prob_eq, huses, Multiset.map_map]
    rfl
  simp only [← hval]
  refine (G.injective_restrictToKeptCoarsening_forget _ s hs
      (G.keptStart (G.supportMask f) s hs)).tsum_eq
    (f := fun τ : G.Derivation s => F (τ.prob f)) fun (τ : G.Derivation s) hτ => ?_
  have hpos : τ.prob f ≠ 0 := by
    intro h0
    exact hτ (by simp only [h0, hF])
  exact G.exists_restrictToKeptCoarsening_forget_eq _ s hs τ ((G.mem_keptReachSet _ hs).2 .refl)
    (uses_mem_keptProductiveMask_supportMask hf τ hpos)

open MeasureTheory in
/-- **The entropy is unchanged on the restriction along the support**: for a nonnegative production
function `f` on a skeleton and a start `s` that derives within the support of `f`, the entropy of
`f` read on the restriction along the support of `f` at `s`, from its start, is the entropy of `f`
from `s`. -/
theorem derivationEntropy_precondition_supportMask {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {f : G.ProdFun}
    (hf : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ f R p) (s : V)
    (hs : G.IsMaskProductive (G.supportMask f) s) :
    (G.restrictToKept (G.supportMask f) s hs).derivationEntropy
        (G.keptProdFun (G.supportMask f) s hs f) (G.keptStart (G.supportMask f) s hs) =
      G.derivationEntropy f s := by
  rw [derivationEntropy_eq, derivationEntropy_eq]
  exact tsum_prob_precondition_supportMask hf s hs _ Real.negMulLog_zero

open MeasureTheory Matrix in
/-- Every rule of the conditioned skeleton (the restriction along the support of `Q` at a start that
finishes with positive probability) finishes with positive probability. Here `Q` is proper. -/
theorem extinctionVector_pos_of_mem_reachSet {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) {s : V} (hq0 : (0 : ℝ) < G.extinctionVector Q s)
    (R : {R : V // R ∈ G.keptReachSet (G.supportMask Q) s
      ((extinctionVector_pos_iff_isMaskProductive hQ).1 hq0)}) :
    (0 : ℝ) < G.extinctionVector Q (↑R : V) :=
  (extinctionVector_pos_iff_isMaskProductive hQ).2
    (G.isMaskProductive_of_mem_keptReachSet _ _ R.2)

end Skeleton

namespace NamedLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **Under a proper subcritical law every rule derives within its support**: a derivation of
positive likelihood exists from every rule (the likelihoods sum to one), and it applies only
productions of the support. -/
theorem isMaskProductive_supportMask_of_isSubcriticalLaw [DecidableEq V]
    {P : G.ProdFun} (hPp : G.IsProperLaw P) (hPs : G.IsSubcriticalLaw P) (R : V) :
    G.IsMaskProductive (G.supportMask P) R := by
  by_contra hng
  have h1 := Skeleton.tsum_ofReal_prob_eq_one hPp hPs R
  simp only [Skeleton.prob_eq_zero_of_not_isMaskProductive_supportMask hPp.1 hng,
    ENNReal.ofReal_zero, tsum_zero] at h1
  exact zero_ne_one h1

end NamedLaw

end PricedGrammars
