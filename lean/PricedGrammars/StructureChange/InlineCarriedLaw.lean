/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ShareScaleChart
public import PricedGrammars.StructureChange.ReferenceInlining
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.ChargedOperator.MeanMatrixMulVec
import PricedGrammars.DerivationLaw.BranchingProcess.LawRestriction
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.ExpectedChargeSupersolutions
import PricedGrammars.Pricing.WallAnyApproach

/-!
# Inlining a reference: the carried law is safe on the preconditioned result, and the accumulated
  charge changes by one constant per use

Inlining a rule `X` at a child occurrence of a production `p` of a rule `R` (an `InlineSite`)
replaces `p` by one lifted production `p[i := x]` per production `x` of `X`; its surcharge is
`c_p + c_x` and its reference count `k_p + k_x − 1`. This module proves two things about an
inlining.

First, it carries rows `Q` of `G` to the inlined skeleton (`InlineSite.carriedRows`): the row of
`G` at every production but the lifted ones, and `Q(p | R) · Q(x | X)` on the lifted production
of `x`. The carried rows of a proper, positive, subcritical law are proper, positive and
subcritical, both on the inlined skeleton and on its preconditioning at a start. For a pricing of
an admissible grammar the rows read on the preconditioned result
(`InlineSite.preconditionedRows`) are therefore the pricing of exactly one share vector at every
positive charge.

Second, under a data-charge family — one family whose charge on every skeleton is
`φ (surcharge, reference count)` for one function `φ` — a derivation and its image under the tree
map `InlineSite.contract` accumulate charges that differ by one constant per node of the image
applying a lifted production: the node applying `p[i := x]` contributes
`φ (c_p + c_x, k_{p[i := x]}) − φ (c_p, k_p) − φ (c_x, k_x)`.

## Main definitions

* `InlineSite.baseEquiv` — at a rule other than the one holding the reference, the productions of
  `G` and of the inlined skeleton correspond one to one.

## Main results

### The carried law

* `InlineSite.sum_graph_production_of_ne`, `InlineSite.sum_graph_production_rule` — a sum over the
  productions of the inlined skeleton: at a rule other than `R` over the productions of `G`, at `R`
  over the productions other than `p` and the productions of `X`.
* `InlineSite.isProperLaw_carriedRows`, `InlineSite.isPositiveLaw_carriedRows`,
  `InlineSite.isSubcriticalLaw_carriedRows` — the carried rows of a proper (resp. positive, proper
  subcritical) law are proper (resp. positive, subcritical).
* `InlineSite.preconditionedRows_safe` — for `Q` the pricing of an admissible grammar at a share
  vector: the preconditioned result is productive, and the preconditioned rows are a
  proper, positive, subcritical law there.
* `InlineSite.existsUnique_chart_eq_preconditionedRows` — they are the pricing of exactly one
  share vector at every positive charge.

### The dial

* `InlineSite.discountedExpectedCharge_carriedRows_eq_iff` — at a proper law with positive
  probability at the inlined production, a positive charge and a share scale above both radii, the
  discounted expected charge is carried by inlining exactly at share scale one.

### The accumulated charge per use

* `Skeleton.InlineSite.derivCharge_dataCharge_contract` — for every inline site, every cost
  family whose charge on every skeleton is `φ` of the surcharge and the reference count, every rule
  and every complete derivation `τ` of `G`: the accumulated family charge of `contract τ` on the
  inlined skeleton is that of `τ` on `G` plus, for each production `x` of the inlined rule, the
  number of nodes of `contract τ` applying the lifted production of `x` times the constant above.

## Modeling decisions

* **Subcriticality by a certificate.** A nonnegative `x` with `1 + M_Q x ≤ x` certifies `Q`
  (`isSubcriticalLaw_iff_exists_one_add_mulVec_le`); the same `x` certifies the carried rows: a
  lifted node stands for two nodes of `G`, so its row of expected children is the row of `p` less
  the inlined occurrence plus the row of `x`, and the bound at `X` absorbs the difference.
* **Preconditioning by a principal submatrix.** The mean matrix of the rows read on the reachable
  rules is a principal submatrix of the ambient one (`ImportedLaw.meanMatrix_precondition`), whose
  spectral radius does not exceed the ambient one.
* **The carried rows are named, never installed.** A pricing of the result installs the share
  vector the chart returns for them.
* **Data-charge family.** The family is a `CostFamily` together with one `φ : ℝ → ℕ → ℝ` such
  that the family charges every production of every skeleton by `φ` of its surcharge and its
  reference count `∑ S, mult R p S`; this is the hypothesis `hF`, read at `G` and at the inlined
  skeleton.
* **The reference count of a lifted production** is written as the reference count of the lifted
  production itself (`∑ S, ι.graph.mult ι.rule (ι.liftedProduction x) S`), which is `k_p + k_x − 1`
  (`InlineSite.sum_graph_mult_liftedProduction` states it without subtraction).
* **A use** of `p[i := x]` is a node of the image applying the lifted production of `x`, counted by
  `ResidualLedger.prodCount` on the inlined skeleton.

## Scope

* The carried-law part proves the safety triple of the carried rows and the resulting chart
  preimage; productivity of the inlined skeleton is proved with the inlining construction, and the
  safety of a law read on the rules reachable from a start with the support of an external law.
  Nothing about a re-solved base or another family's charge.
* The dial part compares the discounted expected charge as a vector over all rules; at a single rule
  nothing is stated.
* The per-use identity is proved at every inline site, the self-reference case `X = rule`
  included, for every rule and every complete derivation; it reads no admissibility, sign or
  positivity of `φ`. It is a statement about single derivations: nothing about laws or
  expectations of the accumulated charge is claimed.

## Tags

structure change, inlining, carried law, proper, positive, subcritical, certificate, precondition,
accumulated charge, data-charge family, per-use constant

-/

@[expose] public section
section CarriedLawSafety

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

/-! ### Safe laws read on the preconditioned skeleton -/

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-! ### Productivity -/

/-! ### Sums over the productions of the inlined skeleton -/

omit [DecidableEq V] in
/-- A production at a rule other than the rule `rule` of the inline site is not the inlined
production. -/
theorem sigma_ne_of_ne {R : V} (hR : R ≠ ι.rule) (q : G.Production R) :
    (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩ := fun h => hR (Sigma.mk.inj_iff.1 h).1

omit [DecidableEq V] in
/-- A production of the rule `rule` of the inline site other than its production `prod` is not the
inlined production. -/
theorem sigma_ne_of_ne_prod {q : G.Production ι.rule} (hq : q ≠ ι.prod) :
    (⟨ι.rule, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩ := fun h =>
  hq (eq_of_heq (Sigma.mk.inj_iff.1 h).2)

/-- The kept base productions are distinct for distinct productions of `G`. -/
theorem baseProduction_injective {R : V} {q q' : G.Production R}
    (hq : (⟨R, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (hq' : (⟨R, q'⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩)
    (h : ι.baseProduction q hq = ι.baseProduction q' hq') : q = q' :=
  Sum.inl_injective (congrArg Subtype.val h)

/-- The lifted productions are distinct for distinct productions of the inlined rule. -/
theorem liftedProduction_injective : Function.Injective ι.liftedProduction := by
  intro x y h
  have h1 := congrArg Subtype.val h
  have h2 := Sum.inr_injective h1
  exact ι.block_injective (congrArg Subtype.val h2)

/-- A kept base production is never a lifted production. -/
theorem baseProduction_ne_liftedProduction {q : G.Production ι.rule}
    (hq : (⟨ι.rule, q⟩ : Σ R', G.Production R') ≠ ⟨ι.rule, ι.prod⟩) (x : G.Production ι.target) :
    ι.baseProduction q hq ≠ ι.liftedProduction x := fun h =>
  Sum.inl_ne_inr (congrArg Subtype.val h)

/-- **A sum over the productions of the inlined skeleton at a rule other than the rule `rule` of the
inline site** is the sum over the productions of `G` there. -/
theorem sum_graph_production_of_ne {M : Type*} [AddCommMonoid M] {R : V} (hR : R ≠ ι.rule)
    (f : ι.graph.Production R → M) :
    ∑ e, f e = ∑ q : G.Production R, f (ι.baseProduction q (ι.sigma_ne_of_ne hR q)) := by
  refine (Fintype.sum_bijective (fun q : G.Production R => ι.baseProduction q (ι.sigma_ne_of_ne hR
      q))
    ⟨fun q q' h => ι.baseProduction_injective _ _ h, fun e => ?_⟩ _ f fun _ => rfl).symm
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · exact ⟨q, rfl⟩
  · exact absurd (Sigma.mk.inj_iff.1 hx).1 hR

open Classical in
/-- **A sum over the productions of the inlined skeleton at the rule `rule` of the inline site** is
the sum over the productions of `rule` other than the inlined production `prod`, plus the sum over
the lifted productions. -/
theorem sum_graph_production_rule {M : Type*} [AddCommMonoid M] (f : ι.graph.Production ι.rule → M)
    :
    ∑ e, f e = ∑ q : {q : G.Production ι.rule // q ≠ ι.prod},
        f (ι.baseProduction q.1 (ι.sigma_ne_of_ne_prod q.2)) +
      ∑ x : G.Production ι.target, f (ι.liftedProduction x) := by
  let φ : {q : G.Production ι.rule // q ≠ ι.prod} ⊕ G.Production ι.target → ι.graph.Production
      ι.rule :=
    fun u => Sum.elim (fun q => ι.baseProduction q.1 (ι.sigma_ne_of_ne_prod q.2)) ι.liftedProduction
        u
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (q | x) (q' | x') h
      · exact congrArg Sum.inl (Subtype.ext (ι.baseProduction_injective (ι.sigma_ne_of_ne_prod q.2)
          (ι.sigma_ne_of_ne_prod q'.2) h))
      · exact absurd h (ι.baseProduction_ne_liftedProduction (ι.sigma_ne_of_ne_prod q.2) x')
      · exact absurd h.symm (ι.baseProduction_ne_liftedProduction (ι.sigma_ne_of_ne_prod q'.2) x)
      · exact congrArg Sum.inr (ι.liftedProduction_injective h)
    · intro e
      rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
      · exact ⟨Sum.inl ⟨q, fun h => hq (h ▸ rfl)⟩, rfl⟩
      · exact ⟨Sum.inr x, (eq_of_heq (Sigma.mk.inj_iff.1 hx).2).symm⟩
  rw [← Fintype.sum_bijective φ hbij (fun u => f (φ u)) f fun _ => rfl, Fintype.sum_sum_type]
  rfl

omit [DecidableEq V] in
open Classical in
/-- A sum over the productions of the rule `rule` of the inline site other than the inlined
production `prod`, plus the value at `prod`, is the full sum. -/
theorem sum_ne_prod_add {M : Type*} [AddCommMonoid M] (f : G.Production ι.rule → M) :
    ∑ q : {q : G.Production ι.rule // q ≠ ι.prod}, f q.1 + f ι.prod = ∑ q, f q := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ ι.prod)]
  congr 1
  exact (Finset.sum_subtype _ (fun q => by simp [Finset.mem_erase]) f).symm

/-! ### The carried rows of a safe law -/

/-- The carried rows of nonnegative rows are nonnegative. -/
theorem carriedRows_nonneg {Q : G.ProdFun} (hQ : ∀ R (p : G.Production R), 0 ≤ Q R p) (R : V)
    (e : ι.graph.Production R) : 0 ≤ ι.carriedRows Q R e := by
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · exact hQ R q
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    rw [carriedRows_liftedProduction]
    exact mul_nonneg (hQ _ _) (hQ _ _)

/-- **The carried rows of a positive law are positive.** -/
theorem isPositiveLaw_carriedRows {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) :
    ι.graph.IsPositiveLaw (ι.carriedRows Q) := by
  intro R e
  rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
  · exact hQ R q
  · obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hx
    obtain rfl := eq_of_heq h
    rw [carriedRows_liftedProduction]
    exact mul_pos (hQ _ _) (hQ _ _)

/-- **The carried rows of a proper law are proper**: at the rule `rule` of the inline site the mass
of the inlined production `prod` is spread over the lifted productions by the row of the inlined
rule, which sums to one. -/
theorem isProperLaw_carriedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q) :
    ι.graph.IsProperLaw (ι.carriedRows Q) := by
  refine ⟨ι.carriedRows_nonneg hQ.1, fun R => ?_⟩
  by_cases hRr : R = ι.rule
  · subst hRr
    rw [ι.sum_graph_production_rule]
    simp only [carriedRows_baseProduction, carriedRows_liftedProduction]
    rw [← Finset.mul_sum, hQ.2 ι.target, mul_one, ι.sum_ne_prod_add (Q ι.rule)]
    exact hQ.2 _
  · rw [ι.sum_graph_production_of_ne hRr]
    simp only [carriedRows_baseProduction]
    exact hQ.2 R

/-- The references of a lifted production, weighed by a vector `y` on the rules: those of the
inlined production and those of the production `x` of the inlined rule it is lifted from, less the
inlined occurrence. -/
theorem sum_mult_liftedProduction_add (x : G.Production ι.target) (y : V → ℝ) :
    ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S + y ι.target =
      ∑ S, (G.mult ι.rule ι.prod S : ℝ) * y S + ∑ S, (G.mult ι.target x S : ℝ) * y S := by
  have h : ∀ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S +
      (if ι.target = S then y S else 0) =
        (G.mult ι.rule ι.prod S : ℝ) * y S + (G.mult ι.target x S : ℝ) * y S := by
    intro S
    have hS := congrArg (fun n : ℕ => (n : ℝ) * y S) (ι.block_frontierMult x S)
    simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hS
    rw [graph_mult_liftedProduction]
    split_ifs at hS ⊢ with h <;> linarith
  calc ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S + y ι.target
      = ∑ S, ((ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S +
          (if ι.target = S then y S else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    _ = ∑ S, ((G.mult ι.rule ι.prod S : ℝ) * y S + (G.mult ι.target x S : ℝ) * y S) :=
        Finset.sum_congr rfl fun S _ => h S
    _ = _ := Finset.sum_add_distrib

/-- **The carried rows of a proper, subcritical law are subcritical**: a certificate `y ≥ 0`,
`1 + M_Q y ≤ y` of the law satisfies the same bound for the carried rows. -/
theorem isSubcriticalLaw_carriedRows {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hsub : G.IsSubcriticalLaw Q) : ι.graph.IsSubcriticalLaw (ι.carriedRows Q) := by
  obtain ⟨y, hy0, hy⟩ := (G.isSubcriticalLaw_iff_exists_one_add_mulVec_le hQ.1).1 hsub
  have hcert : ∀ R, 1 + (ι.graph.meanMatrix (ι.carriedRows Q)).mulVec y R ≤ y R := by
    intro R
    rw [Skeleton.mulVec_meanMatrix_apply]
    by_cases hRr : R = ι.rule
    · subst hRr
      have hX := hy ι.target
      have hR := hy ι.rule
      rw [Skeleton.mulVec_meanMatrix_apply] at hX hR
      rw [ι.sum_graph_production_rule]
      simp only [carriedRows_baseProduction, carriedRows_liftedProduction,
          graph_mult_baseProduction]
      set rowP := ∑ S, (G.mult ι.rule ι.prod S : ℝ) * y S
      have hlift : ∀ x : G.Production ι.target,
          Q ι.rule ι.prod * Q ι.target x * ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ)
              * y S =
            Q ι.rule ι.prod * (Q ι.target x * (rowP - y ι.target) +
              Q ι.target x * ∑ S, (G.mult ι.target x S : ℝ) * y S) := by
        intro x
        have := ι.sum_mult_liftedProduction_add x y
        rw [show ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S =
          rowP + ∑ S, (G.mult ι.target x S : ℝ) * y S - y ι.target by linarith]
        ring
      rw [Finset.sum_congr rfl fun x _ => hlift x, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_mul, hQ.2 _, one_mul]
      have hsplit :=
        ι.sum_ne_prod_add (fun q => Q ι.rule q * ∑ S, (G.mult ι.rule q S : ℝ) * y S)
      have hp0 : 0 ≤ Q ι.rule ι.prod := hQ.1 _ _
      nlinarith
    · rw [ι.sum_graph_production_of_ne hRr]
      simp only [carriedRows_baseProduction, graph_mult_baseProduction]
      have := hy R
      rwa [Skeleton.mulVec_meanMatrix_apply] at this
  exact (ι.graph.isSubcriticalLaw_iff_exists_one_add_mulVec_le (ι.carriedRows_nonneg hQ.1)).2
    ⟨y, hy0, hcert⟩

/-! ### The preconditioned result -/

/-- **The preconditioned rows of a safe law are safe**: proper, positive and subcritical on the
preconditioned inlined skeleton. -/
theorem preconditionedRows_isSafe (s : V) {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hpos : G.IsPositiveLaw Q) (hsub : G.IsSubcriticalLaw Q) :
    (ι.graph.precondition s).IsProperLaw (ι.preconditionedRows s Q) ∧
      (ι.graph.precondition s).IsPositiveLaw (ι.preconditionedRows s Q) ∧
      (ι.graph.precondition s).IsSubcriticalLaw (ι.preconditionedRows s Q) :=
  ⟨(ι.isProperLaw_carriedRows hQ).restrictProdFun s,
    ι.graph.isPositiveLaw_restrictProdFun s (ι.isPositiveLaw_carriedRows hpos),
    ι.graph.isSubcriticalLaw_restrictProdFun s (ι.carriedRows_nonneg hQ.1)
      (ι.isSubcriticalLaw_carriedRows hQ hsub)⟩

/-- **The carried pricing of an admissible grammar is safe on the preconditioned result**: the
preconditioned inlined skeleton is productive, and the preconditioned rows of the pricing `G.chart γ
m` are proper, positive and subcritical there. Here `m` is a share vector. -/
theorem preconditionedRows_safe {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {m : G.ProdFun} (hm : G.IsShareVector m) :
    (ι.graph.precondition s).Productive ∧
      (ι.graph.precondition s).IsProperLaw (ι.preconditionedRows s (G.chart γ m)) ∧
      (ι.graph.precondition s).IsPositiveLaw (ι.preconditionedRows s (G.chart γ m)) ∧
      (ι.graph.precondition s).IsSubcriticalLaw (ι.preconditionedRows s (G.chart γ m)) := by
  obtain ⟨-, hp⟩ := precondition_isPreconditioned_productive (G := ι.graph) s
    (ι.graph_productive hadm.productive)
  obtain ⟨h1, h2, h3⟩ := ChargedChartBijection.chart_mem hadm.productive
    hadm.charge_pos hm
  exact ⟨hp, ι.preconditionedRows_isSafe s h1 h2 h3⟩

/-- **The carried pricing is the pricing of exactly one share vector** of the preconditioned result,
at every positive charge there. Here `G` is admissible at the start `s` at which the result is
preconditioned, and the pricing carried is that of `G` at a share vector. -/
theorem existsUnique_chart_eq_preconditionedRows {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {m : G.ProdFun} (hm : G.IsShareVector m)
    {γ' : (ι.graph.precondition s).ProdFun} (hγ' : (ι.graph.precondition s).IsPositiveCharge γ') :
    ∃! m' : (ι.graph.precondition s).ProdFun, (ι.graph.precondition s).IsShareVector m' ∧
      (ι.graph.precondition s).chart γ' m' = ι.preconditionedRows s (G.chart γ m) := by
  obtain ⟨hp, h1, h2, h3⟩ := ι.preconditionedRows_safe hadm hm
  exact existsUnique_chart_eq_of_isSubcriticalLaw hp h1 h2 h3 hγ'

/-- At a rule `R` other than the rule holding the inlined reference every production is a kept base
production: the productions of `R` in `G` and in the inlined skeleton correspond. -/
noncomputable def baseEquiv {V : Type} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (ι : G.InlineSite) (R : V) (hR : R ≠ ι.rule) :
    G.Production R ≃ ι.graph.Production R :=
  Equiv.ofBijective (fun q => ι.baseProduction q (ι.sigma_ne_of_ne hR q))
    ⟨fun q q' h => Sum.inl_injective (congrArg Subtype.val h), fun e => by
      rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
      · exact ⟨q, rfl⟩
      · exact absurd (congrArg Sigma.fst hx) hR⟩

end InlineSite

end Skeleton

end PricedGrammars

end CarriedLawSafety

section ChargePerUse

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The accumulated charge of an inlining moves by one constant per use.** Under a cost family
charging every production of every skeleton by `φ` of its surcharge and reference count, the image
of a derivation under the tree map accumulates what the derivation accumulates, plus, for each
production `x` of the inlined rule, the number of nodes applying the lifted production of `x` times
`φ (c_p + c_x, k_{p[i := x]}) − φ (c_p, k_p) − φ (c_x, k_x)`. Here `p` is the inlined production,
`p[i := x]` the lifted production of `x`, `c` a surcharge and `k` a reference count. -/
theorem derivCharge_dataCharge_contract (ι : G.InlineSite) (F : CostFamily V) (φ : ℝ → ℕ → ℝ)
    (hF : ∀ (H : Skeleton V) (R : V) (p : H.Production R),
      F.charge H R p = φ (H.cost R p) (∑ S, H.mult R p S)) :
    ∀ (R : V) (τ : G.Derivation R),
      BlockLift.derivCharge (F.charge ι.graph) (ι.contract τ) =
        BlockLift.derivCharge (F.charge G) τ +
          ∑ x : G.Production ι.target,
            (ResidualLedger.prodCount ι.graph (ι.liftedProduction x) (ι.contract τ) : ℝ) *
              (φ (G.cost ι.rule ι.prod + G.cost ι.target x)
                  (∑ S, ι.graph.mult ι.rule (ι.liftedProduction x) S) -
                φ (G.cost ι.rule ι.prod) (∑ S, G.mult ι.rule ι.prod S) -
                φ (G.cost ι.target x) (∑ S, G.mult ι.target x S)) := by
  classical
  intro R τ
  set δ : G.Production ι.target → ℝ := fun x =>
    φ (G.cost ι.rule ι.prod + G.cost ι.target x) (∑ S, ι.graph.mult ι.rule (ι.liftedProduction x) S)
        -
      φ (G.cost ι.rule ι.prod) (∑ S, G.mult ι.rule ι.prod S) -
      φ (G.cost ι.target x) (∑ S, G.mult ι.target x S) with hδ
  have hpt : ∀ (T : V) (e : ι.graph.Production T), F.charge ι.graph T e =
      ι.inlinedCharge (F.charge G) T e + ∑ x : G.Production ι.target,
        if (⟨T, e⟩ : Σ U : V, ι.graph.Production U) = ⟨ι.rule, ι.liftedProduction x⟩ then δ x else 0
            := by
    intro T e
    rcases ι.production_cases e with ⟨q, hq, rfl⟩ | ⟨x, hx⟩
    · rw [Finset.sum_eq_zero, add_zero, inlinedCharge_baseProduction, hF, hF,
          graph_cost_baseProduction]
      · simp only [graph_mult_baseProduction]
      · intro x _
        rw [if_neg]
        intro h
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
        exact ι.baseProduction_ne_liftedProduction hq x (eq_of_heq h')
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hx
      obtain rfl := eq_of_heq h'
      rw [Finset.sum_eq_single x, if_pos rfl, inlinedCharge_liftedProduction, hF, hF G, hF G,
        graph_cost_liftedProduction, hδ]
      · ring
      · intro y _ hy
        rw [if_neg]
        intro h
        exact hy (ι.liftedProduction_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).symm
      · simp
  rw [BlockLift.derivCharge_eq_sum_prodCount ι.graph (F.charge ι.graph)]
  simp_rw [hpt, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_zero]
  rw [← BlockLift.derivCharge_eq_sum_prodCount, derivCharge_contract, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

end InlineSite

end Skeleton

end PricedGrammars

end ChargePerUse

/-! ### The dial is carried at share scale one only -/

namespace PricedGrammars

namespace Skeleton

namespace InlineSite

variable {V : Type} [Fintype V] [DecidableEq V] {G : Skeleton V} (ι : G.InlineSite)

/-- **The affine system of the inlined skeleton away from the inlined reference**: at a rule other
than the one holding the reference, charge per node plus mean matrix applied to a vector `y` is what
it is in the skeleton. Here the inlined skeleton has the inlined charge of the charge `γ` and the
carried rows of the rows `Q` of the skeleton. -/
theorem system_carriedRows_of_ne (γ Q : G.ProdFun) (y : V → ℝ) {R : V} (hR : R ≠ ι.rule) :
    (ι.graph.chargePerNode (ι.inlinedCharge γ) (ι.carriedRows Q) +
      (ι.graph.meanMatrix (ι.carriedRows Q)).mulVec y) R =
        (G.chargePerNode γ Q + (G.meanMatrix Q).mulVec y) R := by
  rw [Pi.add_apply, mulVec_meanMatrix_apply, Pi.add_apply, mulVec_meanMatrix_apply, chargePerNode,
    ι.sum_graph_production_of_ne hR, ι.sum_graph_production_of_ne hR]
  simp only [carriedRows_baseProduction, inlinedCharge_baseProduction, graph_mult_baseProduction]
  rfl

/-- **The affine system of the inlined skeleton at the inlined reference**: at the rule holding the
reference, charge per node plus mean matrix applied to a vector `y` is what it is in the skeleton
plus the probability of the inlined production times the defect of `y` at the referenced rule. Here
the inlined skeleton has the inlined charge of the charge `γ` and the carried rows of the rows `Q`
of the skeleton, and `Q` sums to one at the referenced rule. -/
theorem system_carriedRows_rule (γ : G.ProdFun) {Q : G.ProdFun} (hQ : ∑ x, Q ι.target x = 1)
    (y : V → ℝ) :
    (ι.graph.chargePerNode (ι.inlinedCharge γ) (ι.carriedRows Q) +
      (ι.graph.meanMatrix (ι.carriedRows Q)).mulVec y) ι.rule =
        (G.chargePerNode γ Q + (G.meanMatrix Q).mulVec y) ι.rule + Q ι.rule ι.prod *
          ((G.chargePerNode γ Q + (G.meanMatrix Q).mulVec y) ι.target - y ι.target) := by
  simp only [Pi.add_apply, mulVec_meanMatrix_apply, chargePerNode]
  rw [ι.sum_graph_production_rule, ι.sum_graph_production_rule]
  simp only [carriedRows_baseProduction, inlinedCharge_baseProduction, graph_mult_baseProduction,
    carriedRows_liftedProduction, inlinedCharge_liftedProduction]
  have h1 := ι.sum_ne_prod_add (fun q => Q ι.rule q * γ ι.rule q)
  have h2 := ι.sum_ne_prod_add (fun q => Q ι.rule q * ∑ S, (G.mult ι.rule q S : ℝ) * y S)
  set rowP := ∑ S, (G.mult ι.rule ι.prod S : ℝ) * y S
  have hlift : ∀ x : G.Production ι.target,
      Q ι.rule ι.prod * Q ι.target x * ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ)
          * y S = Q ι.rule ι.prod * (Q ι.target x * (rowP - y ι.target)) +
        Q ι.rule ι.prod * (Q ι.target x * ∑ S, (G.mult ι.target x S : ℝ) * y S) := fun x => by
    have := ι.sum_mult_liftedProduction_add x y
    rw [show ∑ S, (ι.graph.mult ι.rule (ι.liftedProduction x) S : ℝ) * y S =
      rowP + ∑ S, (G.mult ι.target x S : ℝ) * y S - y ι.target by linarith]
    ring
  have hcharge : ∀ x : G.Production ι.target,
      Q ι.rule ι.prod * Q ι.target x * (γ ι.rule ι.prod + γ ι.target x) =
        Q ι.rule ι.prod * (Q ι.target x * γ ι.rule ι.prod) +
          Q ι.rule ι.prod * (Q ι.target x * γ ι.target x) := fun x => by ring
  simp only [hlift, hcharge, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hQ, one_mul]
  linear_combination h1 + h2

/-- **The discounted expected charge is carried by inlining exactly at share scale one.** Let `Q`
be a proper law with positive probability at the inlined production, `γ` a strictly positive
charge and `s` a share scale above the spectral radii of the mean matrices of `Q` and of the
carried rows. The discounted expected charge of the inlined skeleton at the carried rows and charge
is that of the skeleton at every rule if and only if `s = 1`. -/
theorem discountedExpectedCharge_carriedRows_eq_iff {γ Q : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hQ : G.IsProperLaw Q) (hp : 0 < Q ι.rule ι.prod) {s : ℝ}
    (hs : (G.meanMatrix Q).realRadius < s)
    (hs' : (ι.graph.meanMatrix (ι.carriedRows Q)).realRadius < s) :
    ι.graph.discountedExpectedCharge (ι.inlinedCharge γ) (ι.carriedRows Q) s =
      G.discountedExpectedCharge γ Q s ↔ s = 1 := by
  set y := G.discountedExpectedCharge γ Q s
  have hy : ∀ R, (G.chargePerNode γ Q + (G.meanMatrix Q).mulVec y) R = s * y R := fun R =>
    (congrFun (smul_discountedExpectedCharge γ hQ.1 hs) R).symm
  have hpos : 0 < y ι.target := discountedExpectedCharge_pos hγ hQ hs ι.target
  have hother : ∀ R, R ≠ ι.rule → (ι.graph.chargePerNode (ι.inlinedCharge γ) (ι.carriedRows Q) +
      (ι.graph.meanMatrix (ι.carriedRows Q)).mulVec y) R = s * y R := fun R hR => by
    rw [ι.system_carriedRows_of_ne γ Q y hR, hy]
  have hrule : (ι.graph.chargePerNode (ι.inlinedCharge γ) (ι.carriedRows Q) +
      (ι.graph.meanMatrix (ι.carriedRows Q)).mulVec y) ι.rule =
        s * y ι.rule + Q ι.rule ι.prod * ((s - 1) * y ι.target) := by
    rw [ι.system_carriedRows_rule γ (hQ.2 _), hy, hy]
    ring
  constructor
  · intro h
    have h1 := congrFun (smul_discountedExpectedCharge (ι.inlinedCharge γ)
      (ι.carriedRows_nonneg hQ.1) hs') ι.rule
    rw [h, hrule, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : Q ι.rule ι.prod * ((s - 1) * y ι.target) = 0 := by linarith
    have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hp.ne')).resolve_right hpos.ne'
    linarith
  · rintro rfl
    refine (eq_discountedExpectedCharge_of_smul_eq _ (ι.carriedRows_nonneg hQ.1) hs' ?_).symm
    funext R
    by_cases hR : R = ι.rule
    · subst hR
      rw [hrule, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [hother R hR, Pi.smul_apply, smul_eq_mul]

end InlineSite

end Skeleton

end PricedGrammars
