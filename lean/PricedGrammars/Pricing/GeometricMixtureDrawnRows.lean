/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ConditionedSkeleton
public import PricedGrammars.Pricing.GeometricMixture
public import PricedGrammars.Pricing.MaskShares
import PricedGrammars.DerivationLaw.Divergence.TwoLawPoweredSystem
import PricedGrammars.Pricing.GeometricMixtureBeyondUnit
import PricedGrammars.Pricing.GeometricMixtureRows

/-!
# The geometric mixture of two priced laws, read from the hypotheses a statement carries

The geometric mixture of two row assignments `P` and `Q` at an order `α` is the law
`μ_α(τ) = P(τ)^α Q(τ)^{1-α} / Z^{(α)}(s)` and its rows `Q_{α}` (`geometricMixtureRows`). Its
readings
— properness and positivity of the rows, that they generate the mixture, its size bound, its share
vector at a charge, its range of orders — are proved elsewhere under the law properties of `P` and
`Q` as separate hypotheses. This file restates them under the hypotheses a statement about priced
laws carries: both rows drawn (`Skeleton.IsDrawnRows`); or `Q` drawn and `P` the
rows of a mask pricing, given as the existence of a kept set passing the gate at the start, a
positive charge and mask shares whose pricing output, extended by zero, `P` equals on the rules the
start reaches in the mask, with `P` proper and subcritical; or `P` either of the two.

## Main results

* `Skeleton.sum_geometricMixtureRows_of_isDrawnRows`,
  `Skeleton.geometricMixtureRows_pos_of_isDrawnRows`,
  `Skeleton.namedRows_geometricMixtureWeights_of_isDrawnRows`,
  `Skeleton.hasSum_geometricMixtureLaw_of_isDrawnRows`,
  `Skeleton.prob_geometricMixtureRows_of_isDrawnRows` — at two priced laws and an order in
  `[0, 1]` the mixture rows are a strictly positive law generating the mixture.
* `Skeleton.lawShares_geometricMixtureRows_one_of_isDrawnRows`,
  `Skeleton.lawShares_geometricMixtureRows_zero_of_isDrawnRows` — the share vectors at the
  ends of the order range.
* `Skeleton.Icc_subset_twoLawPoweredSum_ne_top_of_isDrawnRows`,
  `Skeleton.ordConnected_twoLawPoweredSum_ne_top_of_isDrawnRows` and their forms at a mask
  pricing — the orders with a finite normaliser form an interval containing
  `[0, 1]`.
* The forms at a mask pricing of the mixture readings at an order in `(0, 1]`, of the share
  vector on the support of `P`
  (`Skeleton.geometricMixtureRows_support_lawShares_of_maskPricingRows`,
  `Skeleton.lawShares_restrict_geometricMixtureRows_one_of_maskPricingRows`), and of the
  readings past order one
  (`Skeleton.geometricMixtureRows_support_of_mem_interior_of_maskPricingRows`,
  `Skeleton.geometricMixtureRows_support_of_mem_frontier_of_maskPricingRows`).
* `Skeleton.geom_mean_le_of_drawn_or_mask`,
  `Skeleton.summable_nodeCount_left_of_drawn_or_mask`,
  `Skeleton.summable_nodeCount_right_of_drawn_or_mask`,
  `Skeleton.summable_nodeCount_geometricMixtureLaw_of_drawn_or_mask`,
  `Skeleton.tsum_nodeCount_geometricMixtureLaw_le_of_drawn_or_mask`,
  `Skeleton.isSubcriticalLaw_geometricMixtureRows_of_drawn_or_mask` — the size bound and
  subcriticality of the mixture when `P` is drawn (order in `[0, 1]`) or a mask pricing (order in
  `(0, 1]`).

## Modeling decisions

* **Hypotheses as carried.** The mask-pricing hypothesis is written out as the existence it
  states; `isProperLaw_of_maskPricingRows` and `isSubcriticalLaw_of_maskPricingRows` read the law
  properties of `P` off it. The proper, positive and subcritical properties of drawn rows are read
  off `Skeleton.IsDrawnRows`.
* **Pricing coordinates.** The geometric mixture is a law named by a formula; nothing here installs
  it. Its share vector at a charge is the chart preimage `lawShares`, the coordinate a pricing
  would install.

## Scope

* Each result restates a reading proved elsewhere under the law properties; no new mathematics
  is claimed.
* At a mask pricing the order is restricted to `(0, 1]` where the source readings are (order zero
  would see the productions `P` does not use), and past order one to the restriction along the
  support of `P` at the start.

## Tags

geometric mixture, two-law powered sum, drawn rows, mask pricing, share vector
-/

@[expose] public section

open scoped BigOperators ENNReal Topology

namespace PricedGrammars

namespace Skeleton

open NamedLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The rows of a mask pricing are proper. -/
theorem isProperLaw_of_maskPricingRows {s : V} {P : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) :
    G.IsProperLaw P :=
  Exists.elim hP fun _ h => Exists.elim h.2 fun _ h' => Exists.elim h'.2 fun _ h'' => h''.2.1

/-- The rows of a mask pricing are subcritical. -/
theorem isSubcriticalLaw_of_maskPricingRows {s : V} {P : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) :
    G.IsSubcriticalLaw P :=
  Exists.elim hP fun _ h => Exists.elim h.2 fun _ h' => Exists.elim h'.2 fun _ h'' =>
    h''.2.2.1

/-- At two priced laws and an order in `[0, 1]` every row of the mixture sums to one. -/
theorem sum_geometricMixtureRows_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (R : V) :
    ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 :=
  (isProperLaw_geometricMixtureRows (Skeleton.isProperLaw_of_isDrawnRows hP)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hα).2 R

/-- At two priced laws and an order in `[0, 1]` the mixture rows are strictly positive. -/
theorem geometricMixtureRows_pos_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (R : V)
    (p : G.Production R) :
    0 < geometricMixtureRows G P Q α R p :=
  geometricMixtureRows_pos_of_pos (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows
      hP) (Skeleton.isProperLaw_of_isDrawnRows hQ) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hα R p
    ((Skeleton.isPositiveLaw_of_isDrawnRows hP) R p)

/-- **The named law of the mixture weights is the mixture rows.** At two priced laws and every order
`α`, the named law of the mixture weights `ω_α` on the skeleton is the rows `Q_α`. -/
theorem namedRows_geometricMixtureWeights_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P)
    (hQ : Skeleton.IsDrawnRows G Q) (α : ℝ) :
    G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α :=
  namedRows_geometricMixtureWeights (Skeleton.isProperLaw_of_isDrawnRows hP).1
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α

/-- At two priced laws and an order in `[0, 1]` the geometric mixture is a law. -/
theorem hasSum_geometricMixtureLaw_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : V) :
    HasSum (geometricMixtureLaw G P Q α s) 1 :=
  hasSum_geometricMixtureLaw (Skeleton.isProperLaw_of_isDrawnRows hP).1
    (Skeleton.isPositiveLaw_of_isDrawnRows
      hQ)
    (twoLawPoweredSum_pos_of_isDrawnRows hP hQ α s).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (twoLawPoweredSum_le_one_of_isDrawnRows hP hQ hα
        s))

/-- At two priced laws and an order in `[0, 1]` the mixture rows generate the mixture. -/
theorem prob_geometricMixtureRows_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (s : V)
    (τ : G.Derivation s) :
    τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ :=
  prob_geometricMixtureRows (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows
      hP) (Skeleton.isProperLaw_of_isDrawnRows hQ) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) hα s τ

/-- At drawn `P` the mixture at order one has the share vector of `P`. -/
theorem lawShares_geometricMixtureRows_one_of_isDrawnRows
    {P : G.ProdFun} (hP : Skeleton.IsDrawnRows G P) (Q γ : G.ProdFun) :
    G.lawShares γ (geometricMixtureRows G P Q 1) = G.lawShares γ P := by
  rw [geometricMixtureRows_one (Skeleton.isProperLaw_of_isDrawnRows hP)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows
      hP)]

/-- At two priced laws the mixture at order zero has the share vector of `Q`. -/
theorem lawShares_geometricMixtureRows_zero_of_isDrawnRows {P Q : G.ProdFun} (hP
    : Skeleton.IsDrawnRows G P)
    (hQ : Skeleton.IsDrawnRows G Q) (γ : G.ProdFun) :
    G.lawShares γ (geometricMixtureRows G P Q 0) = G.lawShares γ Q := by
  rw [geometricMixtureRows_zero (Skeleton.isPositiveLaw_of_isDrawnRows hP)
      (Skeleton.isProperLaw_of_isDrawnRows hQ) (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
      (Skeleton.isPositiveLaw_of_isDrawnRows hQ)]

/-- **The orders of a finite two-law powered sum contain `[0, 1]`** at two priced laws: from every
rule `s`, the powered sum `Z^{(α)}(s)` of the two laws is finite at every order `α` in `[0, 1]`. -/
theorem Icc_subset_twoLawPoweredSum_ne_top_of_isDrawnRows {P Q : G.ProdFun}
    (hP : Skeleton.IsDrawnRows G P) (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    Set.Icc (0 : ℝ) 1 ⊆ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  Icc_subset_twoLawPoweredSum_ne_top (Skeleton.isProperLaw_of_isDrawnRows hP)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- **The orders of a finite two-law powered sum form an interval** at two priced laws: from every
rule `s`, the set of orders `α` at which the powered sum `Z^{(α)}(s)` of the two laws is finite is
order-connected. -/
theorem ordConnected_twoLawPoweredSum_ne_top_of_isDrawnRows {P Q : G.ProdFun} (hP
    : Skeleton.IsDrawnRows G P)
    (hQ : Skeleton.IsDrawnRows G Q) (s : V) :
    Set.OrdConnected {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  ordConnected_twoLawPoweredSum_ne_top (Skeleton.isProperLaw_of_isDrawnRows hP)
      (Skeleton.isSubcriticalLaw_of_isDrawnRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- At a mask pricing `P` and drawn `Q` the two-law powered sum is positive at every order. -/
theorem twoLawPoweredSum_pos_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) (α : ℝ) (R : V) :
    0 < G.twoLawPoweredSum P Q α R :=
  twoLawPoweredSum_pos_of_isDrawnRows_right (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ α R

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` the two-law powered sum is at most
one. -/
theorem twoLawPoweredSum_le_one_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (R : V) :
    G.twoLawPoweredSum P Q α R ≤ 1 :=
  twoLawPoweredSum_le_one_of_isDrawnRows_right (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ (Set.Ioc_subset_Icc_self hα) R

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` every row of the mixture sums to
one. -/
theorem sum_geometricMixtureRows_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (R : V) :
    ∑ p : G.Production R, geometricMixtureRows G P Q α R p = 1 :=
  (isProperLaw_geometricMixtureRows (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
        (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (Set.Ioc_subset_Icc_self hα)).2 R

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` the mixture rows are positive where
`P` is. -/
theorem geometricMixtureRows_pos_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (R : V)
    (p : G.Production R) (hp : 0 < P R p) :
    0 < geometricMixtureRows G P Q α R p :=
  geometricMixtureRows_pos_of_pos (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
        (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (Set.Ioc_subset_Icc_self hα) R p hp

theorem namedRows_geometricMixtureWeights_of_maskPricingRows {s : V} {P Q :
    G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) (α : ℝ) :
    G.namedRows (geometricMixtureWeights G P Q α) = geometricMixtureRows G P Q α :=
  namedRows_geometricMixtureWeights (isProperLaw_of_maskPricingRows hP).1
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) α

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` the geometric mixture is a law. -/
theorem hasSum_geometricMixtureLaw_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    HasSum (geometricMixtureLaw G P Q α s) 1 :=
  hasSum_geometricMixtureLaw (isProperLaw_of_maskPricingRows hP).1
    (Skeleton.isPositiveLaw_of_isDrawnRows
      hQ)
    (twoLawPoweredSum_pos_of_maskPricingRows hP hQ α s).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (twoLawPoweredSum_le_one_of_maskPricingRows hP hQ
        hα s))

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` the mixture rows generate the
mixture. -/
theorem prob_geometricMixtureRows_of_maskPricingRows {s : V} {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (τ : G.Derivation s) :
    τ.prob (geometricMixtureRows G P Q α) = geometricMixtureLaw G P Q α s τ :=
  prob_geometricMixtureRows (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
        (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) (Set.Ioc_subset_Icc_self hα) s τ

/-- At a mask pricing `P`, drawn `Q` and an order in `(0, 1]` the mixture restricted to the support
of `P` has exactly one share vector at every positive charge of the support skeleton. -/
theorem geometricMixtureRows_support_lawShares_of_maskPricingRows {s : V} {P Q :
    G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    {γ : ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).ProdFun}
    (hγ : ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).IsPositiveCharge
      γ) :
    ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).IsShareVector
        (((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).lawShares γ
          ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q α)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask))) ∧
      ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).chart γ
          (((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).lawShares γ
            ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q α)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask))) =
        (G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q α)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask) ∧
      ∀ m : ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).ProdFun,
        ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).IsShareVector m →
        ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).chart γ m =
          (G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q α)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask) →
        m = ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).lawShares γ
          ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q α)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask)) :=
  geometricMixtureRows_support_lawShares s (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ (Set.Ioc_subset_Icc_self hα) hγ

/-- At a mask pricing `P` the mixture at order one, restricted to the support of `P`, has the share
vector of `P`. -/
theorem lawShares_restrict_geometricMixtureRows_one_of_maskPricingRows {s : V} {P : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (Q : G.ProdFun)
    (γ : ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).ProdFun) :
    ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).lawShares γ
        ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P (geometricMixtureRows G P Q 1)
            (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask)) =
      ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).precondition s).lawShares γ
        ((G.maskSub (isProperLaw_of_maskPricingRows hP).support).restrictProdFun s
          (G.supportRestrict P P (isProperLaw_of_maskPricingRows hP).isKeptSet_supportMask)) := by
  rw [geometricMixtureRows_one (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP)]

theorem Icc_subset_twoLawPoweredSum_ne_top_of_maskPricingRows {s : V} {P Q :
    G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) :
    Set.Icc (0 : ℝ) 1 ⊆ {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  Icc_subset_twoLawPoweredSum_ne_top (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) (Skeleton.isProperLaw_of_isDrawnRows hQ)
        (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ)
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

theorem ordConnected_twoLawPoweredSum_ne_top_of_maskPricingRows {s : V} {P Q :
    G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q) :
    Set.OrdConnected {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤} :=
  ordConnected_twoLawPoweredSum_ne_top (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) (Skeleton.isPositiveLaw_of_isDrawnRows hQ) s

/-- At a mask pricing `P`, drawn `Q` and an order past one interior to the orders with a finite
normaliser, the mixture rows are proper on the rules `s` reaches through the productions `P`
uses and generate the mixture, and read on the restriction along the support of `P` at `s` they
are a subcritical law with exactly one share vector at every positive charge there. -/
theorem geometricMixtureRows_support_of_mem_interior_of_maskPricingRows {s : V}
    {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q)
    {α : ℝ} (hα : α ∈ interior {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤}) (h1 : 1 < α) :
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
      0 < G.twoLawPoweredSum P Q α R ∧ G.twoLawPoweredSum P Q α R ≠ ⊤) ∧
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
      ∑ p : G.Production R, G.geometricMixtureRows P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < G.geometricMixtureRows P Q α R p) ∧
    G.namedRows (G.geometricMixtureWeights P Q α) = G.geometricMixtureRows P Q α ∧
    HasSum (G.geometricMixtureLaw P Q α s) 1 ∧
    (∀ τ : G.Derivation s,
      τ.prob (G.geometricMixtureRows P Q α) = G.geometricMixtureLaw P Q α s τ) ∧
    (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP)
          (isSubcriticalLaw_of_maskPricingRows hP) s)).IsSubcriticalLaw
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
        (G.geometricMixtureRows P Q α)) ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP)
          (isSubcriticalLaw_of_maskPricingRows hP) s)).IsPositiveCharge
        γ →
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).IsShareVector
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (G.geometricMixtureRows P Q α))) ∧
      (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).chart γ
        ((G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (G.geometricMixtureRows P Q α))) =
        G.keptProdFun (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
          (G.geometricMixtureRows P Q α) ∧
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).IsShareVector
          m →
        (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).chart
            γ m =
          G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (G.geometricMixtureRows P Q α) →
        m = (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).lawShares γ
          (G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (G.geometricMixtureRows P Q α)) :=
  geometricMixtureRows_support_of_mem_interior s (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ hα h1

/-- At a mask pricing `P`, drawn `Q` and a finite order on the frontier of the orders with a
finite normaliser, the mixture rows read on the restriction along the support of `P` at `s` are
critical and are no pricing output there. -/
theorem geometricMixtureRows_support_of_mem_frontier_of_maskPricingRows {s : V}
    {P Q : G.ProdFun}
    (hP : ∃ A : G.KeptSet,
      (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
      ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
      ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
        G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
        ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p)
    (hQ : Skeleton.IsDrawnRows G Q)
    {α : ℝ} (hαf : α ∈ frontier {α : ℝ | G.twoLawPoweredSum P Q α s ≠ ⊤})
    (hαs : G.twoLawPoweredSum P Q α s ≠ ⊤) :
    (∀ R ∈ G.keptReachSet (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s),
      ∑ p : G.Production R, G.geometricMixtureRows P Q α R p = 1 ∧
      ∀ p : G.Production R, 0 < P R p → 0 < G.geometricMixtureRows P Q α R p) ∧
    Matrix.realRadius ((G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP)
          (isSubcriticalLaw_of_maskPricingRows hP) s)).meanMatrix
      (G.keptProdFun (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
        (G.geometricMixtureRows P Q α))) = 1 ∧
    ∀ γ : (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).ProdFun,
      (G.restrictToKept (G.supportMask P) s
        (isMaskProductive_supportMask_of_isSubcriticalLaw
          (isProperLaw_of_maskPricingRows hP)
          (isSubcriticalLaw_of_maskPricingRows hP) s)).IsPositiveCharge
        γ →
      ∀ m : (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).ProdFun,
        (G.restrictToKept (G.supportMask P) s
          (isMaskProductive_supportMask_of_isSubcriticalLaw
            (isProperLaw_of_maskPricingRows hP)
            (isSubcriticalLaw_of_maskPricingRows hP) s)).IsShareVector
          m →
        (G.restrictToKept (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)).chart
            γ m ≠
          G.keptProdFun (G.supportMask P) s
            (isMaskProductive_supportMask_of_isSubcriticalLaw
              (isProperLaw_of_maskPricingRows hP) (isSubcriticalLaw_of_maskPricingRows hP) s)
            (G.geometricMixtureRows P Q α) :=
  geometricMixtureRows_support_of_mem_frontier s (isProperLaw_of_maskPricingRows hP)
    (isSubcriticalLaw_of_maskPricingRows hP) hQ hαf hαs

/-- Rows that are drawn, taken with an order `α` in `[0, 1]`, or the rows of a mask pricing, with
`α` in `(0, 1]`, are proper and subcritical, and `α` lies in `[0, 1]`. -/
theorem lawData_of_drawn_or_mask {s : V} {P : G.ProdFun} {α : ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1)) :
    G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧ α ∈ Set.Icc (0 : ℝ) 1 :=
  hPα.elim
    (fun h => ⟨Skeleton.isProperLaw_of_isDrawnRows h.1, Skeleton.isSubcriticalLaw_of_isDrawnRows
    h.1, h.2⟩)
    fun h => ⟨isProperLaw_of_maskPricingRows h.1, isSubcriticalLaw_of_maskPricingRows h.1,
      Set.Ioc_subset_Icc_self h.2⟩

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`): The
weighted geometric mean of the two likelihoods is at most their weighted arithmetic
mean. -/
theorem geom_mean_le_of_drawn_or_mask {s : V} {P Q : G.ProdFun} {α : ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    ∀ τ : G.Derivation s,
      τ.prob P ^ α * τ.prob Q ^ (1 - α) ≤ α * τ.prob P + (1 - α) * τ.prob Q :=
  (geometricMixtureLaw_size_bound (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2 s).1

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`): The
expected size under `P` is finite. -/
theorem summable_nodeCount_left_of_drawn_or_mask {s : V} {P Q : G.ProdFun} {α :
    ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    Summable (fun τ : G.Derivation s => τ.prob P * (DerivationLaw.nodeCount τ : ℝ)) :=
  (geometricMixtureLaw_size_bound (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2 s).2.1

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`): The
expected size under `Q` is finite. -/
theorem summable_nodeCount_right_of_drawn_or_mask {s : V} {P Q : G.ProdFun} {α :
    ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    Summable (fun τ : G.Derivation s => τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) :=
  (geometricMixtureLaw_size_bound (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2 s).2.2.1

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`): The
expected size under the geometric mixture is finite. -/
theorem summable_nodeCount_geometricMixtureLaw_of_drawn_or_mask {s : V} {P Q :
    G.ProdFun} {α : ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    Summable (fun τ : G.Derivation s =>
      geometricMixtureLaw G P Q α s τ * (DerivationLaw.nodeCount τ : ℝ)) :=
  (geometricMixtureLaw_size_bound (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2 s).2.2.2.1

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`): The
expected size under the geometric mixture is at most the weighted expected sizes under
`P` and `Q` over the normaliser. -/
theorem tsum_nodeCount_geometricMixtureLaw_le_of_drawn_or_mask {s : V} {P Q :
    G.ProdFun} {α : ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    ∑' τ : G.Derivation s,
        geometricMixtureLaw G P Q α s τ * (DerivationLaw.nodeCount τ : ℝ) ≤
      (α * ∑' τ : G.Derivation s, τ.prob P * (DerivationLaw.nodeCount τ : ℝ) +
        (1 - α) * ∑' τ : G.Derivation s, τ.prob Q * (DerivationLaw.nodeCount τ : ℝ)) /
        (G.twoLawPoweredSum P Q α s).toReal :=
  (geometricMixtureLaw_size_bound (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2 s).2.2.2.2

/-- At drawn `Q` and `P` drawn (order in `[0, 1]`) or a mask pricing (order in `(0, 1]`), the
mixture rows are subcritical. -/
theorem isSubcriticalLaw_geometricMixtureRows_of_drawn_or_mask {s : V} {P Q :
    G.ProdFun} {α : ℝ}
    (hPα : (Skeleton.IsDrawnRows G P ∧ α ∈ Set.Icc (0 : ℝ) 1) ∨
      ((∃ A : G.KeptSet,
        (∀ R, (G.maskSub A).Reach s R → (G.maskSub A).IsProductive R) ∧
        ∃ γ : G.ProdFun, G.IsPositiveCharge γ ∧
        ∃ m' : ∀ R, (G.maskSub A).Production R → ℝ, G.IsMaskShare A m' ∧
          G.IsProperLaw P ∧ G.IsSubcriticalLaw P ∧
          ∀ R ∈ (G.maskSub A).reachSet s, ∀ p : G.Production R, P R p = G.maskLaw γ A m' R p) ∧
        α ∈ Set.Ioc (0 : ℝ) 1))
    (hQ : Skeleton.IsDrawnRows G Q) :
    G.IsSubcriticalLaw (geometricMixtureRows G P Q α) :=
  isSubcriticalLaw_geometricMixtureRows (lawData_of_drawn_or_mask hPα).1
    (lawData_of_drawn_or_mask hPα).2.1 (Skeleton.isProperLaw_of_isDrawnRows hQ)
    (Skeleton.isSubcriticalLaw_of_isDrawnRows hQ) (Skeleton.isPositiveLaw_of_isDrawnRows hQ)
    (lawData_of_drawn_or_mask hPα).2.2

end Skeleton

end PricedGrammars
