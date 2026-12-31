/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.GrammarProductCharge
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.ChargedOperator.ChargedLfpComap
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Skeleton.SkeletonIsoInverse
import PricedGrammars.StructureChange.BisimulationMergeTransport
import PricedGrammars.StructureChange.MaskOrphanRecord

/-!
# The sum charge of a product of two grammars, and the self-product at the sum charge

A pair production of the product of two grammars along a synchronisation carries both of its
factors' productions. Given a charge on each factor, the product is charged the sum of the two:
a pair production `(p₁, p₂)` costs `γ₁(p₁) + γ₂(p₂)`. This charge is read from the two factors'
charges alone, whatever family produced them, and needs no production data of the product.

The sum of two positive charges is positive, so the product is priced under any pair of positive
charges on its factors. At the step charges of the factors the sum charge is the step charge of
the product, whose surcharge is `1 + cost(p₁) + cost(p₂)`. The accumulated sum charge of a
derivation of the product is the sum of the accumulated charges of its two projections.

Along the identity synchronisation the product of an admissible grammar with itself is the
grammar up to renaming (rule `R ↦ (R, R)`, production `p ↦ (p, p)`), and charged with the sum
charge of a charge `γ` with itself each matched production carries `2γ`. Since scaling the charge
by a positive constant scales the solved charges and leaves the chart unchanged, the
self-product prices exactly as the grammar at every share vector: its from-zero solves
are twice the grammar's, read across the renaming, its chart is the grammar's production by
production, and the share vectors of the two correspond exactly.

## Main definitions

* `Synchronization.sumCharge` — the sum charge `γ₁(p₁) + γ₂(p₂)` on the product.

## Main results

### The sum charge on a product

* `Synchronization.isPositiveCharge_sumCharge` — the sum of two positive charges is positive.
* `Synchronization.sumCharge_stepCharge` — at the factors' step charges the sum charge is the
  product's step charge.
* `Synchronization.derivCharge_sumCharge` — on an unrefused product, the accumulated sum charge
  of a derivation from any rule is the sum of its projections' accumulated charges; it holds for
  every pair of production functions on the factors, positive or not.

### The self-product

* `Synchronization.sumCharge_diag` — along the identity synchronisation, for a
  productive grammar preconditioned at its start, the self-product's sum charge `γ + γ` at the
  self pair of a production is twice its charge.
* `Synchronization.diagProductIso_vmap_start`, `Synchronization.isShareVector_comp_diagProductIso`,
  `Synchronization.chargedLfp_sumCharge_diagProductIso`,
  `Synchronization.chart_sumCharge_diagProductIso`,
  `Synchronization.exists_isShareVector_comp_diagProductIso_eq` — for a productive grammar
  preconditioned at its start, at an arbitrary charge `γ` (not only the step charge), along the
  renaming `Synchronization.diagProductIso`: the start goes to the start pair; every share vector
  of the self-product pulls back to a share vector of the grammar; at the pull-back the
  self-product's from-zero solves at the sum charge are twice the grammar's and its
  chart is the grammar's; and every share vector of the grammar is such a pull-back. Proved by
  rescaling the charge by two (`Synchronization.diagHalfCostSkeletonIso`).

## Modeling decisions

* **The product's own object.** The sum charge is a production function on
  `Synchronization.product`, the productive part of the raw product reachable from the start
  pair, formed only when the product is not refused (the hypothesis `hr`); a production of it is
  a pair production `(p₁, p₂)`, read as `e.1.1.1` and `e.1.1.2`. The self-product is never
  refused for a productive grammar (`Synchronization.diag_not_isProductRefused`).
* **Any two charges.** The two factor charges are arbitrary production functions; the definition
  asks nothing of them, and positivity is a separate theorem. They may come from different
  families, and neither is required to be a step charge.
* **The projections.** The accumulated-charge identity reads the two projections
  `Synchronization.fstCoarsening` and `Synchronization.sndCoarsening`.
* **The renaming.** The isomorphism of the self-product with the grammar is
  `Synchronization.diagProductIso` (of `GrammarProductCharge`); share vectors and charges are
  compared by reading them along it, `fun R p => m (e.vmap R) (e.emap R p)`.
* **The surcharge field across the renaming.** The self-product's surcharge is `1 + 2 cost(p)`,
  so the renaming is not an isomorphism of skeletons with their surcharges. Share vectors do not
  read the surcharge, so the share-vector transfer uses a copy of the self-product whose
  surcharge is rewritten to `(cost - 1) / 2`, which is the grammar's surcharge across the
  renaming.
* **The solved charges** are the from-zero solve `chargedLfp`; "prices as" is the
  chart.

## Scope

* The product's surcharge field is unchanged: it still reads `1 + cost(p₁) + cost(p₂)`, and a
  family that charges a production from its surcharge still sees that data. This module
  defines the sum charge beside it and proves that the two agree at the step charges; it does not
  claim that any family's charge on the product equals the sum charge (on the self-product, such
  a family may read the surcharge `1 + 2 cost(p)`).
* Beyond positivity of the charge, the pricing at the sum charge is described only for the
  self-product; nothing is claimed about the solved charges or the chart of a product of two
  different grammars at the sum charge.
* The self-product results assume that `G` is productive and preconditioned at its start, which the
  renaming needs; the charge `γ` is arbitrary.
-/

@[expose] public section
section SumChargeOnProduct

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

namespace Skeleton

namespace Synchronization

section SumCharge

variable {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  {G₁ : Skeleton V₁} {G₂ : Skeleton V₂} (sy : Synchronization G₁ G₂)
  (s₁ : V₁) (s₂ : V₂) (hr : ¬ sy.IsProductRefused s₁ s₂)

/-- **The sum charge of a product**: a pair production `(p₁, p₂)` of an unrefused product is charged
`γ₁(p₁) + γ₂(p₂)`, the sum of its two productions' charges under the factors' charges. -/
def sumCharge (γ₁ : G₁.ProdFun) (γ₂ : G₂.ProdFun) : (sy.product s₁ s₂ hr).ProdFun :=
  fun x e => γ₁ x.1.1 e.1.1 + γ₂ x.1.2 e.1.2

/-- Unfolding the sum charge on an unrefused product: a pair production is charged the sum of its
two productions' charges. -/
@[simp]
theorem sumCharge_apply (γ₁ : G₁.ProdFun) (γ₂ : G₂.ProdFun) (x : sy.ProductRule s₁ s₂ hr)
    (e : (sy.product s₁ s₂ hr).Production x) :
    sy.sumCharge s₁ s₂ hr γ₁ γ₂ x e = γ₁ x.1.1 e.1.1 + γ₂ x.1.2 e.1.2 :=
  rfl

/-- **The sum of two positive charges is a positive charge on the product.** Here the product is
unrefused. -/
theorem isPositiveCharge_sumCharge {γ₁ : G₁.ProdFun} {γ₂ : G₂.ProdFun}
    (h₁ : G₁.IsPositiveCharge γ₁) (h₂ : G₂.IsPositiveCharge γ₂) :
    (sy.product s₁ s₂ hr).IsPositiveCharge (sy.sumCharge s₁ s₂ hr γ₁ γ₂) :=
  fun _ _ => add_pos (h₁ _ _) (h₂ _ _)

/-- **At the step charges the sum charge is the step charge**: summing the factors' step charges
gives the step charge of the product, whose surcharge is `1 + cost(p₁) + cost(p₂)`. Here the product
is unrefused. -/
theorem sumCharge_stepCharge :
    sy.sumCharge s₁ s₂ hr G₁.stepCharge G₂.stepCharge = (sy.product s₁ s₂ hr).stepCharge :=
  funext fun x => funext fun e => (sy.stepCharge_pairGraph x.1 e.1).symm

/-- **The accumulated sum charge splits over the projections**: on an unrefused product, a
derivation of the product from any rule accumulates, under the sum charge of `γ₁` and `γ₂`, the
accumulated charge of its first projection under `γ₁` plus that of its second projection under
`γ₂`. -/
theorem derivCharge_sumCharge (γ₁ : G₁.ProdFun) (γ₂ : G₂.ProdFun) {x : sy.ProductRule s₁ s₂ hr}
    (τ : (sy.product s₁ s₂ hr).Derivation x) :
    BlockLift.derivCharge (sy.sumCharge s₁ s₂ hr γ₁ γ₂) τ =
      BlockLift.derivCharge γ₁ ((sy.fstCoarsening s₁ s₂ hr).forget x τ) +
        BlockLift.derivCharge γ₂ ((sy.sndCoarsening s₁ s₂ hr).forget x τ) := by
  rw [Coarsening.derivCharge_forget, Coarsening.derivCharge_forget, ← BlockLift.derivCharge_add]
  rfl

end SumCharge

section Diag

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **The self-product is charged twice**: along the identity synchronisation, for a
productive grammar preconditioned at `s`, the sum charge of `γ` with itself at the self pair of a
production is twice the production's charge. -/
theorem sumCharge_diag (s : V) (hprod : G.Productive)
    (hpre : G.IsPreconditioned s) (γ : G.ProdFun) (R : V) (p : G.Production R) :
    (Synchronization.diag G).sumCharge s s (diag_not_isProductRefused G hprod s) γ γ
        ((diagProductIso G s hprod hpre).vmap R)
        ((diagProductIso G s hprod hpre).emap R p) = 2 * γ R p := by
  change γ R p + γ R p = 2 * γ R p
  ring

end Diag

end Synchronization

end Skeleton

end PricedGrammars

end SumChargeOnProduct

section SelfProductPricing

namespace PricedGrammars

namespace Skeleton

namespace Synchronization

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V) (s : V)
  (hprod : G.Productive) (hpre : G.IsPreconditioned s)

/-- **The renaming of the self-product sends the start to the start pair.** Here the grammar is
productive and preconditioned at the start. -/
theorem diagProductIso_vmap_start :
    (diagProductIso G s hprod hpre).vmap s =
      (Synchronization.diag G).productStart s s (diag_not_isProductRefused G hprod s) :=
  rfl

/-- The self-product with the cost `(c₁ + c₂)/2` at a pair of productions of costs `c₁` and `c₂`:
the cost that the renaming onto the grammar carries to the grammar's own cost. Here the grammar is
productive. -/
noncomputable abbrev diagHalfCostProduct :
    Skeleton ((Synchronization.diag G).ProductRule s s (diag_not_isProductRefused G hprod s)) :=
  { (Synchronization.diag G).product s s (diag_not_isProductRefused G hprod s) with
    cost := fun x q => (((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).cost x q - 1) / 2
    cost_nonneg := fun x q => by
      have h₁ := G.cost_nonneg x.1.1 q.1.1
      have h₂ := G.cost_nonneg x.1.2 q.1.2
      change 0 ≤ (1 + G.cost x.1.1 q.1.1 + G.cost x.1.2 q.1.2 - 1) / 2
      exact div_nonneg (by linarith) two_pos.le }

/-- The renaming of the self-product, as a skeleton isomorphism from the grammar to the self-product
at the halved cost. Here the grammar is productive and preconditioned at the start. -/
noncomputable def diagHalfCostSkeletonIso :
    G.SkeletonIso (diagHalfCostProduct G s hprod) s
      ((Synchronization.diag G).productStart s s (diag_not_isProductRefused G hprod s)) :=
  ⟨(diagProductIso G s hprod hpre).vmap, rfl, (diagProductIso G s hprod hpre).emap,
    (diagProductIso G s hprod hpre).mult_eq, fun R p => by
      change (1 + G.cost R p + G.cost R p - 1) / 2 = G.cost R p
      ring⟩

/-- Read along the renaming, the sum charge of a charge `γ` with itself is `2 • γ`. Here the grammar
is productive and preconditioned at the start. -/
theorem sumCharge_diagProductIso_eq_smul (γ : G.ProdFun) :
    (fun u q => (Synchronization.diag G).sumCharge s s (diag_not_isProductRefused G hprod s) γ γ
        ((diagProductIso G s hprod hpre).vmap u)
        ((diagProductIso G s hprod hpre).emap u q)) = (2 : ℝ) • γ :=
  funext fun u => funext fun q => sumCharge_diag G s hprod hpre γ u q

/-- **A share vector of the self-product pulls back to a share vector of the grammar.** Here the
grammar is productive and preconditioned at the start. -/
theorem isShareVector_comp_diagProductIso {m : ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).ProdFun}
    (hm : ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).IsShareVector m) :
    G.IsShareVector (fun R p => m ((diagProductIso G s hprod hpre).vmap R)
      ((diagProductIso G s hprod hpre).emap R p)) :=
  (diagHalfCostSkeletonIso G s hprod hpre).isShareVector_comp (m := m) hm

/-- **The self-product's from-zero solves at the sum charge of a charge `γ` with itself are twice
the grammar's at `γ`**, at the pull-back of any production function of the self-product. Here the
grammar is productive and preconditioned at the start. -/
theorem chargedLfp_sumCharge_diagProductIso (γ : G.ProdFun)
    (m : ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).ProdFun) (R : V) :
    ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).chargedLfp
        ((Synchronization.diag G).sumCharge s s (diag_not_isProductRefused G hprod s) γ γ) m
        ((diagProductIso G s hprod hpre).vmap R) =
      2 * G.chargedLfp γ (fun R p => m ((diagProductIso G s hprod hpre).vmap R)
        ((diagProductIso G s hprod hpre).emap R p)) R := by
  set e := diagProductIso G s hprod hpre
  rw [← chargedLfp_comap e.vmap.injective e.mult_eq (fun _ _ T _ => e.vmap.surjective T),
    sumCharge_diagProductIso_eq_smul G s hprod hpre,
    ChargeRescale.chargedLfp_smul G _ _ two_pos.le]
  rfl

/-- **The self-product's chart at the sum charge of a charge `γ` with itself is the grammar's at
`γ`**, at the pull-back of any production function of the self-product. Here the grammar is
productive and preconditioned at the start. -/
theorem chart_sumCharge_diagProductIso (γ : G.ProdFun)
    (m : ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).ProdFun) (R : V) (p : G.Production R) :
    ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).chart
        ((Synchronization.diag G).sumCharge s s (diag_not_isProductRefused G hprod s) γ γ) m
        ((diagProductIso G s hprod hpre).vmap R)
        ((diagProductIso G s hprod hpre).emap R p) =
      G.chart γ (fun R p => m ((diagProductIso G s hprod hpre).vmap R)
        ((diagProductIso G s hprod hpre).emap R p)) R p := by
  set e := diagProductIso G s hprod hpre
  rw [← chart_comap e.vmap.injective e.mult_eq (fun _ _ T _ => e.vmap.surjective T),
    sumCharge_diagProductIso_eq_smul G s hprod hpre, ChargeRescale.chart_smul G _ _ two_pos]

/-- **Every share vector of the grammar is the pull-back of a share vector of the self-product.**
Here the grammar is productive and preconditioned at the start. -/
theorem exists_isShareVector_comp_diagProductIso_eq {mG : G.ProdFun} (hmG : G.IsShareVector mG) :
    ∃ m : ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).ProdFun,
      ((Synchronization.diag G).product s s
      (diag_not_isProductRefused G hprod s)).IsShareVector m ∧
      (fun R p => m ((diagProductIso G s hprod hpre).vmap R)
        ((diagProductIso G s hprod hpre).emap R p)) = mG := by
  set e := diagProductIso G s hprod hpre
  refine ⟨fun x q => mG (e.vmap.symm x) (e.symmEmap x q),
    (diagHalfCostSkeletonIso G s hprod hpre).symm.isShareVector_comp hmG, ?_⟩
  funext R p
  have key : ∀ (a : V) (h : a = R),
      mG a ((e.emap a).symm (cast (congrArg (fun b => ((Synchronization.diag G).product s s
        (diag_not_isProductRefused G hprod s)).Production (e.vmap b)) h).symm (e.emap R p))) =
        mG R p := by
    rintro a rfl
    simp
  exact key _ (e.vmap.symm_apply_apply R)

end Synchronization

end Skeleton

end PricedGrammars

end SelfProductPricing
