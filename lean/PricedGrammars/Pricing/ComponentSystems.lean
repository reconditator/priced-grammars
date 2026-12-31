/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.Reachability
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.ResolveChange
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedLfp
import PricedGrammars.Classical.NonnegMatrix.ClassBlockDual
import PricedGrammars.Classical.NonnegMatrix.ClassBlockRoot

/-!
# Component systems, cut pricings, component radii and occupancies

A skeleton is solved one component of its dependency graph at a time: with the values `Γ̄`
of the rules a component references outside itself held fixed, the component carries the
**effective charge** `γ_C(p) = γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S)` and keeps only its references into
itself. The **cut skeleton** `Condensation.cutGraph G` keeps, at every rule, only the references
into the rule's own component; a **cut pricing** is a priced grammar of the cut skeleton, and its
output, read as rows on the full skeleton, is the **drawn** assignment whose mean matrix is read on
`G`. This file names these objects at a general charge and general shares, together with the
bottom-up passes that assemble component solves, the locality predicate of a charge supplied from
what lies strictly below, the part of a complete derivation that stays inside the components (its
**piece**), the re-chart of drawn rows at another charge, and the radius and occupancy of a
principal block of a matrix.

## Main definitions

* `Skeleton.effectiveCharge` — `γ_C(p) = γ(p) + Σ_{S ∉ C} c_p(S)·Γ̄(S)`.
* `Skeleton.componentSkeleton`, `Skeleton.componentSystemChargedLfp`,
  `Skeleton.IsComponentSystemSolution` — the system on a set `C` of rules (the layer
  over the complement of `C`: references leaving `C` priced in at `Γ̄`), its from-zero solve,
  and the predicate that the restriction of `Γ̄` to `C` is a fixed point of it.
* `Skeleton.componentRule` — a rule as a rule of the system on its own component.
* `Skeleton.componentPassStage`, `Skeleton.componentPassChargedLfp` — the pass that
  solves every component's system at the previous stage's state, and its stage `|V|`.
* `Skeleton.ReadsBelow` — a supplier of charges whose value at a rule depends only on the
  data at the rules strictly below it.
* `Skeleton.suppliedPassStage`, `Skeleton.suppliedChargedLfp`,
  `Skeleton.suppliedCharge` — the pass that solves the cut skeleton at the charge supplied
  from the previous stage's state, its stage `|V|`, and the charge supplied there.
* `Skeleton.CutPricing` — a priced grammar of the cut skeleton.
* `Skeleton.CutPricing.drawnRows`, `Skeleton.CutPricing.drawnMean` — its output as
  rows on `G`, and their mean matrix on `G`.
* `Skeleton.CutPricing.rechart`, `Skeleton.CutPricing.rechartChargedLfp`,
  `Skeleton.CutPricing.rechartProdCharge` — the shares at a charge `γ'` on `G` that the
  chart reads off the drawn rows, the from-zero solves on `G` at `(γ', m')`, and the
  production charges at those solves.
* `Skeleton.piece` — a complete derivation of `G` cut at every reference leaving a component,
  as a complete derivation of the cut skeleton.
* `componentOccupancy` — the Neumann solve `Σ_k (M_C)^k·𝟙` of the principal block of a matrix on
  a set `C`. Its companion `Matrix.componentRadius`, the real spectral radius of that block, is
  declared
  in `PricedGrammars.Classical.NonnegMatrix.RealRadius`.

## Main results

Besides the definitional lemmas — unfolding equations of every object, the charge of the system
on `C` read as the effective charge, the stages of both passes at `0` and at the successor, and
the equations of the piece at a production:

* `Skeleton.isComponentSystemSolution_of_isNonnegFixedPoint` — the restriction of a
  nonnegative fixed point of the whole skeleton to a set of rules solves the system on that set.
* `Skeleton.layer_pricingOutput_layerRestrict` — the pricing output of the layer at the
  restricted state is the pricing output of the whole skeleton.
* `Skeleton.mem_component_of_cutGraph_reach` — reaching in the cut skeleton stays in the
  component.

The component radii these read are treated in other modules: a subcritical nonnegative matrix has
every principal block strictly below one (`Matrix.componentRadius_lt_one_of_spectralRadius_lt_one`,
in `PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries`), and the real radius of a
mean matrix is the supremum of its component radii
(`Skeleton.realRadius_meanMatrix_eq_iSup_componentRadius`, in
`PricedGrammars.ChargedOperator.CondensationRadius`).

## Modeling decisions

* **The charge is a separate argument.** The charge and the shares handed to a system or a pass are
  production functions. The system on `C` is the layer over `Cᶜ` (`layerSkeleton`, `layerCharge`,
  `layerShares`), whose cost field is `0` and never read; no charge is stored in a cost field.
* **Systems on sets, not only on components.** `effectiveCharge γ x C` and the system on `C` are
  defined for every finset `C`: references into `C` are kept, every other reference is priced in at
  `x`. At a component `C = Condensation.component G R` the references leaving `C` go exactly to the
  rules
  strictly below `C`, so the effective charge adds the state's values below; that coincidence is a
  fact about components, not part of the definitions. At the rules of `C` the system on `C` is the
  component with its outside references deleted.
* **Rules of the system on `C`** are the subtype `{R // R ∉ Cᶜ}` of the layer; `componentRule G R`
  is `R` as a rule of the system on its own component.
* **Passes without an order.** Both passes are lagged: stage `k + 1` solves every component (or the
  whole cut skeleton) at the state of stage `k`, starting from the zero vector, and the
  assembled result is stage `|V|`. No topological order of the components is chosen; that a stage
  is exact on every rule of condensation rank below it, and hence that the stage `|V|` is the
  reverse-topological pass, is a theorem, not part of the definition. Each solve is the from-zero
  `chargedLfp`, whose JUNK VALUE `0` at unbounded coordinates is inherited.
* **Suppliers read per-rule data.** `ReadsBelow` takes a supplier `((R : V) → X R) → G.ProdFun` for
  any family of per-rule data types `X` (states, rows of shares, rows of production
  charges, or any bundle of them), so it covers every priced-grammar reading. The
  supplied pass instantiates `X R = ℝ`, a state of the cut skeleton: with the shares
  fixed, the priced grammar below a component is a function of that state.
* **A cut pricing carries its fixed point as a proof**, being `PricedGrammar` of the cut skeleton
  (charge positive on every production, shares a share vector, solved charge a nonnegative fixed
  point). The cut skeleton has the productions of `G` (`Production` is `G.Production`), so the
  output is read on
  `G` without a transport.
* **Drawn rows are outputs.** `drawnRows` is the cut pricing's output on the same productions;
  no row is formed from another row. The derivation law on `G` with these rows is the law
  object applied to `drawnRows`; it is not defined here.
* **The re-chart is a reading.** `rechart γ' cp` is the `chartInv γ'` of the drawn
  rows; it is computed from the pricing output and never installed. It inherits `chartInv`'s
  JUNK VALUE `0` where the accumulated charge vanishes and `expectedCharge`'s junk value `0`
  where the series does not converge.
* **The piece is a retyping.** At a production of `R`, a reference to a rule `S` of the component
  of `R` is kept (its index transported by `Fin.cast` along the equal multiplicity), and a
  reference to a rule outside the component does not exist in the cut skeleton (multiplicity `0`,
  eliminated by `Fin.elim0`). So the piece is the set of nodes reached from the root without
  crossing a component boundary, as a complete derivation of the cut skeleton.
* **Radius and occupancy of a block** take a matrix, not a pricing, so they are read at every
  mean matrix: a pricing, a cut pricing, its drawn rows on `G`, or an external law. The block is
  `Matrix.blockOn` (the principal submatrix on `C`, zero-padded). `Matrix.componentRadius`
  is the `Matrix.realRadius` of it: no case split on acyclic components (the block of a mean
  matrix of `G` at an acyclic component is the zero matrix; that its radius is `0` is a theorem).
  `componentOccupancy` is `Matrix.neumannSolve` with the all-ones vector: JUNK VALUE
  `0` at every coordinate whose series does not converge; it is read on the rules of `C` (at a
  rule outside `C` only the zeroth power contributes).

## Scope

Beyond the results listed above, the radius bounds of the file and the definitional lemmas,
nothing here proves that the system on a component is productive, that its effective charge is at
least the charge, that a component solve or either pass returns the fixed point of the whole
skeleton, that the supplied pass is independent of the stage count beyond `|V|`, that a cut
pricing exists, that its drawn rows are proper, strictly positive or subcritical on `G`, that
the mean matrix on `G` is block-triangular with the cut blocks on its diagonal, that the piece
of a derivation is distributed as the derivation law of the cut skeleton, that the re-chart is
a share vector or reproduces the drawn rows, that the component radius is `0` at an acyclic
component, or that the occupancy solves `x = 𝟙 + M_C·x`.

## Tags

component, condensation, effective charge, cut skeleton, cut pricing, piece, re-chart,
component radius, occupancy
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The effective charge and the system on a set of rules -/

/-- **The effective charge** on a set `C` of rules at a state `x`:
`γ_C(p) = γ(p) + Σ_{S ∉ C} c_p(S)·x(S)`, the charge with every reference leaving `C` priced in
at `x`. It is read on the productions of the rules of `C`. -/
noncomputable def effectiveCharge (γ : G.ProdFun) (x : V → ℝ) (C : Finset V) : G.ProdFun :=
  fun R p => γ R p + ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * x S

/-- Unfolding the effective charge. -/
@[simp]
lemma effectiveCharge_apply (γ : G.ProdFun) (x : V → ℝ) (C : Finset V) (R : V) (p : G.Production R)
    :
    G.effectiveCharge γ x C R p = γ R p + ∑ S ∈ Cᶜ, (G.mult R p S : ℝ) * x S := rfl

/-- **The skeleton of the system on `C`**: the rules of `C` with their productions and their
references into `C`; every reference leaving `C` is deleted. It is the layer over the
complement of `C`. At a component of the dependency graph it is the component with its outside
references deleted. -/
abbrev componentSkeleton (C : Finset V) : Skeleton {R : V // R ∉ Cᶜ} :=
  G.layerSkeleton Cᶜ

/-- **The solution of the system on `C`** at charge `γ`, shares `m` and the state `Γ`
priced in off `C`: the from-zero solve of the layer over `Cᶜ`, with its junk value `0` at
unbounded coordinates. -/
noncomputable def componentSystemChargedLfp (γ m : G.ProdFun) (Γ : V → ℝ) (C : Finset V) :
    {R : V // R ∉ Cᶜ} → ℝ :=
  G.layerChargedLfp Cᶜ γ m Γ

/-- Unfolding the solution of the system on `C`. -/
lemma componentSystemChargedLfp_eq (γ m : G.ProdFun) (Γ : V → ℝ) (C : Finset V) :
    G.componentSystemChargedLfp γ m Γ C =
      (G.componentSkeleton C).chargedLfp (G.layerCharge Cᶜ γ Γ) (G.layerShares Cᶜ m) := rfl

/-- The restriction of `Γ` to `C` **solves the system on `C`** at `(γ, m)`: it is a nonnegative
fixed point of the charged operator of the system on `C` at the effective charge `γ_C` (read at
`Γ` itself) and the shares restricted to `C`. -/
def IsComponentSystemSolution (γ m : G.ProdFun) (Γ : V → ℝ) (C : Finset V) : Prop :=
  (G.componentSkeleton C).IsNonnegFixedPoint (G.layerCharge Cᶜ γ Γ) (G.layerShares Cᶜ m)
    (layerRestrict Cᶜ Γ)

/-- **A rule as a rule of the system on its own component.** -/
def componentRule (R : V) : {S : V // S ∉ (Condensation.component G R)ᶜ} :=
  ⟨R, Finset.notMem_compl.2 (Condensation.mem_component_self G R)⟩

/-- The rule underlying `componentRule G R` is `R`. -/
@[simp]
lemma componentRule_val (R : V) : (G.componentRule R).1 = R := rfl

/-! ### The component pass -/

/-- **The component pass**: stage `0` is the zero vector, and stage `k + 1` gives every rule `R` the
value at `R` of the solution of the system on the component of `R`, with the state off
that component read from stage `k`. No order of the components is chosen. -/
noncomputable def componentPassStage (γ m : G.ProdFun) : ℕ → V → ℝ
  | 0 => 0
  | k + 1 => fun R =>
      G.componentSystemChargedLfp γ m (componentPassStage γ m k) (Condensation.component G R)
          (G.componentRule R)

/-- Stage `0` of the component pass is the zero vector. -/
@[simp]
lemma componentPassStage_zero (γ m : G.ProdFun) : G.componentPassStage γ m 0 = 0 := rfl

/-- Stage `k + 1` of the component pass, unfolded. -/
lemma componentPassStage_succ (γ m : G.ProdFun) (k : ℕ) (R : V) :
    G.componentPassStage γ m (k + 1) R =
      G.componentSystemChargedLfp γ m (G.componentPassStage γ m k) (Condensation.component G R)
        (G.componentRule R) := rfl

/-- **The assembled component solve**: stage `|V|` of the component pass. -/
noncomputable def componentPassChargedLfp (γ m : G.ProdFun) : V → ℝ :=
  G.componentPassStage γ m (Fintype.card V)

/-! ### Charges supplied from below -/

/-- A supplier of charges **reads below**: for per-rule data `x` (states, rows, or any
bundle `X R` at each rule), its charge at the productions of a rule `R` is the same for any two data
that agree at every rule strictly below `R` (reachable from `R` and outside its component). -/
def ReadsBelow {X : V → Type*} (supply : ((R : V) → X R) → G.ProdFun) : Prop :=
  ∀ x y : (R : V) → X R, ∀ R : V, (∀ S, Condensation.StrictlyBelow G S R → x S = y S) →
    ∀ p : G.Production R, supply x R p = supply y R p

/-- **The supplied pass**: stage `0` is the zero vector, and stage `k + 1` is the from-zero
solve of the cut skeleton at the charge supplied from the state of stage `k` and the
shares `m`. No order of the components is chosen. -/
noncomputable def suppliedPassStage (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) : ℕ → V → ℝ
  | 0 => 0
  | k + 1 => (Condensation.cutGraph G).chargedLfp (supply (suppliedPassStage supply m k)) m

/-- Stage `0` of the supplied pass is the zero vector. -/
@[simp]
lemma suppliedPassStage_zero (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) :
    G.suppliedPassStage supply m 0 = 0 := rfl

/-- Stage `k + 1` of the supplied pass, unfolded. -/
lemma suppliedPassStage_succ (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) (k : ℕ) :
    G.suppliedPassStage supply m (k + 1) =
      (Condensation.cutGraph G).chargedLfp (supply (G.suppliedPassStage supply m
          k)) m := rfl

/-- **The assembled supplied result**: stage `|V|` of the supplied pass. -/
noncomputable def suppliedChargedLfp (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) : V → ℝ :=
  G.suppliedPassStage supply m (Fintype.card V)

/-- **The assembled supplied charge**: the charge supplied from the assembled supplied
result. -/
noncomputable def suppliedCharge (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) : G.ProdFun :=
  supply (G.suppliedChargedLfp supply m)

/-- Unfolding the assembled supplied charge. -/
lemma suppliedCharge_eq (supply : (V → ℝ) → G.ProdFun) (m : G.ProdFun) :
    G.suppliedCharge supply m = supply (G.suppliedChargedLfp supply m) := rfl

/-! ### Cut pricings -/

/-- **A cut pricing**: a priced grammar of the cut skeleton — a charge positive on every
production, a share vector and a nonnegative fixed point of the charged operator of the cut
skeleton. -/
abbrev CutPricing : Type _ := (Condensation.cutGraph G).PricedGrammar

namespace CutPricing

variable {G}

/-- **The drawn rows** of a cut pricing: its output `P^cut(p|R)`, read on the productions of
`G` (the cut skeleton has the productions of `G`). -/
noncomputable def drawnRows (cp : G.CutPricing) : G.ProdFun :=
  fun R p => cp.output R p

/-- Unfolding the drawn rows. -/
lemma drawnRows_apply (cp : G.CutPricing) (R : V) (p : G.Production R) :
    cp.drawnRows R p = cp.output R p := rfl

/-- **The mean matrix on `G`** of the drawn rows: `M(R,S) = Σ_p P^cut(p|R)·c_p(S)`, with every
reference of `G`, those leaving a component included. -/
noncomputable def drawnMean (cp : G.CutPricing) : Matrix V V ℝ :=
  G.meanMatrix cp.drawnRows

/-- The entries of the mean matrix on `G` of the drawn rows. -/
@[simp]
lemma drawnMean_apply (cp : G.CutPricing) (R S : V) :
    cp.drawnMean R S = ∑ p : G.Production R, cp.drawnRows R p * (G.mult R p S : ℝ) := rfl

/-- **The re-chart** of a cut pricing at a charge `γ'` on `G`: the shares
`m' = χ_{γ'}⁻¹(P^cut)`, the shares the chart reads off the drawn rows. It inherits the junk values
of `chartInv`. -/
noncomputable def rechart (γ' : G.ProdFun) (cp : G.CutPricing) : G.ProdFun :=
  G.chartInv γ' cp.drawnRows

/-- Unfolding the re-chart. -/
lemma rechart_eq (γ' : G.ProdFun) (cp : G.CutPricing) :
    cp.rechart γ' = G.chartInv γ' cp.drawnRows := rfl

/-- **The re-charted from-zero solve** `Γ̄' = Γ̄_{γ',m'}` on `G`: the from-zero solve at the
charge `γ'` and the re-chart shares, with its junk value `0` at unbounded coordinates. -/
noncomputable def rechartChargedLfp (γ' : G.ProdFun) (cp : G.CutPricing) : V → ℝ :=
  G.chargedLfp γ' (cp.rechart γ')

/-- Unfolding the re-charted from-zero solve. -/
lemma rechartChargedLfp_eq (γ' : G.ProdFun) (cp : G.CutPricing) :
    cp.rechartChargedLfp γ' = G.chargedLfp γ' (cp.rechart γ') := rfl

/-- **The re-charted production charges** `Γ̄'(p) = γ'(p) + Σ_S c_p(S)·Γ̄'(S)`
on `G`. -/
noncomputable def rechartProdCharge (γ' : G.ProdFun) (cp : G.CutPricing) : G.ProdFun :=
  G.prodChargeFun γ' (cp.rechartChargedLfp γ')

/-- Unfolding the re-charted production charges. -/
lemma rechartProdCharge_eq (γ' : G.ProdFun) (cp : G.CutPricing) :
    cp.rechartProdCharge γ' = G.prodChargeFun γ' (cp.rechartChargedLfp γ') := rfl

end CutPricing

/-! ### The piece of a complete derivation -/

/-- **The piece** of a complete derivation from `R`: the nodes reached from the root without
crossing a component boundary, as a complete derivation of the cut skeleton. At a production, a
reference to a rule of the component of the node's rule is kept (index transported along the equal
multiplicity); the cut skeleton has no reference to a rule outside that component. -/
noncomputable def piece : ∀ {R : V}, G.Derivation R → (Condensation.cutGraph G).Derivation R
  | R, .node p children => .node p fun S i =>
      if hS : S ∈ Condensation.component G R then
        piece (children S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i))
      else (Fin.cast (Condensation.cutGraph_mult_of_not_mem G p hS) i).elim0

/-- The piece of a node keeps its production, and the pieces of its children inside the
component. -/
lemma piece_node {R : V} (p : G.Production R) (children : ∀ S, Fin (G.mult R p S) → G.Derivation S)
    :
    G.piece (.node p children) =
      (.node p fun S i =>
        if hS : S ∈ Condensation.component G R then
          G.piece (children S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i))
        else (Fin.cast (Condensation.cutGraph_mult_of_not_mem G p hS) i).elim0 :
        (Condensation.cutGraph G).Derivation R) := by
  simp [piece]

/-! ### What a fixed point and the global pricing give on a set of rules -/

/-- **A fixed point solves the system on every set**: the restriction of a nonnegative fixed
point of the whole skeleton to a set `C` of rules is a nonnegative fixed point of the system on
`C`, with the references leaving `C` priced in at the fixed point itself. -/
theorem isComponentSystemSolution_of_isNonnegFixedPoint {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (C : Finset V) : G.IsComponentSystemSolution
        γ m Γ C := by
  refine ⟨fun R => hΓ.1 R.1, fun R => ?_⟩
  have h := G.layerPhiAtShares_apply Cᶜ γ m Γ (layerRestrict Cᶜ Γ) R
  rw [layerExtend_layerRestrict] at h
  exact h.trans (hΓ.2 R.1)

/-- **The pricing of the system on a set is the global pricing**: at the state priced in
off the set and restricted to it, the pricing output of the layer is the pricing output of the whole
skeleton. -/
theorem layer_pricingOutput_layerRestrict (Vsol : Finset V) (γ m : G.ProdFun) (x : V → ℝ)
    (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R) :
    (G.layerSkeleton Vsol).pricingOutput (G.layerCharge Vsol γ x) (G.layerShares Vsol m)
      (layerRestrict Vsol x) R p = G.pricingOutput γ m x R.1 p := by
  simp only [pricingOutput_apply, layer_prodCharge, layerExtend_layerRestrict, layerShares_apply,
    layerRestrict_apply, layerSkeleton_n]
  rfl

/-! ### The cut skeleton reads only the component -/

/-- **Reaching in the cut skeleton stays in the component.** -/
theorem mem_component_of_cutGraph_reach {R T : V} (h : (Condensation.cutGraph G).Reach R T) :
    T ∈ Condensation.component G R := by
  induction h with
  | refl => exact Condensation.mem_component_self G R
  | step _ q _ hm ih =>
    by_contra hS
    exact hm (Condensation.cutGraph_mult_of_not_mem G q (by
        rwa [Condensation.component_eq_of_mem G ih]))

end Skeleton

/-! ### Radius and occupancy of a principal block -/

section Block

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The occupancy** of a matrix `M` on a set `C`: `Σ_k (M_C)^k·𝟙`, the
`Matrix.neumannSolve` of the principal block on `C` with the all-ones vector. JUNK VALUE: `0` at
every coordinate whose series does not converge. It is read on the rules of `C`. -/
noncomputable def componentOccupancy (M : Matrix V V ℝ) (C : Finset V) : V → ℝ :=
  (M.blockOn (C : Set V)).neumannSolve 1

/-- Unfolding the occupancy. -/
lemma componentOccupancy_apply (M : Matrix V V ℝ) (C : Finset V) (R : V) :
    componentOccupancy M C R = ∑' k, ((M.blockOn (C : Set V) ^ k) *ᵥ 1) R := rfl

end Block

/-! ### The real radius of a mean matrix, component by component -/

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

end Skeleton

namespace BlockPowerSeries

variable {V : Type*} [Fintype V] [DecidableEq V]

end BlockPowerSeries

namespace BranchingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A positive supersolution caps the block's radius**: if a vector positive on a forward-closed
set dominates the matrix acting on it up to a nonnegative factor, that factor caps the radius. Here
the matrix is entrywise nonnegative and the set is nonempty. -/
theorem componentRadius_le_of_supersolution {M : Matrix V V ℝ} (hMnn : ∀ i j, 0 ≤ M i j)
    {C : Finset V} (hfcM : M.ForwardClosed ((C : Finset V) : Set V)) {u : V → ℝ} {θ : ℝ}
    (hupos : ∀ T ∈ C, 0 < u T) (hθ : 0 ≤ θ)
    (hsup : ∀ R ∈ C, (M *ᵥ u) R ≤ θ * u R) (hne : C.Nonempty) : componentRadius M C ≤ θ := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  have hV : Nonempty V := ⟨c₀⟩
  have hNnn : ∀ x y : V, 0 ≤ M.blockOn ((C : Finset V) : Set V) x y := fun x y => by
    by_cases hx : x ∈ ((C : Finset V) : Set V)
    · by_cases hy : y ∈ ((C : Finset V) : Set V)
      · rw [Matrix.blockOn_of_mem hx hy]; exact hMnn x y
      · rw [Matrix.blockOn_of_notMem_right hy]
    · rw [Matrix.blockOn_of_notMem_left hx]
  have hout : ∀ {i : V}, i ∈ C → ∀ j : V, j ∉ C → M i j = 0 := by
    intro i hi j hj
    rcases lt_or_eq_of_le (hMnn i j) with h | h
    · exact absurd (hfcM i (Finset.mem_coe.2 hi) j h) (by simpa using hj)
    · exact h.symm
  set v : V → ℝ := fun T => if T ∈ C then u T else 1 with hvdef
  have hvmem : ∀ T ∈ C, v T = u T := fun T hT => if_pos hT
  have hvpos : ∀ T, 0 < v T := by
    intro T
    by_cases hT : T ∈ C
    · rw [hvmem T hT]; exact hupos T hT
    · rw [hvdef]; simp [hT]
  have hsubinv : ∀ i, (M.blockOn ((C : Finset V) : Set V) *ᵥ v) i ≤ θ * v i := by
    intro i
    by_cases hi : i ∈ C
    · have hrow : (M.blockOn ((C : Finset V) : Set V) *ᵥ v) i = (M *ᵥ u) i := by
        change ∑ j : V, M.blockOn ((C : Finset V) : Set V) i j * v j = ∑ j : V, M i j * u j
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ C
        · rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj), hvmem j hj]
        · rw [Matrix.blockOn_of_notMem_right (by simpa using hj), hout hi j hj, zero_mul, zero_mul]
      rw [hrow, hvmem i hi]
      exact hsup i hi
    · have hzero : (M.blockOn ((C : Finset V) : Set V) *ᵥ v) i = 0 := by
        change ∑ j : V, M.blockOn ((C : Finset V) : Set V) i j * v j = 0
        exact Finset.sum_eq_zero fun j _ => by
          rw [Matrix.blockOn_of_notMem_left (show i ∉ ((C : Finset V) : Set V) by simpa using hi),
            zero_mul]
      rw [hzero]
      exact mul_nonneg hθ (hvpos i).le
  have hrad := Matrix.spectralRadius_le_of_mulVec_le hNnn hvpos hθ hsubinv
  rw [← Matrix.ofReal_componentRadius] at hrad
  exact (ENNReal.ofReal_le_ofReal_iff hθ).1 hrad

end BranchingGap

open scoped BigOperators ENNReal in
open Condensation Skeleton in
/-- **The block on a component carries a Perron pair at the block's own radius.** The left and the
right vector are strictly positive on the component and vanish off it, and the common root is the
real spectral radius of the block, which is positive. Here the matrix is entrywise nonnegative and
the component is one of its classes. -/
theorem PoweredComponent.exists_perron_pair_componentRadius {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) {C : Finset V}
    (hcl : Matrix.IsClass A (↑C : Set V)) : ∃ u v, (∀ i ∈ C, (0 :
    ℝ) < u i) ∧ (∀ i ∉ C, u i = (0 : ℝ)) ∧ (∀ i ∈ C, (0 : ℝ) < v i) ∧ (∀ i ∉ C, v i = (0 : ℝ)) ∧
    Matrix.vecMul u (A.blockOn (↑C : Set V)) = Matrix.componentRadius A C • u ∧
    (A.blockOn (↑C : Set V)).mulVec v = Matrix.componentRadius A C • v ∧ (0 : ℝ) <
    Matrix.componentRadius A C := by
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty V := ⟨c₀⟩
  obtain ⟨u, v, rho, hrho, hupos, hvpos, huzero, hvzero, hueig, hveig, -⟩ :=
    Matrix.exists_class_perron_pair hA hcl
  have hspec : componentRadius A C = rho := by
    rw [componentRadius_eq, realRadius,
      Matrix.spectralRadius_blockOn_class hA hcl.nonempty hrho hupos huzero hueig,
      ENNReal.toReal_ofReal hrho.le]
  refine ⟨u, v, fun i hi => hupos i hi, fun i hi => huzero i hi, fun i hi => hvpos i hi,
    fun i hi => hvzero i hi, ?_, ?_, ?_⟩
  · rw [hspec]; exact hueig
  · rw [hspec]; exact hveig
  · rw [hspec]; exact hrho

open scoped BigOperators ENNReal in
open Condensation Skeleton in
/-- **In-component row sums at least one force a radius at least one.** The right Perron vector of
the block is positive on the component, and the row sums move its least value up. Here the matrix is
entrywise nonnegative and the component is one of its classes. -/
theorem PoweredComponent.one_le_componentRadius_of_one_le_rowSum {V : Type*} [Fintype V]
    [DecidableEq V]
    {A : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) {C : Finset V}
    (hcl : Matrix.IsClass A (↑C : Set V))
    (hrow : ∀ i ∈ C, (1 : ℝ) ≤ ∑ j ∈ C, A i j) : (1 : ℝ) ≤ Matrix.componentRadius A
    C := by
  classical
  obtain ⟨u, v, -, -, hvpos, hvzero, -, hveig, hrho⟩ :=
    exists_perron_pair_componentRadius hA hcl
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have hCne : (C : Finset V).Nonempty := ⟨c₀, hc₀⟩
  obtain ⟨i₀, hi₀, hmin⟩ := C.exists_min_image v hCne
  have hv₀ : 0 < v i₀ := hvpos i₀ hi₀
  have hstep : componentRadius A C * v i₀ = ∑ j ∈ C, A i₀ j * v j := by
    have h := congrFun hveig i₀
    rw [Pi.smul_apply, smul_eq_mul] at h
    rw [← h, Matrix.mulVec, dotProduct]
    refine (Finset.sum_subset (Finset.subset_univ C) fun j _ hj => ?_).symm.trans ?_
    · rw [hvzero j hj, mul_zero]
    · exact Finset.sum_congr rfl fun j hj =>
        congrArg₂ _ (Matrix.blockOn_of_mem (Finset.mem_coe.2 hi₀) (Finset.mem_coe.2 hj)) rfl
  have hge : ∑ j ∈ C, A i₀ j * v j ≥ v i₀ := by
    calc ∑ j ∈ C, A i₀ j * v j ≥ ∑ j ∈ C, A i₀ j * v i₀ :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hA i₀ j)
      _ = (∑ j ∈ C, A i₀ j) * v i₀ := by rw [Finset.sum_mul]
      _ ≥ 1 * v i₀ := mul_le_mul_of_nonneg_right (hrow i₀ hi₀) hv₀.le
      _ = v i₀ := one_mul _
  nlinarith [hstep, hge, hv₀]

open scoped BigOperators ENNReal in
open Condensation Skeleton in
/-- **Raising one entry of the block strictly raises the radius**, at a component: the left Perron
vector of the smaller matrix pairs against the right Perron vector of the larger one. Here both
matrices are entrywise nonnegative, the second is at least the first entry by entry and larger at
one entry of the block, and the component is a class of each. -/
theorem PoweredComponent.componentRadius_lt_of_lt_entry {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j) (hB : ∀ (i j : V), (0 : ℝ) ≤ B i j)
    {C : Finset V} (hclA : Matrix.IsClass A (↑C : Set V))
    (hclB : Matrix.IsClass B (↑C : Set V))
    (hle : ∀ (i j : V), A i j ≤ B i j) {i₀ j₀ : V} (hi₀ : i₀ ∈ C) (hj₀ : j₀ ∈ C)
    (hlt : A i₀ j₀ < B i₀ j₀) : Matrix.componentRadius A C <
    Matrix.componentRadius B C := by
  classical
  obtain ⟨uA, -, huApos, huAzero, -, -, huAeig, -, -⟩ := exists_perron_pair_componentRadius hA hclA
  obtain ⟨-, vB, -, -, hvBpos, hvBzero, -, hvBeig, -⟩ := exists_perron_pair_componentRadius hB hclB
  set a := componentRadius A C with ha
  set b := componentRadius B C with hb
  have huAnn : ∀ i, 0 ≤ uA i := fun i => by
    by_cases hi : i ∈ C
    · exact (huApos i hi).le
    · rw [huAzero i hi]
  have hvBnn : ∀ i, 0 ≤ vB i := fun i => by
    by_cases hi : i ∈ C
    · exact (hvBpos i hi).le
    · rw [hvBzero i hi]
  have hblock : ∀ i j, A.blockOn (C : Set V) i j ≤ B.blockOn (C : Set V) i j := by
    intro i j
    by_cases hi : i ∈ (C : Set V)
    · by_cases hj : j ∈ (C : Set V)
      · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj]; exact hle i j
      · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
    · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
  -- the left vector of `A` pushed through `B` dominates it, strictly at `j₀`
  have hvecMul : ∀ j, (uA ᵥ* A.blockOn (C : Set V)) j ≤ (uA ᵥ* B.blockOn (C : Set V)) j := by
    intro j
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hblock i j) (huAnn i)
  have hltblock : A.blockOn (C : Set V) i₀ j₀ < B.blockOn (C : Set V) i₀ j₀ := by
    rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hi₀) (Finset.mem_coe.2 hj₀),
      Matrix.blockOn_of_mem (Finset.mem_coe.2 hi₀) (Finset.mem_coe.2 hj₀)]
    exact hlt
  have hstrict : (uA ᵥ* A.blockOn (C : Set V)) j₀ < (uA ᵥ* B.blockOn (C : Set V)) j₀ :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hblock i j₀) (huAnn i))
      ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hltblock (huApos i₀ hi₀)⟩
  have hpair : 0 < uA ⬝ᵥ vB :=
    Matrix.dotProduct_pos hclA.nonempty huAnn hvBnn (fun i hi => huApos i hi)
      (fun i hi => hvBpos i hi)
  have hkey : a * (uA ⬝ᵥ vB) < b * (uA ⬝ᵥ vB) := by
    have h1 : uA ᵥ* B.blockOn (C : Set V) ⬝ᵥ vB = b * (uA ⬝ᵥ vB) := by
      rw [← Matrix.dotProduct_mulVec, hvBeig, dotProduct_smul, smul_eq_mul]
    have h2 : uA ᵥ* A.blockOn (C : Set V) ⬝ᵥ vB = a * (uA ⬝ᵥ vB) := by
      rw [huAeig, smul_dotProduct, smul_eq_mul]
    have h3 : uA ᵥ* A.blockOn (C : Set V) ⬝ᵥ vB < uA ᵥ* B.blockOn (C : Set V) ⬝ᵥ vB := by
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hvecMul j) (hvBnn j))
        ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hstrict (hvBpos j₀ hj₀)⟩
    rw [← h2, ← h1]
    exact h3
  exact lt_of_mul_lt_mul_right hkey hpair.le

open scoped BigOperators ENNReal in
open Condensation Skeleton in
/-- **Raising the entries does not lower the radius of the block.** Here the first matrix is
entrywise nonnegative and at most the second entry by entry. -/
theorem PoweredComponent.componentRadius_le_of_entrywise_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A B : Matrix V V ℝ} (hA : ∀ (i j : V), (0 : ℝ) ≤ A i j)
    (hle : ∀ (i j : V), A i j ≤ B i j) (C : Finset V) : Matrix.componentRadius A C
    ≤ Matrix.componentRadius B C := by
  have hblock : ∀ i j, A.blockOn (C : Set V) i j ≤ B.blockOn (C : Set V) i j := by
    intro i j
    by_cases hi : i ∈ (C : Set V)
    · by_cases hj : j ∈ (C : Set V)
      · rw [Matrix.blockOn_of_mem hi hj, Matrix.blockOn_of_mem hi hj]; exact hle i j
      · rw [Matrix.blockOn_of_notMem_right hj, Matrix.blockOn_of_notMem_right hj]
    · rw [Matrix.blockOn_of_notMem_left hi, Matrix.blockOn_of_notMem_left hi]
  exact ENNReal.toReal_mono (Matrix.spectralRadius_map_ofReal_ne_top _)
    (Matrix.spectralRadius_le_of_entrywise_le (Matrix.blockOn_nonneg hA (C : Set V)) hblock)

namespace CutDrawnPiece

open PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **When a derivation's piece is a given cut node.** The piece of a node is that very node's
production together with the pieces of the children whose rule stays in the root's component; the
children whose rule leaves the component are discarded. -/
lemma piece_node_eq_node_iff {R : V} (p : G.Production R)
    (chc : ∀ S, Fin ((Condensation.cutGraph G).mult R p S) →
      (Condensation.cutGraph G).Derivation S)
    (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    (Derivation.node p chc : (Condensation.cutGraph G).Derivation R) = G.piece (.node p ch) ↔
      ∀ (S : V) (hS : S ∈ Condensation.component G R)
        (i : Fin ((Condensation.cutGraph G).mult R p S)),
        chc S i = G.piece (ch S (Fin.cast (Condensation.cutGraph_mult_of_mem G p hS) i)) := by
  have hnode : ∀ a b : ∀ S, Fin ((Condensation.cutGraph G).mult R p S) →
      (Condensation.cutGraph G).Derivation S,
      (Derivation.node p a : (Condensation.cutGraph G).Derivation R)
        = (Derivation.node p b : (Condensation.cutGraph G).Derivation R) ↔ a = b := by
    intro a b
    constructor
    · intro hab
      injection hab with hb
    · rintro rfl
      rfl
  rw [G.piece_node p ch, hnode]
  constructor
  · intro hfun S hS i
    have := congrFun (congrFun hfun S) i
    rwa [dif_pos hS] at this
  · intro h
    funext S i
    by_cases hS : S ∈ Condensation.component G R
    · rw [dif_pos hS]; exact h S hS i
    · exfalso
      have hi := i.isLt
      have h0 := Condensation.cutGraph_mult_of_not_mem G p hS
      omega

end CutDrawnPiece

open Skeleton in
/-- **A fixed point restricts to the layer's fixed point.** A nonnegative fixed point `Γ` of the
whole skeleton, read on the rules off `Vsol`, is a nonnegative fixed point of the layer over
`Vsol` priced in at `Γ` itself, for every set `Vsol`. -/
theorem ChargedLayer.isNonnegFixedPoint_layerRestrict {V : Type*} [Fintype V]
    [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (Vsol : Finset V) : (G.layerSkeleton
        Vsol).IsNonnegFixedPoint
    (G.layerCharge Vsol γ Γ) (G.layerShares Vsol m)
    (PricedGrammars.Skeleton.layerRestrict Vsol Γ) := by
  refine ⟨fun R => hΓ.1 R.1, fun R => ?_⟩
  have h := G.layerPhiAtShares_apply Vsol γ m Γ (layerRestrict Vsol Γ) R
  rw [layerExtend_layerRestrict] at h
  exact h.trans (hΓ.2 R.1)

open Skeleton in
/-- **A layer at nonnegative priced-in values has a fixed point**, on a productive skeleton at a
positive charge and a share vector. -/
theorem ChargedLayer.exists_layer_isNonnegFixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} (hG : G.Productive) {γ m : G.ProdFun}
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Vsol : Finset V) {u : V → ℝ}
    (hu : ∀ S ∈ Vsol, (0 : ℝ) ≤ u S) : ∃ Γl, (G.layerSkeleton Vsol).IsNonnegFixedPoint
    (G.layerCharge Vsol γ u) (G.layerShares Vsol m) Γl :=
  ⟨_, ChargedLfp.isNonnegFixedPoint_chargedLfp
    (layerCharge_isPositiveCharge hγ Vsol hu) (layerShares_isShareVector hm Vsol).1
    (G.layerSkeleton_productive hG Vsol)⟩

open Filter Topology in
/-- **A radius bound on a component from an in-component supersolution.** For a nonnegative matrix
`M`, a nonempty set `C`, a vector `u` positive on `C` and `θ ≥ 0` with `Σ_{S ∈ C} M(R,S)·u(S) ≤
θ·u(R)` at every `R ∈ C`, the radius of the block of `M` on `C` is at most `θ`. -/
theorem _root_.Matrix.componentRadius_le_of_sum_comp_le {V : Type*} [Fintype V] [DecidableEq V] {M :
    Matrix V V ℝ}
    (hM : ∀ (i j : V), (0 : ℝ) ≤ M i j) {C : Finset V} (hC : C.Nonempty) {u : V → ℝ} {θ : ℝ}
    (hu : ∀ T ∈ C, (0 : ℝ) < u T) (hθ : (0 : ℝ) ≤ θ) (h : ∀ R ∈ C, ∑ S ∈ C, M R S * u S ≤ θ * u R) :
    Matrix.componentRadius M C ≤ θ := by
  have key := BranchingGap.componentRadius_le_of_supersolution (M := M.blockOn (C : Set V))
    (Matrix.blockOn_nonneg hM _) (Matrix.forwardClosed_blockOn M _) hu hθ (fun R hR => ?_) hC
  · rw [componentRadius_eq, Matrix.blockOn_blockOn, Set.inter_self] at key
    exact key
  · have hmul : (M.blockOn (C : Set V)).mulVec u R = ∑ S ∈ C, M R S * u S := by
      simp only [Matrix.mulVec, dotProduct, Matrix.blockOn, Matrix.of_apply, Finset.mem_coe,
        hR, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hmul]
    exact h R hR

end PricedGrammars
