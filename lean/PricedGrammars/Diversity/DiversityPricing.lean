/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.PricedLaw
public import PricedGrammars.Pricing.ChargedMagnitudes
public import PricedGrammars.Pricing.ComponentSystems

/-!
# The Diversity pricing: export vectors, the export map, the Diversity charge and base

The Diversity cost family charges a production the reciprocal of the variety it commits to outside
its own component. Fix an **export vector** `pool : V → ℝ` (what each rule exports upward) and a
share vector `m`. The charge at the export vector is
`Condensation.charge G pool p = 1 / Π_{S ∉ C(R)} pool(S)^{c_p(S)}`. The **Diversity pricing at
`(pool, m)`** is the from-zero solve of the cut skeleton `Condensation.cutGraph G` at that charge
and those shares; its output rows are read on the full skeleton `G` (they are *drawn* on `G`), and
the diversity of the derivation law of those rows, from every rule, is the **export map** applied to
`pool`. An export vector that the export map reproduces is a **Diversity export vector**. The lagged
iteration of the export map at equal shares from the all-ones export vector, stopped at `|V|`
passes, is the **Diversity export vector**; its charge is the **Diversity charge** and its pricing
at equal shares is the **Diversity base**, handed on as values.

This file also names the stay-free derivations and the stay count of a derivation's piece, and the
entries of a derivation into a set of rules with their expectation under proper rows.

## Main definitions

* `Skeleton.diversityChargedLfp`, `Skeleton.diversityProdCharge`,
  `Skeleton.diversityRows`, `Skeleton.diversityMean`,
  `Skeleton.diversityChargePerNode` — at an export vector `pool` and shares `m`: the from-zero
  solve `Γ̄_{pool,m}` of the cut skeleton at charge `γ_pool`, the production
  charges `Γ̄_{pool,m}(p) = γ_pool(p) + inSum(p)`, the output rows
  `P(p|R) = m_p·Γ̄_{pool,m}(R)/(n_R·Γ̄_{pool,m}(p))` read on `G`, their mean matrix on `G`, and the
  charge per node `d(R) = Σ_p P(p|R)·γ_pool(p)`.
* `Skeleton.diversityInSum` — the in-component continuation at the Diversity from-zero solve
  `inSum(p) = Σ_{S ∈ C(R)} c_p(S)·Γ̄_{pool,m}(S)` (the `Condensation.inSum`).
* `Skeleton.stayGain` — `g(p) = ln(Γ̄_{pool,m}(p)/γ_pool(p))`.
* `Skeleton.diversityCutPricing` — the Diversity pricing packaged as a cut pricing, from
  a positive export vector, a share vector and the fixed-point property of its from-zero solve.
* `Skeleton.exportMap`, `Skeleton.IsDiversityExportVector`, `Skeleton.exportIter` —
  `eff_{pool,m}(R)`, the diversity of the drawn rows from `R`; the export vectors it reproduces; the
  lagged iteration `pool_{k+1} = eff_{pool_k,m}`.
* `Skeleton.diversityExportVectorAt`, `Skeleton.diversityExportVector` — pass `|V|` of the
  iteration from the all-ones export vector, at shares `m` and at equal shares.
* `Skeleton.diversityChargeAt`, `Skeleton.diversityCharge`,
  `Skeleton.diversityLogVariety` — the charge at those export vectors, and the logarithmic record
  `υ(p) = −ln γ_D(p)`.
* `Skeleton.DiversityBaseGrammar`, `Skeleton.diversityBase` — the values handed on by
  the Diversity base: export vector, charge, shares, solved charges, solved charges through the
  productions and rows.
* `Skeleton.IsStayFree`, `Skeleton.stayCount` — the root production of a
  derivation is an exit; the number of stay applications in its piece.
* `Skeleton.entryCount`, `Skeleton.expectedEntries` — the entries of a derivation
  at a rule `T` of a set `C` (the root if it is `T`, and every reference to `T` at a node whose
  rule is outside `C`), and their expected number under proper rows.

## Main results

The recursions over a node of the stay count (`Skeleton.stayCount_node`), of a product over the
applications of a piece (`Skeleton.prod_map_filter_piece_node`) and of the entries at a rule outside
the set (`Skeleton.entryCount_node_of_not_mem`), and the count of a production's references into the
component, which is its stay multiplicity (`Skeleton.sum_ite_mem_component_eq_stayMult`). The rest
are definitional lemmas: unfolding equations of the objects, the production charge as the base
production charge and as charge plus in-component continuation, the drawn rows of the packaged cut
pricing, the stages of the export iteration, and the projections of the Diversity base.

## Modeling decisions

* **Everything is a charge, a share or the from-zero solve.** The charge is the `Condensation.charge
  G pool`, passed as a separate production function; no `cost` field is
  read. Rows appear only as the pricing output of the cut skeleton. No probability row is
  edited: no tilt, mixture, floor, refit or renormalisation is formed.
* **Computed on the cut skeleton, drawn on the full skeleton.** The from-zero solve is taken on the
  cut skeleton (`Production` is `G.Production`), so the rows are production functions of `G` without
  a transport; the mean matrix, the derivation law and the diversity are read on `G`.
* **General export vector, general shares.** Every pricing object takes `pool` and `m` as arguments;
  the equal-share instances are specialisations (`diversityExportVector`, `diversityCharge`,
  `diversityBase`). The Diversity export vector at other shares is `diversityExportVectorAt m`.
* **The solve is the from-zero Kleene supremum** (`chargedLfp`), whose JUNK VALUE `0` at unbounded
  coordinates is inherited: off a productive cut skeleton the from-zero solve, rows and exports may
  be junk. The rows inherit `pricingOutput`'s junk value `0` where `n_R·Γ̄_{pool,m}(p) = 0`.
* **The export is the diversity of the cut law**: the `derivationDiversity` of the
  rows from each rule, with its JUNK VALUE `1` when the entropy family is not summable.
  Positivity of an export vector is not built into the export map; `IsDiversityExportVector` asks
  for it.
* **The Diversity export vector is a bounded lagged iterate**, pass `|V|` from the all-ones export
  vector, not a chosen fixed point: it is defined on every skeleton, without an existence theorem.
  That it is a Diversity export vector on a productive skeleton, that it does not depend on the
  start, and that the passes beyond `|V|` do not move it, are theorems, not part of the definition.
  No order on the components is chosen.
* **Frozen once.** `diversityCharge G` is a production function of `G`; reading the cut pricing
  at `(diversityCharge G, m)` for other shares `m` is `diversityRows G (diversityExportVector G) m`
  (the charge at the Diversity export vector is the Diversity charge by definition). Nothing here
  re-reads exports at other shares for an operation; `diversityExportVectorAt m` is a comparison
  object.
* **The base is a bundle of values**, not of proofs; its positivity and subcriticality are theorems
  of other modules, and the structure `DiversityBaseGrammar` holds none of them.
* **Stay-free and stay count.** The stay count reads the applications of the
  piece and classifies each by `Condensation.IsStay` of `G`.
* **Entries** are counted through the applications of a derivation: at an application of a
  production `p` of a rule outside `C`, its `c_p(T)` references to `T ∈ C` are entries, and the
  root is an entry when it is `T`. The count is `0` at `T ∉ C`. The expectation is the `toReal`
  of a lower integral under the derivation measure: JUNK VALUE `0` when it is infinite,
  and `0` off subcriticality.

## Scope

Objects, definitional lemmas and recursions over a node only. Nothing here proves that the Diversity
from-zero solve is a positive fixed point, that the rows are proper, strictly positive or
subcritical on `G`, that the export map reads an export vector only strictly below each component,
that a Diversity export vector exists or is unique at any shares, that the Diversity export vector
is one, that the Diversity charge lies in `(0,1]`, that the Diversity charge reads the solution
below, that a stay-free derivation has a closed-form probability, or that the expected entries
factor through the expected visits. The Diversity cost family is packaged as a `CostFamily` in
`PricedGrammars.Diversity.DiversityTicket` (`diversityFamily`), not here.

## Tags

diversity, export vector, export map, cut pricing, drawn rows, stay gain, frozen charge,
stay-free, stay count, entries
-/

@[expose] public section

open scoped BigOperators ENNReal

open MeasureTheory

namespace PricedGrammars

namespace Skeleton

section BaseValues

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The values of a Diversity base -/

/-- **The values handed on by a Diversity base**: an export vector, its charge, the shares, the
solved charges of the cut skeleton, the solved charges through the productions and the rows
drawn on `G`. The structure carries values only; `diversityBase G` is the Diversity base of `G`. -/
structure DiversityBaseGrammar where
  /-- The Diversity export vector `eff_D`. -/
  field : V → ℝ
  /-- The charge `γ_D`. -/
  charge : G.ProdFun
  /-- The shares. -/
  shares : G.ProdFun
  /-- The solved charges `Γ̄_D` of the cut skeleton. -/
  solvedCharge : V → ℝ
  /-- The solved charges `Γ̄_D(·)` through the productions. -/
  prodSolvedCharge : G.ProdFun
  /-- The rows `P_D`, read on `G`. -/
  rows : G.ProdFun

/-- **The mean matrix on `G`** of a Diversity base's rows. -/
noncomputable def DiversityBaseGrammar.mean {G : Skeleton V} (b : G.DiversityBaseGrammar) :
    Matrix V V ℝ :=
  G.meanMatrix b.rows

end BaseValues

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The Diversity pricing at an export vector and shares -/

section Pricing

variable (pool : V → ℝ) (m : G.ProdFun)

/-- **The Diversity from-zero solve** at an export vector `pool` and shares `m`: the from-zero
solve of the cut skeleton at the charge `γ_pool = Condensation.charge G pool` and the shares `m`.
JUNK VALUE: `0` at every coordinate whose iterates are unbounded. -/
noncomputable def diversityChargedLfp : V → ℝ :=
  (Condensation.cutGraph G).chargedLfp (Condensation.charge G pool) m

/-- Unfolding the Diversity from-zero solve. -/
lemma diversityChargedLfp_eq :
    G.diversityChargedLfp pool m =
      (Condensation.cutGraph G).chargedLfp (Condensation.charge G pool) m := rfl

/-- **The Diversity production charges**
`Γ̄_{pool,m}(p) = γ_pool(p) + Σ_S c^cut_p(S)·Γ̄_{pool,m}(S)`: the production charges of the
cut skeleton at the Diversity from-zero solve (only references into the
component of the production's rule survive the cut). -/
noncomputable def diversityProdCharge : G.ProdFun :=
  (Condensation.cutGraph G).prodChargeFun (Condensation.charge G pool)
      (G.diversityChargedLfp pool m)

/-- Unfolding the Diversity production charges. -/
lemma diversityProdCharge_eq :
    G.diversityProdCharge pool m =
      (Condensation.cutGraph G).prodChargeFun (Condensation.charge G pool)
        (G.diversityChargedLfp pool m) := rfl

/-- The Diversity production charge is the base production charge at the
Diversity from-zero solve. -/
lemma diversityProdCharge_eq_baseProdCharge (R : V) (p : G.Production R) :
    G.diversityProdCharge pool m R p
        = Condensation.baseProdCharge G pool (G.diversityChargedLfp pool m) R p :=
  (Condensation.baseProdCharge_eq_prodCharge G pool _ R p).symm

/-- **The in-component continuation** `inSum(p) = Σ_{S ∈ C(R)} c_p(S)·Γ̄_{pool,m}(S)` at the
Diversity from-zero solve: the `Condensation.inSum`. -/
noncomputable def diversityInSum : G.ProdFun :=
  Condensation.inSum G (G.diversityChargedLfp pool m)

/-- Unfolding the in-component continuation. -/
lemma diversityInSum_apply (R : V) (p : G.Production R) :
    G.diversityInSum pool m R p =
      ∑ S ∈ Condensation.component G R, (G.mult R p S : ℝ) * G.diversityChargedLfp pool m S
          := rfl

/-- The Diversity production charge is the charge plus the in-component
continuation. -/
lemma diversityProdCharge_eq_charge_add_inSum (R : V) (p : G.Production R) :
    G.diversityProdCharge pool m R p =
      Condensation.charge G pool R p + G.diversityInSum pool m R p :=
  G.diversityProdCharge_eq_baseProdCharge pool m R p

/-- **The Diversity rows** `P(p|R) = m_p·Γ̄_{pool,m}(R)/(n_R·Γ̄_{pool,m}(p))`: the output of the cut
skeleton at `(γ_pool, m)` and the Diversity from-zero solve, read on the productions of `G`. JUNK
VALUE: `0` where `n_R·Γ̄_{pool,m}(p) = 0`. -/
noncomputable def diversityRows : G.ProdFun :=
  (Condensation.cutGraph G).pricingOutput (Condensation.charge G pool) m
      (G.diversityChargedLfp pool m)

/-- Unfolding the Diversity rows. -/
lemma diversityRows_eq :
    G.diversityRows pool m =
      (Condensation.cutGraph G).pricingOutput (Condensation.charge G pool) m
        (G.diversityChargedLfp pool m) := rfl

/-- The Diversity rows through the Diversity from-zero solve and production
charges. -/
lemma diversityRows_apply (R : V) (p : G.Production R) :
    G.diversityRows pool m R p =
      m R p * G.diversityChargedLfp pool m R / ((G.n R : ℝ)
          * G.diversityProdCharge pool m R p) :=
  rfl

/-- **The mean matrix on `G`** of the Diversity rows: `M(R,S) = Σ_p P(p|R)·c_p(S)`, every
reference of `G` included, those leaving a component too. -/
noncomputable def diversityMean : Matrix V V ℝ :=
  G.meanMatrix (G.diversityRows pool m)

/-- The entries of the mean matrix of the Diversity rows. -/
@[simp]
lemma diversityMean_apply (R S : V) :
    G.diversityMean pool m R S =
      ∑ p : G.Production R, G.diversityRows pool m R p * (G.mult R p S : ℝ) := rfl

/-- **The charge per node** `d(R) = Σ_p P(p|R)·γ_pool(p)` of the Diversity rows. -/
noncomputable def diversityChargePerNode : V → ℝ :=
  G.chargePerNode (Condensation.charge G pool) (G.diversityRows pool m)

/-- Unfolding the charge per node. -/
@[simp]
lemma diversityChargePerNode_apply (R : V) :
    G.diversityChargePerNode pool m R =
      ∑ p : G.Production R, G.diversityRows pool m R p * Condensation.charge G pool R p := rfl

/-- **The stay gain** `g(p) = ln(Γ̄_{pool,m}(p)/γ_pool(p))` (`Real.log` conventions: `log 0 = 0`).
JUNK VALUE: `0` where `γ_pool(p) = 0`. -/
noncomputable def stayGain : G.ProdFun :=
  fun R p => Real.log (G.diversityProdCharge pool m R p / Condensation.charge G pool R p)

/-- Unfolding the stay gain. -/
@[simp]
lemma stayGain_apply (R : V) (p : G.Production R) :
    G.stayGain pool m R p =
      Real.log (G.diversityProdCharge pool m R p / Condensation.charge G pool R p) := rfl

/-- **The Diversity pricing as a cut pricing**: charge `γ_pool`, shares `m`, the Diversity
solved charges, from a strictly positive export vector, a share vector and the fixed-point
property of the Diversity from-zero solve (all passed as hypotheses; nothing is chosen). -/
noncomputable def diversityCutPricing (hpool : ∀ S, 0 < pool S) (hm : G.IsShareVector m)
    (hW : (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m
      (G.diversityChargedLfp pool m)) : G.CutPricing where
  charge := Condensation.charge G pool
  shares := m
  solvedCharge := G.diversityChargedLfp pool m
  charge_pos := Condensation.charge_pos G pool hpool
  isShareVector := hm
  isFixedPoint := hW

/-- The drawn rows of the packaged Diversity pricing are the Diversity rows. Here `pool` is strictly
positive, `m` is a share vector and the Diversity from-zero solve at them is a nonnegative fixed
point of the cut skeleton. -/
@[simp]
lemma diversityCutPricing_drawnRows (hpool : ∀ S, 0 < pool S) (hm : G.IsShareVector m)
    (hW : (Condensation.cutGraph G).IsNonnegFixedPoint (Condensation.charge G pool) m
      (G.diversityChargedLfp pool m)) :
    (G.diversityCutPricing pool m hpool hm hW).drawnRows = G.diversityRows pool m := rfl

end Pricing

/-! ### The export map and Diversity export vectors -/

/-- **The export map at shares `m`**: `eff_{pool,m}(R)`, the diversity of the derivation law of
the Diversity rows at `(pool, m)`, from `R`, on the full skeleton. JUNK VALUE: `1` at a rule
whose entropy family is not summable. -/
noncomputable def exportMap (m : G.ProdFun) (pool : V → ℝ) : V → ℝ :=
  fun R => G.derivationDiversity (G.diversityRows pool m) R

/-- Unfolding the export map. -/
@[simp]
lemma exportMap_apply (m : G.ProdFun) (pool : V → ℝ) (R : V) :
    G.exportMap m pool R = G.derivationDiversity (G.diversityRows pool m) R := rfl

/-- **A Diversity export vector at shares `m`**: a strictly positive export vector that the export
map at `m` reproduces, `pool = eff_{pool,m}`. -/
def IsDiversityExportVector (m : G.ProdFun) (pool : V → ℝ) : Prop :=
  (∀ S, 0 < pool S) ∧ G.exportMap m pool = pool

/-- **The lagged export iteration** at shares `m` from a start vector `pool`:
`pool_0 = pool`, `pool_{k+1} = eff_{pool_k,m}`. Every rule is updated at every pass; no order on
the components is chosen. -/
noncomputable def exportIter (m : G.ProdFun) (pool : V → ℝ) : ℕ → V → ℝ
  | 0 => pool
  | k + 1 => G.exportMap m (exportIter m pool k)

/-- Pass `0` of the export iteration is the start vector. -/
@[simp]
lemma exportIter_zero (m : G.ProdFun) (pool : V → ℝ) : G.exportIter m pool 0 = pool := rfl

/-- Pass `k + 1` of the export iteration is the export map at pass `k`. -/
lemma exportIter_succ (m : G.ProdFun) (pool : V → ℝ) (k : ℕ) :
    G.exportIter m pool (k + 1) = G.exportMap m (G.exportIter m pool k) := rfl

/-- **The export vector at shares `m`**: pass `|V|` of the export iteration at `m` from the all-ones
export vector. At equal shares it is the Diversity export vector; at other shares it is the re-read
export vector, a comparison object. -/
noncomputable def diversityExportVectorAt (m : G.ProdFun) : V → ℝ :=
  G.exportIter m 1 (Fintype.card V)

/-- Unfolding the export vector at shares `m`. -/
lemma diversityExportVectorAt_eq (m : G.ProdFun) :
    G.diversityExportVectorAt m = G.exportIter m 1 (Fintype.card V) := rfl

/-- **The Diversity export vector** `eff_D`: the export vector at equal shares. -/
noncomputable def diversityExportVector : V → ℝ :=
  G.diversityExportVectorAt G.equalShares

/-- Unfolding the Diversity export vector: it is the export vector at equal shares. -/
lemma diversityExportVector_eq : G.diversityExportVector = G.diversityExportVectorAt G.equalShares
    := rfl

/-! ### The Diversity charge -/

/-- **The charge at the export vector at shares `m`**: `Condensation.charge G
(diversityExportVectorAt m)`. -/
noncomputable def diversityChargeAt (m : G.ProdFun) : G.ProdFun :=
  Condensation.charge G (G.diversityExportVectorAt m)

/-- Unfolding the charge at the export vector at shares `m`. -/
lemma diversityChargeAt_eq (m : G.ProdFun) :
    G.diversityChargeAt m = Condensation.charge G (G.diversityExportVectorAt m) := rfl

/-- **The Diversity charge** `γ_D`: the charge at the Diversity export vector. It is a production
function of `G`; it is computed once and read thereafter as a fixed charge. -/
noncomputable def diversityCharge : G.ProdFun :=
  G.diversityChargeAt G.equalShares

/-- The Diversity charge is the charge at the Diversity export vector. -/
lemma diversityCharge_eq : G.diversityCharge = Condensation.charge G G.diversityExportVector := rfl

/-- **The logarithmic record** of the Diversity charge, `υ(p) = −ln γ_D(p)`. -/
noncomputable def diversityLogVariety : G.ProdFun :=
  fun R p => -Real.log (G.diversityCharge R p)

/-- Unfolding the logarithmic record. -/
@[simp]
lemma diversityLogVariety_apply (R : V) (p : G.Production R) :
    G.diversityLogVariety R p = -Real.log (G.diversityCharge R p) := rfl

/-! ### The Diversity base -/

/-- **The Diversity base** of `G`: the Diversity export vector, the Diversity charge, equal shares,
and the Diversity solved charges, solved charges through the productions and rows at the
Diversity export vector and equal shares. -/
noncomputable def diversityBase : G.DiversityBaseGrammar where
  field := G.diversityExportVector
  charge := G.diversityCharge
  shares := G.equalShares
  solvedCharge := G.diversityChargedLfp G.diversityExportVector G.equalShares
  prodSolvedCharge := G.diversityProdCharge G.diversityExportVector G.equalShares
  rows := G.diversityRows G.diversityExportVector G.equalShares

/-- The Diversity export vector of the Diversity base. -/
@[simp]
lemma diversityBase_field : G.diversityBase.field = G.diversityExportVector := rfl

/-- The charge of the Diversity base. -/
@[simp]
lemma diversityBase_charge : G.diversityBase.charge = G.diversityCharge := rfl

/-- The shares of the Diversity base are equal shares. -/
@[simp]
lemma diversityBase_shares : G.diversityBase.shares = G.equalShares := rfl

/-- The solved charges of the Diversity base are the Diversity solved charges at the Diversity
export vector and equal shares. -/
@[simp]
lemma diversityBase_solvedCharge :
    G.diversityBase.solvedCharge = G.diversityChargedLfp G.diversityExportVector G.equalShares
        := rfl

/-- The solved charges through the productions of the Diversity base are the Diversity production
charges at the Diversity export vector and equal shares. -/
@[simp]
lemma diversityBase_prodSolvedCharge :
    G.diversityBase.prodSolvedCharge
        = G.diversityProdCharge G.diversityExportVector G.equalShares := rfl

/-- The rows of the Diversity base are the Diversity rows at the Diversity export vector and equal
shares. -/
@[simp]
lemma diversityBase_rows :
    G.diversityBase.rows = G.diversityRows G.diversityExportVector G.equalShares := rfl

/-! ### Stay-free derivations and the stay count -/

/-- A derivation is **stay-free** when its root production is an exit. -/
def IsStayFree : ∀ {R : V}, G.Derivation R → Prop
  | R, .node p _ => Condensation.IsExit G R p

/-- A node is stay-free exactly when its production is an exit. -/
@[simp]
lemma isStayFree_node {R : V} (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.IsStayFree (.node p ch) ↔ Condensation.IsExit G R p := Iff.rfl

open Classical in
/-- **The stay count** `st(τ)`: the number of applications in the piece of `τ` whose
production is a stay of `G` (stay classified classically). -/
noncomputable def stayCount {R : V} (τ : G.Derivation R) : ℕ :=
  Multiset.card ((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2)

open Classical in
/-- Unfolding the stay count. -/
lemma stayCount_eq {R : V} (τ : G.Derivation R) :
    G.stayCount τ =
      Multiset.card ((G.piece τ).uses.filter fun q => Condensation.IsStay G q.1 q.2) := rfl

/-! ### Entries into a set of rules -/

/-- **The entries of a derivation at a rule `T` of a set `C`**: the root if it is `T`, plus,
over the applications of a production `p` of a rule outside `C`, the `c_p(T)` references to
`T`. The count is `0` when `T ∉ C`. -/
noncomputable def entryCount (C : Finset V) (T : V) {R : V} (τ : G.Derivation R) : ℕ :=
  if T ∈ C then
    (if R = T then 1 else 0) +
      ((τ.uses.filter fun q => q.1 ∉ C).map fun q => G.mult q.1 q.2 T).sum
  else 0

/-- Unfolding the entry count. -/
lemma entryCount_eq (C : Finset V) (T : V) {R : V} (τ : G.Derivation R) :
    G.entryCount C T τ =
      if T ∈ C then
        (if R = T then 1 else 0) +
          ((τ.uses.filter fun q => q.1 ∉ C).map fun q => G.mult q.1 q.2 T).sum
      else 0 := rfl

/-- **The expected entries** `e_s(T)` at a rule `T` of `C`, in a derivation from `s` under
proper rows `Q`. JUNK VALUE: `0` when the expectation is infinite, and `0` off subcriticality
(the derivation measure is then zero). -/
noncomputable def expectedEntries (Q : G.ProdFun) (hQ : G.IsProperLaw Q) (C : Finset V)
    (s T : V) : ℝ :=
  (∫⁻ τ, (G.entryCount C T τ : ℝ≥0∞) ∂G.derivationMeasure Q hQ s).toReal

section

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The stay count of a node**: one if its production is a stay, plus the stay counts of its
children inside the component of its rule. -/
theorem stayCount_node (G : Skeleton V) {T : V} (p : G.Production T)
    (ch : ∀ S, Fin (G.mult T p S) → G.Derivation S) :
    G.stayCount (.node p ch) = (if Condensation.IsStay G T p then 1 else 0) +
      ∑ c : Σ S : V, Fin (G.mult T p S),
        (if c.1 ∈ Condensation.component G T then G.stayCount (ch c.1 c.2) else 0) := by
  rw [stayCount_eq, piece_node]
  erw [Derivation.uses_node]
  rw [Multiset.filter_cons, Multiset.card_add]
  congr 1
  · split_ifs <;> rfl
  · rw [← Multiset.countP_eq_card_filter, ← Multiset.coe_countPAddMonoidHom, map_sum]
    simp only [Multiset.coe_countPAddMonoidHom, Multiset.countP_eq_card_filter]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ Condensation.component G T
    · refine Fintype.sum_equiv (finCongr (Condensation.cutGraph_mult_of_mem G p hS)) _ _
        fun y => ?_
      simp only [dif_pos hS, if_pos hS, stayCount_eq]
      rfl
    · rw [Finset.sum_eq_zero fun y _ =>
          (Fin.cast (Condensation.cutGraph_mult_of_not_mem G p hS) y).elim0,
        Finset.sum_eq_zero fun y _ => if_neg hS]

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The references of a production into its rule's component number its stay multiplicity. -/
theorem sum_ite_mem_component_eq_stayMult (G : Skeleton V) {T : V} (p : G.Production T) :
    ∑ c : Σ S : V, Fin (G.mult T p S), (if c.1 ∈ Condensation.component G T then 1 else 0) =
      Condensation.stayMult G T p := by
  have h : ∀ S : V, (∑ y : Fin (G.mult T p S),
      (if (⟨S, y⟩ : Σ S : V, Fin (G.mult T p S)).1 ∈ Condensation.component G T then 1 else 0)) =
        if S ∈ Condensation.component G T then G.mult T p S else 0 := fun S => by
    change (∑ _y : Fin (G.mult T p S), if S ∈ Condensation.component G T then 1 else 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun S _ => h S, Finset.sum_ite_mem,
    Finset.univ_inter, Condensation.stayMult]

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Entries add up over the children of a node outside the component**: at a node applying `p` at
a rule outside `C`, the entries at `T ∈ C` are those of the children, each child at `T` itself
counting as an entry. -/
theorem entryCount_node_of_not_mem {C : Finset V} {T : V} (hT : T ∈ C) {R : V} (hR : R ∉ C)
    (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S) :
    G.entryCount C T (Derivation.node p ch) =
      ∑ o : Σ S, Fin (G.mult R p S), G.entryCount C T (ch o.1 o.2) := by
  have hRT : R ≠ T := fun h => hR (h ▸ hT)
  simp only [entryCount_eq, if_pos hT, if_neg hRT, Derivation.uses_node, zero_add]
  rw [Multiset.filter_cons_of_pos (p := fun q : (Σ T, G.Production T) => q.1 ∉ C) _ hR,
    Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_sigma]
    simp [apply_ite Finset.card]
  · let F : Multiset (Σ T, G.Production T) →+ ℕ :=
      { toFun := fun m => ((m.filter fun q => q.1 ∉ C).map fun q => G.mult q.1 q.2 T).sum
        map_zero' := by simp
        map_add' := fun a b => by simp [Multiset.filter_add] }
    exact map_sum F _ _

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A product over the filtered applications of a piece, at a node.** For any predicate `P`
on applications and any real factor `f`, the product of `f` over the applications of the piece
of a node that satisfy `P` is the root's factor (when the root satisfies `P`) times the same
products over the children inside the component of the node's rule. -/
theorem prod_map_filter_piece_node (G : Skeleton V) {T : V} (p : G.Production T)
    (ch : ∀ S, Fin (G.mult T p S) → G.Derivation S)
    (P : (Σ U : V, (Condensation.cutGraph G).Production U) → Prop) [DecidablePred P]
    (f : (Σ U : V, (Condensation.cutGraph G).Production U) → ℝ) :
    (((G.piece (.node p ch)).uses.filter P).map f).prod =
      (if P ⟨T, p⟩ then f ⟨T, p⟩ else 1) *
        ∏ c : Σ S : V, Fin (G.mult T p S),
          (if c.1 ∈ Condensation.component G T then
            (((G.piece (ch c.1 c.2)).uses.filter P).map f).prod else 1) := by
  rw [piece_node]
  erw [Derivation.uses_node]
  rw [Multiset.filter_cons, Multiset.map_add, Multiset.prod_add]
  congr 1
  · split_ifs <;> simp
  · have key : ∀ (s : Finset (Σ S : V, Fin ((Condensation.cutGraph G).mult T p S)))
        (g : (Σ S : V, Fin ((Condensation.cutGraph G).mult T p S)) →
          Multiset (Σ U : V, (Condensation.cutGraph G).Production U)),
        ((Multiset.filter P (∑ i ∈ s, g i)).map f).prod =
          ∏ i ∈ s, ((Multiset.filter P (g i)).map f).prod := by
      intro s g
      let φ : Multiset (Σ U : V, (Condensation.cutGraph G).Production U) →+
          Multiset (Σ U : V, (Condensation.cutGraph G).Production U) :=
        ⟨⟨Multiset.filter P, Multiset.filter_zero P⟩, Multiset.filter_add P⟩
      have h := map_sum φ g s
      simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
      rw [h, EntropyLedger.prod_map_finsetSum]
    erw [key]
    rw [Fintype.prod_sigma, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun S _ => ?_
    by_cases hS : S ∈ Condensation.component G T
    · refine Fintype.prod_equiv (finCongr (Condensation.cutGraph_mult_of_mem G p hS)) _ _
        fun y => ?_
      simp only [dif_pos hS, if_pos hS]
      rfl
    · rw [Finset.prod_eq_one fun y _ =>
          (Fin.cast (Condensation.cutGraph_mult_of_not_mem G p hS) y).elim0,
        Finset.prod_eq_one fun y _ => if_neg hS]

end

end

end

end

end Skeleton

end PricedGrammars
