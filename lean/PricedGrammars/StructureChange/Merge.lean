/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
public import PricedGrammars.StructureChange.ChargeConsistent
import PricedGrammars.Classical.Combinatorics.SigmaFiberSum

/-!
# The merge of a grammar, and what it carries

A *merge* of a grammar `G` with start `s` onto a coarse grammar `H` is the arrow a fusion of rules
supplies: a surjective rule map whose fiber over the image of the start is the start alone, a
production map for every fine rule, jointly onto the productions of every coarse rule, and a
bijection between the references of a coarse production and those of each fine production over it.
The underlying arrow is a `GrammarCoarsening.Coarsening`; its action on complete derivations (the
tree map) is `Coarsening.forget`, which relabels every node and keeps the shape.

This file names the objects that statements about merges read. A merge acts on the grammar
and on its charge: charges pull back along the production map, and a fine charge is
readable on the coarse grammar exactly when it is consistent (the
`Coarsening.ChargeConsistent`, with the `Coarsening.descendCharge`). The codelength
of a corpus is read under priced rows; no law is pushed forward and refitted.

## Main definitions

* `Merge` — a coarsening with a surjective rule map, a singleton start fiber and
  jointly onto production maps.
* `GrammarCoarsening.Coarsening.IsRowBijective`, `Merge.IsBisimulation` — every production map is a
  bijection, for a coarsening and for a merge.
* `GrammarCoarsening.Coarsening.pullProdFun` — the pullback of a production function (a
  charge or a share vector) along the production map.
* `GrammarCoarsening.Coarsening.IsCutPreserving` — components map into components, and a reference
  lies inside its component exactly when its image does.
* `Merge.chargeVec` — a production function read as a vector on the productions.
* `Merge.lumpColumns`, `Merge.IsLumpingOf` — the lumping of a rule-indexed
  matrix along the rule map.
* `Merge.corpusCodelength`, `Merge.pricedCodelength` — the codelength of a
  corpus under a row table, and under the pricing output of a charge and a share vector.

## Main results

* `Merge.descendCharge_pullProdFun` — descending the pullback of a coarse production function along
  a merge returns the function.

## Modeling decisions

* **Orientation.** Following the arrow, the fine grammar is the source: a merge
  `μ : Merge G s H` goes from the fine `G` onto the coarse `H`. The coarse start is
  `μ.vmap s`.
* **Joint surjectivity** is phrased on sigma types of productions: every coarse production
  is `⟨vmap R, emap R p⟩` for some fine production. Rule surjectivity is a separate field.
* **Reused, not restated.** The tree map (`Coarsening.forget`), charge consistency and the
  descended charge (`Coarsening.ChargeConsistent`, `Coarsening.descendCharge`), the
  probability of a derivation under a row table (`ResidualLedger.treeProb`) and the chart
  (`Skeleton.chart`) are defined elsewhere and used as they are.
* **A corpus is a finite family** `𝒟 : ι → G.Derivation s` with `[Fintype ι]`, unweighted;
  its size is `Fintype.card ι`.
* **Rows only as outputs.** `corpusCodelength` reads a row table as given and never edits
  it; `pricedCodelength` reads the pricing output `G.chart γ m` of a charge and a share
  vector. No refit row, no pushforward of a law, no tilt is formed.
* **Cut preservation reads references.** `IsCutPreserving` asks the in-component test to agree
  on references only (what the cut skeleton reads), together with components mapping into
  components; it does not ask components to be full preimages.

## Junk values

* `corpusCodelength` uses `Real.log 0 = 0`: a derivation of probability `0` under the row
  table contributes `0`, not `+∞`. Statements that need the honest value carry positivity
  of the rows on the productions the corpus uses.
* `pricedCodelength` inherits the junk value of `Skeleton.chargedLfp` through the
  chart.

## Scope

Only objects, definitional lemmas, the descent of a pullback, and a sum over the productions of a
coarse rule read over the fine productions above it, when the merge identifies no two of these
(`Merge.sum_production_eq_sum_fiber`). No information loss of a merge and no law-free linear algebra
of accumulated charge are defined here. Nothing here proves that the tree map preserves completeness
or node counts, that counts aggregate, that the descended charge is positive on the coarse grammar,
that accumulated charge is carried, that a bisimulation merge transports the fixed point or lumps
the mean matrix, or any bound on the codelength of a corpus. Token bodies of productions are not
part of the grammar model, so token-faithfulness of a merge is not expressible here. The merge does
not tie the coarse grammar's surcharges to the fine grammar's: a statement that reads a charge
family on the coarse grammar must assume that every production keeps its surcharge under the merge
(as `Merge.toSkeletonMerge` does), since without it the coarse pricing is unrelated to the fine one.

## Tags

merge, coarsening, bisimulation, charge consistency, lumping, corpus, codelength
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ### The merge -/

/-- **The merge** of a fine grammar `G` with start `s` onto a coarse grammar `H`:
a coarsening whose rule map is surjective, whose fiber over the image of the start is the
start alone, and whose production maps are jointly onto the productions of every coarse
rule. The surcharges of the coarse grammar are not constrained: a statement reading a charge
family on `H` carries the hypothesis `H.cost (vmap R) (emap R p) = G.cost R p` itself. -/
structure Merge (G : Skeleton V) (s : V) (H : Skeleton W) extends
    Coarsening G H where
  /-- Every coarse rule is the image of a fine rule. -/
  vmap_surjective : Function.Surjective vmap
  /-- Only the start maps to the image of the start. -/
  start_fiber : ∀ R : V, vmap R = vmap s → R = s
  /-- Every coarse production is the image of a fine production. -/
  emap_onto : ∀ (A : W) (q : H.Production A), ∃ (R : V) (p : G.Production R),
    (⟨vmap R, emap R p⟩ : Prods H) = ⟨A, q⟩

/-- A coarsening is **row-bijective** when every fine rule carries its image's whole row: the
production map of each fine rule is a bijection onto the productions of its image. -/
def GrammarCoarsening.Coarsening.IsRowBijective {G : Skeleton V} {H : Skeleton W}
    (c : Coarsening G H) : Prop :=
  ∀ R : V, Function.Bijective (c.emap R)

namespace Merge

variable {G : Skeleton V} {s : V} {H : Skeleton W}

/-- A merge is a **bisimulation merge** when its coarsening is row-bijective: the production map of
every fine rule is a bijection onto the productions of its image. -/
def IsBisimulation (μ : Merge G s H) : Prop :=
  μ.toCoarsening.IsRowBijective

end Merge

/-! ### Pullback and cut preservation, on any coarsening -/

namespace GrammarCoarsening.Coarsening

variable {G : Skeleton V} {H : Skeleton W}

/-- The **pullback** of a production function on the coarse grammar (a charge or a share
vector) along the production map: the fine production reads the value of its image. -/
def pullProdFun (c : Coarsening G H) (f : H.ProdFun) : G.ProdFun :=
  fun R p => f (c.vmap R) (c.emap R p)

/-- Evaluating a pullback. -/
@[simp]
theorem pullProdFun_apply (c : Coarsening G H) (f : H.ProdFun) (R : V) (p : G.Production R) :
    c.pullProdFun f R p = f (c.vmap R) (c.emap R p) := rfl

section Components

variable [DecidableEq V] [DecidableEq W]

/-- A coarsening is **cut-preserving** when every component of the fine dependency graph maps
into a component of the coarse one, and a reference of a fine production lies inside the component
of its rule exactly when its image lies inside the component of the image rule. The cut
skeleton removes exactly the in-component references, so this is what keeps it relabelled. -/
def IsCutPreserving (c : Coarsening G H) : Prop :=
  (∀ R S : V, S ∈ Condensation.component G R → c.vmap S ∈ Condensation.component H (c.vmap R)) ∧
    ∀ (R : V) (p : G.Production R) (S : V), G.mult R p S ≠ 0 →
      (S ∈ Condensation.component G R ↔ c.vmap S ∈ Condensation.component H (c.vmap R))

end Components

end GrammarCoarsening.Coarsening

namespace Merge

variable {G : Skeleton V} {s : V} {H : Skeleton W}

/-! ### Production functions as vectors -/

/-- A production function read as a vector on the productions of the grammar. -/
def chargeVec (γ : G.ProdFun) : Prods G → ℝ := fun e => γ e.1 e.2

/-- Evaluating the vector of a production function. -/
@[simp]
theorem chargeVec_apply (γ : G.ProdFun) (e : Prods G) : chargeVec γ e = γ e.1 e.2 := rfl

/-! ### Lumping along the rule map -/

section Lumping

variable [DecidableEq W]

/-- The **column lumping** of a rule-indexed matrix along a rule map: the entry at a fine row
and a coarse column is the total of the row over the fiber of the column. -/
noncomputable def lumpColumns (ψ : V → W) (M : Matrix V V ℝ) : Matrix V W ℝ :=
  fun R B => ∑ S ∈ Finset.univ.filter (fun S => ψ S = B), M R S

omit [Fintype W] in
/-- Evaluating the column lumping. -/
theorem lumpColumns_apply (ψ : V → W) (M : Matrix V V ℝ) (R : V) (B : W) :
    lumpColumns ψ M R B = ∑ S ∈ Finset.univ.filter (fun S => ψ S = B), M R S := rfl

/-- A coarse matrix `M'` is **the lumping of** `M` along `ψ` when the row of `M'` at the image
of every fine rule is the column lumping of that rule's row. -/
def IsLumpingOf (ψ : V → W) (M : Matrix V V ℝ) (M' : Matrix W W ℝ) : Prop :=
  ∀ (R : V) (B : W), M' (ψ R) B = lumpColumns ψ M R B

end Lumping

/-! ### Corpora -/

section Corpus

variable {ι : Type*} [Fintype ι]

/-! ### Codelength under priced rows -/

variable (G) in
/-- The **codelength** of a corpus under a row table `Q`: `Σ_i −ln P_Q(τ_i)`, with `P_Q` the
probability of a derivation under `Q`. `Q` is read as given (a pricing output), never edited.
JUNK: a derivation of probability `0` contributes `0` (`Real.log 0 = 0`). -/
noncomputable def corpusCodelength {R : V} (Q : G.ProdFun) (𝒟 : ι → G.Derivation R) : ℝ :=
  ∑ i, -Real.log (ResidualLedger.treeProb G Q (𝒟 i))

variable (G) in
/-- The **priced codelength** of a corpus at a charge `γ` and a share vector `m`: its
codelength under the pricing output `G.chart γ m`. Inherits the junk value of the chart. -/
noncomputable def pricedCodelength {R : V} (γ m : G.ProdFun) (𝒟 : ι → G.Derivation R) : ℝ :=
  corpusCodelength G (G.chart γ m) 𝒟

open PricedGrammars.Skeleton in
/-- Descending the pullback of a coarse production function along a merge returns the function. -/
theorem descendCharge_pullProdFun {V : Type*} {W : Type*} [Fintype V] [Fintype W]
    {G : PricedGrammars.Skeleton V} {s : V}
    {H : PricedGrammars.Skeleton W} (μ : PricedGrammars.Merge G s H)
    (X : H.ProdFun) : μ.descendCharge (μ.pullProdFun X) = X := by
  funext A q
  obtain ⟨R, p, h⟩ := μ.emap_onto A q
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h'
  exact μ.descendCharge_apply (μ.chargeConsistent_pullback X) R p

section

variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq U]
variable {G : Skeleton V} {s : V} {H : Skeleton U}

/-- **A sum over the productions of a coarse rule is a sum over the fine productions over it**,
when the merge identifies no two fine productions over the rule. -/
theorem sum_production_eq_sum_fiber (μ : Merge G s H) (u : U) (F : Prods H → ℝ)
    (hinj : Set.InjOn μ.imgProd ↑(Finset.univ.filter (fun x : Prods G => μ.vmap x.1 = u))) :
    ∑ q : H.Production u, F ⟨u, q⟩ =
      ∑ x ∈ Finset.univ.filter (fun x : Prods G => μ.vmap x.1 = u), F (μ.imgProd x) := by
  classical
  rw [← Finset.sum_filter_fst F u, ← Finset.sum_image hinj]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro he
    obtain ⟨R, p, hRp⟩ := μ.emap_onto e.1 e.2
    exact ⟨⟨R, p⟩, (congrArg Sigma.fst hRp).trans he, hRp⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

end

end Corpus

end Merge

end PricedGrammars
