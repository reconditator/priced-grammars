/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Estimation.ShareEstimators
public import PricedGrammars.StructureChange.Merge

/-!
# The data term of a corpus, the estimate it is read at, and the fiber count

A structure change of a grammar is scored on a corpus by a two-part codelength: a model cost
that reads the skeleton, plus the codelength of the corpus under the rows the pricing outputs
at the share vector the corpus estimates. This file names three ingredients of that score.

* **The data term** `L(G, γ, m; 𝒟) = −Σ_{τ∈𝒟} ln P_{γ,m}(τ)`: at the full chart, the priced
  codelength `Merge.pricedCodelength` (on the cut skeleton, the codelength under the output of the
  cut chart); and at the masked grammar, the codelength under the re-priced output of `m` (the chart
  at `m`, at a closed share vector the pricing of its support at its face shares extended by zero,
  `Skeleton.maskLaw_faceShares_eq_chart`), on the full or the cut skeleton.
* **The estimate** of a corpus at a reading: the plug-in or the pooled estimate, on the full or
  on the cut skeleton.
* **The fiber count** along a coarsening `c : G' → G` with fine counts `N`: `n(R', p)`, the fine
  counts over the productions of `R'` sent to `p`. Splits, annotations and merges are
  coarsenings of this shape.

## Main definitions

* `ShareEstimate` — the plug-in or the pooled estimate; `Skeleton.Corpus.estimate` — the
  estimate of a corpus at a reading (full or cut skeleton).
* `Skeleton.cutPricedCodelength`, `Skeleton.dataTerm` — the full-chart data term;
  `Skeleton.maskedDataTerm` — the data term of the masked (re-priced) grammar.
* `GrammarCoarsening.Coarsening.fiberCount` — the fiber count of a fine rule at a production of
  its image.

## Main results

Definitional lemmas: the two readings of each data term (`Skeleton.dataTerm_false`,
`Skeleton.dataTerm_true`, `Skeleton.maskedDataTerm_false`,
`Skeleton.maskedDataTerm_true`), the four cases of the estimate
(`Skeleton.Corpus.estimate_false_plugIn` and its three siblings), and the unfolding of the
fiber count (`GrammarCoarsening.Coarsening.fiberCount_eq`). Besides those:

* `GrammarCoarsening.Coarsening.sum_mul_emap_eq_sum_fiberCount_mul` — a fine row summed against a
  function of the image production regroups by fiber counts.

## Modeling decisions

* **Rows are outputs, never refits.** The full-chart data term reads the rows `G.chart γ m` (on the
  cut skeleton, `(cutGraph G).chart γ m`); the masked data term reads the re-priced output
  `repricedOutput γ m` (on the cut skeleton, that of the cut skeleton), the chart at `m`, which at a
  closed share vector is the pricing of its support at its face shares extended by zero. The share
  vector a codelength is read at is an estimate of the corpus (`plugInEstimate`, `pooledEstimate` or
  their cut readings); no law is pushed forward along a tree map and refitted.
* **General charge, general shares.** Every data term takes the charge `γ` as a separate
  production function (the `cost` field is never read) and an arbitrary share vector `m`; the
  estimate takes the base shares `m⁰` used at unvisited rules. The cut reading covers
  component-supplied charges (for the Diversity family, its frozen charge passed as `γ`).
* **Corpora.** The data terms take any finite family `𝒟 : ι → G.Derivation R` of derivations;
  the estimate takes a `Corpus`. The fiber count takes any real count vector on the fine
  productions, weighted or not.

## Junk values

* The data terms inherit the junk values of `corpusCodelength` (a derivation of probability `0`
  contributes `0`), and of the chart (`chargedLfp`), which the masked data term reads as well; the
  estimates inherit theirs (Neumann-solve junk, share-row junk).

## Scope

Objects and definitional lemmas only. The model cost, the empirical cross-entropy, the two-part
codelength itself and the information terms of splits, annotations and merges are not defined
here. Nothing here proves that the plug-in estimate reproduces the corpus frequencies or
minimises the data term, nor any identity relating a structure change to a change of the data
term.

## Tags

codelength, two-part code, data term, plug-in shares, pooled shares, fiber count, coarsening
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

open GrammarCoarsening

/-! ### The estimate a codelength reads -/

/-- The **share estimate** a codelength is taken at: the plug-in estimate or the pooled
estimate of the corpus. -/
inductive ShareEstimate : Type where
  /-- The plug-in estimate: the share map at counts at the solve of the count system. -/
  | plugIn
  /-- The pooled estimate: the share map at counts at the pooled subtree charge. -/
  | pooled

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The data term -/

variable [DecidableEq V]

/-- **The codelength of a corpus on the cut skeleton** at a charge `γ` and shares `m`: its
codelength under the output `(cutGraph G).chart γ m` of the cut pricing, read on the productions
of `G` (every reference of `G` drawn). Inherits the junk values of the chart and of
`corpusCodelength`. -/
noncomputable def cutPricedCodelength {ι : Type*} [Fintype ι] {R : V} (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) : ℝ :=
  Merge.corpusCodelength G ((Condensation.cutGraph G).chart γ m) 𝒟

/-- **The data term** `L(G, γ, m; 𝒟) := −Σ_{τ∈𝒟} ln P_{γ,m}(τ)` at a reading: on the full skeleton
(`cut = false`) the priced codelength, on the cut skeleton (`cut = true`) the codelength under the
output of the cut pricing. Inherits the junk values of the chart and of `corpusCodelength`. -/
noncomputable def dataTerm {ι : Type*} [Fintype ι] {R : V} (cut : Bool) (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) : ℝ :=
  match cut with
  | false => Merge.pricedCodelength G γ m 𝒟
  | true => G.cutPricedCodelength γ m 𝒟

/-- On the full skeleton the data term is the priced codelength. -/
@[simp]
lemma dataTerm_false {ι : Type*} [Fintype ι] {R : V} (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) :
    G.dataTerm false γ m 𝒟 = Merge.pricedCodelength G γ m 𝒟 := rfl

/-- On the cut skeleton the data term is the codelength under the cut pricing's output. -/
@[simp]
lemma dataTerm_true {ι : Type*} [Fintype ι] {R : V} (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) : G.dataTerm true γ m 𝒟 = G.cutPricedCodelength γ m 𝒟 := rfl

/-- **The masked data term** `L(G_{A}, γ, m; 𝒟)` at a reading, with `A` the support of `m`: the
codelength of the corpus under the rows of the re-priced grammar of `m` (the chart at `m`, which at
a closed share vector is the pricing of its support at its face shares extended by zero), read on
the productions of `G`. On the full skeleton (`cut = false`) the rows are `G.repricedOutput γ m`; on
the cut skeleton (`cut = true`) they are the re-priced cut pricing
`(cutGraph G).repricedOutput γ m`. Inherits the junk values of the chart and of `corpusCodelength`.
-/
noncomputable def maskedDataTerm {ι : Type*} [Fintype ι] {R : V} (cut : Bool) (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) : ℝ :=
  match cut with
  | false => Merge.corpusCodelength G (G.repricedOutput γ m) 𝒟
  | true => Merge.corpusCodelength G ((Condensation.cutGraph G).repricedOutput γ m) 𝒟

/-- On the full skeleton the masked data term reads the re-priced output. -/
@[simp]
lemma maskedDataTerm_false {ι : Type*} [Fintype ι] {R : V} (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) :
    G.maskedDataTerm false γ m 𝒟 = Merge.corpusCodelength G (G.repricedOutput γ m) 𝒟 :=
  rfl

/-- On the cut skeleton the masked data term reads the re-priced cut output. -/
@[simp]
lemma maskedDataTerm_true {ι : Type*} [Fintype ι] {R : V} (γ m : G.ProdFun)
    (𝒟 : ι → G.Derivation R) :
    G.maskedDataTerm true γ m 𝒟 =
      Merge.corpusCodelength G ((Condensation.cutGraph G).repricedOutput γ m) 𝒟 := rfl

/-! ### The estimate of a corpus at a reading -/

namespace Corpus

variable {G} {s : V}

/-- **The estimate** of a corpus at a reading and a charge `γ`, with base shares `m⁰`: the
plug-in or pooled estimate on the full skeleton (`cut = false`), or its reading on the cut
skeleton (`cut = true`). -/
noncomputable def estimate (c : G.Corpus s) (cut : Bool) (e : ShareEstimate) (γ m0 : G.ProdFun) :
    G.ProdFun :=
  match cut, e with
  | false, .plugIn => c.plugInEstimate γ m0
  | false, .pooled => c.pooledEstimate γ m0
  | true, .plugIn => c.cutPlugInEstimate γ m0
  | true, .pooled => c.cutPooledEstimate γ m0

/-- The plug-in estimate on the full skeleton. -/
@[simp]
lemma estimate_false_plugIn (c : G.Corpus s) (γ m0 : G.ProdFun) :
    c.estimate false .plugIn γ m0 = c.plugInEstimate γ m0 := rfl

/-- The pooled estimate on the full skeleton. -/
@[simp]
lemma estimate_false_pooled (c : G.Corpus s) (γ m0 : G.ProdFun) :
    c.estimate false .pooled γ m0 = c.pooledEstimate γ m0 := rfl

/-- The plug-in estimate on the cut skeleton. -/
@[simp]
lemma estimate_true_plugIn (c : G.Corpus s) (γ m0 : G.ProdFun) :
    c.estimate true .plugIn γ m0 = c.cutPlugInEstimate γ m0 := rfl

/-- The pooled estimate on the cut skeleton. -/
@[simp]
lemma estimate_true_pooled (c : G.Corpus s) (γ m0 : G.ProdFun) :
    c.estimate true .pooled γ m0 = c.cutPooledEstimate γ m0 := rfl

end Corpus

variable {s : V} {n : ℕ}

end Skeleton

/-! ### The fiber count along a coarsening -/

namespace GrammarCoarsening.Coarsening

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : Skeleton V} {G' : Skeleton V'}

open Classical in
/-- **The fiber count** `n(R', p) := Σ_{q ∈ R', image of q = p} N(q)` of a fine rule `R'` at a
production `p` of its image: the fine counts over the productions of `R'` sent to `p`. -/
noncomputable def fiberCount (c : Coarsening G' G) (N : G'.ProdFun) (R' : V')
    (p : G.Production (c.vmap R')) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => c.emap R' q = p), N R' q

open Classical in
/-- Unfolding the fiber count. -/
lemma fiberCount_eq (c : Coarsening G' G) (N : G'.ProdFun) (R' : V') (p : G.Production (c.vmap R'))
    :
    c.fiberCount N R' p = ∑ q ∈ Finset.univ.filter (fun q => c.emap R' q = p), N R' q := rfl

/-- Summing the fine rows against a function of the image production regroups by the fibres. -/
theorem sum_mul_emap_eq_sum_fiberCount_mul (c : Coarsening G' G) (P' : G'.ProdFun) (R' : V')
    (h : G.Production (c.vmap R') → ℝ) :
    ∑ p', P' R' p' * h (c.emap R' p') = ∑ p, c.fiberCount P' R' p * h p := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (c.emap R')]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fiberCount_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]

end GrammarCoarsening.Coarsening

end PricedGrammars
