/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Sums and products over a random finite index set

Let `(X j)` be a family of random variables indexed by a countable type, and let `S` be a random
finite set of indices which, together with a weight `g`, is measurable for a σ-algebra `𝓖`
independent of the family. Then expectations over `S` are computed by freezing `S` at its value and
integrating the family alone: for mutually independent `X j` the product over `S` of `f j (X j)` has
the expectation of the product of the means `𝔼[f j (X j)]` (the multitype random-sum lemma). The
same holds for the sum (Wald's identity, with no independence among the `X j`) and, again for
mutually independent `X j`, for the square of the sum (Wald's second identity) and for the square of
a centred sum, each with the weight `g`. With `S = range N` these are the one-count identities
`ProbabilityTheory.lintegral_pow_sum_range_eq_of_indepFun`,
`ProbabilityTheory.lintegral_mul_sum_range_eq_of_indep` and
`ProbabilityTheory.lintegral_ofReal_sq_sum_range_eq_of_indepFun`; in a multitype branching process
the index set of a generation is the set of pairs (type, rank) with rank below the count of that
type (`measurableSet_biUnion_singleton_product_range_eq`).

## Main results

Throughout, `𝓖 ≤ mΩ`, every `X j` is measurable, the family is independent of `𝓖`
(`Indep 𝓖 (MeasurableSpace.comap (fun ω j ↦ X j ω) MeasurableSpace.pi) P`), every event
`{S = s}` is in `𝓖`, and the weight `g` is `𝓖`-measurable.

* `ProbabilityTheory.lintegral_mul_comp_eq_of_indep` — **freezing an independent countably
  valued index**: for `T` countably valued with `{T = b}` in `𝓖` and `Z` independent of `𝓖`,
  `𝔼[g · F (T, Z)] = 𝔼[g · c (T)]` with `c b = 𝔼[F (b, Z)]`, in `ℝ≥0∞`.
* `ProbabilityTheory.lintegral_mul_prod_finset_eq_of_indep`,
  `ProbabilityTheory.lintegral_prod_finset_eq_of_indep` — **the product form**: for mutually
  independent `X j` (`iIndepFun X P`) and `𝔼[f j (X j)] = c j`,
  `𝔼[g · ∏_{j ∈ S} f j (X j)] = 𝔼[g · ∏_{j ∈ S} c j]` in `ℝ≥0∞`;
  `ProbabilityTheory.integral_mul_prod_finset_eq_of_indep`,
  `ProbabilityTheory.integral_prod_finset_eq_of_indep` — the real form for `f j` valued in
  `[0, 1]` and an integrable real weight `g` (of any sign).
* `ProbabilityTheory.lintegral_mul_sum_finset_eq_of_indep`,
  `ProbabilityTheory.lintegral_sum_finset_eq_of_indep` — **Wald's identity**:
  `𝔼[g · ∑_{j ∈ S} f j (X j)] = 𝔼[g · ∑_{j ∈ S} c j]` in `ℝ≥0∞`, with no independence among the
  `X j`.
* `ProbabilityTheory.lintegral_mul_sq_sum_finset_eq_of_indep` — **Wald's second identity**: for
  mutually independent `X j` with `𝔼[f j (X j)] = a j` and `𝔼[f j (X j) ^ 2] = b j`,
  `𝔼[g · (∑_{j ∈ S} f j (X j))²] = 𝔼[g · ∑_{i, j ∈ S} (if i = j then b i else a i a j)]` in
  `ℝ≥0∞`.
* `ProbabilityTheory.lintegral_mul_ofReal_sq_sum_finset_eq_of_indep`,
  `ProbabilityTheory.lintegral_ofReal_sq_sum_finset_eq_of_indep`,
  `ProbabilityTheory.integral_mul_sq_sum_finset_eq_of_indep`,
  `ProbabilityTheory.integral_sq_sum_finset_eq_of_indep` — **the centred second moment**: for
  mutually independent real `Y j` in `L²` with `𝔼[Y j] = 0` and `𝔼[(Y j)²] = σ j`,
  `𝔼[g · (∑_{j ∈ S} Y j)²] = 𝔼[g · ∑_{j ∈ S} σ j]`, in `ℝ≥0∞` and, for a nonnegative real
  weight, in `ℝ`.
* `Finset.prod_biUnion_singleton_product`, `Finset.sum_biUnion_singleton_product` — a product or sum
  over `s.biUnion (fun a ↦ {a} ×ˢ t a)` is the iterated product or sum over `a ∈ s`, `b ∈ t a`;
  `measurableSet_biUnion_singleton_product_range_eq` — the set of pairs `(R, i)` with `i < N ω R`
  (`R` in a finite type) has its events `{S = s}` in any σ-algebra making every count `N · R`
  measurable; `measurable_apply_of_measurableSet_eq` — `F (T ω) (Z ω)` is measurable for a
  measurable `Z`, measurable sections `F b` and a countably valued `T` with measurable fibres.

## Modeling decisions

* The index type `ι` is countable, so that `Finset ι` is countable and the law of `S` is a sum
  of point masses; the identities are proved by splitting over the values of `S` and using the
  independence of `{S = s} ∩ ·` and the family on each piece.
* The measurability of `S` is stated through its fibres `{ω | S ω = s}`, so no σ-algebra on
  `Finset ι` is needed. The independence of the family from `𝓖` is that of the whole family
  `ω ↦ (X j ω)_j`, as in the one-count weighted identity.
* The family need not be identically distributed: only the means `c j` (or `a j`, `b j`, `σ j`)
  enter, index by index. The product and second-moment forms assume mutual independence
  (`iIndepFun`); Wald's identity assumes none.
* The identities are stated in `ℝ≥0∞` with an `ℝ≥0∞` weight; the real product form follows from
  the bound `0 ≤ f j ≤ 1` and the splitting of the weight into its positive and negative parts;
  the real centred form holds for a nonnegative weight with no integrability hypothesis, both
  sides being the `toReal` of equal lower integrals.
* For a multitype process the index type is `V × ℕ` (type, rank) and the index set is
  `univ.biUnion (fun R ↦ {R} ×ˢ range (N ω R))`; `Finset.sum_biUnion_singleton_product` turns
  a sum over it into `∑ R, ∑ i ∈ range (N ω R), ·`.

## Scope

* The index set is measurable for a σ-algebra independent of the family; index sets given by
  stopping times and counts that depend on the summands are not covered.
* Wald's identity and Wald's second identity are stated in `ℝ≥0∞` only (no real form); the real
  product form needs `f j` valued in `[0, 1]`, and the real weighted centred form needs a
  nonnegative weight.
* The second-moment forms assume mutual independence, although the cross terms only use the
  independence of pairs; a pairwise-independent version is not stated.

## References

* A. Wald, *On cumulative sums of random variables*, Ann. Math. Statist. 15 (1944).
* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963, Chapter II.
* K. B. Athreya, P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V.

## Tags

random sum, Wald's identity, random finite set, independence, multitype branching process
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped ENNReal

/-- **A product over a union of slices is the iterated product**: the product of `f` over
`s.biUnion (fun a ↦ {a} ×ˢ t a)` is the product over `a ∈ s` of the product over `b ∈ t a` of
`f (a, b)`. -/
@[to_additive /-- **A sum over a union of slices is the iterated sum**: the sum of `f` over
`s.biUnion (fun a ↦ {a} ×ˢ t a)` is the sum over `a ∈ s` of the sum over `b ∈ t a` of
`f (a, b)`. -/]
theorem Finset.prod_biUnion_singleton_product {γ α β : Type*} [DecidableEq γ] [DecidableEq α]
    [CommMonoid β] (s : Finset γ) (t : γ → Finset α) (f : γ × α → β) :
    ∏ p ∈ s.biUnion (fun a => {a} ×ˢ t a), f p = ∏ a ∈ s, ∏ b ∈ t a, f (a, b) :=
  prod_finset_product _ s t fun p => by
    simp only [mem_biUnion, mem_product, mem_singleton]
    exact ⟨fun ⟨a, ha, h1, h2⟩ => h1 ▸ ⟨ha, h2⟩, fun ⟨h1, h2⟩ => ⟨p.1, h1, rfl, h2⟩⟩

variable {Ω : Type*} {𝓖 mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The pairs `(R, i)` with `i < N ω R` form a random finite set whose events `{S = s}` are
measurable for any σ-algebra making every count `N · R` measurable. -/
theorem measurableSet_biUnion_singleton_product_range_eq {V : Type*} [Fintype V]
    [DecidableEq V] {N : Ω → V → ℕ} (hN : ∀ R, Measurable[𝓖] fun ω => N ω R)
    (s : Finset (V × ℕ)) :
    MeasurableSet[𝓖] {ω | (univ : Finset V).biUnion (fun R => {R} ×ˢ range (N ω R)) = s} :=
  (measurable_pi_iff.2 hN) (Set.to_countable
    {n : V → ℕ | (univ : Finset V).biUnion (fun R => {R} ×ˢ range (n R)) = s}).measurableSet

/-- A function `F (T ω) (Z ω)` of a measurable `Z` and a countably valued `T` with measurable
fibres `{T = b}` is measurable as soon as each section `F b` is. -/
theorem measurable_apply_of_measurableSet_eq {β γ δ : Type*} [Countable β] [MeasurableSpace γ]
    [MeasurableSpace δ] {Z : Ω → γ} (hZ : Measurable[mΩ] Z) {T : Ω → β}
    (hT : ∀ b, MeasurableSet[mΩ] {ω | T ω = b}) {F : β → γ → δ} (hF : ∀ b, Measurable (F b)) :
    Measurable[mΩ] fun ω => F (T ω) (Z ω) := by
  intro A hA
  have h : (fun ω => F (T ω) (Z ω)) ⁻¹' A = ⋃ b, {ω | T ω = b} ∩ (fun ω => F b (Z ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨T ω, rfl, h⟩, fun ⟨b, hb, h⟩ => hb ▸ h⟩
  rw [h]
  exact MeasurableSet.iUnion fun b => (hT b).inter ((hF b).comp hZ hA)

namespace ProbabilityTheory

/-- **Conditioning on an independent countably valued index.** Let `T` (countably valued) and a
weight `g` be measurable for a σ-algebra `𝓖` independent of the random element `Z`. Then
`𝔼[g · F (T, Z)] = 𝔼[g · c (T)]` with `c b = 𝔼[F (b, Z)]`: the index may be frozen at its value
and the integral taken over `Z` alone. -/
theorem lintegral_mul_comp_eq_of_indep {β γ : Type*} [Countable β] {mγ : MeasurableSpace γ}
    (h𝓖 : 𝓖 ≤ mΩ) {Z : Ω → γ} (hZ : Measurable Z) (hind : Indep 𝓖 (mγ.comap Z) P)
    {T : Ω → β} (hT : ∀ b, MeasurableSet[𝓖] {ω | T ω = b}) {g : Ω → ℝ≥0∞}
    (hg : Measurable[𝓖] g) {F : β → γ → ℝ≥0∞} (hF : ∀ b, Measurable (F b)) :
    ∫⁻ ω, g ω * F (T ω) (Z ω) ∂P = ∫⁻ ω, g ω * ∫⁻ ω', F (T ω) (Z ω') ∂P ∂P := by
  set c : β → ℝ≥0∞ := fun b => ∫⁻ ω', F b (Z ω') ∂P
  have hgb : ∀ b, Measurable[𝓖] ({ω | T ω = b}.indicator g) := fun b => hg.indicator (hT b)
  have hFb : ∀ b, Measurable[mγ.comap Z] fun ω => F b (Z ω) := fun b =>
    (hF b).comp (comap_measurable Z)
  have hsplit : ∀ (H : β → Ω → ℝ≥0∞) ω,
      g ω * H (T ω) ω = ∑' b, {ω | T ω = b}.indicator g ω * H b ω := by
    intro H ω
    rw [tsum_eq_single (T ω) fun b hb => by simp [Set.indicator, Ne.symm hb]]
    simp [Set.indicator]
  calc ∫⁻ ω, g ω * F (T ω) (Z ω) ∂P
      = ∑' b, ∫⁻ ω, {ω | T ω = b}.indicator g ω * F b (Z ω) ∂P := by
        rw [lintegral_congr fun ω => hsplit (fun b ω => F b (Z ω)) ω]
        exact lintegral_tsum fun b =>
          (((hgb b).mono h𝓖 le_rfl).mul ((hF b).comp hZ)).aemeasurable
    _ = ∑' b, ∫⁻ ω, {ω | T ω = b}.indicator g ω * c b ∂P := by
        refine tsum_congr fun b => ?_
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace h𝓖
          hZ.comap_le hind (hgb b) (hFb b), lintegral_mul_const _ ((hgb b).mono h𝓖 le_rfl)]
    _ = ∫⁻ ω, g ω * c (T ω) ∂P := by
        rw [lintegral_congr fun ω => hsplit (fun b _ => c b) ω]
        exact (lintegral_tsum fun b => (((hgb b).mono h𝓖 le_rfl).mul_const _).aemeasurable).symm

variable {ι α : Type*} [Countable ι] {mα : MeasurableSpace α}

/-- **The product form over a random finite index set.** Let `(X j)` be independent, let the
random finite set `S` and the weight `g` be measurable for a σ-algebra `𝓖` independent of the
family, and let `𝔼[f j (X j)] = c j` for every `j`. Then
`𝔼[g · ∏_{j ∈ S} f j (X j)] = 𝔼[g · ∏_{j ∈ S} c j]`, in `ℝ≥0∞`. -/
theorem lintegral_mul_prod_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ≥0∞}
    (hg : Measurable[𝓖] g) {f : ι → α → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) {c : ι → ℝ≥0∞}
    (hc : ∀ j, ∫⁻ ω, f j (X j ω) ∂P = c j) :
    ∫⁻ ω, g ω * ∏ j ∈ S ω, f j (X j ω) ∂P = ∫⁻ ω, g ω * ∏ j ∈ S ω, c j ∂P := by
  refine (lintegral_mul_comp_eq_of_indep h𝓖 (measurable_pi_lambda _ hX) hind hS hg
    (F := fun s x => ∏ j ∈ s, f j (x j)) fun s =>
      Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)).trans
    (lintegral_congr fun ω => ?_)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (S ω) (fun j ω => f j (X j ω))
    (hXi.comp f hf) fun j => (hf j).comp (hX j)]
  simp only [hc]

/-- **The product form over a random finite index set**, unweighted: for independent `(X j)`, a
random finite set `S` independent of the family, and `𝔼[f j (X j)] = c j`,
`𝔼[∏_{j ∈ S} f j (X j)] = 𝔼[∏_{j ∈ S} c j]`, in `ℝ≥0∞`. -/
theorem lintegral_prod_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {f : ι → α → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) {c : ι → ℝ≥0∞} (hc : ∀ j, ∫⁻ ω, f j (X j ω) ∂P = c j) :
    ∫⁻ ω, ∏ j ∈ S ω, f j (X j ω) ∂P = ∫⁻ ω, ∏ j ∈ S ω, c j ∂P := by
  simpa only [one_mul] using lintegral_mul_prod_finset_eq_of_indep h𝓖 hX hXi hind hS
    (measurable_const (a := (1 : ℝ≥0∞))) hf hc

/-- **Wald's identity over a random finite index set.** Let the random finite set `S` and the
weight `g` be measurable for a σ-algebra `𝓖` independent of the family `(X j)`, and let
`𝔼[f j (X j)] = c j` for every `j`. Then `𝔼[g · ∑_{j ∈ S} f j (X j)] = 𝔼[g · ∑_{j ∈ S} c j]`, in
`ℝ≥0∞`. No independence among the `X j` is needed. -/
theorem lintegral_mul_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j))
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ≥0∞}
    (hg : Measurable[𝓖] g) {f : ι → α → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) {c : ι → ℝ≥0∞}
    (hc : ∀ j, ∫⁻ ω, f j (X j ω) ∂P = c j) :
    ∫⁻ ω, g ω * ∑ j ∈ S ω, f j (X j ω) ∂P = ∫⁻ ω, g ω * ∑ j ∈ S ω, c j ∂P := by
  refine (lintegral_mul_comp_eq_of_indep h𝓖 (measurable_pi_lambda _ hX) hind hS hg
    (F := fun s x => ∑ j ∈ s, f j (x j)) fun s =>
      Finset.measurable_sum _ fun j _ => (hf j).comp (measurable_pi_apply j)).trans
    (lintegral_congr fun ω => ?_)
  rw [lintegral_finsetSum (S ω) (f := fun j ω' => f j (X j ω')) fun j _ => (hf j).comp (hX j)]
  simp only [hc]

/-- **Wald's identity over a random finite index set**, unweighted: for a random finite set `S`
independent of the family `(X j)` and `𝔼[f j (X j)] = c j`,
`𝔼[∑_{j ∈ S} f j (X j)] = 𝔼[∑_{j ∈ S} c j]`, in `ℝ≥0∞`. -/
theorem lintegral_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j))
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {f : ι → α → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) {c : ι → ℝ≥0∞} (hc : ∀ j, ∫⁻ ω, f j (X j ω) ∂P = c j) :
    ∫⁻ ω, ∑ j ∈ S ω, f j (X j ω) ∂P = ∫⁻ ω, ∑ j ∈ S ω, c j ∂P := by
  simpa only [one_mul] using lintegral_mul_sum_finset_eq_of_indep h𝓖 hX hind hS
    (measurable_const (a := (1 : ℝ≥0∞))) hf hc

/-- **Wald's second identity over a random finite index set.** Let `(X j)` be independent, let
the random finite set `S` and the weight `g` be measurable for a σ-algebra `𝓖` independent of
the family, and let `𝔼[f j (X j)] = a j` and `𝔼[(f j (X j))²] = b j`. Then
`𝔼[g · (∑_{j ∈ S} f j (X j))²] = 𝔼[g · ∑_{i, j ∈ S} (if i = j then b i else a i a j)]`, in
`ℝ≥0∞`. -/
theorem lintegral_mul_sq_sum_finset_eq_of_indep [DecidableEq ι] (h𝓖 : 𝓖 ≤ mΩ)
    {X : ι → Ω → α} (hX : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ≥0∞}
    (hg : Measurable[𝓖] g) {f : ι → α → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) {a b : ι → ℝ≥0∞}
    (ha : ∀ j, ∫⁻ ω, f j (X j ω) ∂P = a j) (hb : ∀ j, ∫⁻ ω, f j (X j ω) ^ 2 ∂P = b j) :
    ∫⁻ ω, g ω * (∑ j ∈ S ω, f j (X j ω)) ^ 2 ∂P =
      ∫⁻ ω, g ω * ∑ i ∈ S ω, ∑ j ∈ S ω, (if i = j then b i else a i * a j) ∂P := by
  have hm : ∀ j, Measurable fun ω => f j (X j ω) := fun j => (hf j).comp (hX j)
  refine (lintegral_mul_comp_eq_of_indep h𝓖 (measurable_pi_lambda _ hX) hind hS hg
    (F := fun s x => (∑ j ∈ s, f j (x j)) ^ 2) fun s =>
      (Finset.measurable_sum _ fun j _ => (hf j).comp (measurable_pi_apply j)).pow_const 2).trans
    (lintegral_congr fun ω => ?_)
  congr 1
  simp only [sq, sum_mul_sum]
  rw [lintegral_finsetSum (S ω) (f := fun i ω' => ∑ j ∈ S ω, f i (X i ω') * f j (X j ω'))
    fun i _ => Finset.measurable_sum _ fun j _ => (hm i).mul (hm j)]
  refine sum_congr rfl fun i _ => ?_
  rw [lintegral_finsetSum (S ω) (f := fun j ω' => f i (X i ω') * f j (X j ω'))
    fun j _ => (hm i).mul (hm j)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← hb i]
    simp only [sq]
  · rw [if_neg hij, ← ha i, ← ha j]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hm i) (hm j)
      ((hXi.indepFun hij).comp (hf i) (hf j))

/-- **The product form over a random finite index set**, real form. Let `(X j)` be independent,
let the random finite set `S` and an integrable weight `g` be measurable for a σ-algebra `𝓖`
independent of the family, and let `f j` take values in `[0, 1]` with `𝔼[f j (X j)] = c j`. Then
`𝔼[g · ∏_{j ∈ S} f j (X j)] = 𝔼[g · ∏_{j ∈ S} c j]`. -/
theorem integral_mul_prod_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ}
    (hg : Measurable[𝓖] g) (hgi : Integrable g P) {f : ι → α → ℝ} (hf : ∀ j, Measurable (f j))
    (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1) {c : ι → ℝ}
    (hc : ∀ j, ∫ ω, f j (X j ω) ∂P = c j) :
    ∫ ω, g ω * ∏ j ∈ S ω, f j (X j ω) ∂P = ∫ ω, g ω * ∏ j ∈ S ω, c j ∂P := by
  have := hXi.isProbabilityMeasure
  have hint : ∀ j, Integrable (fun ω => f j (X j ω)) P := fun j =>
    Integrable.of_bound ((hf j).comp (hX j)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hf0 j _)]; exact hf1 j _)
  have hc0 : ∀ j, 0 ≤ c j := fun j => hc j ▸ integral_nonneg fun ω => hf0 j _
  have hc1 : ∀ j, c j ≤ 1 := fun j => by
    rw [← hc j]
    calc ∫ ω, f j (X j ω) ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono (hint j) (integrable_const 1) fun ω => hf1 j _
      _ = 1 := by simp
  have hlc : ∀ j, ∫⁻ ω, ENNReal.ofReal (f j (X j ω)) ∂P = ENNReal.ofReal (c j) := fun j => by
    rw [← hc j, ofReal_integral_eq_lintegral_ofReal (hint j) (ae_of_all _ fun ω => hf0 j _)]
  have hZ : Measurable fun ω j => X j ω := measurable_pi_lambda _ hX
  have hS' : ∀ s, MeasurableSet {ω | S ω = s} := fun s => h𝓖 _ (hS s)
  set p : Ω → ℝ := fun ω => ∏ j ∈ S ω, f j (X j ω)
  set q : Ω → ℝ := fun ω => ∏ j ∈ S ω, c j
  have hp : Measurable p := measurable_apply_of_measurableSet_eq hZ hS'
    (F := fun s x => ∏ j ∈ s, f j (x j)) fun s =>
      Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
  have hq : Measurable q := measurable_apply_of_measurableSet_eq hZ hS'
    (F := fun s (_ : ι → α) => ∏ j ∈ s, c j) fun s => measurable_const
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => prod_nonneg fun j _ => hf0 j _
  have hq0 : ∀ ω, 0 ≤ q ω := fun ω => prod_nonneg fun j _ => hc0 j
  have hp1 : ∀ ω, |p ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (hp0 ω)]; exact prod_le_one (fun j _ => hf0 j _) fun j _ => hf1 j _
  have hq1 : ∀ ω, |q ω| ≤ 1 := fun ω => by
    rw [abs_of_nonneg (hq0 ω)]; exact prod_le_one (fun j _ => hc0 j) fun j _ => hc1 j
  have hpos : ∀ h : Ω → ℝ, Measurable[𝓖] h → (∀ ω, 0 ≤ h ω) →
      ∫ ω, h ω * p ω ∂P = ∫ ω, h ω * q ω ∂P := by
    intro h hh hh0
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hh0 ω) (hp0 ω))
        ((hh.mono h𝓖 le_rfl).mul hp).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hh0 ω) (hq0 ω))
        ((hh.mono h𝓖 le_rfl).mul hq).aestronglyMeasurable]
    congr 1
    simp only [p, q, ENNReal.ofReal_mul (hh0 _), ENNReal.ofReal_prod_of_nonneg fun j _ => hf0 j _,
      ENNReal.ofReal_prod_of_nonneg fun j _ => hc0 j]
    exact lintegral_mul_prod_finset_eq_of_indep h𝓖 hX hXi hind hS
      (ENNReal.measurable_ofReal.comp hh) (fun j => ENNReal.measurable_ofReal.comp (hf j)) hlc
  have hI : ∀ (h r : Ω → ℝ), Measurable h → Measurable r → (∀ ω, |h ω| ≤ |g ω|) →
      (∀ ω, |r ω| ≤ 1) → Integrable (fun ω => h ω * r ω) P := by
    intro h r hh hr hhg hr1
    refine hgi.mono (hh.mul hr).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |h ω| * |r ω| ≤ |g ω| * 1 := mul_le_mul (hhg ω) (hr1 ω) (abs_nonneg _) (abs_nonneg _)
      _ = |g ω| := mul_one _
  have hplus : Measurable[𝓖] fun ω => max (g ω) 0 := hg.max measurable_const
  have hminus : Measurable[𝓖] fun ω => max (-g ω) 0 := hg.neg.max measurable_const
  have hb1 : ∀ ω, |max (g ω) 0| ≤ |g ω| := fun ω => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hb2 : ∀ ω, |max (-g ω) 0| ≤ |g ω| := fun ω => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit : ∀ r : Ω → ℝ, ∀ ω, g ω * r ω = max (g ω) 0 * r ω - max (-g ω) 0 * r ω :=
    fun r ω => by rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have hm1 := hplus.mono h𝓖 le_rfl
  have hm2 := hminus.mono h𝓖 le_rfl
  calc ∫ ω, g ω * p ω ∂P
      = ∫ ω, max (g ω) 0 * p ω - max (-g ω) 0 * p ω ∂P := integral_congr_ae
        (ae_of_all _ (hsplit p))
    _ = ∫ ω, max (g ω) 0 * p ω ∂P - ∫ ω, max (-g ω) 0 * p ω ∂P :=
        integral_sub (hI _ _ hm1 hp hb1 hp1) (hI _ _ hm2 hp hb2 hp1)
    _ = ∫ ω, max (g ω) 0 * q ω ∂P - ∫ ω, max (-g ω) 0 * q ω ∂P := by
        rw [hpos _ hplus fun ω => le_max_right _ _, hpos _ hminus fun ω => le_max_right _ _]
    _ = ∫ ω, max (g ω) 0 * q ω - max (-g ω) 0 * q ω ∂P :=
        (integral_sub (hI _ _ hm1 hq hb1 hq1) (hI _ _ hm2 hq hb2 hq1)).symm
    _ = ∫ ω, g ω * q ω ∂P := integral_congr_ae (ae_of_all _ fun ω => (hsplit q ω).symm)

/-- **The product form over a random finite index set**, real unweighted form: for independent
`(X j)`, a random finite set `S` independent of the family, and `f j` valued in `[0, 1]` with
`𝔼[f j (X j)] = c j`, `𝔼[∏_{j ∈ S} f j (X j)] = 𝔼[∏_{j ∈ S} c j]`. -/
theorem integral_prod_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {X : ι → Ω → α}
    (hX : ∀ j, Measurable (X j)) (hXi : iIndepFun X P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => X j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {f : ι → α → ℝ}
    (hf : ∀ j, Measurable (f j)) (hf0 : ∀ j x, 0 ≤ f j x) (hf1 : ∀ j x, f j x ≤ 1) {c : ι → ℝ}
    (hc : ∀ j, ∫ ω, f j (X j ω) ∂P = c j) :
    ∫ ω, ∏ j ∈ S ω, f j (X j ω) ∂P = ∫ ω, ∏ j ∈ S ω, c j ∂P := by
  have := hXi.isProbabilityMeasure
  simpa only [one_mul] using integral_mul_prod_finset_eq_of_indep h𝓖 hX hXi hind hS
    (measurable_const (a := (1 : ℝ))) (integrable_const 1) hf hf0 hf1 hc

/-- **The second moment of a centred sum over a random finite index set.** Let `(Y j)` be
independent real variables, square-integrable with `𝔼[Y j] = 0` and `𝔼[(Y j)²] = σ j`, and let
the random finite set `S` and the weight `g` be measurable for a σ-algebra `𝓖` independent of
the family. Then `𝔼[g · (∑_{j ∈ S} Y j)²] = 𝔼[g · ∑_{j ∈ S} σ j]`, in `ℝ≥0∞`. -/
theorem lintegral_mul_ofReal_sq_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {Y : ι → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ≥0∞}
    (hg : Measurable[𝓖] g) (hY2 : ∀ j, MemLp (Y j) 2 P) (h0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {σ : ι → ℝ} (hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = σ j) :
    ∫⁻ ω, g ω * ENNReal.ofReal ((∑ j ∈ S ω, Y j ω) ^ 2) ∂P =
      ∫⁻ ω, g ω * ENNReal.ofReal (∑ j ∈ S ω, σ j) ∂P := by
  have := hYi.isProbabilityMeasure
  have hfix : ∀ s : Finset ι, ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ s, Y j ω) ^ 2) ∂P =
      ENNReal.ofReal (∑ j ∈ s, σ j) := by
    intro s
    have hmem : MemLp (fun ω => ∑ j ∈ s, Y j ω) 2 P := memLp_finsetSum _ fun j _ => hY2 j
    rw [← ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _)]
    congr 1
    have hmean : ∫ ω, ∑ j ∈ s, Y j ω ∂P = 0 := by
      rw [integral_finsetSum _ fun j _ => (hY2 j).integrable one_le_two]
      simp [h0]
    rw [← variance_of_integral_eq_zero hmem.aestronglyMeasurable.aemeasurable hmean]
    have hsum := IndepFun.variance_sum (s := s) (fun j _ => hY2 j)
      (fun i _ j _ hij => hYi.indepFun hij)
    have hfun : (∑ j ∈ s, Y j) = fun ω => ∑ j ∈ s, Y j ω := by
      ext ω; simp
    rw [hfun] at hsum
    rw [hsum]
    exact sum_congr rfl fun j _ => by
      rw [variance_of_integral_eq_zero (hY j).aemeasurable (h0 j), hσ j]
  refine (lintegral_mul_comp_eq_of_indep h𝓖 (measurable_pi_lambda _ hY) hind hS hg
    (F := fun s y => ENNReal.ofReal ((∑ j ∈ s, y j) ^ 2)) fun s =>
      ENNReal.measurable_ofReal.comp
        ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).pow_const 2)).trans
    (lintegral_congr fun ω => ?_)
  rw [hfix]

/-- **The second moment of a centred sum over a random finite index set**, unweighted: for
independent square-integrable centred `(Y j)` with `𝔼[(Y j)²] = σ j` and a random finite set `S`
independent of the family, `𝔼[(∑_{j ∈ S} Y j)²] = 𝔼[∑_{j ∈ S} σ j]`, in `ℝ≥0∞`. -/
theorem lintegral_ofReal_sq_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {Y : ι → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s})
    (hY2 : ∀ j, MemLp (Y j) 2 P) (h0 : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {σ : ι → ℝ} (hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = σ j) :
    ∫⁻ ω, ENNReal.ofReal ((∑ j ∈ S ω, Y j ω) ^ 2) ∂P =
      ∫⁻ ω, ENNReal.ofReal (∑ j ∈ S ω, σ j) ∂P := by
  simpa only [one_mul] using lintegral_mul_ofReal_sq_sum_finset_eq_of_indep h𝓖 hY hYi hind hS
    (measurable_const (a := (1 : ℝ≥0∞))) hY2 h0 hσ

/-- **The second moment of a centred sum over a random finite index set**, real form: for
independent square-integrable centred `(Y j)` with `𝔼[(Y j)²] = σ j`, and a random finite set
`S` and a nonnegative weight `g` measurable for a σ-algebra `𝓖` independent of the family,
`𝔼[g · (∑_{j ∈ S} Y j)²] = 𝔼[g · ∑_{j ∈ S} σ j]` (both sides `0` when not integrable). -/
theorem integral_mul_sq_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {Y : ι → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s}) {g : Ω → ℝ}
    (hg : Measurable[𝓖] g) (hg0 : ∀ ω, 0 ≤ g ω) (hY2 : ∀ j, MemLp (Y j) 2 P)
    (h0 : ∀ j, ∫ ω, Y j ω ∂P = 0) {σ : ι → ℝ} (hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = σ j) :
    ∫ ω, g ω * (∑ j ∈ S ω, Y j ω) ^ 2 ∂P = ∫ ω, g ω * ∑ j ∈ S ω, σ j ∂P := by
  have hσ0 : ∀ j, 0 ≤ σ j := fun j => hσ j ▸ integral_nonneg fun ω => sq_nonneg _
  have hZ : Measurable fun ω j => Y j ω := measurable_pi_lambda _ hY
  have hS' : ∀ s, MeasurableSet {ω | S ω = s} := fun s => h𝓖 _ (hS s)
  have hgm : Measurable g := hg.mono h𝓖 le_rfl
  have hl : Measurable fun ω => (∑ j ∈ S ω, Y j ω) ^ 2 :=
    measurable_apply_of_measurableSet_eq hZ hS' (F := fun s y => (∑ j ∈ s, y j) ^ 2) fun s =>
      (Finset.measurable_sum _ fun j _ => measurable_pi_apply j).pow_const 2
  have hr : Measurable fun ω => ∑ j ∈ S ω, σ j := measurable_apply_of_measurableSet_eq hZ hS'
    (F := fun s (_ : ι → ℝ) => ∑ j ∈ s, σ j) fun s => measurable_const
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => mul_nonneg (hg0 ω) (sq_nonneg _))
      (hgm.mul hl).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => mul_nonneg (hg0 ω) (sum_nonneg fun j _ => hσ0 j))
      (hgm.mul hr).aestronglyMeasurable]
  congr 1
  simp only [ENNReal.ofReal_mul (hg0 _)]
  exact lintegral_mul_ofReal_sq_sum_finset_eq_of_indep h𝓖 hY hYi hind hS
    (ENNReal.measurable_ofReal.comp hg) hY2 h0 hσ

/-- **The second moment of a centred sum over a random finite index set**, real unweighted
form: for independent square-integrable centred `(Y j)` with `𝔼[(Y j)²] = σ j` and a random
finite set `S` independent of the family, `𝔼[(∑_{j ∈ S} Y j)²] = 𝔼[∑_{j ∈ S} σ j]` (both sides
`0` when not integrable). -/
theorem integral_sq_sum_finset_eq_of_indep (h𝓖 : 𝓖 ≤ mΩ) {Y : ι → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hYi : iIndepFun Y P)
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω j => Y j ω) MeasurableSpace.pi) P)
    {S : Ω → Finset ι} (hS : ∀ s, MeasurableSet[𝓖] {ω | S ω = s})
    (hY2 : ∀ j, MemLp (Y j) 2 P) (h0 : ∀ j, ∫ ω, Y j ω ∂P = 0) {σ : ι → ℝ}
    (hσ : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = σ j) :
    ∫ ω, (∑ j ∈ S ω, Y j ω) ^ 2 ∂P = ∫ ω, ∑ j ∈ S ω, σ j ∂P := by
  simpa only [one_mul] using integral_mul_sq_sum_finset_eq_of_indep h𝓖 hY hYi hind hS
    (measurable_const (a := (1 : ℝ))) (fun _ => zero_le_one) hY2 h0 hσ

end ProbabilityTheory
