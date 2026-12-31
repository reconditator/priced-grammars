/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Maxima of real vectors and of summable families in `[0, ∞]`

A family `f : α → [0, ∞]` with a finite total `Σ' f ≠ ⊤` attains its supremum (on a nonempty
type): only finitely many values exceed any positive level. Over a finite product of choice sets,
when each coordinate attains its supremum, the supremum of the product equals the product of the
suprema. The sum of a family in `[0, ∞]` is lower semicontinuous along a filter, and a series of
terms at most one and at most a geometric sequence is bounded by a cut plus a geometric tail.
The largest entry of a real vector is named as the real supremum of its entries.

## Main definitions

* `Real.vectorMax` — the largest entry `max_R W(R) = ⨆ R, W R` of a real vector.

## Main results

* `ENNReal.exists_max_of_tsum_ne_top` — a family of finite total has a largest
  value.
* `ENNReal.iSup_pi_prod` — `⨆ b, Π_i g_i (b i) = Π_i ⨆ w, g_i w`, when each
  coordinate attains its supremum.
* `ENNReal.eventually_lt_tsum_of_tendsto` — if every term of a family in `[0, ∞]` converges
  along a filter, every value strictly below the sum of the limits is eventually strictly below
  the sum (lower semicontinuity of the sum; no bound in the other direction is claimed).
* `ENNReal.tsum_le_of_le_one_of_le_geometric` — a series of terms at most `1` and at most a
  geometric sequence is at most the cut `L` plus the geometric tail from `L`.
* `Real.vectorMax_eq` — the unfolding of `Real.vectorMax`.

## Modeling decisions

* Values are in `[0, ∞]`. When some coordinate's choice set is empty, both sides of the product
  identity are `0`.
* JUNK VALUE: `Real.vectorMax` is Mathlib's real supremum, so it is `0` on an empty type and on
  an infinite type whose entries are unbounded above; on a nonempty finite type it is the
  largest entry.

## Scope

* The maximiser is not unique in general, and none is singled out.
* For `Real.vectorMax` this module states only the definition and its unfolding; no
  attainment or comparison lemma for it is given here.

## Tags

supremum, maximum, summable family, product, vector

-/

@[expose] public section
section

namespace ENNReal

open Filter in
open scoped ENNReal Topology in
/-- **A family of finite total mass attains its supremum.** The maximum is a
genuine maximum, not a limit: super-level sets are finite by the counting
bound, so a nonzero value confines the search to a finite set. The all-zero
family is not excluded — it attains its maximum at every point. -/
theorem exists_max_of_tsum_ne_top {α : Type*} [Nonempty α] {f : α → ENNReal}
    (hf : ∑' (a : α), f a ≠ ⊤) : ∃ a₀, ∀ (a : α), f a ≤ f a₀ := by
  by_cases hzero : ∀ a, f a = 0
  · exact ⟨Classical.arbitrary α, fun a => by
      simp [hzero a, hzero (Classical.arbitrary α)]⟩
  · push Not at hzero
    obtain ⟨a₁, ha₁⟩ := hzero
    obtain ⟨a₀, ha₀mem, ha₀⟩ :=
      Set.exists_max_image {a | f a₁ ≤ f a} f
        (ENNReal.finite_const_le_of_tsum_ne_top hf ha₁) ⟨a₁, le_refl (f a₁)⟩
    refine ⟨a₀, fun a => ?_⟩
    by_cases hmem : f a₁ ≤ f a
    · exact ha₀ a hmem
    · exact le_trans (not_le.mp hmem).le ha₀mem

open scoped ENNReal in
/-- **The supremum of a product over independent choices is the product of
the suprema**, over a finite index, whenever each coordinate attains its own
supremum. If some coordinate's choice set is empty the whole product of
choices is empty and both sides are `0` — not `1`, which is what a vacuous
reading of the statement would give. -/
theorem iSup_pi_prod {ι : Type*} [Fintype ι] {β : ι → Type*} (g : ∀ i, β i → ℝ≥0∞)
    (hatt : ∀ i, Nonempty (β i) → ∃ w : β i, ∀ w' : β i, g i w' ≤ g i w) :
    ⨆ b : (∀ i, β i), ∏ i, g i (b i) = ∏ i, ⨆ w : β i, g i w := by
  by_cases hne : ∀ i, Nonempty (β i)
  · have hmax : ∀ i, ∃ w : β i, ∀ w' : β i, g i w' ≤ g i w := fun i => hatt i (hne i)
    choose m hm using hmax
    refine le_antisymm (iSup_le fun b => Finset.prod_le_prod' fun i _ => le_iSup _ (b i)) ?_
    have hval : ∀ i, ⨆ w : β i, g i w = g i (m i) := fun i =>
      le_antisymm (iSup_le (hm i)) (le_iSup (g i) (m i))
    calc ∏ i, ⨆ w : β i, g i w = ∏ i, g i (m i) := Finset.prod_congr rfl fun i _ => hval i
      _ ≤ ⨆ b : (∀ i, β i), ∏ i, g i (b i) := le_iSup (fun b : (∀ i, β i) => ∏ i, g i (b i)) m
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hempty : IsEmpty (∀ i, β i) := ⟨fun b => hi₀.false (b i₀)⟩
    rw [iSup_of_empty, Finset.prod_eq_zero (Finset.mem_univ i₀) (iSup_of_empty _), bot_eq_zero]

open Filter Set Topology in
open scoped Topology BigOperators in
/-- **Sums in `[0, ∞]` are lower semicontinuous under termwise convergence**: if every term
converges along a filter, then every value strictly below the sum of the limits is eventually
strictly below the sum. -/
theorem eventually_lt_tsum_of_tendsto {ι : Type*} {α : Type*} {l : Filter α} {f : α → ι → ENNReal}
    {g : ι → ENNReal} (h : ∀ (i : ι), Filter.Tendsto (fun a ↦ f a i) l (nhds (g i))) {K : ENNReal}
    (hK : K < ∑' (i : ι), g i) : ∀ᶠ (a : α) in l, K < ∑' (i : ι), f a i := by
  rw [ENNReal.tsum_eq_iSup_sum] at hK
  obtain ⟨F, hF⟩ := lt_iSup_iff.1 hK
  have hlim : Tendsto (fun a => ∑ i ∈ F, f a i) l (𝓝 (∑ i ∈ F, g i)) :=
    tendsto_finsetSum F fun i _ => h i
  filter_upwards [hlim.eventually (lt_mem_nhds hF)] with a ha
  exact ha.trans_le (ENNReal.sum_le_tsum F)

open Filter in
open scoped NNReal Topology in
/-- **A capped geometric series**: terms at most `1` and at most `a·ρ^i` sum to at most
`L + a·ρ^L·(1 − ρ)⁻¹`, for every cut `L` (the first `L` terms by `1`, the rest by the geometric
tail). -/
theorem tsum_le_of_le_one_of_le_geometric {s : ℕ → ENNReal} {a ρ : ENNReal}
    (h1 : ∀ (i : ℕ), s i ≤ (1 : ENNReal)) (h2 : ∀ (i : ℕ), s i ≤ a * ρ ^ i) (L : ℕ) : ∑' (i : ℕ), s
    i ≤ (↑L : ENNReal) + a * ρ ^ L * ((1 : ENNReal) - ρ)⁻¹ := by
  rw [← (ENNReal.summable : Summable fun i => s (i + L)).sum_add_tsum_nat_add']
  refine add_le_add ?_ ?_
  · calc ∑ i ∈ Finset.range L, s i ≤ ∑ _i ∈ Finset.range L, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = L := by simp
  · calc ∑' i, s (i + L) ≤ ∑' i, a * ρ ^ L * ρ ^ i :=
          ENNReal.tsum_le_tsum fun i => (h2 (i + L)).trans_eq (by rw [pow_add]; ring)
      _ = a * ρ ^ L * (1 - ρ)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end ENNReal

end

/-! ### The largest entry of a real vector -/

section

namespace Real

/-- **The largest entry** `max_R W(R)` of a vector, as a real supremum (on a nonempty finite
type, the largest entry). JUNK VALUE: `0` on an empty type, and on an infinite
type where the entries are unbounded above. -/
noncomputable def vectorMax {V : Type*} (W : V → ℝ) : ℝ :=
  ⨆ R, W R

/-- Unfolding `Real.vectorMax`. -/
lemma vectorMax_eq {V : Type*} (W : V → ℝ) : Real.vectorMax W = ⨆
    R,
    W R := rfl

end Real

end
