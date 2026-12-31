/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Monotone arcs through a compact set with no order gaps

In a partially ordered space whose order relation is closed, let `K` be a compact set that has no
order gaps — between any two of its points `c₁ < c₂` lies a third point of `K` — and that carries
a continuous real functional strictly increasing on `K`. Then any two points `a ≤ b` of `K` are
joined by a continuous monotone path `[0, 1] → K`, an arc (a strictly increasing closed embedding)
when `a ≠ b`, whose range is a maximal chain of `K` between `a` and `b`. On `[0, ∞]^ι` with `ι`
countable, such a functional exists below any vector finite at every coordinate.

## Main results

* `IsChain.closure` — in a partially ordered space with closed order, the closure of a chain is a
  chain.
* `exists_isChain_maximal_subset` — two comparable points of a set lie in a chain of the set that
  is maximal among the chains of the set (Hausdorff's maximality principle, relative to a set).
* `IsCompact.exists_monotone_arc` — the arc: for `K` compact with no order gaps and `f`
  continuous and strictly increasing on `K`, two points `a ≤ b` of `K` are joined by a continuous
  monotone path in `K` from `[0, 1]` whose range is a maximal chain of `K ∩ [a, b]`, strictly
  increasing and a closed embedding when `a ≠ b`.
* `ENNReal.exists_continuous_strictMonoOn_Iic` — for `ι` countable and `b : ι → [0, ∞]` finite at
  every coordinate, a continuous functional `(ι → [0, ∞]) → ℝ` strictly increasing on the vectors
  below `b` (product topology, pointwise order).

## Modeling decisions

* "Monotone" and "strictly increasing" are for the partial order of `X`; on `ι → [0, ∞]` this is
  the pointwise order, so a monotone path is nondecreasing at every coordinate.
* The path is parametrised by Mathlib's `unitInterval`; its parameter is the functional, rescaled
  affinely from `[f a, f b]` to `[0, 1]`.
* The functional on `ι → [0, ∞]` is `∑ 2^(-e i) · min(y i, b i) / (1 + b i)` for an injection
  `e : ι → ℕ`; truncation at `b i` makes each term continuous on the whole product.

## Scope

* The order relation is assumed closed (`OrderClosedTopology`) and the functional continuous on the
  whole space; weaker forms are not treated here.
* The functional on `ι → [0, ∞]` is built for countable `ι` only; uncountable index sets are not
  treated here.
* Uniqueness of the arc is not claimed: different maximal chains give different arcs.

## Tags

maximal chain, arc, compact, order closed topology, Zorn
-/

@[expose] public section

noncomputable section

open Set Topology

section Chain

variable {X : Type*} [PartialOrder X]

/-- **Hausdorff's maximality principle relative to a set.** Two comparable points `a ≤ b` of a set
`S` lie in a chain `M ⊆ S` that contains every chain of `S` containing it. -/
theorem exists_isChain_maximal_subset {S : Set X} {a b : X} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≤ b) :
    ∃ M : Set X, a ∈ M ∧ b ∈ M ∧ M ⊆ S ∧ IsChain (· ≤ ·) M ∧
      ∀ C ⊆ S, IsChain (· ≤ ·) C → M ⊆ C → C ⊆ M := by
  have hU : ∀ c ⊆ {C : Set X | C ⊆ S ∧ IsChain (· ≤ ·) C}, IsChain (· ⊆ ·) c →
      IsChain (· ≤ ·) (⋃₀ c) := by
    rintro c hc hcc x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
    rcases hcc.total hs ht with h | h
    · exact (hc ht).2 (h hxs) hyt hxy
    · exact (hc hs).2 hxs (h hyt) hxy
  obtain ⟨M, habM, hM⟩ := zorn_subset_nonempty {C : Set X | C ⊆ S ∧ IsChain (· ≤ ·) C}
    (fun c hc hcc _ ↦ ⟨⋃₀ c, ⟨sUnion_subset fun s hs ↦ (hc hs).1, hU c hc hcc⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩)
    {a, b} ⟨by simp [insert_subset_iff, ha, hb], IsChain.pair hab⟩
  exact ⟨M, habM (mem_insert _ _), habM (mem_insert_of_mem _ rfl), hM.1.1, hM.1.2,
    fun C hCS hC hMC ↦ hM.2 ⟨hCS, hC⟩ hMC⟩

variable [TopologicalSpace X] [OrderClosedTopology X]

/-- In a partially ordered space whose order relation is closed, the closure of a chain is a
chain. -/
theorem IsChain.closure {s : Set X} (hs : IsChain (· ≤ ·) s) :
    IsChain (· ≤ ·) (closure s) := by
  have hT : IsClosed {p : X × X | p.1 ≤ p.2 ∨ p.2 ≤ p.1} :=
    (isClosed_le continuous_fst continuous_snd).union (isClosed_le continuous_snd continuous_fst)
  have hsub : s ×ˢ s ⊆ {p : X × X | p.1 ≤ p.2 ∨ p.2 ≤ p.1} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rcases eq_or_ne a b with rfl | hab
    · exact Or.inl le_rfl
    · exact hs ha hb hab
  intro a ha b hb _
  have h := closure_minimal hsub hT
  rw [closure_prod_eq] at h
  exact h (show (a, b) ∈ _root_.closure s ×ˢ _root_.closure s from ⟨ha, hb⟩)

/-- **A monotone arc through a compact set with no order gaps.** Let `K` be compact in a partially
ordered space with closed order, with a third point of `K` strictly between any two points
`c₁ < c₂` of `K`, and let `f` be continuous and strictly increasing on `K`. Two points `a ≤ b` of
`K` are joined by a continuous monotone path `p : [0, 1] → K`; when `a ≠ b` it is strictly
increasing and a closed embedding (an arc). Its range is a maximal chain of `K ∩ [a, b]`: every
chain of `K ∩ [a, b]` containing the range is contained in it. -/
theorem IsCompact.exists_monotone_arc {K : Set X} (hK : IsCompact K) {f : X → ℝ}
    (hf : Continuous f) (hfK : StrictMonoOn f K)
    (hd : ∀ c₁ ∈ K, ∀ c₂ ∈ K, c₁ < c₂ → ∃ c ∈ K, c₁ < c ∧ c < c₂)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) :
    ∃ p : unitInterval → X, Continuous p ∧ Monotone p ∧ p 0 = a ∧ p 1 = b ∧ (∀ t, p t ∈ K) ∧
      (∀ C ⊆ K ∩ Icc a b, IsChain (· ≤ ·) C → range p ⊆ C → C ⊆ range p) ∧
      (a ≠ b → StrictMono p ∧ IsClosedEmbedding p) := by
  set S := K ∩ Icc a b with hSdef
  have hS : IsCompact S := hK.inter_right isClosed_Icc
  obtain ⟨M, haM, hbM, hMS, hMc, hMmax⟩ :=
    exists_isChain_maximal_subset (S := S) ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩ hab
  have hMcl : IsClosed M := closure_subset_iff_isClosed.mp
    (hMmax _ (closure_minimal hMS hS.isClosed) hMc.closure subset_closure)
  have hMK : IsCompact M := hS.of_isClosed_subset hMcl hMS
  have hfM : ∀ c ∈ M, ∀ d ∈ M, c < d → f c < f d :=
    fun c hc d hd h ↦ hfK (hMS hc).1 (hMS hd).1 h
  have hrefl : ∀ c ∈ M, ∀ d ∈ M, f c ≤ f d → c ≤ d := by
    intro c hc d hd h
    rcases eq_or_ne c d with rfl | hne
    · exact le_rfl
    rcases hMc hc hd hne with h' | h'
    · exact h'
    · exact absurd h (not_le.mpr (hfM d hd c hc (lt_of_le_of_ne h' hne.symm)))
  have himage : ∀ t ∈ Icc (f a) (f b), ∃ c ∈ M, f c = t := by
    intro t ht
    by_contra hnot
    push Not at hnot
    have hL : IsCompact (M ∩ f ⁻¹' Iic t) := hMK.inter_right (isClosed_Iic.preimage hf)
    have hU : IsCompact (M ∩ f ⁻¹' Ici t) := hMK.inter_right (isClosed_Ici.preimage hf)
    obtain ⟨c₁, ⟨hc₁M, hc₁t⟩, hc₁max⟩ := hL.exists_isMaxOn ⟨a, haM, ht.1⟩ hf.continuousOn
    obtain ⟨c₂, ⟨hc₂M, hc₂t⟩, hc₂min⟩ := hU.exists_isMinOn ⟨b, hbM, ht.2⟩ hf.continuousOn
    rw [isMaxOn_iff] at hc₁max
    rw [isMinOn_iff] at hc₂min
    have h1 : f c₁ < t := lt_of_le_of_ne hc₁t (hnot c₁ hc₁M)
    have h2 : t < f c₂ := lt_of_le_of_ne hc₂t (hnot c₂ hc₂M).symm
    have h12 : c₁ < c₂ := lt_of_le_of_ne (hrefl c₁ hc₁M c₂ hc₂M (by linarith))
      (by rintro rfl; linarith)
    obtain ⟨c, hcK, hc₁c, hcc₂⟩ := hd c₁ (hMS hc₁M).1 c₂ (hMS hc₂M).1 h12
    have hcS : c ∈ S := ⟨hcK, (hMS hc₁M).2.1.trans hc₁c.le, hcc₂.le.trans (hMS hc₂M).2.2⟩
    have hins : IsChain (· ≤ ·) (insert c M) := hMc.insert fun d hd _ ↦ by
      rcases le_total (f d) t with h | h
      · exact Or.inr ((hrefl d hd c₁ hc₁M (hc₁max d ⟨hd, h⟩)).trans hc₁c.le)
      · exact Or.inl (hcc₂.le.trans (hrefl c₂ hc₂M d hd (hc₂min d ⟨hd, h⟩)))
    have hcM : c ∈ M :=
      hMmax _ (insert_subset_iff.mpr ⟨hcS, hMS⟩) hins (subset_insert _ _) (mem_insert _ _)
    rcases le_total (f c) t with h | h
    · exact absurd (hc₁max c ⟨hcM, h⟩) (not_le.mpr (hfM _ hc₁M _ hcM hc₁c))
    · exact absurd (hc₂min c ⟨hcM, h⟩) (not_le.mpr (hfM _ hcM _ hc₂M hcc₂))
  have hfab : f a ≤ f b := hfK.monotoneOn ha hb hab
  have hinj : Function.Injective (fun c : M ↦ f c) := fun c d h ↦
    Subtype.ext (le_antisymm (hrefl _ c.2 _ d.2 h.le) (hrefl _ d.2 _ c.2 h.ge))
  have : CompactSpace M := isCompact_iff_compactSpace.mp hMK
  have he : Continuous (Equiv.ofInjective _ hinj) :=
    (hf.comp continuous_subtype_val).subtype_mk _
  set h := he.homeoOfEquivCompactToT2 with hh
  set s : unitInterval → ℝ := fun t ↦ f a + (t : ℝ) * (f b - f a) with hsdef
  have hs_mem : ∀ t, s t ∈ Set.range (fun c : M ↦ f c) := by
    intro t
    obtain ⟨c, hcM, hc⟩ := himage (s t) ⟨by
      have := mul_nonneg t.2.1 (sub_nonneg.mpr hfab); simp only [hsdef]; linarith, by
      have := mul_le_mul_of_nonneg_right t.2.2 (sub_nonneg.mpr hfab)
      simp only [hsdef]; linarith⟩
    exact ⟨⟨c, hcM⟩, hc⟩
  have hs_cont : Continuous s := continuous_const.add (continuous_subtype_val.mul continuous_const)
  set p : unitInterval → X := fun t ↦ (h.symm ⟨s t, hs_mem t⟩ : M) with hpdef
  have hpM : ∀ t, p t ∈ M := fun t ↦ (h.symm ⟨s t, hs_mem t⟩).2
  have hfp : ∀ t, f (p t) = s t := fun t ↦
    congrArg Subtype.val (h.apply_symm_apply ⟨s t, hs_mem t⟩)
  have hp_cont : Continuous p :=
    continuous_subtype_val.comp (h.symm.continuous.comp (hs_cont.subtype_mk _))
  have hp_eq : ∀ t, ∀ c ∈ M, f c = s t → p t = c := fun t c hc hfc ↦
    le_antisymm (hrefl _ (hpM t) _ hc (by rw [hfp, hfc]))
      (hrefl _ hc _ (hpM t) (by rw [hfp, hfc]))
  have hp_mono : Monotone p := by
    intro t t' htt'
    refine hrefl _ (hpM t) _ (hpM t') ?_
    rw [hfp, hfp]
    have : (t : ℝ) ≤ t' := htt'
    simp only [hsdef]
    nlinarith
  have hrange : range p = M := by
    refine Subset.antisymm (range_subset_iff.mpr hpM) fun c hc ↦ ?_
    have hfc : f c ∈ Icc (f a) (f b) := ⟨hfK.monotoneOn ha (hMS hc).1 (hMS hc).2.1,
      hfK.monotoneOn (hMS hc).1 hb (hMS hc).2.2⟩
    rcases hfab.lt_or_eq with hlt | heq
    · have hτ0 : 0 ≤ (f c - f a) / (f b - f a) := div_nonneg (by linarith [hfc.1]) (by linarith)
      have hτ1 : (f c - f a) / (f b - f a) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith [hfc.2])
      refine ⟨⟨_, hτ0, hτ1⟩, hp_eq _ c hc ?_⟩
      simp only [hsdef]
      field_simp
      ring
    · exact ⟨0, hp_eq 0 c hc (by simp [hsdef]; linarith [hfc.1, hfc.2])⟩
  refine ⟨p, hp_cont, hp_mono, hp_eq 0 a haM (by simp [hsdef]),
    hp_eq 1 b hbM (by simp [hsdef]), fun t ↦ (hMS (hpM t)).1, fun C hC hCc hpC ↦ ?_,
    fun hne ↦ ?_⟩
  · rw [hrange] at hpC ⊢
    exact hMmax C hC hCc hpC
  have hfab' : f a < f b := hfK ha hb (lt_of_le_of_ne hab hne)
  have hp_strict : StrictMono p := by
    intro t t' htt'
    refine lt_of_le_of_ne (hp_mono htt'.le) fun heq ↦ ?_
    have h1 := hfp t
    rw [heq, hfp] at h1
    have : (t : ℝ) < t' := htt'
    simp only [hsdef] at h1
    nlinarith
  exact ⟨hp_strict, hp_cont.isClosedEmbedding hp_strict.injective⟩

end Chain

namespace ENNReal

open scoped ENNReal

/-- **A strictly increasing continuous functional below a finite vector.** For a countable index
type `ι` and a vector `b : ι → [0, ∞]` finite at every coordinate, some continuous functional
`(ι → [0, ∞]) → ℝ` (product topology) is strictly increasing, for the pointwise order, on the
vectors below `b`. -/
theorem exists_continuous_strictMonoOn_Iic {ι : Type*} [Countable ι] {b : ι → ℝ≥0∞}
    (hb : ∀ i, b i ≠ ⊤) :
    ∃ f : (ι → ℝ≥0∞) → ℝ, Continuous f ∧ StrictMonoOn f (Iic b) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  set w : ι → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (e i) with hw_def
  have hw : Summable w := summable_geometric_two.comp_injective he
  have hw0 : ∀ i, 0 < w i := fun i ↦ by positivity
  set g : ι → (ι → ℝ≥0∞) → ℝ :=
    fun i y ↦ w i * ((b i).truncateToReal (y i) / (1 + (b i).toReal)) with hg_def
  have hg0 : ∀ i y, 0 ≤ g i y := fun i y ↦ by
    have := (hw0 i).le
    simp only [hg_def, truncateToReal]
    positivity
  have hg1 : ∀ i y, g i y ≤ w i := fun i y ↦ by
    have hle := truncateToReal_le (hb i) (x := y i)
    have h0 : 0 ≤ (b i).toReal := toReal_nonneg
    have hdiv : (b i).truncateToReal (y i) / (1 + (b i).toReal) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    simpa [hg_def] using mul_le_of_le_one_right (hw0 i).le hdiv
  have hgs : ∀ y, Summable (fun i ↦ g i y) :=
    fun y ↦ hw.of_nonneg_of_le (fun i ↦ hg0 i y) (fun i ↦ hg1 i y)
  refine ⟨fun y ↦ ∑' i, g i y, continuous_tsum (fun i ↦ ?_) hw (fun i y ↦ ?_), ?_⟩
  · exact continuous_const.mul
      (((continuous_truncateToReal (hb i)).comp (continuous_apply i)).div_const _)
  · rw [Real.norm_of_nonneg (hg0 i y)]
    exact hg1 i y
  · intro y hy z hz hyz
    obtain ⟨hyz', i, hi⟩ := Pi.lt_def.mp hyz
    have hpos : 0 < 1 + (b i).toReal := by have : 0 ≤ (b i).toReal := toReal_nonneg; linarith
    refine Summable.tsum_lt_tsum (i := i) (fun j ↦ ?_) ?_ (hgs y) (hgs z)
    · have := monotone_truncateToReal (hb j) (hyz' j)
      have hpos' : 0 ≤ 1 + (b j).toReal := by have : 0 ≤ (b j).toReal := toReal_nonneg; linarith
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hpos') (hw0 j).le
    · refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ hpos) (hw0 i)
      rw [truncateToReal_eq_toReal (hb i) (hy i), truncateToReal_eq_toReal (hb i) (hz i)]
      exact toReal_strict_mono (ne_top_of_le_ne_top (hb i) (hz i)) hi

end ENNReal
