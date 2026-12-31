/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.RealRadiusContinuity
import PricedGrammars.Classical.NonnegMatrix.SubstochasticLeak

/-!
# Spectral radius one of a row-substochastic matrix: a class that loses no mass

A real matrix is row-substochastic when its entries are nonnegative and its row sums at most one.
Its spectral radius is one exactly when some nonempty set of indices keeps the whole mass of each of
its rows inside itself. Along a sequence of such matrices the condition is read at the subsequential
limits.

## Main definitions

* `Matrix.HasLeaklessClass` — a nonempty `C` with `Σ_{S∈C} A(R,S) = 1` for every `R ∈ C`.

## Main results

* `Matrix.realRadius_eq_one_iff_hasLeaklessClass` — `ρ(A) = 1` iff `A.HasLeaklessClass`.
* `Matrix.limsup_realRadius_eq_one_iff`, `Matrix.frequently_lt_realRadius_iff` — on a nonempty index
  type, `limsup ρ(A_n) = 1` iff some subsequential limit has a closed class without leak.
* `Matrix.tendsto_realRadius_one_iff` — `ρ(A_n) → 1` iff every subsequential limit has one.
* `Matrix.isCompact_substochastic`, `Matrix.exists_tendsto_subseq`,
  `Matrix.substochastic_of_tendsto` — the row-substochastic matrices form a compact set, so
  subsequential limits exist and are row-substochastic.
* `Matrix.continuous_realRadius` — the real spectral radius is continuous.
* `Real.limsup_eq_one_iff_frequently` — for a sequence in `[0, 1]`, limsup one means values above
  every `1 - ε` infinitely often.
* `Finset.sum_mixture_eq_one_iff` — a mixture of families of mass at most one keeps mass one on a
  set iff every family of positive weight does.

## Modeling decisions

* The radius is `Matrix.realRadius`; a class is a nonempty `Finset` of indices, and it need not be
  strongly connected; the topology on matrices is the product topology.

## Scope

* Finite index types. Row sums at most one are assumed throughout; no rate is given for the
  approach of the radius to one.

## Tags

nonnegative matrix, substochastic matrix, spectral radius, closed class
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matrix has a **closed class without leak** when some nonempty set `C` of indices keeps the
whole mass of every one of its own rows inside itself: `Σ_{S∈C} A(R,S) = 1` for every `R ∈ C`. -/
def HasLeaklessClass (A : Matrix V V ℝ) : Prop :=
  ∃ C : Finset V, C.Nonempty ∧ ∀ R ∈ C, ∑ S ∈ C, A R S = 1

/-- A nonnegative matrix with row sums at most one and a closed class without leak has radius
one. -/
theorem realRadius_eq_one_of_hasLeaklessClass {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) (h : A.HasLeaklessClass) : A.realRadius = 1 := by
  obtain ⟨C, hC, hCR⟩ := h
  have : Nonempty V := ⟨hC.choose⟩
  refine le_antisymm ?_ ?_
  · refine realRadius_le_of_mulVec_le hA (fun _ => one_pos) zero_le_one fun i => ?_
    simpa [Matrix.mulVec, dotProduct] using hrow i
  · refine le_trans ?_ (componentRadius_le_realRadius hA C)
    exact le_componentRadius_of_le_sum_comp hA hC (fun _ _ => one_pos) zero_le_one
      fun R hR => by simpa using (hCR R hR).ge

/-- **Radius one is a closed class without leak.** A nonnegative matrix with row sums at most one
has real spectral radius `1` iff some nonempty set of indices keeps the whole mass of each of its
rows inside itself. -/
theorem realRadius_eq_one_iff_hasLeaklessClass {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j ≤ 1) : A.realRadius = 1 ↔ A.HasLeaklessClass := by
  refine ⟨fun h1 => ?_, realRadius_eq_one_of_hasLeaklessClass hA hrow⟩
  by_contra hno
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    rw [realRadius_eq_zero_of_isEmpty] at h1
    exact zero_ne_one h1
  have hdef : ∀ C : Finset V, C.Nonempty → ∃ R ∈ C, ∑ S ∈ C, A R S < 1 := by
    intro C hC
    by_contra hc
    simp only [not_exists, not_and, not_lt] at hc
    refine hno ⟨C, hC, fun R hR => le_antisymm ?_ (hc R hR)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun _ _ _ => hA _ _)).trans (hrow R)
  classical
  let mC : Finset V → ℝ := fun C =>
    if h : C.Nonempty then C.inf' h (fun R => ∑ S ∈ C, A R S) else 0
  have hmC : ∀ C : Finset V, C.Nonempty → mC C < 1 := by
    intro C hC
    simp only [mC, dif_pos hC]
    obtain ⟨R, hR, hlt⟩ := hdef C hC
    exact (Finset.inf'_le _ hR).trans_lt hlt
  obtain ⟨C0, hC0, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun C : Finset V => C.Nonempty) mC
    ⟨{hV.some}, by simp⟩
  have hC0' : C0.Nonempty := (Finset.mem_filter.1 hC0).2
  have hδ : 0 < 1 - mC C0 := sub_pos.2 (hmC C0 hC0')
  have hlt : spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
    refine spectralRadius_lt_one_of_deficient (δ := min (1 - mC C0) 1) hA hrow
      (lt_min hδ one_pos) (min_le_right _ _) fun C hC => ?_
    obtain ⟨R, hR, hRe⟩ := Finset.exists_mem_eq_inf' hC (fun R => ∑ S ∈ C, A R S)
    refine ⟨R, hR, ?_⟩
    have h1 : mC C ≤ mC C0 := hmax C (by simp [hC])
    have h2 : mC C = ∑ S ∈ C, A R S := by simp only [mC, dif_pos hC]; exact hRe
    have := min_le_left (1 - mC C0) 1
    linarith
  exact (realRadius_lt_one_iff A).2 hlt |>.ne h1

omit [DecidableEq V] in
/-- The set of nonnegative matrices with row sums at most one is compact. -/
theorem isCompact_substochastic :
    IsCompact {A : Matrix V V ℝ | (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1} := by
  have hbox : IsCompact (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox ?_ ?_
  · have h1 : IsClosed {A : Matrix V V ℝ | ∀ i j, 0 ≤ A i j} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (continuous_apply_apply i j)
    have h2 : IsClosed {A : Matrix V V ℝ | ∀ i, ∑ j, A i j ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        (continuous_finsetSum _ fun j _ => continuous_apply_apply i j) continuous_const
    exact h1.inter h2
  · rintro A ⟨h0, h1⟩ i - j -
    refine ⟨h0 i j, ?_⟩
    exact (Finset.single_le_sum (fun k _ => h0 i k) (Finset.mem_univ j)).trans (h1 i)

omit [DecidableEq V] in
/-- Every sequence of nonnegative matrices with row sums at most one has a convergent subsequence,
with a limit of the same kind. -/
theorem exists_tendsto_subseq {A : ℕ → Matrix V V ℝ} (h0 : ∀ n i j, 0 ≤ A n i j)
    (h1 : ∀ n i, ∑ j, A n i j ≤ 1) :
    ∃ A' : Matrix V V ℝ, (∀ i j, 0 ≤ A' i j) ∧ (∀ i, ∑ j, A' i j ≤ 1) ∧
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun n => A (ψ n)) atTop (𝓝 A') := by
  have hK : IsCompact {A : V → V → ℝ | (∀ i j, 0 ≤ A i j) ∧ ∀ i, ∑ j, A i j ≤ 1} :=
    isCompact_substochastic (V := V)
  let B : ℕ → V → V → ℝ := fun n => A n
  obtain ⟨A', ⟨ha0, ha1⟩, ψ, hψ, ht⟩ :=
    hK.tendsto_subseq (x := B) fun n => ⟨h0 n, h1 n⟩
  exact ⟨A', ha0, ha1, ψ, hψ, ht⟩

/-- A nonnegative matrix with row sums at most one has radius at most one. -/
theorem realRadius_le_one_of_substochastic [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ 1) : A.realRadius ≤ 1 :=
  realRadius_le_of_mulVec_le hA (fun _ => one_pos) zero_le_one fun i => by
    simpa [Matrix.mulVec, dotProduct] using hrow i

omit [DecidableEq V] in
/-- The limit of nonnegative matrices with row sums at most one is again one. -/
theorem substochastic_of_tendsto {B : ℕ → Matrix V V ℝ} {A' : Matrix V V ℝ}
    (h0 : ∀ n i j, 0 ≤ B n i j) (h1 : ∀ n i, ∑ j, B n i j ≤ 1)
    (ht : Tendsto B atTop (𝓝 A')) :
    (∀ i j, 0 ≤ A' i j) ∧ ∀ i, ∑ j, A' i j ≤ 1 := by
  have hent : ∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (A' i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto A').comp ht
  refine ⟨fun i j => ge_of_tendsto (hent i j) (Eventually.of_forall fun n => h0 n i j),
    fun i => le_of_tendsto (tendsto_finsetSum _ fun j _ => hent i j)
      (Eventually.of_forall fun n => h1 n i)⟩

/-- The real spectral radius is continuous on real matrices over a nonempty index type. -/
theorem continuous_realRadius [Nonempty V] :
    Continuous fun A : Matrix V V ℝ => A.realRadius :=
  continuous_toReal_spectralRadius_real

/-- **Radii accumulating at one.** For a sequence of nonnegative matrices with row sums at most
one, the radii exceed `1 - ε` infinitely often for every `ε > 0` iff some subsequence converges to
a matrix with a closed class without leak. -/
theorem frequently_lt_realRadius_iff [Nonempty V] {A : ℕ → Matrix V V ℝ}
    (h0 : ∀ n i j, 0 ≤ A n i j) (h1 : ∀ n i, ∑ j, A n i j ≤ 1) :
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, 1 - ε < (A n).realRadius) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A' : Matrix V V ℝ,
        Tendsto (fun n => A (φ n)) atTop (𝓝 A') ∧ A'.HasLeaklessClass := by
  constructor
  · intro h
    have key : ∀ k : ℕ, ∃ᶠ n in atTop, 1 - 1 / ((k : ℝ) + 1) < (A n).realRadius :=
      fun k => h _ (by positivity)
    obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently key
    obtain ⟨A', ha0, ha1, ψ, hψ, ht⟩ := exists_tendsto_subseq (A := fun n => A (φ n))
      (fun _ => h0 _) (fun _ => h1 _)
    refine ⟨φ ∘ ψ, hφ.comp hψ, A', ht, ?_⟩
    have hcont : Tendsto (fun n => (A (φ (ψ n))).realRadius) atTop (𝓝 A'.realRadius) :=
      ((continuous_realRadius (V := V)).tendsto A').comp ht
    have hlow : Tendsto (fun n : ℕ => 1 - 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 1) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
    have hlim : Tendsto (fun n => (A (φ (ψ n))).realRadius) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n => (hφP (ψ n)).le)
        (fun n => realRadius_le_one_of_substochastic (h0 _) (h1 _))
    exact (realRadius_eq_one_iff_hasLeaklessClass ha0 ha1).1 (tendsto_nhds_unique hcont hlim)
  · rintro ⟨φ, hφ, A', ht, hc⟩ ε hε
    obtain ⟨ha0, ha1⟩ := substochastic_of_tendsto (fun n => h0 (φ n)) (fun n => h1 (φ n)) ht
    have hcont : Tendsto (fun n => (A (φ n)).realRadius) atTop (𝓝 A'.realRadius) :=
      ((continuous_realRadius (V := V)).tendsto A').comp ht
    rw [realRadius_eq_one_of_hasLeaklessClass ha0 ha1 hc] at hcont
    have hev : ∀ᶠ n in atTop, 1 - ε < (A (φ n)).realRadius :=
      hcont.eventually (lt_mem_nhds (by linarith))
    exact hφ.tendsto_atTop.frequently hev.frequently

/-- For a real sequence with values in `[0, 1]`, `limsup = 1` is the same as exceeding `1 - ε`
infinitely often for every `ε > 0`. -/
theorem _root_.Real.limsup_eq_one_iff_frequently {u : ℕ → ℝ} (h0 : ∀ n, 0 ≤ u n)
    (h1 : ∀ n, u n ≤ 1) :
    limsup u atTop = 1 ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, 1 - ε < u n := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop h0
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, h1⟩
  constructor
  · intro h ε hε
    exact frequently_lt_of_lt_limsup hcob (by rw [h]; linarith)
  · intro h
    refine le_antisymm (limsup_le_of_le hcob (Eventually.of_forall h1)) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := le_limsup_of_frequently_le ((h ε hε).mono fun n hn => hn.le) hbdd
    linarith

/-- **The limsup criterion.** For a sequence of nonnegative matrices with row sums at most one,
`limsup ρ(A_n) = 1` iff some subsequential limit has a closed class without leak. -/
theorem limsup_realRadius_eq_one_iff [Nonempty V] {A : ℕ → Matrix V V ℝ}
    (h0 : ∀ n i j, 0 ≤ A n i j) (h1 : ∀ n i, ∑ j, A n i j ≤ 1) :
    limsup (fun n => (A n).realRadius) atTop = 1 ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A' : Matrix V V ℝ,
        Tendsto (fun n => A (φ n)) atTop (𝓝 A') ∧ A'.HasLeaklessClass :=
  (Real.limsup_eq_one_iff_frequently (fun _ => realRadius_nonneg _)
    (fun n => realRadius_le_one_of_substochastic (h0 n) (h1 n))).trans
    (frequently_lt_realRadius_iff h0 h1)

/-- **The limit criterion.** For a sequence of nonnegative matrices with row sums at most one,
`ρ(A_n) → 1` iff every subsequential limit has a closed class without leak. -/
theorem tendsto_realRadius_one_iff [Nonempty V] {A : ℕ → Matrix V V ℝ}
    (h0 : ∀ n i j, 0 ≤ A n i j) (h1 : ∀ n i, ∑ j, A n i j ≤ 1) :
    Tendsto (fun n => (A n).realRadius) atTop (𝓝 1) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ A' : Matrix V V ℝ,
        Tendsto (fun n => A (φ n)) atTop (𝓝 A') → A'.HasLeaklessClass := by
  constructor
  · intro h φ hφ A' ht
    obtain ⟨ha0, ha1⟩ := substochastic_of_tendsto (fun n => h0 (φ n)) (fun n => h1 (φ n)) ht
    have hcont : Tendsto (fun n => (A (φ n)).realRadius) atTop (𝓝 A'.realRadius) :=
      ((continuous_realRadius (V := V)).tendsto A').comp ht
    have hlim : Tendsto (fun n => (A (φ n)).realRadius) atTop (𝓝 1) :=
      h.comp hφ.tendsto_atTop
    exact (realRadius_eq_one_iff_hasLeaklessClass ha0 ha1).1 (tendsto_nhds_unique hcont hlim)
  · intro h
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
      (realRadius_le_one_of_substochastic (h0 n) (h1 n)).trans_lt ha⟩
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, (A n).realRadius ≤ a := by
      simpa [Filter.Frequently, not_lt] using hnot
    obtain ⟨φ, hφ, hφa⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨A', ha0, ha1, ψ, hψ, ht⟩ := exists_tendsto_subseq (A := fun n => A (φ n))
      (fun _ => h0 _) (fun _ => h1 _)
    have hcont : Tendsto (fun n => (A (φ (ψ n))).realRadius) atTop (𝓝 A'.realRadius) :=
      ((continuous_realRadius (V := V)).tendsto A').comp ht
    have hle : A'.realRadius ≤ a := le_of_tendsto hcont (Eventually.of_forall fun n => hφa _)
    have hone := realRadius_eq_one_of_hasLeaklessClass ha0 ha1 (h (φ ∘ ψ) (hφ.comp hψ) A' ht)
    linarith

omit [DecidableEq V] in
/-- **Where a mixture of rows keeps its mass.** Let a row be the mixture `Σ_p P(p)·a_p` of
nonnegative rows `a_p`, where the coefficients `P(p) ≥ 0` sum to one and each `a_p` falls short of
mass one by `l_p ≥ 0`. The mixture has mass one inside a set `C` iff every `a_p` of positive
coefficient has `l_p = 0` and its whole mass inside `C`. -/
theorem _root_.Finset.sum_mixture_eq_one_iff {ι : Type*} [Fintype ι] {P l : ι → ℝ} {a : ι → V → ℝ}
    (hP0 : ∀ p, 0 ≤ P p) (hP1 : ∑ p, P p = 1) (ha0 : ∀ p S, 0 ≤ a p S) (hl0 : ∀ p, 0 ≤ l p)
    (hla : ∀ p, l p + ∑ S, a p S = 1) (C : Finset V) :
    ∑ S ∈ C, ∑ p, P p * a p S = 1 ↔ ∀ p, 0 < P p → l p = 0 ∧ ∑ S ∈ C, a p S = 1 := by
  have hCle : ∀ p, ∑ S ∈ C, a p S ≤ 1 := fun p => by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun S _ _ => ha0 p S)
    linarith [hla p, hl0 p]
  have hswap : ∑ S ∈ C, ∑ p, P p * a p S = ∑ p, P p * ∑ S ∈ C, a p S := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hdiff : 1 - ∑ S ∈ C, ∑ p, P p * a p S = ∑ p, P p * (1 - ∑ S ∈ C, a p S) := by
    rw [hswap]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hP1]
  have hterm : ∀ p ∈ Finset.univ, 0 ≤ P p * (1 - ∑ S ∈ C, a p S) := fun p _ =>
    mul_nonneg (hP0 p) (sub_nonneg.2 (hCle p))
  have hzero : ∑ S ∈ C, ∑ p, P p * a p S = 1 ↔ ∀ p, P p * (1 - ∑ S ∈ C, a p S) = 0 := by
    constructor
    · intro h
      have : ∑ p, P p * (1 - ∑ S ∈ C, a p S) = 0 := by rw [← hdiff, h, sub_self]
      exact fun p => (Finset.sum_eq_zero_iff_of_nonneg hterm).1 this p (Finset.mem_univ p)
    · intro h
      have : 1 - ∑ S ∈ C, ∑ p, P p * a p S = 0 := by
        rw [hdiff]; exact Finset.sum_eq_zero fun p _ => h p
      linarith
  rw [hzero]
  refine forall_congr' fun p => ?_
  constructor
  · intro h hp
    have h1 : 1 - ∑ S ∈ C, a p S = 0 := (mul_eq_zero.1 (h)).resolve_left hp.ne'
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun S _ _ => ha0 p S)
    refine ⟨?_, by linarith⟩
    linarith [hla p, hl0 p]
  · intro h
    by_cases hp : 0 < P p
    · rw [(h hp).2]; simp
    · rw [le_antisymm (not_lt.1 hp) (hP0 p)]; simp

end Matrix
