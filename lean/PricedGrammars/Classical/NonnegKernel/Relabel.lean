/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.Lumping
public import PricedGrammars.Classical.NonnegKernel.Potential
public import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# Nonnegative kernels related by a bijection of the index sets

Two nonnegative kernels `K` on `ι` and `K'` on `κ` are related by a bijection `ρ : ι ≃ κ` when
`K'(ρ i, ρ j) = K(i, j)`; this is exactly a lumping (`NonnegKernel.IsLumpingOf`) along the
bijection `ρ`, every class a single point. Every object of the kernel theory read from the entries
is then carried: the powers, the action on functions, the taboo kernels, the transition and
first-return series, the convergence norm, the row growth rate, the potential, the mean return
time and the R-classes. What the lumping theory carries (products, powers, the action, the row
growth rate, the potential) is read from it; the entrywise objects at a point (the diagonal of
the powers, the taboo kernels and what is built on them) are proved here, the lumping theory
giving for them only an inequality at a general lumping.

## Main results

* `NonnegKernel.isLumpingOf_of_equiv`, `NonnegKernel.IsLumpingOf.apply_equiv` — the relation is
  a lumping along `ρ`, and a lumping along a bijection is the relation.
* `NonnegKernel.pow_apply_equiv` — `(K'^n)(ρ i, ρ j) = (K^n)(i, j)`.
* `NonnegKernel.pow_smul_apply_equiv` — `(K'^n • f)(ρ i) = (K^n • (f ∘ ρ))(i)`.
* `NonnegKernel.convergenceNorm_equiv`, `NonnegKernel.rowGrowthRate_equiv`,
  `NonnegKernel.potential_equiv` — the convergence norm, the row growth rate and the potential.
* `NonnegKernel.transitionSeries_equiv`, `NonnegKernel.firstReturnSeries_equiv`,
  `NonnegKernel.meanReturnTime_equiv` — the series and the mean return time.
* `NonnegKernel.isRTransient_equiv_iff`, `NonnegKernel.isRPositive_equiv_iff`,
  `NonnegKernel.isRNull_equiv_iff` — the R-classes.

## Modeling decisions

* The relation is the hypothesis `∀ i j, K' (ρ i) (ρ j) = K i j`; no relabelled kernel is defined.

## Scope

Bijections only: along a map that is not injective a lumping relates class sums, not entries, and no
entrywise transport is stated here for such a map.

## Tags

nonnegative kernel, relabelling, convergence norm, R-transience, first return
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι κ : Type*} (ρ : ι ≃ κ)

/-- **A relabelling is a lumping**: kernels related by a bijection `ρ` are a lumping along `ρ`. -/
theorem isLumpingOf_of_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) : IsLumpingOf ρ K K' := fun i b => by
  classical
  obtain ⟨k, rfl⟩ := ρ.surjective b
  have key : ∀ j, (if ρ j = ρ k then K i j else 0) = if j = k then K i k else 0 := fun j => by
    by_cases hj : j = k
    · subst hj; simp
    · rw [if_neg (ρ.injective.ne hj), if_neg hj]
  rw [tsum_congr key, tsum_ite_eq k, h i k]

/-- **A lumping along a bijection is a relabelling**: it relates the entries. -/
theorem IsLumpingOf.apply_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : IsLumpingOf ρ K K') (i j : ι) : K' (ρ i) (ρ j) = K i j := by
  classical
  have key : ∀ k, (if ρ k = ρ j then K i k else 0) = if k = j then K i j else 0 := fun k => by
    by_cases hk : k = j
    · subst hk; simp
    · rw [if_neg (ρ.injective.ne hk), if_neg hk]
  have := h i (ρ j)
  rw [tsum_congr key, tsum_ite_eq j] at this
  exact this.symm

/-- A product of related kernels is related. -/
theorem mul_apply_equiv {A B : NonnegKernel ι} {A' B' : NonnegKernel κ}
    (hA : ∀ i j, A' (ρ i) (ρ j) = A i j) (hB : ∀ i j, B' (ρ i) (ρ j) = B i j) (i j : ι) :
    (A' * B') (ρ i) (ρ j) = (A * B) i j :=
  ((isLumpingOf_of_equiv ρ hA).mul (isLumpingOf_of_equiv ρ hB)).apply_equiv ρ i j

/-- The identity kernels are related. -/
theorem one_apply_equiv (i j : ι) :
    (1 : NonnegKernel κ) (ρ i) (ρ j) = (1 : NonnegKernel ι) i j :=
  IsLumpingOf.one.apply_equiv ρ i j

/-- **Powers of related kernels are related.** -/
theorem pow_apply_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (n : ℕ) (i j : ι) :
    (K' ^ n) (ρ i) (ρ j) = (K ^ n) i j :=
  ((isLumpingOf_of_equiv ρ h).pow n).apply_equiv ρ i j

/-- The action of related kernels. -/
theorem smul_apply_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (f : κ → ℝ≥0∞) (i : ι) :
    (K' • f) (ρ i) = (K • (f ∘ ρ)) i :=
  (congrFun ((isLumpingOf_of_equiv ρ h).smul_comp f) i).symm

/-- The action of the powers of related kernels. -/
theorem pow_smul_apply_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (n : ℕ) (f : κ → ℝ≥0∞) (i : ι) :
    (K' ^ n • f) (ρ i) = (K ^ n • (f ∘ ρ)) i :=
  (congrFun ((isLumpingOf_of_equiv ρ h).pow_smul_comp n f) i).symm

/-- The taboo kernels at corresponding points are related. -/
theorem taboo_apply_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o i j : ι) :
    taboo K' {ρ o} (ρ i) (ρ j) = taboo K {o} i j := by
  classical
  by_cases hj : j = o
  · subst hj
    rw [taboo_apply_of_mem _ (Set.mem_singleton _), taboo_apply_of_mem _ (Set.mem_singleton _)]
  · have hj' : ρ j ∉ ({ρ o} : Set κ) := by simpa using hj
    simp only [taboo, Set.indicator_of_mem (Set.mem_compl hj'),
      Set.indicator_of_mem (Set.mem_compl (by simpa using hj : j ∉ ({o} : Set ι))), h]

/-- **The convergence norm is carried.** -/
theorem convergenceNorm_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (i : ι) :
    convergenceNorm K' (ρ i) = convergenceNorm K i := by
  simp only [convergenceNorm, pow_apply_equiv ρ h]

/-- **The row growth rate is carried.** -/
theorem rowGrowthRate_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (i : ι) :
    rowGrowthRate K' (ρ i) = rowGrowthRate K i :=
  ((isLumpingOf_of_equiv ρ h).rowGrowthRate_eq i).symm

/-- **The potential is carried.** -/
theorem potential_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (d : κ → ℝ≥0∞) (i : ι) :
    potential K' d (ρ i) = potential K (d ∘ ρ) i :=
  (congrFun ((isLumpingOf_of_equiv ρ h).potential_comp d) i).symm

/-- The transition series are carried. -/
theorem transitionSeries_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (i j : ι) :
    transitionSeries K' (ρ i) (ρ j) = transitionSeries K i j := by
  simp only [transitionSeries, pow_apply_equiv ρ h]

/-- The first-return series are carried. -/
theorem firstReturnSeries_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o : ι) :
    firstReturnSeries K' (ρ o) = firstReturnSeries K o := by
  simp only [firstReturnSeries, firstPassageSeries,
    mul_apply_equiv ρ (pow_apply_equiv ρ (taboo_apply_equiv ρ h o) _) h]

/-- The mean return time is carried. -/
theorem meanReturnTime_equiv {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o : ι) :
    meanReturnTime K' (ρ o) = meanReturnTime K o := by
  simp only [meanReturnTime, firstReturnSeries_equiv ρ h, convergenceNorm_equiv ρ h]

/-- **R-transience is carried.** -/
theorem isRTransient_equiv_iff {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o : ι) :
    IsRTransient K' (ρ o) ↔ IsRTransient K o := by
  simp only [IsRTransient, transitionSeries_equiv ρ h]

/-- **R-positivity is carried.** -/
theorem isRPositive_equiv_iff {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o : ι) :
    IsRPositive K' (ρ o) ↔ IsRPositive K o := by
  simp only [IsRPositive, IsRRecurrent, isRTransient_equiv_iff ρ h, meanReturnTime_equiv ρ h]

/-- **R-nullity is carried.** -/
theorem isRNull_equiv_iff {K : NonnegKernel ι} {K' : NonnegKernel κ}
    (h : ∀ i j, K' (ρ i) (ρ j) = K i j) (o : ι) :
    IsRNull K' (ρ o) ↔ IsRNull K o := by
  simp only [IsRNull, IsRRecurrent, isRTransient_equiv_iff ρ h, meanReturnTime_equiv ρ h]

end NonnegKernel

end
