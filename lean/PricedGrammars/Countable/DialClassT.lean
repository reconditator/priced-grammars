/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.LawClasses
public import PricedGrammars.Countable.ThinnedSkeleton
import PricedGrammars.Classical.Analysis.ENNRealSubsetProducts
import PricedGrammars.Classical.NonnegKernel.ScaledKernel

/-!
# Class T and class D on the dial

At a bounded Perron vector `v^pf` of the mean matrix with eigenvalue `ρ_pf` (T1), the generation
means grow exactly at the rate `ρ_pf`: `ρ_pf^n v^pf / sup v^pf ≤ M_Q^n 𝟙 ≤ ρ_pf^n v^pf / inf v^pf`,
so the global rate at every rule and the bounded spectral radius are `ρ_pf`. The thinned law at
retention `1/𝔰`, `1 ≤ 𝔰 < ∞`, of a law of class D has mean matrix `𝔰⁻¹ M_Q`, the same `v^pf`, the
Doeblin condition with constant `c_{Dn} / 𝔰^{n_{Dn}}`, boundedly many references per production and
a finishing floor: it is in class D. The thinned law is a reading of `Q`; nothing is installed.

## Main results

* `CountableSkeleton.globalRate_eq_radius_of_boundedPerronVector`,
  `CountableSkeleton.boundedSpectralRadius_eq_radius_of_boundedPerronVector`,
  `CountableSkeleton.generationMeans_bounds_of_boundedPerronVector` — T1 alone (any row function):
  `ρ_glob(R) = ρ_pf` at every rule, `ρ_∞ = ρ_pf` (nonempty rules), and the two-sided bound.
* `CountableSkeleton.thinned_refCount`, `CountableSkeleton.thinned_mult_prod` — the reference
  multiset of a thinned production.
* `CountableSkeleton.generatingMap_le_thinned_generatingMap` — for a law and `𝔰 ≥ 1`, at a vector
  at most `𝟙`, the tree system of the thinned law lies above that of the law.
* `CountableSkeleton.isClassD_thinnedLaw` — for a law of class D and `1 ≤ 𝔰 < ∞`, the thinned law
  is in class D on the thinned skeleton.

## Modeling decisions

* **T1 as data.** The theorems take the bounded Perron vector `P` (with `P.radius = ρ_pf`,
  `P.vec = v^pf`); T2 and T3 are not used for the rates.
* **Retention `1/𝔰` at a finite `𝔰 ≥ 1`.** Irreducibility and the Doeblin condition of `𝔰⁻¹ M_Q`
  need `𝔰⁻¹ ≠ 0`.

## Scope

The thinned law is not related to the chart or to finishing here beyond the finishing floor and the
comparison of the height-bounded masses (`CountableSkeleton.heightMass_le_thinned_heightMass`).

## Tags

countable skeleton, class T, class D, Perron vector, dial, thinning
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Class T: the generation means and the rates -/

/-- **At a bounded Perron vector the global rate is `ρ_pf` at every rule.** Here the Perron vector
is a bounded one of the mean matrix of a row function `Q`, and `ρ_pf` is its eigenvalue. -/
theorem globalRate_eq_radius_of_boundedPerronVector {Q : ∀ R, G.Production R → ℝ≥0∞}
    (P : (G.meanMatrix Q).BoundedPerronVector) (R : V) : G.globalRate Q R = P.radius :=
  P.rowGrowthRate_eq R

/-- **At a bounded Perron vector the bounded spectral radius is `ρ_pf`** (nonempty rules). Here the
Perron vector is a bounded one of the mean matrix of a row function `Q`, and `ρ_pf` is its
eigenvalue. -/
theorem boundedSpectralRadius_eq_radius_of_boundedPerronVector [Nonempty V]
    {Q : ∀ R, G.Production R → ℝ≥0∞} (P : (G.meanMatrix Q).BoundedPerronVector) :
    G.boundedSpectralRadius Q = P.radius :=
  P.boundedSpectralRadius_eq

/-- **The generation means grow exactly at the rate `ρ_pf`**:
`ρ_pf^n v^pf(R) / sup v^pf ≤ (M_Q^n 𝟙)(R) ≤ ρ_pf^n v^pf(R) / inf v^pf`. Here `v^pf` is a bounded
Perron vector of the mean matrix `M_Q` of a row function `Q`, and `ρ_pf` is its eigenvalue. -/
theorem generationMeans_bounds_of_boundedPerronVector {Q : ∀ R, G.Production R → ℝ≥0∞}
    (P : (G.meanMatrix Q).BoundedPerronVector) (n : ℕ) (R : V) :
    (⨆ S, P.vec S)⁻¹ * (P.radius ^ n * P.vec R) ≤
        (G.meanMatrix Q ^ n • fun _ : V => (1 : ℝ≥0∞)) R ∧
      (G.meanMatrix Q ^ n • fun _ : V => (1 : ℝ≥0∞)) R ≤
        (⨅ S, P.vec S)⁻¹ * (P.radius ^ n * P.vec R) :=
  ⟨P.le_pow_smul_one n R, P.pow_smul_one_le n R⟩

/-! ### The thinned skeleton -/

/-- A thinned production `(p, A)` has `|A|` references. -/
theorem thinned_refCount {R : V} (p : G.Production R) (A : Finset (G.ChildRef p)) :
    G.thinned.refCount (R := R) ⟨p, A⟩ = A.card := by
  change Finsupp.degree (∑ i ∈ A, Finsupp.single (i.1 : V) 1) = A.card
  rw [map_sum]
  simp [Finsupp.degree_single]

/-- The product over the references of a thinned production `(p, A)` is the product over the kept
references of `p`. -/
theorem thinned_mult_prod {R : V} (p : G.Production R) (A : Finset (G.ChildRef p))
    (u : V → ℝ≥0∞) :
    (G.thinned.mult R ⟨p, A⟩).prod (fun S k => u S ^ k) = ∏ i ∈ A, u i.1 := by
  change (∑ i ∈ A, Finsupp.single (i.1 : V) 1).prod (fun S k => u S ^ k) = _
  rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  exact Finset.prod_congr rfl fun i _ =>
    (Finsupp.prod_single_index (h := fun S k => u S ^ k) (pow_zero _)).trans (pow_one _)

/-- **Thinning raises the tree system below `𝟙`**: for a law, `𝔰 ≥ 1` and `u ≤ 1`,
`T_Q(u) ≤ T_{Q^thin_𝔰}(u)`. -/
theorem generatingMap_le_thinned_generatingMap (Q : G.ProperLaw) {s : ℝ≥0∞} (hs : 1 ≤ s)
    {u : V → ℝ≥0∞} (hu : u ≤ 1) (R : V) :
    G.generatingMap Q.rows u R ≤ G.thinned.generatingMap (G.thinnedLaw Q.rows s) u R := by
  have hr : s⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hs
  rw [generatingMap_apply, generatingMap_apply, tsum_thinned_production]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have hb : (G.mult R p).prod (fun S k => u S ^ k) = ∏ i : G.ChildRef p, u i.1 := by
    rw [← thinned_mult_prod p Finset.univ u, thinned_mult_univ]
  calc Q.rows R p * (G.mult R p).prod (fun S k => u S ^ k)
      = Q.rows R p * ∏ i : G.ChildRef p, u i.1 := by rw [hb]
    _ ≤ Q.rows R p * ∏ i : G.ChildRef p, ((1 - s⁻¹) + s⁻¹ * u i.1) :=
        mul_le_mul' le_rfl (ENNReal.prod_le_prod_tsub_add_mul hr fun i => hu _)
    _ = ∑ A : Finset (G.ChildRef p), G.thinnedLaw Q.rows s R ⟨p, A⟩ *
          (G.thinned.mult R ⟨p, A⟩).prod (fun S k => u S ^ k) := by
        rw [← ENNReal.sum_pow_mul_pow_mul_prod_eq_prod, Finset.mul_sum, card_childRef]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [thinnedLaw_apply, thinned_mult_prod]
        ring

/-- For a law and `𝔰 ≥ 1`, the height-bounded masses of the thinned law lie above the law's. -/
theorem heightMass_le_thinned_heightMass (Q : G.ProperLaw) {s : ℝ≥0∞} (hs : 1 ≤ s) (n : ℕ)
    (R : V) : G.heightMass Q.rows n R ≤ G.thinned.heightMass (G.thinnedLaw Q.rows s) n R := by
  rw [heightMass_eq_iterate, heightMass_eq_iterate]
  induction n generalizing R with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hle1 : (G.generatingMap Q.rows)^[n] 0 ≤ 1 :=
      (iterate_generatingMap_zero_le Q.rows n).trans (extinctionVector_le_one Q)
    exact (generatingMap_le_thinned_generatingMap Q hs hle1 R).trans
      ((G.thinned.generatingMap (G.thinnedLaw Q.rows s)).monotone (fun S => ih S) R)

/-- **Class D is closed under the dial's thinning**: for a law of class D and `1 ≤ 𝔰 < ∞`, the
thinned law at retention `1/𝔰` is in class D on the thinned skeleton, with mean matrix `𝔰⁻¹ M_Q`
(`CountableSkeleton.thinned_meanMatrix_thinnedLaw`). The argument uses the same Perron vector and
the Doeblin constant `c_{Dn} / 𝔰^{n_{Dn}}`. -/
theorem isClassD_thinnedLaw (Q : G.ProperLaw) (h : G.IsClassD Q.rows) {s : ℝ≥0∞} (hs : 1 ≤ s)
    (hst : s ≠ ⊤) : G.thinned.IsClassD (G.thinnedLaw Q.rows s) := by
  obtain ⟨hK, ⟨P⟩, ⟨bd, hbd⟩, ⟨n, c, hc, hfl⟩, n', c', 𝔡, hD⟩ := h
  have hsi : s⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hst
  rw [IsClassD, thinned_meanMatrix_thinnedLaw Q.rows hs]
  refine ⟨hK.smul hsi, ⟨P.smul s⁻¹⟩, ⟨bd, fun R q => ?_⟩, ⟨n, c, hc, fun R => ?_⟩, n',
    s⁻¹ ^ n' * c', 𝔡, hD.smul hsi⟩
  · obtain ⟨p, A⟩ := q
    rw [thinned_refCount]
    exact (Finset.card_le_univ A).trans ((card_childRef p).le.trans (hbd R p))
  · exact (hfl R).trans (heightMass_le_thinned_heightMass Q hs n R)

end CountableSkeleton

end PricedGrammars

end
