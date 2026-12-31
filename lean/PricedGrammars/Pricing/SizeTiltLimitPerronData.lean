/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.SizeTiltLimitMiddle
public import PricedGrammars.Pricing.SizeTiltLimitValue
import PricedGrammars.Classical.NonnegMatrix.AffineCertificate
import PricedGrammars.Classical.NonnegMatrix.ClassLinearCertificates
import PricedGrammars.Pricing.SizeBiasedShares

/-!
# Perron vectors and solved-charge amplitudes for the generic tilt limit

At a strictly positive law whose mean matrix has real radius one, every critical component
carries a left and a right Perron vector at root one, and the solved-charge amplitudes `β` of the
generic limit of the size tilt exist and are unique: on the rules that reach a critical
component without lying in one, `β` solves an affine system whose matrix is the mean matrix
restricted to those rules, a matrix of spectral radius below one (the Neumann series).

## Main results

* `Skeleton.exists_perronData_of_realRadius_le_one` — the vectors `ℓ, v` and the solved-charge
  amplitudes `β`
  with exactly the hypotheses of `tendsto_chartInv_sizeTiltRows_generic_value`, and `β` unique.
* `Skeleton.exists_tendsto_chartInv_sizeTiltRows_generic_value` — the value theorem with those data
  supplied (it rests on the value theorem of `SizeTiltLimitValue`).

## Modeling decisions

* The data are the library's own: the Perron pair is
  `PoweredComponent.exists_perron_pair_componentRadius` and the solve is `Matrix.neumannSolve`.
* The matrix of the affine system is `blockOn (meanMatrix Q) N`, `N` the rules that reach a
  critical component and lie in none.

## Scope

Existence and uniqueness of the data for any strictly positive law of real radius at most one on
a finite skeleton. The existence lemma does not use properness or the absence of a critical
component above another; the corollary inherits all of the value theorem's hypotheses.

## Tags

size tilt, critical component, Perron vector, Neumann series
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-! ### The affine system on a finset of rules -/

section Affine

variable (M : Matrix V V ℝ) (N : Finset V) (f : V → ℝ)

/-- The source of the affine system: on `N` the part of the row that leaves `N`, where the
value is given by `f`; off `N` the value `f` itself. -/
def affineSource (R : V) : ℝ :=
  if R ∈ N then ∑ S ∈ Finset.univ.filter (· ∉ N), M R S * f S else f R

variable {M N f}

theorem sum_eq_add_sum_filter_notMem (R : V) (y : V → ℝ) :
    ∑ S, M R S * y S = ∑ S ∈ N, M R S * y S + ∑ S ∈ Finset.univ.filter (· ∉ N), M R S * y S := by
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ N) (fun S => M R S * y S)
  rw [← this]
  simp

/-- **The affine system read off the rules.** `y = source + block·y` says: off `N` the value is `f`,
and on `N` it is the `M`-weighted sum of `y`. Here `M` is any matrix indexed by the rules, `N` a set
of rules, `f` a function on the rules, the source is `affineSource M N f` and the block is that of
`M` on `N`. -/
theorem eq_affineSource_add_iff {y : V → ℝ} :
    y = affineSource M N f + M.blockOn (↑N : Set V) *ᵥ y ↔
      (∀ R ∉ N, y R = f R) ∧ ∀ R ∈ N, y R = ∑ S, M R S * y S := by
  constructor
  · intro h
    have hy : ∀ R, y R = affineSource M N f R + (M.blockOn (↑N : Set V) *ᵥ y) R :=
      fun R => congrFun h R
    have h1 : ∀ R ∉ N, y R = f R := fun R hR => by
      rw [hy R, Matrix.mulVec_blockOn_of_notMem hR _, affineSource, if_neg hR, add_zero]
    refine ⟨h1, fun R hR => ?_⟩
    rw [hy R, affineSource, if_pos hR, Matrix.blockOn_mulVec_apply_of_mem M N y hR,
      sum_eq_add_sum_filter_notMem, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [h1 S (Finset.mem_filter.1 hS).2]
  · rintro ⟨h1, h2⟩
    funext R
    by_cases hR : R ∈ N
    · rw [Pi.add_apply, affineSource, if_pos hR, Matrix.blockOn_mulVec_apply_of_mem M N y hR,
        h2 R hR, sum_eq_add_sum_filter_notMem, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [h1 S (Finset.mem_filter.1 hS).2]
    · rw [Pi.add_apply, affineSource, if_neg hR, Matrix.mulVec_blockOn_of_notMem hR _, add_zero,
        h1 R hR]

end Affine

/-! ### The Perron data and the solved-charge amplitudes -/

/-- The hypotheses of the value theorem on `ℓ, v`: strictly positive left and right Perron
vectors at root one on every critical component. -/
def IsPerronData (G : Skeleton V) (Q : G.ProdFun) (ℓ v : V → ℝ) : Prop :=
  ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, 0 < ℓ R ∧ 0 < v R ∧
    ∑ S ∈ C, ℓ S * G.meanMatrix Q S R = ℓ R ∧ ∑ S ∈ C, G.meanMatrix Q R S * v S = v R

/-- The hypotheses of the value theorem on `β`: the solved-charge amplitude on a critical component,
zero at a rule reaching none, the linear extension elsewhere. -/
def IsTiltSolvedChargeAmplitude (G : Skeleton V) (γ Q : G.ProdFun) (ℓ v β : V → ℝ) : Prop :=
  (∀ C, IsCriticalComponent G Q C → ∀ R ∈ C,
    β R = (1 / 2) * G.amplitude Q C ℓ v * G.meanChargePerNode γ Q C ℓ * v R) ∧
  (∀ R, ¬ G.ReachesCritical Q R → β R = 0) ∧
  (∀ R, G.ReachesCritical Q R → (¬ ∃ C, IsCriticalComponent G Q C ∧ R ∈ C) →
    β R = ∑ p : G.Production R, Q R p * ∑ S, (G.mult R p S : ℝ) * β S)

/-- The solved-charge amplitude on the critical rules: the amplitude formula; zero elsewhere. -/
noncomputable def criticalSolvedChargeAmplitude (G : Skeleton V) (γ Q : G.ProdFun) (ℓ v : V → ℝ) (R
    : V) : ℝ :=
  open Classical in
  if G.IsCriticalRule Q R then (1 / 2) * G.amplitude Q (Condensation.component G R) ℓ v *
    G.meanChargePerNode γ Q (Condensation.component G R) ℓ * v R else 0

/-- **The solved-charge amplitudes are the fixed points of the affine system.** -/
theorem isTiltSolvedChargeAmplitude_iff_eq_affineSource_add {γ Q : G.ProdFun} {ℓ v β : V → ℝ} :
    IsTiltSolvedChargeAmplitude G γ Q ℓ v β ↔
      β = affineSource (G.meanMatrix Q) (G.middleSet Q) (criticalSolvedChargeAmplitude G γ Q ℓ v) +
        (G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V) *ᵥ β := by
  classical
  rw [eq_affineSource_add_iff]
  have hcw : ∀ R, G.IsCriticalRule Q R → criticalSolvedChargeAmplitude G γ Q ℓ v R =
      (1 / 2) * G.amplitude Q (Condensation.component G R) ℓ v *
        G.meanChargePerNode γ Q (Condensation.component G R) ℓ * v R := fun R hR => by
    simp [criticalSolvedChargeAmplitude, hR]
  have hcw0 : ∀ R, ¬ G.IsCriticalRule Q R → criticalSolvedChargeAmplitude G γ Q ℓ v R = 0 := fun R
    hR => by
    simp [criticalSolvedChargeAmplitude, hR]
  constructor
  · rintro ⟨hC, h0, hlin⟩
    refine ⟨fun R hR => ?_, fun R hR => ?_⟩
    · rw [mem_middleSet, IsMiddleRule, not_and, not_not] at hR
      by_cases hk : G.IsCriticalRule Q R
      · obtain ⟨C, hCc, hRC⟩ := hk
        rw [hcw R ⟨C, hCc, hRC⟩, hCc.component_eq hRC]
        exact hC C hCc R hRC
      · rw [hcw0 R hk, h0 R fun hreach => hk (hR hreach)]
    · rw [mem_middleSet] at hR
      rw [ShareCeilingFence.sum_meanMatrix_mul_eq]
      exact hlin R hR.1 hR.2
  · rintro ⟨h1, h2⟩
    refine ⟨fun C hC R hR => ?_, fun R hR => ?_, fun R hR hk => ?_⟩
    · have hk : G.IsCriticalRule Q R := ⟨C, hC, hR⟩
      have hnm : R ∉ G.middleSet Q := fun h => (mem_middleSet.1 h).2 hk
      rw [h1 R hnm, hcw R hk, hC.component_eq hR]
    · have hk : ¬ G.IsCriticalRule Q R := fun h => hR h.reachesCritical
      have hnm : R ∉ G.middleSet Q := fun h => hR (mem_middleSet.1 h).1
      rw [h1 R hnm, hcw0 R hk]
    · have hm : R ∈ G.middleSet Q := mem_middleSet.2 ⟨hR, hk⟩
      rw [← ShareCeilingFence.sum_meanMatrix_mul_eq]
      exact h2 R hm

/-- A critical component's Perron pair, at root one, in the form the value theorem takes. Here `Q`
is strictly positive. -/
theorem exists_perronPair_of_isCriticalComponent {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : IsCriticalComponent G Q C) :
    ∃ u w : V → ℝ, (∀ R ∈ C, 0 < u R) ∧ (∀ R ∈ C, 0 < w R) ∧
      (∀ R ∈ C, ∑ S ∈ C, u S * G.meanMatrix Q S R = u R) ∧
      ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * w S = w R := by
  obtain ⟨u, w, hu, -, hw, -, hue, hwe, -⟩ :=
    PoweredComponent.exists_perron_pair_componentRadius (G.meanMatrix_nonneg fun R p => (hQ R p).le)
      (isClass_meanMatrix hQ hC.1)
  rw [hC.2, one_smul] at hue hwe
  refine ⟨u, w, hu, hw, fun R hR => ?_, fun R hR => ?_⟩
  · have := congrFun hue R
    rw [← this]
    simp only [Matrix.vecMul, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    · exact Finset.sum_congr rfl fun S hS => by
        rw [Matrix.blockOn_of_mem (Finset.mem_coe.2 hS) (Finset.mem_coe.2 hR)]
    · intro S _ hS
      rw [Matrix.blockOn_of_notMem_left (fun h => hS (Finset.mem_coe.1 h)), mul_zero]
  · have := congrFun hwe R
    rw [Matrix.blockOn_mulVec_apply_of_mem _ C _ hR] at this
    exact this

/-- **The Perron vectors and the solved-charge amplitudes exist, and the solved-charge amplitudes
are unique.** At a
strictly positive law whose mean matrix has real radius at most one: positive left and right
Perron vectors `ℓ, v` at root one on every critical component, and exactly one `β` with the
three defining equations of the generic limit's solved-charge amplitudes. -/
theorem exists_perronData_of_realRadius_le_one {γ Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    (hcrit : (G.meanMatrix Q).realRadius ≤ 1) :
    ∃ ℓ v : V → ℝ, IsPerronData G Q ℓ v ∧ ∃! β : V → ℝ, IsTiltSolvedChargeAmplitude G γ Q ℓ v β :=
      by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, 0, fun C _ R => isEmptyElim R,
      ⟨0, ⟨fun C _ R => isEmptyElim R, fun R => isEmptyElim R, fun R => isEmptyElim R⟩,
        fun β _ => funext fun R => isEmptyElim R⟩⟩
  have hex : ∀ C, IsCriticalComponent G Q C → ∃ u w : V → ℝ, (∀ R ∈ C, 0 < u R) ∧
      (∀ R ∈ C, 0 < w R) ∧ (∀ R ∈ C, ∑ S ∈ C, u S * G.meanMatrix Q S R = u R) ∧
      ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * w S = w R := fun C hC =>
    exists_perronPair_of_isCriticalComponent hQ hC
  choose! U W hU hW hUe hWe using hex
  set ℓ : V → ℝ := fun R => U (Condensation.component G R) R with hℓ
  set v : V → ℝ := fun R => W (Condensation.component G R) R with hv
  have hℓC : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, ℓ R = U C R := fun C hC R hR => by
    simp only [hℓ, hC.component_eq hR]
  have hvC : ∀ C, IsCriticalComponent G Q C → ∀ R ∈ C, v R = W C R := fun C hC R hR => by
    simp only [hv, hC.component_eq hR]
  have hperron : IsPerronData G Q ℓ v := fun C hC R hR => by
    refine ⟨by rw [hℓC C hC R hR]; exact hU C hC R hR, by rw [hvC C hC R hR]; exact hW C hC R hR,
      ?_, ?_⟩
    · rw [hℓC C hC R hR, ← hUe C hC R hR]
      exact Finset.sum_congr rfl fun S hS => by rw [hℓC C hC S hS]
    · rw [hvC C hC R hR, ← hWe C hC R hR]
      exact Finset.sum_congr rfl fun S hS => by rw [hvC C hC S hS]
  have hrad := spectralRadius_blockOn_middleSet_lt_one (G := G) (Q := Q) (fun R p => (hQ R p).le)
    hcrit
  refine ⟨ℓ, v, hperron, Matrix.neumannSolve ((G.meanMatrix Q).blockOn (↑(G.middleSet Q) : Set V))
    (affineSource (G.meanMatrix Q) (G.middleSet Q) (criticalSolvedChargeAmplitude G γ Q ℓ v)), ?_,
    ?_⟩
  · change G.IsTiltSolvedChargeAmplitude γ Q ℓ v _
    rw [isTiltSolvedChargeAmplitude_iff_eq_affineSource_add]
    exact Matrix.neumannSolve_affine hrad _
  · intro β hβ
    rw [isTiltSolvedChargeAmplitude_iff_eq_affineSource_add] at hβ
    exact Matrix.eq_neumannSolve_of_spectralRadius_lt_one hrad hβ

/-- **The generic limit of the size tilt, with the data supplied.** Under the hypotheses of the
value theorem, other than the vectors `ℓ, v` and the solved-charge amplitudes `β`, those exist, `β`
is the only solution of its equations, and the shares at every rule reaching a critical component
converge to the weighted value. (It rests on `tendsto_chartInv_sizeTiltRows_generic_value`.) Here
`G` is admissible from `s` at the charge `γ`, `Q` is proper and strictly positive with mean matrix
of radius one, and no critical component of `G` reaches another. -/
theorem exists_tendsto_chartInv_sizeTiltRows_generic_value {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' → C ≠ C' →
      ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ ℓ v β : V → ℝ, IsPerronData G Q ℓ v ∧ IsTiltSolvedChargeAmplitude G γ Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude G γ Q ℓ v β' → β' = β) ∧ ∀ {R : V}, G.ReachesCritical Q R →
        ∀ p : G.Production R,
          Tendsto (fun x => G.chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 ((G.n R : ℝ) * Q R p * (∑ S, (G.mult R p S : ℝ) * β S) / β R)) := by
  obtain ⟨ℓ, v, hperron, β, hβ, huniq⟩ :=
    exists_perronData_of_realRadius_le_one (γ := γ) hQ hcrit.le
  exact ⟨ℓ, v, β, hperron, hβ, fun β' h => huniq β' h, fun {R} hR p =>
    tendsto_chartInv_sizeTiltRows_generic_value hadm hQp hQ hcrit hgen ℓ v β hperron hβ.1 hβ.2.1
      hβ.2.2 hR p⟩

end Skeleton

end PricedGrammars

end
