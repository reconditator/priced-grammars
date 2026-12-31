/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.CutSkeletonChoice
public import PricedGrammars.Pricing.SizeTiltLimitPerronData
import PricedGrammars.Pricing.CriticalTiltWall
import PricedGrammars.Pricing.SizeTiltLimitGeneric

/-!
# The value of the wall limit on the cut arm

The size tilt of `Q` is formed on `G`; the shares are read on the cut skeleton `G.cutIf true`,
which keeps only the references inside a rule's component. In the cut skeleton no rule reaches a
rule outside its own component, so no critical component reaches another and the value of the limit
needs no hypothesis on the arrangement of the critical components.

## Main results

* `Skeleton.reflTransGen_cutIf_true_symm` — reaching in the cut skeleton is mutual.
* `Skeleton.tendsto_chartInv_cutIf_true_sizeTiltRows_value` — the value limit on the cut arm, with
  the Perron data, the solved-charge amplitudes, their uniqueness and the positivity of the second
  moments and
  solved-charge amplitudes, all read in the cut skeleton.
* `Skeleton.tendsto_chartInv_cutIf_sizeTiltRows_value` — the same at either value of the cut flag
  (at `cut = false` under the hypothesis of the uncut theorem).

## Modeling decisions

* The data `ℓ, v, β`, `IsPerronData`, `IsTiltSolvedChargeAmplitude`, `ReachesCritical` and the
  second moment are
  those of the skeleton `G.cutIf cut`, where the limit's references are counted.
* The charge `γ`, the law `Q` and the size tilt are those of `G`.

## Scope

Finite admissible `G`, a proper strictly positive critical law. At `cut = false` the hypothesis on
critical components is that of `tendsto_chartInv_sizeTiltRows_generic_value_pos`.

## Tags

size tilt, share vector, wall, cut skeleton, critical component
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- A reference of the cut skeleton is a reference of `G` staying in the component. -/
theorem refs_cutIf_true_iff {R S : V} :
    Condensation.Refs (G.cutIf true) R S ↔
      Condensation.Refs G R S ∧ S ∈ Condensation.component G R := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases h : S ∈ Condensation.component G R
    · refine ⟨⟨p, ?_⟩, h⟩
      rwa [show (G.cutIf true).mult R p S = G.mult R p S from
        Condensation.cutGraph_mult_of_mem G p h] at hp
    · exact absurd (Condensation.cutGraph_mult_of_not_mem G p h) hp
  · rintro ⟨⟨p, hp⟩, h⟩
    exact ⟨p, by rwa [show (G.cutIf true).mult R p S = G.mult R p S from
      Condensation.cutGraph_mult_of_mem G p h]⟩

/-- Rules reached in the cut skeleton lie in the component. -/
theorem mem_component_of_reflTransGen_cutIf_true {R T : V}
    (h : Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) R T) :
    T ∈ Condensation.component G R := by
  induction h with
  | refl => exact Condensation.mem_component_self G R
  | tail _ hbc ih =>
    have := (refs_cutIf_true_iff.1 hbc).2
    rwa [Condensation.component_eq_of_mem G ih] at this

private theorem reflTransGen_cutIf_true_of_mutual {R T : V}
    (h1 : Relation.ReflTransGen (Condensation.Refs G) R T)
    (h2 : Relation.ReflTransGen (Condensation.Refs G) T R) :
    Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) R T := by
  induction h1 with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hRb hbc ih =>
    have hcR : Relation.ReflTransGen (Condensation.Refs G) c R := h2
    have hbR : Relation.ReflTransGen (Condensation.Refs G) b R :=
      Relation.ReflTransGen.head hbc hcR
    refine (ih hbR).tail (refs_cutIf_true_iff.2 ⟨hbc, ?_⟩)
    rw [Condensation.mem_component_iff]
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 (hcR.trans hRb) with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨Relation.TransGen.single hbc, h⟩

/-- **Reaching in the cut skeleton is mutual**: a rule reached from `R` reaches `R` back. -/
theorem reflTransGen_cutIf_true_symm {R T : V}
    (h : Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) R T) :
    Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) T R := by
  have hT := mem_component_of_reflTransGen_cutIf_true h
  exact reflTransGen_cutIf_true_of_mutual (CensusShape.reflTransGen_of_mem_component hT)
    (CensusShape.reflTransGen_of_mem_comp' hT)

/-- In the cut skeleton, a rule reached from a member of a cyclic component lies in it. -/
theorem mem_of_reflTransGen_cutIf_true {C : Finset V}
    (hC : C ∈ Condensation.cycComponents (G.cutIf true)) {R T : V} (hR : R ∈ C)
    (h : Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) R T) : T ∈ C := by
  have hT : T ∈ Condensation.component (G.cutIf true) R := by
    rw [Condensation.mem_component_iff]
    by_cases e : T = R
    · exact Or.inl e
    · exact Or.inr ⟨(Relation.reflTransGen_iff_eq_or_transGen.1 h).resolve_left e,
        (Relation.reflTransGen_iff_eq_or_transGen.1 (reflTransGen_cutIf_true_symm h)).resolve_left
          (Ne.symm e)⟩
  rwa [CensusShape.component_eq_of_mem_cycComponents hC hR] at hT

/-- **The value of the wall limit on the cut arm.** The size tilt is that of `G`, the shares are
read on the cut skeleton `H = G.cutIf true`. With no hypothesis on the arrangement of the critical
components (none reaches another in `H`): Perron data `ℓ, v` on every critical component of `H`, one
solved-charge amplitude `β`, positive second moments, and at every rule reaching a critical
component of `H`, `β R > 0` and the share of every production tends to `n_R Q(p|R) Σ_S c^H_p(S) β_S
/ β_R`. Here `G` is admissible from `s` at the charge `γ` and `Q` is proper and strictly positive,
with mean matrix of radius one. -/
theorem tendsto_chartInv_cutIf_true_sizeTiltRows_value {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1) :
    ∃ ℓ v β : V → ℝ, IsPerronData (G.cutIf true) Q ℓ v ∧ IsTiltSolvedChargeAmplitude (G.cutIf true)
      γ Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude (G.cutIf true) γ Q ℓ v β' → β' = β) ∧
      (∀ C, IsCriticalComponent (G.cutIf true) Q C → 0 < (G.cutIf true).secondMoment Q C ℓ v) ∧
      ∀ {R : V}, (G.cutIf true).ReachesCritical Q R → 0 < β R ∧ ∀ p : G.Production R,
          Tendsto (fun x => (G.cutIf true).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 (((G.cutIf true).n R : ℝ) * Q R p *
              (∑ S, ((G.cutIf true).mult R p S : ℝ) * β S) / β R)) := by
  have hnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQ R p).le
  have hH : ((G.cutIf true).meanMatrix Q).realRadius = 1 := by
    rw [realRadius_meanMatrix_cutIf true hnn, hcrit]
  have hprod : (G.cutIf true).Productive := cutIf_productive G true hadm.productive
  obtain ⟨ℓ, v, hperron, β, hβ, huniq⟩ :=
    exists_perronData_of_realRadius_le_one (G := G.cutIf true) (γ := γ) hQ hH.le
  have hκ : ∀ C, IsCriticalComponent (G.cutIf true) Q C → ∀ S ∈ C,
      0 < (1 / 2) * (G.cutIf true).amplitude Q C ℓ v * (G.cutIf true).meanChargePerNode γ Q C ℓ :=
    fun C hC S hS => amplitude_mul_meanChargePerNode_pos (G := G.cutIf true) hprod
      (fun R p => hadm.charge_pos R p) hQp hQ hC (hperron C hC) hS
  have hreach : ∀ {R}, (G.cutIf true).ReachesCritical Q R →
      ∃ C, IsCriticalComponent (G.cutIf true) Q C ∧ R ∈ C := by
    rintro R ⟨C, hC, T, hT, h⟩
    exact ⟨C, hC, mem_of_reflTransGen_cutIf_true hC.1 hT (reflTransGen_cutIf_true_symm h)⟩
  refine ⟨ℓ, v, β, hperron, hβ, fun β' h => huniq β' h, fun C hC =>
    secondMoment_pos_of_isCriticalComponent (G := G.cutIf true) hprod hQp hQ hC (hperron C hC),
    fun {R} hR => ?_⟩
  obtain ⟨C, hC, hRC⟩ := hreach hR
  set κ := (1 / 2) * (G.cutIf true).amplitude Q C ℓ v *
    (G.cutIf true).meanChargePerNode γ Q C ℓ with hκdef
  have hκpos : 0 < κ := hκ C hC R hRC
  have hβC : ∀ S ∈ C, β S = κ * v S := fun S hS => hβ.1 C hC S hS
  have hvpos : ∀ S ∈ C, 0 < v S := fun S hS => (hperron C hC S hS).2.1
  refine ⟨by rw [hβC R hRC]; exact mul_pos hκpos (hvpos R hRC), fun p => ?_⟩
  -- the maximality bookkeeping: `C` is the only critical component reached from `R`
  have hsame : ∀ C', IsCriticalComponent (G.cutIf true) Q C' →
      (∃ T ∈ C', Relation.ReflTransGen (Condensation.Refs (G.cutIf true)) R T) → C' = C := by
    rintro C' hC' ⟨T, hT, hRT⟩
    have hTC : T ∈ C := mem_of_reflTransGen_cutIf_true hC.1 hRC hRT
    rw [← CensusShape.component_eq_of_mem_cycComponents hC.1 hTC,
      CensusShape.component_eq_of_mem_cycComponents hC'.1 hT]
  classical
  have hlim := cutIf_wallDirection_limits hadm true hQp hQ hcrit (R := R) (C := C)
    ⟨⟨hC, ⟨R, hRC, Relation.ReflTransGen.refl⟩,
      fun C' hC' hr hne => absurd (hsame C' hC' hr) hne⟩,
      fun C' hC' => hsame C' hC'.1 hC'.2.1⟩
  set y : V → ℝ := fun T => if T ∈ C then v T else 0 with hy
  have hyC : ∀ S ∈ C, y S = v S := fun S hS => if_pos hS
  have hyperron : (G.cutIf true).IsRightPerronVectorOn Q C y := by
    refine ⟨fun S hS => by rw [hyC S hS]; exact hvpos S hS, fun S hS => ?_⟩
    rw [hC.2, one_mul, hyC S hS, ← (hperron C hC S hS).2.2.2]
    exact Finset.sum_congr rfl fun T hT => by rw [hyC T hT]
  have hlim' := hlim.2.1 y ⟨hyperron, fun T hT hnr => absurd
    ⟨T, mem_of_reflTransGen_cutIf_true hC.1 hRC hT, Relation.ReflTransGen.refl⟩ hnr,
    fun T hT hex hTC => absurd (mem_of_reflTransGen_cutIf_true hC.1 hRC hT) hTC⟩ p
  have hzero : ∀ S ∉ C, ((G.cutIf true).mult R p S : ℝ) = 0 := fun S hS => by
    by_contra hne
    exact hS (mem_of_reflTransGen_cutIf_true hC.1 hRC
      (Relation.ReflTransGen.single ⟨p, by exact_mod_cast hne⟩))
  have hsum : ∑ S, ((G.cutIf true).mult R p S : ℝ) * β S =
      κ * ∑ S, ((G.cutIf true).mult R p S : ℝ) * y S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S ∈ C
    · rw [hβC S hS, hyC S hS]; ring
    · rw [hzero S hS]; ring
  have hβR : β R = κ * y R := by rw [hβC R hRC, hyC R hRC]
  have hyR : 0 < y R := by rw [hyC R hRC]; exact hvpos R hRC
  convert hlim' using 2
  rw [hsum, hβR]
  field_simp

/-- **The value of the wall limit on either arm of the cut flag.** At `cut = true` no hypothesis on
the critical components is needed; at `cut = false` it is that of the uncut theorem. Here `G` is
admissible from `s` at the charge `γ`, `Q` is proper and strictly positive with mean matrix of
radius one, and when `cut` is false no critical component of `G` reaches another. -/
theorem tendsto_chartInv_cutIf_sizeTiltRows_value (cut : Bool) {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {Q : G.ProdFun} (hQp : G.IsProperLaw Q)
    (hQ : G.IsPositiveLaw Q) (hcrit : (G.meanMatrix Q).realRadius = 1)
    (hgen : cut = false → ∀ C C', IsCriticalComponent G Q C → IsCriticalComponent G Q C' →
      C ≠ C' → ¬ ∃ T ∈ C, ∃ T' ∈ C', Relation.ReflTransGen (Condensation.Refs G) T T') :
    ∃ ℓ v β : V → ℝ, IsPerronData (G.cutIf cut) Q ℓ v ∧ IsTiltSolvedChargeAmplitude (G.cutIf cut) γ
      Q ℓ v β ∧
      (∀ β', IsTiltSolvedChargeAmplitude (G.cutIf cut) γ Q ℓ v β' → β' = β) ∧
      (∀ C, IsCriticalComponent (G.cutIf cut) Q C → 0 < (G.cutIf cut).secondMoment Q C ℓ v) ∧
      ∀ {R : V}, (G.cutIf cut).ReachesCritical Q R → 0 < β R ∧ ∀ p : G.Production R,
          Tendsto (fun x => (G.cutIf cut).chartInv γ (G.sizeTiltRows Q x) R p) (𝓝[<] 1)
            (𝓝 (((G.cutIf cut).n R : ℝ) * Q R p *
              (∑ S, ((G.cutIf cut).mult R p S : ℝ) * β S) / β R)) := by
  cases cut
  · exact tendsto_chartInv_sizeTiltRows_generic_value_pos hadm hQp hQ hcrit (hgen rfl)
  · exact tendsto_chartInv_cutIf_true_sizeTiltRows_value hadm hQp hQ hcrit

end Skeleton

end PricedGrammars

end
