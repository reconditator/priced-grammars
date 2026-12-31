/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.LeakBound
public import PricedGrammars.DerivationLaw.Visitation.CriticalVisits
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ReferenceComponents
import PricedGrammars.Classical.NonnegMatrix.Subinvariance
import PricedGrammars.Diversity.DiversityCycleDivergence

/-!
# Bounded visits keep a component block uniformly subcritical

Fix a proper subcritical law `Q` whose probabilities are all at least `ε > 0`, a start rule `s`, and
a set `C` of rules reached from `s`. If the expected visits from `s` are at least `c ∈ (0, 1]` at
every rule reached from `s` and at most `K ≥ c` on `C`, the block of the mean matrix on `C` has real
spectral radius at most `leakBound (ε·c/K) |V|`, a number below one that depends on `ε`, `c`, `K`
and the number of rules only.

The certificate is the visit vector itself, read on `C`: the renewal identity of the visits says
that the visits entering a rule of `C` from inside `C` never exceed its visits, and every nonempty
subset `D` of `C` has a rule receiving at least `ε·c` from outside `D` (the start itself, or the
first rule of `D` on a path from the start). This is the deficiency the quantitative leak
certificate (`Matrix.spectralRadius_le_leakBound_of_deficient_mulVec`) reads, applied to the
transposed
block.

## Main results

* `DiversityDivergence.exists_pow_mul_visits_le` — visits propagate along paths of references: for
  probabilities at least `ε ∈ [0, 1]` there is one exponent `N` with
  `ε^N·visits(s, T) ≤ visits(s, S)` whenever `S` is reached from `T`, for every proper
  subcritical law with those probabilities.
* `DiversityDivergence.componentRadius_meanMatrix_le_leakBound` — bounded visits on `C` bound the
  radius of the block on `C` by the leak bound.

## Modeling decisions

* **Uniform constants.** Every constant is independent of the law beyond the probability floor `ε`
  and the visit bounds `c`, `K`, so the bound holds uniformly along any family of laws sharing them.
* **Reachability is reflexive.** Paths are `Relation.ReflTransGen` of the reference relation, so
  the start itself and its own visits count.
* **The block is the zero-padded principal submatrix** `Matrix.blockOn`, and its radius is
  `Matrix.componentRadius`, the real spectral radius.

## Scope

The law must be proper and subcritical on the whole skeleton (the visits are its Neumann visits),
and the probability floor must hold at every production. The bound is the leak bound, not the
radius; its sharpness is not claimed. Nothing is claimed for a set `C` containing a rule not reached
from the start.

## Tags

visits, renewal, component block, spectral radius, leak certificate
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace DiversityDivergence

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **Visits propagate along paths, with one exponent for every path.** For a probability floor
`ε ∈ [0, 1]` there is `N` such that, for every proper subcritical law whose probabilities are all at
least `ε`, every start `s` and every path of references from `T` to `S`,
`ε^N·visits(s, T) ≤ visits(s, S)`. -/
theorem exists_pow_mul_visits_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ N : ℕ, ∀ T S : V, Relation.ReflTransGen (Condensation.Refs G) T S →
      ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsSubcriticalLaw Q → (∀ U (p : G.Production U), ε ≤ Q U
          p) →
        ∀ s, ε ^ N * CriticalVisits.visits G Q s T ≤ CriticalVisits.visits G Q s S := by
  classical
  have hpath : ∀ T S : V, Relation.ReflTransGen (Condensation.Refs G) T S → ∃ k : ℕ,
      ∀ Q : G.ProdFun, G.IsProperLaw Q → G.IsSubcriticalLaw Q →
        (∀ U (p : G.Production U), ε ≤ Q U p) →
        ∀ s, ε ^ k * CriticalVisits.visits G Q s T ≤ CriticalVisits.visits G Q s S := by
    intro T S h
    induction h with
    | refl => exact ⟨0, fun Q _ _ _ s => by simp⟩
    | @tail U S' _ hUS ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨p, hp⟩ := hUS
      refine ⟨k + 1, fun Q hQ hsub hrow s => ?_⟩
      have h1 := hk Q hQ hsub hrow s
      have h2 := mul_visits_le hQ hsub (s := s) p (Nat.one_le_iff_ne_zero.mpr hp)
      have h3 : ε * CriticalVisits.visits G Q s U ≤ Q U p * CriticalVisits.visits G Q s U :=
        mul_le_mul_of_nonneg_right (hrow U p) (CriticalVisits.visits_nonneg G Q s U)
      calc ε ^ (k + 1) * CriticalVisits.visits G Q s T
          = ε * (ε ^ k * CriticalVisits.visits G Q s T) := by ring
        _ ≤ ε * CriticalVisits.visits G Q s U := mul_le_mul_of_nonneg_left h1 hε0
        _ ≤ _ := h3.trans h2
  set kf : V × V → ℕ := fun x => if h : Relation.ReflTransGen (Condensation.Refs G) x.1 x.2
    then Classical.choose (hpath x.1 x.2 h) else 0 with hkf
  refine ⟨Finset.univ.sup kf, fun T S h Q hQ hsub hrow s => ?_⟩
  have hk := Classical.choose_spec (hpath T S h) Q hQ hsub hrow s
  have hle : kf (T, S) ≤ Finset.univ.sup kf := Finset.le_sup (Finset.mem_univ _)
  simp only [hkf, h, dite_true] at hle
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1 hle)
    (CriticalVisits.visits_nonneg G Q s T)).trans hk

omit [Fintype V] [DecidableEq V] in
/-- **A path into a set crosses its boundary**: a path of a relation from a point outside `D` to a
point of `D` has a step from a point outside `D` (reached from the start) into `D`. -/
theorem exists_step_into_of_reflTransGen {r : V → V → Prop} {D : Set V} {a b : V}
    (h : Relation.ReflTransGen r a b) (ha : a ∉ D) (hb : b ∈ D) :
    ∃ u w, Relation.ReflTransGen r a u ∧ u ∉ D ∧ r u w ∧ w ∈ D := by
  induction h with
  | refl => exact absurd hb ha
  | tail hau huw ih =>
    rename_i u w
    by_cases hu : u ∈ D
    · exact ih hu
    · exact ⟨u, w, hau, hu, huw, hb⟩

/-- **Bounded visits on a reached set bound the radius of its block.** Let `Q` be a proper
subcritical law with every probability at least `ε ∈ (0, 1]`, and `C` a set of rules reached from
`s`. If the visits from `s` are at least `c ∈ (0, 1]` at every rule reached from `s` and at most
`K ≥ c` on `C`, the block of the mean matrix on `C` has real spectral radius at most
`leakBound (ε·c/K) |V|`. -/
theorem componentRadius_meanMatrix_le_leakBound [Nonempty V] {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hsub : G.IsSubcriticalLaw Q) {C : Finset V} {s : V} {ε c K : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hcK : c ≤ K)
    (hrow : ∀ U (p : G.Production U), ε ≤ Q U p)
    (hreach : ∀ S ∈ C, Relation.ReflTransGen (Condensation.Refs G) s S)
    (hlow : ∀ U, Relation.ReflTransGen (Condensation.Refs G) s U →
      c ≤ CriticalVisits.visits G Q s U)
    (hup : ∀ S ∈ C, CriticalVisits.visits G Q s S ≤ K) :
    Matrix.componentRadius (G.meanMatrix Q) C ≤ Matrix.leakBound (ε * c / K) (Fintype.card V) := by
  classical
  set x := CriticalVisits.visits G Q s with hx
  set a := G.meanMatrix Q with ha
  set B := a.blockOn (C : Set V) with hB
  have hann : ∀ i j, 0 ≤ a i j := G.meanMatrix_nonneg hQ.1
  have hBnn : ∀ i j, 0 ≤ B i j := Matrix.blockOn_nonneg hann _
  have hK : 0 < K := hc.trans_le hcK
  set δ := ε * c / K with hδ
  have hδ0 : 0 < δ := by positivity
  have hεc : ε * c ≤ K := (mul_le_of_le_one_left hc.le hε1).trans hcK
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one hK]; exact hεc
  have hδK : δ * K = ε * c := by rw [hδ]; field_simp
  have hδx : ∀ S ∈ C, δ * x S ≤ ε * c := fun S hS =>
    hδK ▸ mul_le_mul_of_nonneg_left (hup S hS) hδ0.le
  set v : V → ℝ := fun S => if S ∈ C then x S else 1 with hv
  have hvpos : ∀ i, 0 < v i := by
    intro i
    simp only [hv]
    split_ifs with hi
    · exact hc.trans_le (hlow i (hreach i hi))
    · exact one_pos
  -- the transposed block, read on subsets of `C`
  have hcol : ∀ i ∈ C, ∀ D ⊆ C, ∑ j ∈ D, B.transpose i j * v j = ∑ j ∈ D, a j i * x j := by
    intro i hi D hD
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjC := hD hj
    simp only [Matrix.transpose_apply, hB, hv, hjC, if_true]
    rw [Matrix.blockOn_of_mem (Finset.mem_coe.mpr hjC) (Finset.mem_coe.mpr hi)]
  have hzero : ∀ i ∉ C, ∀ j, B.transpose i j = 0 := fun i hi j => by
    simp only [Matrix.transpose_apply, hB]
    exact Matrix.blockOn_of_notMem_right (by simpa using hi)
  have hsubinv : ∀ i, B.transpose.mulVec v i ≤ v i := by
    intro i
    by_cases hi : i ∈ C
    · have h1 : B.transpose.mulVec v i = ∑ j ∈ C, B.transpose i j * v j := by
        rw [Matrix.mulVec, dotProduct]
        refine (Finset.sum_subset (Finset.subset_univ C) fun j _ hj => ?_).symm
        simp only [Matrix.transpose_apply, hB]
        rw [Matrix.blockOn_of_notMem_left (by simpa using hj), zero_mul]
      rw [h1, hcol i hi C le_rfl]
      have h2 := sum_le_visits hQ hsub s i C
      have h0 : (0 : ℝ) ≤ if i = s then 1 else 0 := by split_ifs <;> norm_num
      simp only [hv, hi, if_true]
      linarith
    · have h1 : B.transpose.mulVec v i = 0 := by
        simp only [Matrix.mulVec, dotProduct, hzero i hi, zero_mul, Finset.sum_const_zero]
      rw [h1]
      exact (hvpos i).le
  have hdef : ∀ D : Finset V, D.Nonempty → ∃ R ∈ D,
      ∑ S ∈ D, B.transpose R S * v S ≤ (1 - δ) * v R := by
    intro D hDne
    by_cases hDC : ∃ i ∈ D, i ∉ C
    · obtain ⟨i, hiD, hiC⟩ := hDC
      refine ⟨i, hiD, ?_⟩
      simp only [hzero i hiC, zero_mul, Finset.sum_const_zero]
      exact mul_nonneg (by linarith) (hvpos i).le
    push Not at hDC
    have hDsub : D ⊆ C := fun i hi => hDC i hi
    by_cases hsD : s ∈ D
    · refine ⟨s, hsD, ?_⟩
      rw [hcol s (hDsub hsD) D hDsub]
      have h2 := sum_le_visits hQ hsub s s D
      rw [if_pos rfl] at h2
      have h3 := hδx s (hDsub hsD)
      have h4 : ε * c ≤ 1 := mul_le_one₀ hε1 hc.le hc1
      simp only [hv, hDsub hsD, if_true]
      nlinarith
    · obtain ⟨S₀, hS₀⟩ := hDne
      obtain ⟨U, R', hsU, hUD, ⟨p, hp⟩, hR'D⟩ :=
        exists_step_into_of_reflTransGen (D := (D : Set V)) (hreach S₀ (hDsub hS₀))
          (by simpa using hsD) (by simpa using hS₀)
      have hUD' : U ∉ D := by simpa using hUD
      have hR'D' : R' ∈ D := by simpa using hR'D
      refine ⟨R', hR'D', ?_⟩
      rw [hcol R' (hDsub hR'D') D hDsub]
      have h2 := sum_le_visits hQ hsub s R' (insert U D)
      rw [Finset.sum_insert hUD'] at h2
      have h0 : (0 : ℝ) ≤ if R' = s then 1 else 0 := by split_ifs <;> norm_num
      have haU : ε ≤ a U R' :=
        (hrow U p).trans (le_meanMatrix hQ p (Nat.one_le_iff_ne_zero.mpr hp))
      have hxU : c ≤ x U := hlow U hsU
      have h5 : ε * c ≤ a U R' * x U := mul_le_mul haU hxU hc.le (hε.le.trans haU)
      have h3 := hδx R' (hDsub hR'D')
      simp only [hv, hDsub hR'D', if_true]
      nlinarith
  have hrad := Matrix.realRadius_le_leakBound_of_deficient_mulVec
    (A := B.transpose) (fun i j => hBnn j i) hvpos hδ0 hδ1 hsubinv hdef
  have htr : Matrix.realRadius B.transpose = Matrix.realRadius B := by
    simp only [Matrix.realRadius, Matrix.transpose_map, Matrix.spectralRadius_transpose]
  rw [Matrix.componentRadius_eq, ← htr]
  exact hrad

end DiversityDivergence

end PricedGrammars
