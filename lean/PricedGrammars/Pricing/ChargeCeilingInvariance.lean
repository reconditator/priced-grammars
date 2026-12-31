/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeCeiling
public import PricedGrammars.Skeleton.GrammarSkeleton

/-!
# What the charge ceiling reads

The selection bound `ρ_sel(G, m)` (`Skeleton.selectionBound`) and the ceiling constant
`κ(G, m)` (`Skeleton.ceilingConst`) are functions of a skeleton and a share vector. This file
records which part of the skeleton each one reads, as invariance under a relabelling of the
productions. Let `G` and `G'` be skeletons on the same rules, `e` a bijection between the
productions of each rule, and `m'` the shares `m` carried along `e`.

* If `e` preserves the set of rules each production references, `ρ_sel(G, m) = ρ_sel(G', m')`:
  the selection bound reads only the out-degrees, the shares and the referenced sets.
* If `e` preserves the multiplicities, `κ(G, m) = κ(G', m')`: the ceiling constant reads also the
  multiplicities, and nothing else.

## Main results

* `ChargeCeilingInvariance.ceilingMeanMatrix_transport` — the mean matrix of the output carried
  along `e`.
* `ChargeCeilingInvariance.selectionBound_eq_of_productionEquiv`,
  `ChargeCeilingInvariance.ceilingConst_eq_of_productionEquiv`,
  `ChargeCeilingInvariance.ceiling_reads`
  — the two invariances, and their conjunction.

## Modeling decisions

* **Transport is composition with `e⁻¹`.** A selection, a charge or a share vector of `G` is
  carried to `G'` by reading it at `e⁻¹(p')`; the shares `m'` are given with the hypothesis
  `m'(e p) = m(p)` rather than constructed.
* **No hypothesis on the skeleton.** The invariances hold on every pair of skeletons with such a
  bijection, including skeletons with unproductive rules, and at every share family; the
  junk values of the suprema are transported with them.

## Scope

Only invariance is proved: nothing here computes either quantity, compares skeletons whose
production sets are not in bijection (adding productions), or relates the ceilings of a skeleton
and of a lifted skeleton. No probability row is formed or modified.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace ChargeCeilingInvariance

open Skeleton

variable {V : Type*} [Fintype V]

variable {G G' : Skeleton V} (e : ∀ R, G.Production R ≃ G'.Production R)

/-! ### The mean matrix of the output -/

/-- **The mean matrix at the from-zero solve carried along `e`.** When the bijections `e` of the
productions preserve the multiplicities and `m'` carries the shares `m`, the mean matrix of `G'` at
`m'` and at `γ` carried along `e` is that of `G` at `γ` and `m`, for any function `γ` in place of
the charge. -/
theorem ceilingMeanMatrix_transport
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p S)
    (γ : ∀ R, G.Production R → ℝ) {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    G'.ceilingMeanMatrix (fun R p' => γ R ((e R).symm p')) m' = G.ceilingMeanMatrix γ m := by
  rw [ceilingMeanMatrix, ceilingMeanMatrix, chargedLfp_transport e hmult γ hmm]
  exact Skeleton.meanMatrix_eq_of_productionEquiv G G' _ _ e
    (fun R p => chargedPAtShares_transport e hmult γ hmm _ p) hmult

variable [DecidableEq V]

/-- **The ceiling constant reads the multiplicities and the shares.** When `e` preserves the
multiplicities and `m'` carries the shares `m`, `κ(G, m) = κ(G', m')`. -/
theorem ceilingConst_eq_of_productionEquiv
    (hmult : ∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p S)
    {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    G.ceilingConst m = G'.ceilingConst m' := by
  rw [ceilingConst_eq, ceilingConst_eq]
  let carry : {γ : ∀ R, G.Production R → ℝ // G.IsPositiveCharge γ} ≃
      {γ' : ∀ R, G'.Production R → ℝ // G'.IsPositiveCharge γ'} :=
    { toFun := fun γ => ⟨fun R p' => γ.1 R ((e R).symm p'), fun R p' => γ.2 R _⟩
      invFun := fun γ' => ⟨fun R p => γ'.1 R (e R p), fun R p => γ'.2 R _⟩
      left_inv := fun γ => Subtype.ext (funext fun R => funext fun p => by
        simp only [Equiv.symm_apply_apply])
      right_inv := fun γ' => Subtype.ext (funext fun R => funext fun p' => by
        simp only [Equiv.apply_symm_apply]) }
  exact Equiv.iSup_congr carry fun γ => by
    change Matrix.realRadius (G'.ceilingMeanMatrix (fun R p' => γ.1 R ((e R).symm p')) m') = _
    rw [ceilingMeanMatrix_transport e hmult γ.1 hmm]

/-- **The selection bound reads the out-degrees, the shares and the referenced sets.** When `e`
preserves the referenced sets and `m'` carries the shares `m`, `ρ_sel(G, m) = ρ_sel(G', m')`. -/
theorem selectionBound_eq_of_productionEquiv
    (hmult : ∀ R (p : G.Production R) S, G.mult R p S ≠ 0 ↔ G'.mult R (e R p) S ≠ 0)
    {m : ∀ R, G.Production R → ℝ} {m' : ∀ R, G'.Production R → ℝ}
    (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    G.selectionBound m = G'.selectionBound m' := by
  rw [selectionBound_eq, selectionBound_eq]
  let carry : {σ : (R : V) → G.Production R → V // ReferenceSelection.IsSel G σ} ≃
      {σ' : (R : V) → G'.Production R → V // ReferenceSelection.IsSel G' σ'} :=
    { toFun := fun σ => ⟨fun R p' => σ.1 R ((e R).symm p'),
        (ReferenceSelection.isSel_transport_iff e hmult σ.1).mpr σ.2⟩
      invFun := fun σ' => ⟨fun R p => σ'.1 R (e R p),
        (ReferenceSelection.isSel_transport_iff e hmult _).mp
          (by simpa only [Equiv.apply_symm_apply] using σ'.2)⟩
      left_inv := fun σ => Subtype.ext (funext fun R => funext fun p => by
        simp only [Equiv.symm_apply_apply])
      right_inv := fun σ' => Subtype.ext (funext fun R => funext fun p' => by
        simp only [Equiv.apply_symm_apply]) }
  exact Equiv.iSup_congr carry fun σ => by
    change Matrix.realRadius (G'.selMatrixAt (fun R p' => σ.1 R ((e R).symm p')) m') = _
    rw [selMatrixAt_transport e hmult hmm σ.1]

/-- **What the charge ceiling reads.** For skeletons `G`, `G'` on the same rules with a bijection
`e` between the productions of each rule and shares `m'` carried from `m`: if `e` preserves the
referenced sets then `ρ_sel(G, m) = ρ_sel(G', m')`, and if `e` preserves the multiplicities then
`κ(G, m) = κ(G', m')`. -/
theorem ceiling_reads (G G' : Skeleton V) (e : ∀ R, G.Production R ≃ G'.Production R)
    (m : G.ProdFun) (m' : G'.ProdFun) (hmm : ∀ R (p : G.Production R), m' R (e R p) = m R p) :
    ((∀ R (p : G.Production R) S, G.mult R p S ≠ 0 ↔ G'.mult R (e R p) S ≠ 0) →
      G.selectionBound m = G'.selectionBound m') ∧
    ((∀ R (p : G.Production R) S, G'.mult R (e R p) S = G.mult R p S) →
      G.ceilingConst m = G'.ceilingConst m') :=
  ⟨fun hmult => selectionBound_eq_of_productionEquiv e hmult hmm,
    fun hmult => ceilingConst_eq_of_productionEquiv e hmult hmm⟩

end ChargeCeilingInvariance

end PricedGrammars
