/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Classical.NonnegMatrix.ClassBlockPerron
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Pricing.PricingOutput
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Classical.NonnegMatrix.Perron
import PricedGrammars.DerivationLaw.Collision.PoweredComponentRadius
import PricedGrammars.Pricing.ComponentSystems

/-!
# Perron vectors of a component and the size-biased production law

Let `Q` be a strictly positive law and `C` a cyclic component of the skeleton. The block of the mean
matrix `M_Q` on `C` is irreducible; its *right and left Perron vectors* are the vectors strictly
positive on `C` that are eigenvectors of the block at its spectral radius `ρ(M_Q|_C)`, which is
positive. A *left Perron vector of `M_Q`* is any nonnegative nonzero `u` with `uᵀ M_Q = ρ(M_Q)·uᵀ`.
The *size-biased production law* of `Q` at `C` is, at `R ∈ C`,
`Q^sb_C(p|R) = Q(p|R)·(Σ_{S∈C} c_p(S)·v(S)) / (ρ(M_Q|_C)·v(R))` with `v` a right Perron vector (in
Kesten's tree, the law by which the distinguished line of descent chooses its production: at an
irreducible critical `M_Q` on the whole skeleton the root's production, given a node at depth `n`,
converges to it as `n → ∞` when some production of positive probability has two references or more —
`Skeleton.tendsto_root_cond_lt_height` with `Skeleton.sizeBiasedLaw_univ_eq_of_isIrreducible`, in
`PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeOnGrammar`). Its *share vector* is
`m^sb_C(Q)_p = n_R·Q^sb_C(p|R)` on the rules of `C`.

## Main definitions

* `Skeleton.IsRightPerronVectorOn`, `Skeleton.IsLeftPerronVectorOn` — right and left Perron
  vectors of the block of `M_Q` on `C`.
* `Skeleton.IsLeftPerronVector` — a left Perron vector of `M_Q`.
* `Skeleton.rightPerronVector` — one chosen right Perron vector of the block.
* `Skeleton.sizeBiasedLaw` — the size-biased production law `Q^sb_C`.
* `Skeleton.sizeBiasedShares` — its share vector `m^sb_C(Q)`.

## Main results

Each result below about the skeleton is stated at a strictly positive law `Q`
(`Skeleton.IsPositiveLaw`) and a cyclic component `C` (`C ∈ Condensation.cycComponents G`).

* `Skeleton.isClass_meanMatrix` — `C` is a class of `M_Q`.
* `Skeleton.exists_isRightPerronVectorOn`, `Skeleton.exists_isLeftPerronVectorOn`,
  `Skeleton.componentRadius_meanMatrix_pos` — the block has right and left Perron vectors, and
  its spectral radius is positive.
* `Skeleton.isRightPerronVectorOn_rightPerronVector` — the chosen vector is a right Perron vector.
* `Skeleton.IsRightPerronVectorOn.eq_smul` — two right Perron vectors are proportional on `C`
  by a positive factor.
* `Skeleton.sizeBiasedLaw_eq` — at `R ∈ C` the size-biased law is given by the formula at every
  right Perron vector; it does not depend on the chosen one.
* `Skeleton.sizeBiasedLaw_nonneg`, `Skeleton.sum_sizeBiasedLaw` — at every `R ∈ C` it is a proper
  row.
* `Skeleton.sum_sizeBiasedShares` — its share vector has row mass `n_R` at every `R ∈ C`.
* `Matrix.vecMul_blockOn_apply_of_mem` — at an index of `C` a vector times the zero-padded block
  on `C` reads the vector on `C` only (the action on the right is
  `Matrix.blockOn_mulVec_apply_of_mem`).

## Modeling decisions

* **Readings of a law.** Every object here is a function of the law `Q` given as data: the
  size-biased law is read off `Q` and its mean matrix; nothing here installs it or forms a law
  from it.
* **A component is a `Finset`** of rules, and "cyclic component" is membership in
  `Condensation.cycComponents`. The block's spectral radius is `Matrix.componentRadius`, the real
  spectral radius of the zero-padded block (`Matrix.blockOn`).
* **Perron vectors are vectors on all rules, read on `C`.** The predicates constrain only the
  values on `C`; the values off `C` are free and never read by the size-biased law.
* **The size-biased law reads one chosen right Perron vector** (`rightPerronVector`, a choice
  with junk value `0` when the block has none). By `IsRightPerronVectorOn.eq_smul` the Perron
  vector is unique up to a positive scale, and the formula is scale-free, so `sizeBiasedLaw_eq`
  gives the same law at every right Perron vector.
* **The law is read at the rules of `C`.** `sizeBiasedLaw Q C` is a production function on every
  rule, but only its rows at `R ∈ C` are the size-biased law; off `C` the formula has no meaning.
* **Hypotheses.** Strict positivity of `Q` is what makes `C` a class of `M_Q`; properness of `Q`
  is not used by any result here.

## Scope

* Existence of a left Perron vector of the full mean matrix `M_Q` (reducible in general) is not
  proved here; `IsLeftPerronVector` is a predicate only.
* No statement is made at an acyclic component, at a law with zero rows, or about where the
  size-biased law vanishes, its support, or its dependence on a charge.
* Uniqueness up to scale is proved for right Perron vectors only.
* The reading of the size-biased law as the production law of the distinguished line of descent
  of the size-biased Galton–Watson tree is a description, not a theorem of this module.

## References

* T. Kurtz, R. Lyons, R. Pemantle and Y. Peres, *A conceptual proof of the Kesten–Stigum
  theorem for multi-type branching processes*, 1997.

## Tags

Perron vector, size-biased law, Kesten tree, cyclic component, spectral radius
-/

@[expose] public section

open scoped BigOperators

open Matrix

namespace Matrix

variable {V : Type*} [Fintype V]

/-- At an index of `C`, a vector times the zero-padded block on `C` reads the vector on `C`
only. -/
theorem vecMul_blockOn_apply_of_mem (M : Matrix V V ℝ) (C : Finset V) (u : V → ℝ) {S : V}
    (hS : S ∈ C) : (u ᵥ* M.blockOn (C : Set V)) S = ∑ R ∈ C, u R * M R S := by
  rw [vecMul, dotProduct, ← Finset.sum_subset (Finset.subset_univ C)]
  · exact Finset.sum_congr rfl fun R hR => by
      rw [blockOn_of_mem (Finset.mem_coe.mpr hR) (Finset.mem_coe.mpr hS)]
  · intro R _ hR
    rw [blockOn_of_notMem_left (fun h => hR (Finset.mem_coe.mp h)), mul_zero]

end Matrix

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### Perron vectors -/

/-- **A right Perron vector of the block of `M_Q` on `C`**: a vector `v` strictly positive on `C`,
with `Σ_{S∈C} M_Q(R,S)·v(S) = ρ(M_Q|_C)·v(R)` at every `R ∈ C`. Its values off `C` are not read. -/
def IsRightPerronVectorOn (Q : G.ProdFun) (C : Finset V) (v : V → ℝ) : Prop :=
  (∀ R ∈ C, 0 < v R) ∧
    ∀ R ∈ C, ∑ S ∈ C, G.meanMatrix Q R S * v S = (G.meanMatrix Q).componentRadius C * v R

/-- **A left Perron vector of the block of `M_Q` on `C`**: a vector `u` strictly positive on `C`,
with `Σ_{R∈C} u(R)·M_Q(R,S) = ρ(M_Q|_C)·u(S)` at every `S ∈ C`. Its values off `C` are not read. -/
def IsLeftPerronVectorOn (Q : G.ProdFun) (C : Finset V) (u : V → ℝ) : Prop :=
  (∀ S ∈ C, 0 < u S) ∧
    ∀ S ∈ C, ∑ R ∈ C, u R * G.meanMatrix Q R S = (G.meanMatrix Q).componentRadius C * u S

/-- **A left Perron vector of `M_Q`**: a nonnegative nonzero `u` with `uᵀ M_Q = ρ(M_Q)·uᵀ`. -/
def IsLeftPerronVector (Q : G.ProdFun) (u : V → ℝ) : Prop :=
  (∀ R, 0 ≤ u R) ∧ u ≠ 0 ∧ u ᵥ* G.meanMatrix Q = (G.meanMatrix Q).realRadius • u

open Classical in
/-- **The right Perron vector of the block of `M_Q` on `C`**, one chosen right Perron vector
(`IsRightPerronVectorOn`). JUNK VALUE: `0` when the block has none. -/
noncomputable def rightPerronVector (Q : G.ProdFun) (C : Finset V) : V → ℝ :=
  if h : ∃ v, G.IsRightPerronVectorOn Q C v then h.choose else 0

/-- **The size-biased production law** of `Q` at `C`: at a rule `R ∈ C`,
`Q^sb_C(p|R) = Q(p|R)·(Σ_{S∈C} c_p(S)·v(S)) / (ρ(M_Q|_C)·v(R))` with `v` the right Perron vector of
the block. It is read at the rules of `C` only; elsewhere the formula is not a law. Where the block
has no right Perron vector every value is `0`. -/
noncomputable def sizeBiasedLaw (Q : G.ProdFun) (C : Finset V) : G.ProdFun :=
  fun R p => Q R p * (∑ S ∈ C, (G.mult R p S : ℝ) * G.rightPerronVector Q C S)
    / ((G.meanMatrix Q).componentRadius C * G.rightPerronVector Q C R)

/-- **The share vector of the size-biased production law**, `m^sb_C(Q)_p = n_R·Q^sb_C(p|R)`,
read at the rules of `C`. -/
noncomputable def sizeBiasedShares (Q : G.ProdFun) (C : Finset V) : G.ProdFun :=
  fun R p => (G.n R : ℝ) * G.sizeBiasedLaw Q C R p

variable {G}

/-! ### Existence and uniqueness of the Perron vectors -/

/-- At a strictly positive law the mean matrix has the cyclic component `C` as a class. -/
theorem isClass_meanMatrix {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : (G.meanMatrix Q).IsClass (C : Set V) := by
  have h := PoweredComponent.isClass_poweredMatrix hQ 1 hC
  rwa [poweredMatrix_one] at h

/-- **A cyclic component carries a right Perron vector** of the block of a strictly positive
law's mean matrix. -/
theorem exists_isRightPerronVectorOn {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : ∃ v, G.IsRightPerronVectorOn Q C v := by
  obtain ⟨-, v, -, -, hv, -, -, hveig, -⟩ := PoweredComponent.exists_perron_pair_componentRadius
    (G.meanMatrix_nonneg fun R p => (hQ R p).le) (isClass_meanMatrix hQ hC)
  refine ⟨v, hv, fun R hR => ?_⟩
  have h := congrFun hveig R
  rwa [Pi.smul_apply, smul_eq_mul, blockOn_mulVec_apply_of_mem _ _ _ hR] at h

/-- **A cyclic component carries a left Perron vector** of the block of a strictly positive
law's mean matrix. -/
theorem exists_isLeftPerronVectorOn {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : ∃ u, G.IsLeftPerronVectorOn Q C u := by
  obtain ⟨u, -, hu, -, -, -, hueig, -, -⟩ := PoweredComponent.exists_perron_pair_componentRadius
    (G.meanMatrix_nonneg fun R p => (hQ R p).le) (isClass_meanMatrix hQ hC)
  refine ⟨u, hu, fun S hS => ?_⟩
  have h := congrFun hueig S
  rwa [Pi.smul_apply, smul_eq_mul, vecMul_blockOn_apply_of_mem _ _ _ hS] at h

/-- **The block radius is positive** on a cyclic component at a strictly positive law. -/
theorem componentRadius_meanMatrix_pos {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) : 0 < (G.meanMatrix Q).componentRadius C := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := PoweredComponent.exists_perron_pair_componentRadius
    (G.meanMatrix_nonneg fun R p => (hQ R p).le) (isClass_meanMatrix hQ hC)
  exact h

/-- The chosen right Perron vector is a right Perron vector, on a cyclic component at a strictly
positive law. -/
theorem isRightPerronVectorOn_rightPerronVector {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q)
    {C : Finset V} (hC : C ∈ Condensation.cycComponents G) :
    G.IsRightPerronVectorOn Q C (G.rightPerronVector Q C) := by
  have h := exists_isRightPerronVectorOn hQ hC
  rw [rightPerronVector, dif_pos h]
  exact h.choose_spec

/-- **The right Perron vector is unique up to scale**: on a cyclic component at a strictly
positive law, two right Perron vectors of the block are proportional on `C`, by a positive
factor. -/
theorem IsRightPerronVectorOn.eq_smul {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {v w : V → ℝ} (hv : G.IsRightPerronVectorOn Q C v)
    (hw : G.IsRightPerronVectorOn Q C w) : ∃ t : ℝ, 0 < t ∧ ∀ R ∈ C, w R = t * v R := by
  classical
  have hcl := isClass_meanMatrix hQ hC
  have hM : ∀ i j, 0 ≤ G.meanMatrix Q i j := G.meanMatrix_nonneg fun R p => (hQ R p).le
  obtain ⟨c₀, hc₀⟩ := hcl.nonempty
  have : Nonempty ↥(C : Set V) := ⟨⟨c₀, hc₀⟩⟩
  have hirr : ∀ a b : ↥(C : Set V), ∃ k, 0 <
      ((G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
        (fun x : ↥(C : Set V) => (x : V)) ^ k) a b := fun a b => by
    obtain ⟨k, -, hk⟩ := hcl.connected a a.2 b b.2
    exact ⟨k, IsClass.pow_pos_submatrix hM hcl k a b hk⟩
  have hsum : ∀ (x : V → ℝ) (a : ↥(C : Set V)),
      ((G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
        (fun x : ↥(C : Set V) => (x : V)) *ᵥ fun b => x b) a
        = ∑ S ∈ C, G.meanMatrix Q a S * x S := fun x a => by
    rw [mulVec, dotProduct]
    exact (Finset.sum_subtype C (fun _ => Iff.rfl) (fun S => G.meanMatrix Q a S * x S)).symm
  obtain ⟨t, ht⟩ := eq_smul_of_mulVec_eq
    (A := (G.meanMatrix Q).submatrix (fun x : ↥(C : Set V) => (x : V))
      (fun x : ↥(C : Set V) => (x : V))) (fun a b => hM a b) hirr
    (z := fun b => v b) (w := fun b => w b) (r := (G.meanMatrix Q).componentRadius C)
    (fun a => hv.1 a a.2) (fun a => by rw [hsum]; exact hv.2 a a.2)
    (fun a => by rw [hsum]; exact hw.2 a a.2)
  have ht' : ∀ R ∈ C, w R = t * v R := fun R hR => ht ⟨R, hR⟩
  refine ⟨t, ?_, ht'⟩
  have h0 := hw.1 c₀ hc₀
  rw [ht' c₀ hc₀] at h0
  exact (mul_pos_iff_of_pos_right (hv.1 c₀ hc₀)).mp h0

/-! ### The size-biased production law -/

/-- **The size-biased production law at any right Perron vector**: on a cyclic component at a
strictly positive law, the size-biased law at `R ∈ C` is
`Q(p|R)·(Σ_{S∈C} c_p(S)·v(S)) / (ρ(M_Q|_C)·v(R))` for EVERY right Perron vector `v` of the
block; it does not depend on the scale of `v`. -/
theorem sizeBiasedLaw_eq {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {v : V → ℝ} (hv : G.IsRightPerronVectorOn Q C v)
    {R : V} (hR : R ∈ C) (p : G.Production R) :
    G.sizeBiasedLaw Q C R p = Q R p * (∑ S ∈ C, (G.mult R p S : ℝ) * v S)
      / ((G.meanMatrix Q).componentRadius C * v R) := by
  obtain ⟨t, ht, hvt⟩ := (isRightPerronVectorOn_rightPerronVector hQ hC).eq_smul hQ hC hv
  have hX : ∑ S ∈ C, (G.mult R p S : ℝ) * v S
      = t * ∑ S ∈ C, (G.mult R p S : ℝ) * G.rightPerronVector Q C S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS => by rw [hvt S hS]; ring
  rw [hX, hvt R hR, sizeBiasedLaw,
    show Q R p * (t * ∑ S ∈ C, (G.mult R p S : ℝ) * G.rightPerronVector Q C S)
      = t * (Q R p * ∑ S ∈ C, (G.mult R p S : ℝ) * G.rightPerronVector Q C S) by ring,
    show (G.meanMatrix Q).componentRadius C * (t * G.rightPerronVector Q C R)
      = t * ((G.meanMatrix Q).componentRadius C * G.rightPerronVector Q C R) by ring,
    mul_div_mul_left _ _ ht.ne']

/-- The size-biased production law is nonnegative at a rule of a cyclic component, at a strictly
positive law. -/
theorem sizeBiasedLaw_nonneg {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) (p : G.Production R) :
    0 ≤ G.sizeBiasedLaw Q C R p := by
  have hv := isRightPerronVectorOn_rightPerronVector hQ hC
  exact div_nonneg (mul_nonneg (hQ R p).le (Finset.sum_nonneg fun S hS =>
      mul_nonneg (Nat.cast_nonneg _) (hv.1 S hS).le))
    (mul_pos (componentRadius_meanMatrix_pos hQ hC) (hv.1 R hR)).le

/-- **The size-biased production law is a proper row** at every rule of a cyclic component, at a
strictly positive law: `Σ_p Q^sb_C(p|R) = 1`. -/
theorem sum_sizeBiasedLaw {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) :
    ∑ p : G.Production R, G.sizeBiasedLaw Q C R p = 1 := by
  have hv := isRightPerronVectorOn_rightPerronVector hQ hC
  have hden := (mul_pos (componentRadius_meanMatrix_pos hQ hC) (hv.1 R hR)).ne'
  simp only [sizeBiasedLaw]
  rw [← Finset.sum_div, ← ShareCeilingFence.sum_meanMatrix_mul_eq, hv.2 R hR, div_self hden]

/-- **The share vector of the size-biased law has row mass `n_R`** at every rule of a cyclic
component, at a strictly positive law. -/
theorem sum_sizeBiasedShares {Q : G.ProdFun} (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R : V} (hR : R ∈ C) :
    ∑ p : G.Production R, G.sizeBiasedShares Q C R p = (G.n R : ℝ) := by
  simp only [sizeBiasedShares, ← Finset.mul_sum, sum_sizeBiasedLaw hQ hC hR, mul_one]

end Skeleton

end PricedGrammars
