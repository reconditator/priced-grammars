/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.StepAtShares
public import PricedGrammars.Skeleton.Masks
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.StepAtSharesPersistence

/-!
# The share-normalized slice and the closed faces of the share simplex

A share family `m` is *share-normalized* when `Σ_{p ∈ out(R)} m_p = n_R` at every rule
(`IsShareNormalized`) — the contribution shares `m_p/n_R` form a unit simplex per rule, with
`m ≡ 1` the uniform (harmonic) point. The slice contains the uniform point and is closed under
convex combinations. Its interior carries the fixed-point theory at shares (every statement there
needs `0 < m_p`); this module also reads the **closed** simplex. A boundary point `m^cl ≥ 0` with
`∑_p m^cl_p = n_R` kills some productions, and the operator at such a point is governed by the
surviving support: `supportMask m^cl` keeps, at each rule, the productions with `m^cl_p > 0`; the
subgraph `maskSub (supportMask m^cl)` is the face's own skeleton, with out-degree
`k_R = |{p : m^cl_p > 0}|`, and `faceMult m^cl` rescales the surviving shares by `k_R/n_R` into a
share vector *there*. Then the boundary operator **is** the face's own share-operator at shares,
which restores the positivity hypothesis the boundary destroyed, and a nonnegative fixed point at
the boundary point forces the face productive.

Standing assumptions: `V` finite; for the faces, `m^cl` nonnegative and share-normalized.

## Main definitions

* `Skeleton.IsShareNormalized` — the slice condition `Σ_p m_p = n_R` at every rule.
* `Skeleton.supportMask` — the face's surviving support `out′(R) = {p : m^cl_p > 0}`.
* `Skeleton.supportOf` — that support as a kept set, from a proof that it keeps a production at
  every rule.
* `Skeleton.faceMult` — the face's own share vector `m′_p = (k_R/n_R)·m^cl_p` on
  `maskSub (supportOf m^cl _)`.

## Main results

### The slice

* `Skeleton.isShareNormalized_one` — the uniform shares are share-normalized.
* `Skeleton.isShareNormalized_convex`, `Skeleton.convex_mult_pos` — a combination
  `t·m₀ + (1 − t)·m₁` of share-normalized share families is share-normalized at every real `t`, and
  of positive ones positive at `t ∈ [0, 1]`.

### The closed faces

* `Skeleton.IsShareNormalized.isKeptSet_supportMask` — the support of a share-normalized family
  keeps a production at every rule.
* `Skeleton.isShareNormalized_faceMult` — `m′` is share-normalized on the face,
  `∑_{p ∈ out′(R)} m′_p = k_R`; it is also strictly positive there (`Skeleton.faceMult_pos`).
* `Skeleton.PhiAtShares_eq_maskSub_PhiAtShares_faceMult` — **the reduction**: at a nonnegative
  point whose support keeps a production at every rule, the operator at the
  boundary point `m^cl` is the face's share-operator at shares at `m′`.
* `Skeleton.productive_maskSub_of_fixedPointAtShares` — a nonnegative fixed point at the
  boundary point forces the face productive.

## Modeling decisions

* **Shares as positive numbers.** A share vector is a positive number `m_p` per production;
  `Skeleton.IsShareNormalized` fixes each rule's sum at `n_R`, `m ≡ 1` being the flat
  share.
* **Convex combinations are of shares**, never of probability rows.
* **The face results use the cost family** `γ_x(p) = 1 + κ_p + ∑_S c_p(S)·x(S)`, so the floor of
  the production charges on the nonnegative orthant is `1`.
* **The face's skeleton** is the masked subgraph `maskSub (supportOf m^cl hA)`, defined only when
  the support keeps a production at every rule (`hA`, automatic for a share-normalized point); a
  definition on the face takes `hA` as an argument. Its out-degree at `R` is the surviving count
  `k_R`, and the face's shares are `m′ = (k_R/n_R)·m^cl`, which sum to `k_R` there. This is *not*
  the constant-share reduction `maskMult = k_R/n_R` of the masked operator: that one keeps the full
  `n_R` in the numerator and, where a rule loses a production, is not share-normalized, so its fixed
  point is a different number. The rescaling is what makes the boundary operator equal to a
  **share-weighted** system, hence subject to the share-slice theory.

## Scope

* The slice results are the slice condition and its closure properties. Positivity of a convex
  combination is a separate statement from share-normalization; neither implies the other.
* The face is not defined at a nonnegative point whose support empties a rule,
  and the reduction is not stated there.
  Nothing is stated about reading shares off a target assignment.
* The face results are stated for the cost family `1 + κ_p + ∑_S c_p(S)·x(S)` only, not at a
  general charge.
* *Limits.* Nothing here concerns the fixed point `stepChargedLfpAtShares m` as `m` runs along
  interior points converging to `m^cl`: neither convergence to the face's fixed point on a
  productive face nor blow-up off one is proved here.
* *The probabilistic reading of the face's fixed point.* That the face's fixed point is the expected
  charge of a derivation under the law the face induces is not stated here. At a positive share
  vector that reading is part of `Skeleton.PricedGrammar.safe_pricing`, and on a productive face at
  a positive charge, the face's re-priced output is proper, positive on the support and subcritical
  (`Skeleton.repricedOutput_pricing`). What is available at the face is the share-slice theory at
  `faceMult` — subcriticality of the induced mean matrix and the affine identity — by citation at
  the face, not re-proved here; its mean matrix and spectral radius are not treated in this module.
* *The composition with a parametrization.* The statements are about the shares
  themselves; nothing here mentions a parametrization `θ ↦ m(θ)`.

## Tags

skeleton, share normalization, share, share simplex, closed face, weighted harmonic
mean, fixed point
-/

@[expose] public section
section NormalizedSlice

open scoped BigOperators Topology

open Matrix Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (m : ∀ R, G.Production R → ℝ)

/-! ### The share-normalized slice -/

/-- **Share normalization**: the shares at every
rule sum to the out-degree — the contribution shares `m_p/n_R` form
a unit simplex per rule, `m ≡ 1` the uniform point. -/
def IsShareNormalized (m : ∀ R, G.Production R → ℝ) : Prop :=
  ∀ R, ∑ p : G.Production R, m R p = (G.n R : ℝ)

/-- The uniform shares are share-normalized. -/
lemma isShareNormalized_one : G.IsShareNormalized (fun _ _ => (1 : ℝ)) := by
  intro R
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- **The slice is convex** — the share constraint is linear, so the combinations
`t·m₀ + (1 − t)·m₁` of share-normalized share families are share-normalized, at every real `t`. -/
lemma isShareNormalized_convex {m₀ m₁ : ∀ R, G.Production R → ℝ}
    (h₀ : G.IsShareNormalized m₀) (h₁ : G.IsShareNormalized m₁) {t : ℝ} :
    G.IsShareNormalized (fun R p => t * m₀ R p + (1 - t) * m₁ R p) := by
  intro R
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    h₀ R, h₁ R]
  ring

/-- Convex combinations of positive share families are positive
(`t ∈ [0,1]`). -/
lemma convex_mult_pos {m₀ m₁ : ∀ R, G.Production R → ℝ}
    (hm₀ : ∀ R p, 0 < m₀ R p) (hm₁ : ∀ R p, 0 < m₁ R p) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ R p, 0 < t * m₀ R p + (1 - t) * m₁ R p := by
  intro R p
  rcases eq_or_lt_of_le ht0 with h | h
  · have : t = 0 := h.symm
    rw [this]
    have := hm₁ R p
    nlinarith
  · have h₀ := hm₀ R p
    have h₁ := hm₁ R p
    nlinarith

end Skeleton

end PricedGrammars

end NormalizedSlice

section ClosedFaces

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)
variable (mbar : ∀ R, G.Production R → ℝ)

/-! ### The face: its support, its own share vector, and the reduction -/

open Classical in
/-- The **surviving support** of a point of the closed share simplex: at each rule, the
productions whose share is positive. -/
noncomputable def supportMask : ∀ R, Finset (G.Production R) :=
  fun R => Finset.univ.filter fun p => 0 < mbar R p

@[simp]
lemma mem_supportMask {R : V} (p : G.Production R) :
    p ∈ G.supportMask mbar R ↔ 0 < mbar R p := by
  rw [supportMask, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

variable {G} in
/-- **A share-normalized family keeps a production at every rule**: its
shares there sum to the positive production count, so one of them is positive. -/
theorem IsShareNormalized.isKeptSet_supportMask {m : ∀ R, G.Production R → ℝ}
    (hshare : G.IsShareNormalized m) : G.IsKeptSet (G.supportMask m) := by
  intro R
  have hsum : ∑ _p : G.Production R, (0 : ℝ) < ∑ p : G.Production R, m R p := by
    rw [hshare R, Finset.sum_const_zero]
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero Fintype.card_ne_zero)
  obtain ⟨p, -, hp⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨p, (G.mem_supportMask m p).2 hp⟩

/-- **The support as a kept set**: the surviving support of `mbar`, bundled with a proof that it
keeps a production at every rule. -/
noncomputable def supportOf (hA : G.IsKeptSet (G.supportMask mbar)) : G.KeptSet :=
  ⟨G.supportMask mbar, hA⟩

/-- The kept set `supportOf` is the surviving support. -/
@[simp]
lemma coe_supportOf (hA : G.IsKeptSet (G.supportMask mbar)) :
    ⇑(G.supportOf mbar hA) = G.supportMask mbar := rfl

/-- The **face's own share vector**: the surviving shares rescaled by `k_R/n_R`, the
ratio of the surviving count to the full out-degree, on the face of a support that keeps a
production at every rule. -/
noncomputable def faceMult (hA : G.IsKeptSet (G.supportMask mbar)) :
    ∀ R, (G.maskSub (G.supportOf mbar hA)).Production R → ℝ :=
  fun R p => (G.maskDeg (G.supportMask mbar) R : ℝ) / (G.n R : ℝ) * mbar R p.1

/-- **The face's own share vector is strictly positive**: at every rule and every production of the
face of a support that keeps a production at every rule. -/
lemma faceMult_pos (hA : G.IsKeptSet (G.supportMask mbar)) :
    ∀ R (p : (G.maskSub (G.supportOf mbar hA)).Production R), 0 < G.faceMult mbar hA R p := by
  intro R p
  have hp : 0 < mbar R p.1 := (G.mem_supportMask mbar p.1).mp p.2
  have hk : 0 < G.maskDeg (G.supportMask mbar) R := Finset.card_pos.mpr ⟨p.1, p.2⟩
  have hn : 0 < G.n R := lt_of_lt_of_le hk (G.maskDeg_le_n _ R)
  have hk' : (0 : ℝ) < (G.maskDeg (G.supportMask mbar) R : ℝ) := by exact_mod_cast hk
  have hn' : (0 : ℝ) < (G.n R : ℝ) := by exact_mod_cast hn
  exact mul_pos (div_pos hk' hn') hp

/-- The dead shares of a nonnegative boundary point vanish identically. -/
lemma eq_zero_of_notMem_supportMask (hmbar : ∀ R p, 0 ≤ mbar R p) {R : V} {p : G.Production R}
    (hp : p ∉ G.supportMask mbar R) : mbar R p = 0 :=
  le_antisymm (not_lt.mp fun h => hp ((G.mem_supportMask mbar p).mpr h)) (hmbar R p)

/-- For a nonnegative share family `mbar`, summing a share-weighted quantity over the surviving
support is summing it over all productions. -/
lemma sum_supportMask_mul_eq (hmbar : ∀ R p, 0 ≤ mbar R p) {R : V} (f : G.Production R → ℝ) :
    ∑ p ∈ G.supportMask mbar R, mbar R p * f p = ∑ p : G.Production R, mbar R p * f p :=
  Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
    rw [G.eq_zero_of_notMem_supportMask mbar hmbar hp, zero_mul]

/-- **`m′` is share-normalized on the face** of a nonnegative share-normalized point: the rescaled
surviving shares sum to the surviving count, which is the face's own out-degree. -/
theorem isShareNormalized_faceMult (hmbar : ∀ R p, 0 ≤ mbar R p)
    (hshare : G.IsShareNormalized mbar) :
    (G.maskSub (G.supportOf mbar hshare.isKeptSet_supportMask)).IsShareNormalized
      (G.faceMult mbar hshare.isKeptSet_supportMask) := by
  have hA := hshare.isKeptSet_supportMask
  intro R
  have hk : G.maskDeg (G.supportMask mbar) R ≠ 0 := (Finset.card_pos.mpr (hA R)).ne'
  have hn : G.n R ≠ 0 := Fintype.card_ne_zero
  have h1 : ∑ p : (G.maskSub (G.supportOf mbar hA)).Production R, G.faceMult mbar hA R p
      = ((G.maskDeg (G.supportMask mbar) R : ℝ) / (G.n R : ℝ)) *
        ∑ p ∈ G.supportMask mbar R, mbar R p := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort (G.supportMask mbar R)
      (fun p => ((G.maskDeg (G.supportMask mbar) R : ℝ) / (G.n R : ℝ)) * mbar R p)]
    exact Finset.sum_congr rfl fun p _ => rfl
  have h2 : ∑ p ∈ G.supportMask mbar R, mbar R p = (G.n R : ℝ) := by
    have h3 := G.sum_supportMask_mul_eq mbar hmbar (R := R) (fun _ => (1 : ℝ))
    simp only [mul_one] at h3
    rw [h3]
    exact hshare R
  rw [h1, h2, G.maskSub_n (G.supportOf mbar hA), coe_supportOf]
  have hnR : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

/-- **The reduction.** At a nonnegative boundary point whose support keeps a production at every
rule, the operator at shares IS the share-operator at shares of the face at the face's own share
vector: the dead productions contribute nothing, and the surviving count replaces the full
out-degree exactly as the rescaling `k_R/n_R` prescribes. This is what restores, on the face, the
strict positivity of the shares that the boundary destroyed. -/
theorem PhiAtShares_eq_maskSub_PhiAtShares_faceMult (hA : G.IsKeptSet (G.supportMask mbar))
    (hmbar : ∀ R p, 0 ≤ mbar R p) :
    G.PhiAtShares mbar = (G.maskSub (G.supportOf mbar hA)).PhiAtShares (G.faceMult mbar hA) := by
  funext x R
  have hsub : ∑ p : (G.maskSub (G.supportOf mbar hA)).Production R,
      G.faceMult mbar hA R p * ((G.maskSub (G.supportOf mbar hA)).stepProdCharge x p)⁻¹
      = ((G.maskDeg (G.supportMask mbar) R : ℝ) / (G.n R : ℝ)) *
        ∑ p : G.Production R, mbar R p * (G.stepProdCharge x p)⁻¹ := by
    rw [← G.sum_supportMask_mul_eq mbar hmbar (fun p =>
        (G.stepProdCharge x p)⁻¹), Finset.mul_sum,
      ← Finset.sum_coe_sort (G.supportMask mbar R)
        (fun p => ((G.maskDeg (G.supportMask mbar) R : ℝ) / (G.n R : ℝ)) *
          (mbar R p * (G.stepProdCharge x p)⁻¹))]
    exact Finset.sum_congr rfl fun p _ => by
      rw [faceMult, G.maskSub_stepProdCharge (G.supportOf mbar hA), mul_assoc]
  have hn : G.n R ≠ 0 := Fintype.card_ne_zero
  have hk : G.maskDeg (G.supportMask mbar) R ≠ 0 := (Finset.card_pos.mpr (hA R)).ne'
  rw [PhiAtShares, PhiAtShares, hsub, G.maskSub_n (G.supportOf mbar hA), coe_supportOf]
  rcases eq_or_ne (∑ p : G.Production R, mbar R p * (G.stepProdCharge x p)⁻¹) 0 with hS
      | hS
  · rw [hS, mul_zero, div_zero, div_zero]
  · have hnR : (G.n R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hkR : (G.maskDeg (G.supportMask mbar) R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp

/-! ### A fixed point at the boundary -/

/-- **A fixed point at the boundary forces the face productive.** At a nonnegative share-normalized
boundary point, a nonnegative fixed point of the boundary operator is one of the face's own
share-weighted system, where share-normalization restores the divergence criterion: the iteration
from zero is nondecreasing and caps at that fixed point, so it converges everywhere, which is
productivity of the face. -/
theorem productive_maskSub_of_fixedPointAtShares (hmbar : ∀ R p, 0 ≤ mbar R p)
    (hshare : G.IsShareNormalized mbar) {y : V → ℝ} (hy : ∀ S, 0 ≤ y S)
    (hyfix : ∀ R, G.PhiAtShares mbar y R = y R) :
    (G.maskSub (G.supportOf mbar hshare.isKeptSet_supportMask)).Productive := by
  have hA := hshare.isKeptSet_supportMask
  have hm' := G.faceMult_pos mbar hA
  have hshare' := G.isShareNormalized_faceMult mbar hmbar hshare
  have hyfix' : ∀ R,
      (G.maskSub (G.supportOf mbar hA)).PhiAtShares (G.faceMult mbar hA) y R = y R := by
    intro R
    rw [← congrFun (congrFun (G.PhiAtShares_eq_maskSub_PhiAtShares_faceMult mbar hA hmbar) y) R]
    exact hyfix R
  have hcond : ∀ R, ¬ (G.maskSub (G.supportOf mbar hA)).IsProductive R →
      ∑ p : (G.maskSub (G.supportOf mbar hA)).Production R, G.faceMult mbar hA R p
        ≤ ((G.maskSub (G.supportOf mbar hA)).n R : ℝ) := fun R _ =>
    le_of_eq (hshare' R)
  refine ((G.maskSub (G.supportOf mbar hA)).productive_iff_forall_exists_limAtShares
    (G.faceMult mbar hA) hm' hcond).mpr fun R => ?_
  refine ⟨⨆ k, (((G.maskSub (G.supportOf mbar hA)).PhiAtShares (G.faceMult mbar hA))^[k]
      (0 : V → ℝ)) R, ?_⟩
  refine tendsto_atTop_ciSup
    ((G.maskSub (G.supportOf mbar hA)).iterAtShares_monotone (G.faceMult mbar hA) hm' R)
    ⟨y R, ?_⟩
  rintro z ⟨k, rfl⟩
  exact (G.maskSub (G.supportOf mbar hA)).iterAtShares_le_postfixed (G.faceMult mbar hA) hm' hy
    (fun S => le_of_eq (hyfix' S)) k R

end Skeleton

end PricedGrammars

end ClosedFaces
