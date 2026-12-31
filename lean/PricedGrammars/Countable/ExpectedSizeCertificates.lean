/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import PricedGrammars.Classical.Order.FixedPointCertificates

/-!
# Certificates for the expected size and the expected charge of a law

The expected size `Σ_k M_Q^k 𝟙` and the expected charge `Γ̄^γ_Q = Σ_k M_Q^k d^γ_Q` of a row
function `Q` are least fixed points of the affine maps `y ↦ 𝟙 + M_Q y` and `y ↦ d^γ_Q + M_Q y`.
A lower bound on either is certified by a graded sequence `g_0 = 0`, `g_{k+1} ≤ 𝟙 + M_Q g_k`
(respectively `≤ d^γ_Q + M_Q g_k`): such a sequence stays below the least fixed point, and the
iterates from `0` are one reaching it. In particular the expected size is infinite at a rule — the
law does not have finite expected size (¬FS) — exactly when some graded sequence is unbounded
there. An upper bound on the expected charge at a rule is certified by one vector: `Γ̄^γ_Q(R) ≤ a`
exactly when some `g` with `d^γ_Q + M_Q g ≤ g` has `g(R) ≤ a`.

## Main results

* `CountableSkeleton.le_expectedSize_iff_exists_graded`,
  `CountableSkeleton.expectedSize_eq_top_iff_exists_graded`,
  `CountableSkeleton.not_hasFiniteExpectedSize_iff_exists_graded` — graded certificates for lower
  bounds on the expected size, for its being infinite at a rule, and for ¬FS; no hypothesis.
* `CountableSkeleton.le_expectedCharge_iff_exists_graded`,
  `CountableSkeleton.expectedCharge_eq_top_iff_exists_graded` — graded certificates for lower
  bounds on the expected charge and for its being infinite at a rule, at any charge; no hypothesis.
* `CountableSkeleton.expectedCharge_apply_le_iff_exists` — certificates for upper bounds on the
  expected charge, at any charge; no hypothesis.

## Modeling decisions

* **Any row function.** The statements hold for every row function `Q` in `[0, ∞]`, a law's rows
  included; the graded sequences live in `[0, ∞]^V`.
* **Through the Classical certificate.** Soundness is `OrderHom.le_lfp_apply_of_graded` for the
  affine map `NonnegKernel.affineOrderHom`, whose least fixed point is the potential
  (`NonnegKernel.lfp_affineOrderHom`); completeness reads the potential as the supremum of the
  iterates from `0` (`NonnegKernel.potential_eq_iSup_iterate`).
* **Upper bounds.** The expected charge lies below every `g` with `d^γ_Q + M_Q g ≤ g`
  (`CountableSkeleton.expectedCharge_le_of_le`) and is one itself
  (`CountableSkeleton.expectedCharge_eq`).

## Scope

The vector that certifies an upper bound at a rule takes its values in `[0, ∞]` and may be `0` or
`∞` at the other rules; vectors finite and positive at every rule (Park certificates,
`CountableSkeleton.IsParkCertificate`) are not treated here. Nothing about rule-local reading of a
certificate is stated here.

## Tags

countable skeleton, expected size, expected charge, graded certificate, supersolution, least fixed
point
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Graded certificates for the potential of the mean matrix**: for any source `d`,
`a ≤ (Σ_k M_Q^k d)(R)` iff some sequence with `g 0 = 0` and `g (k + 1) ≤ d + M_Q g k` has
`a ≤ ⨆ k, g k R`. -/
theorem le_potential_meanMatrix_apply_iff_exists_graded (Q : ∀ R, G.Production R → ℝ≥0∞)
    (d : V → ℝ≥0∞) (R : V) (a : ℝ≥0∞) :
    a ≤ (G.meanMatrix Q).potential d R ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ d + G.meanMatrix Q • g k) ∧
        a ≤ ⨆ k, g k R := by
  set F := (G.meanMatrix Q).affineOrderHom d
  refine ⟨fun h => ⟨fun k => F^[k] 0, rfl, fun k => ?_, ?_⟩, fun ⟨g, h0, hstep, ha⟩ => ?_⟩
  · exact (Function.iterate_succ_apply' F k 0).le
  · rwa [NonnegKernel.potential_eq_iSup_iterate, iSup_apply] at h
  · rw [← NonnegKernel.lfp_affineOrderHom]
    exact ha.trans (OrderHom.le_lfp_apply_of_graded F h0 hstep R)

/-- **Graded certificates for the expected size**: `a ≤ (Σ_k M_Q^k 𝟙)(R)` iff some sequence with
`g 0 = 0` and `g (k + 1) ≤ 𝟙 + M_Q g k` has `a ≤ ⨆ k, g k R`. -/
theorem le_expectedSize_iff_exists_graded (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (a : ℝ≥0∞) :
    a ≤ G.expectedSize Q R ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ 1 + G.meanMatrix Q • g k) ∧
        a ≤ ⨆ k, g k R :=
  le_potential_meanMatrix_apply_iff_exists_graded Q 1 R a

/-- **An infinite expected size at a rule has a graded certificate**: `(Σ_k M_Q^k 𝟙)(R) = ∞` iff
some sequence with `g 0 = 0` and `g (k + 1) ≤ 𝟙 + M_Q g k` is unbounded at `R`. -/
theorem expectedSize_eq_top_iff_exists_graded (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.expectedSize Q R = ⊤ ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ 1 + G.meanMatrix Q • g k) ∧
        ⨆ k, g k R = ⊤ := by
  simp_rw [← top_le_iff]
  exact le_expectedSize_iff_exists_graded Q R ⊤

/-- **¬FS has a graded certificate**: the expected size fails to be finite iff at some rule some
sequence with `g 0 = 0` and `g (k + 1) ≤ 𝟙 + M_Q g k` is unbounded. -/
theorem not_hasFiniteExpectedSize_iff_exists_graded (Q : ∀ R, G.Production R → ℝ≥0∞) :
    ¬ G.HasFiniteExpectedSize Q ↔
      ∃ R, ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ 1 + G.meanMatrix Q • g k) ∧
        ⨆ k, g k R = ⊤ := by
  simp only [HasFiniteExpectedSize, not_forall, not_not, expectedSize_eq_top_iff_exists_graded]

/-- **Graded certificates for the expected charge**: `a ≤ Γ̄^γ_Q(R)` iff some sequence with
`g 0 = 0` and `g (k + 1) ≤ d^γ_Q + M_Q g k` has `a ≤ ⨆ k, g k R`. -/
theorem le_expectedCharge_iff_exists_graded (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (a : ℝ≥0∞) :
    a ≤ G.expectedCharge γ Q R ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ G.chargePerNode γ Q + G.meanMatrix Q • g k) ∧ a ≤ ⨆ k, g k R :=
  le_potential_meanMatrix_apply_iff_exists_graded Q _ R a

/-- **Certificates for upper bounds on the expected charge**: `Γ̄^γ_Q(R) ≤ a` iff some `g` with
`d^γ_Q + M_Q g ≤ g` has `g R ≤ a`. -/
theorem expectedCharge_apply_le_iff_exists (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (a : ℝ≥0∞) :
    G.expectedCharge γ Q R ≤ a ↔
      ∃ g : V → ℝ≥0∞, G.chargePerNode γ Q + G.meanMatrix Q • g ≤ g ∧ g R ≤ a :=
  ⟨fun h => ⟨G.expectedCharge γ Q, (expectedCharge_eq γ Q).symm.le, h⟩,
    fun ⟨_, hg, ha⟩ => (expectedCharge_le_of_le hg R).trans ha⟩

/-- **An infinite expected charge at a rule has a graded certificate**: `Γ̄^γ_Q(R) = ∞` iff some
sequence with `g 0 = 0` and `g (k + 1) ≤ d^γ_Q + M_Q g k` is unbounded at `R`. -/
theorem expectedCharge_eq_top_iff_exists_graded (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.expectedCharge γ Q R = ⊤ ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧
        (∀ k, g (k + 1) ≤ G.chargePerNode γ Q + G.meanMatrix Q • g k) ∧ ⨆ k, g k R = ⊤ := by
  simp_rw [← top_le_iff]
  exact le_expectedCharge_iff_exists_graded γ Q R ⊤

end CountableSkeleton

end PricedGrammars

end
