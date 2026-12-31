/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Classical.Order.FixedPointCertificates
import PricedGrammars.Countable.NamedLaw

/-!
# Certificates for finishing on a countable skeleton

The finishing probabilities `q` of a law are the least fixed point of its tree system `T_Q` and the
supremum of the iterates `T_Q^n(0)(R) = Q_R(height ≤ n)`. This module reads the three kinds of
certificate of `PricedGrammars/Classical/Order/FixedPointCertificates.lean` on `q`: a Park
certificate for an upper bound (in particular for not finishing), one height for a strict lower
bound, a graded sequence for a non-strict one (in particular for finishing), and a height `N` with
`Q_R(height ≤ N) ≥ 1 − tol` for every tolerance as a complete certificate of finishing at a rule.
It also proves that a strictly positive law finishes with positive probability from every
productive rule.

## Main results

* `CountableSkeleton.extinctionVector_pos` — for a row function nonzero at every production,
  `q(R) > 0` at every productive rule; `CountableSkeleton.IsPositiveLaw.extinctionVector_pos` for a
  strictly positive law.
* `CountableSkeleton.extinctionVector_apply_le_iff_exists` — `q(R) ≤ a` iff some `s` with
  `T_Q(s) ≤ s` has `s(R) ≤ a`; no hypothesis.
* `CountableSkeleton.lt_extinctionVector_iff_exists_height` — `a < q(R)` iff
  `a < Q_R(height ≤ n)` for some `n`; no hypothesis.
* `CountableSkeleton.le_extinctionVector_iff_exists_graded` — `a ≤ q(R)` iff some graded sequence
  `g_0 = 0`, `g_{k+1} ≤ T_Q(g_k)` has `a ≤ sup_k g_k(R)`; no hypothesis.
* `CountableSkeleton.extinctionVector_eq_one_iff` — for a law, `q(R) = 1` iff for every
  tolerance `tol > 0` some height `N` has `Q_R(height ≤ N) ≥ 1 − tol`.

## Modeling decisions

* **Masses in `[0, ∞]`.** The law is any row function where no normalisation is needed; the
  height-truncated mass is `Σ_τ [height τ ≤ n] mass(τ)`, which is `T_Q^n(0)(R)`
  (`CountableSkeleton.tsum_ite_height_le_derivMass`).

## Scope

The certificates for the expected size, the expected charge, local extinction and local survival,
and the population (Lyapunov) certificates, are not stated here; the first two are the Park
certificates of `PricedGrammars.Countable.ParkCertificates`.

## Tags

countable skeleton, finishing probabilities, tree system, Park certificate, graded certificate,
height
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Finishing has positive probability from a productive rule**: under a row function nonzero
at every production, `q(R) > 0` at every productive rule. -/
theorem extinctionVector_pos {Q : ∀ R, G.Production R → ℝ≥0∞} (hQ : ∀ R p, Q R p ≠ 0) {R : V}
    (hR : G.IsProductive R) : 0 < G.extinctionVector Q R := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive hR
  rw [← tsum_derivMass]
  exact (pos_iff_ne_zero.mpr (derivMass_ne_zero hQ τ)).trans_le (ENNReal.le_tsum τ)

/-- **A strictly positive law finishes with positive probability** from every productive rule. -/
theorem IsPositiveLaw.extinctionVector_pos {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R : V}
    (hR : G.IsProductive R) : 0 < G.extinctionVector Q.rows R :=
  CountableSkeleton.extinctionVector_pos (fun S p => (hQ S p).ne') hR

/-- **Upper bounds on finishing have complete Park certificates**: `q(R) ≤ a` iff some `s` with
`T_Q(s) ≤ s` has `s(R) ≤ a`. -/
theorem extinctionVector_apply_le_iff_exists (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (a : ℝ≥0∞) :
    G.extinctionVector Q R ≤ a ↔ ∃ s, G.generatingMap Q s ≤ s ∧ s R ≤ a :=
  OrderHom.lfp_apply_le_iff_exists (G.generatingMap Q) R a

/-- **Strict lower bounds on finishing have finite certificates**: `a < q(R)` iff
`a < Q_R(height ≤ n)` for some `n`. -/
theorem lt_extinctionVector_iff_exists_height (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (a : ℝ≥0∞) :
    a < G.extinctionVector Q R ↔
      ∃ n, a < ∑' τ : G.Derivation R, if τ.height ≤ n then G.derivMass Q τ else 0 := by
  simp only [tsum_ite_height_le_derivMass]
  rw [extinctionVector_apply_eq_iSup, lt_iSup_iff]

/-- **Non-strict lower bounds on finishing have complete graded certificates**: `a ≤ q(R)` iff
some sequence with `g 0 = 0` and `g (k + 1) ≤ T_Q(g k)` has `a ≤ ⨆ k, g k R`. -/
theorem le_extinctionVector_iff_exists_graded (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (a : ℝ≥0∞) :
    a ≤ G.extinctionVector Q R ↔
      ∃ g : ℕ → V → ℝ≥0∞, g 0 = 0 ∧ (∀ k, g (k + 1) ≤ G.generatingMap Q (g k)) ∧
        a ≤ ⨆ k, g k R := by
  refine ⟨fun h => ⟨fun k => (G.generatingMap Q)^[k] 0, rfl, fun k => ?_, ?_⟩,
    fun ⟨_, h0, hstep, ha⟩ =>
      ha.trans (OrderHom.le_lfp_apply_of_graded (G.generatingMap Q) h0 hstep R)⟩
  · exact (Function.iterate_succ_apply' (G.generatingMap Q) k 0).le
  · rwa [← extinctionVector_apply_eq_iSup]

/-- **Finishing at a rule has complete height certificates**: for a law, `q(R) = 1` iff for every
tolerance `tol > 0` some height `N` has `Q_R(height ≤ N) ≥ 1 − tol`. -/
theorem extinctionVector_eq_one_iff (Q : G.ProperLaw) (R : V) :
    G.extinctionVector Q.rows R = 1 ↔
      ∀ tol : ℝ≥0∞, 0 < tol → ∃ N, 1 - tol ≤
        ∑' τ : G.Derivation R, if τ.height ≤ N then G.derivMass Q.rows τ else 0 := by
  simp only [tsum_ite_height_le_derivMass]
  constructor
  · intro h tol htol
    have hlt : 1 - tol < G.extinctionVector Q.rows R := by
      rw [h]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero htol.ne'
    rw [extinctionVector_apply_eq_iSup] at hlt
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt
    exact ⟨N, hN.le⟩
  · intro h
    refine le_antisymm (extinctionVector_le_one Q R) ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨N, hN⟩ := h ε (ENNReal.coe_pos.mpr hε)
    rw [← tsub_le_iff_right]
    exact hN.trans (iterate_generatingMap_zero_le Q.rows N R)

end CountableSkeleton

end PricedGrammars

end
