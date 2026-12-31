/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.LawFamily
public import PricedGrammars.Countable.NamedLaw
public import PricedGrammars.Witness.CountableSolvedChargeContinuumWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.ExactDepthLimit
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# Without a charge floor a named law can have no exact read-off

On the pass/stop chain at the charge that fades along the passes, `c > 2`, take the law priced at
the greatest fixed point of the half shares. It is positive, it finishes, its expected size is
finite at every rule, and the charge is positive and at most one. No exact share profile prices it:
a share profile that did would price at the greatest fixed point, where the harmonic part is not
zero.

## Main results

* `CountableSkeleton.SolvedChargeContinuumWitness.expectedSize_pricingOutput_gfp_ne_top` — the
  expected size of the law is finite.
* `CountableSkeleton.SolvedChargeContinuumWitness.not_exists_exact_chart_eq_pricedLaw_gfp` — no
  exact share profile has it for priced law.
* `CountableSkeleton.SolvedChargeContinuumWitness.exists_chargedLfp_lawFamily_expectedCharge_ne` —
  some strictly positive law of finite expected charge has a read-off at its expected charge whose
  least fixed point is another vector.
* `CountableSkeleton.SolvedChargeContinuumWitness.namedLaw_gfp_not_priced_exactly` — the law as a
  named law: a positive charge at most one with no floor, a positive law of finite expected size at
  every rule, priced by no exact share profile.

## Modeling decisions

* The chain is `CountableSkeleton.SolvedChargeContinuumWitness.passChain 1` at `passCharge c` and
  `halfShares`; the greatest fixed point is that of the charged operator.

## Scope

* One chain. With a charge floor every such law has exactly one exact share profile:
  `CountableSkeleton.existsUnique_chart_eq_namedLaw_of_le`.

## Tags

witness, named law, chart, exact profile, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace SolvedChargeContinuumWitness

variable {c : ℝ≥0}

/-- **The law priced at the greatest fixed point has a finite expected size** at every rule. Here
`c ≠ 0`, the grammar is the pass/stop chain, the shares are the half shares and the charge is
`passCharge c`. -/
theorem expectedSize_pricingOutput_gfp_ne_top (hc : c ≠ 0) (n : ℕ) :
    (passChain 1).expectedSize ((passChain 1).pricingOutput (passCharge c) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp) n ≠ ⊤ := by
  have hg := isSolvedCharge_greatest (bs := 1) hc
  set x := ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp
  have h1 : ∀ k, 1 ≤ x k := fun k => by
    have := le_gfp hc one_ne_zero k
    norm_num at this
    exact this
  rw [chain_expectedSize_apply]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.tsum_geometric 2⁻¹ ▸
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt (ENNReal.inv_lt_one.mpr (by norm_num))).ne')
    (hg.ne_top n)) ?_
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun j => (le_mul_of_one_le_right' (h1 (n + j))).trans
    (prod_chainMean_mul_le x n j)

/-- **No exact share profile prices the law of the greatest fixed point**, for `c > 2`. Here the
grammar is the pass/stop chain, the shares are the half shares and the charge is `passCharge c`. -/
theorem not_exists_exact_chart_eq_pricedLaw_gfp (hc : 2 < c) :
    ¬ ∃ m, ((passChain 1).IsShareProfile m ∧ (passChain 1).IsExactProfile (passCharge c) m) ∧
      (passChain 1).chart (passCharge c) m = (passChain 1).pricingOutput (passCharge c) halfShares
        ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp := by
  rintro ⟨m, ⟨hm, hex⟩, hch⟩
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hg := isSolvedCharge_greatest (bs := 1) hc0
  set x := ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp with hx
  set y := (passChain 1).chargedLfp (passCharge c) m with hy
  have hP : (passChain 1).pricingOutput (passCharge c) m y =
      (passChain 1).pricingOutput (passCharge c) halfShares x := hch
  have hys : (passChain 1).IsSolvedCharge (passCharge c) m y :=
    isSolvedCharge_of_tsum_pricingOutput_eq_one (chargedPhiAtShares_chargedLfp _ _) fun n => by
      rw [hP]; exact hg.pricedLaw.tsum_rows n
  have hyx : y = x := by
    have h := hys.expectedCharge_add_harmonicPart hm.2
    rw [(hex : (passChain 1).harmonicPart (passCharge c) m y = 0), add_zero, hP,
      expectedCharge_pricingOutput hg] at h
    exact h.symm
  have hmh : m = halfShares := by
    have hγ : (passChain 1).IsPositiveCharge (passCharge c) := passCharge_pos hc0
    rw [← IsSolvedCharge.lawFamily_pricedLaw hγ hys, ← IsSolvedCharge.lawFamily_pricedLaw hγ hg]
    funext n p
    rw [lawFamily_apply, lawFamily_apply, hys.pricedLaw_productionLaw, hg.pricedLaw_productionLaw,
      hP, hyx]
  refine chargedLfp_ne_gfp (c := c) (bs := 1) (by exact_mod_cast hc) one_ne_zero ?_
  rw [← hx, ← hyx, hy, hmh]

/-- **Without a floor the read-off at the expected charge can have a least fixed point other than
that charge**: some strictly positive law of finite expected charge has a read-off at its expected
charge whose least fixed point is another vector. Here `c > 2`, the grammar is the pass/stop chain
and the charge is `passCharge c`. -/
theorem exists_chargedLfp_lawFamily_expectedCharge_ne (hc : 2 < c) :
    ∃ Q : (passChain 1).ProperLaw, IsPositiveLaw Q ∧
      (passChain 1).HasFiniteExpectedCharge (passCharge c) Q.rows ∧
      (passChain 1).chargedLfp (passCharge c) ((passChain 1).lawFamily (passCharge c) Q
        ((passChain 1).expectedCharge (passCharge c) Q.rows)) ≠
          (passChain 1).expectedCharge (passCharge c) Q.rows := by
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hg := isSolvedCharge_greatest (bs := 1) hc0
  have hexp := expectedCharge_pricingOutput hg
  have hγ : (passChain 1).IsPositiveCharge (passCharge c) := passCharge_pos hc0
  refine ⟨hg.pricedLaw, hg.isPositiveLaw_pricedLaw halfShares_pos_ne_top, fun n => ?_, ?_⟩
  · exact (congrFun hexp n).trans_ne (hg.ne_top n)
  · change (passChain 1).chargedLfp (passCharge c) ((passChain 1).lawFamily (passCharge c)
      hg.pricedLaw ((passChain 1).expectedCharge (passCharge c) ((passChain 1).pricingOutput
        (passCharge c) halfShares _))) ≠ (passChain 1).expectedCharge (passCharge c)
          ((passChain 1).pricingOutput (passCharge c) halfShares _)
    rw [hexp, IsSolvedCharge.lawFamily_pricedLaw hγ hg]
    exact chargedLfp_ne_gfp (c := c) (bs := 1) (by exact_mod_cast hc) one_ne_zero

/-- **A named law with no exact read-off**: at the positive charge `passCharge c ≤ 1`, which has no
floor, the law priced at the greatest fixed point is positive, has a finite expected size, is its
own named law, and is the priced law of no exact share profile. Here `c > 2`, the grammar is the
pass/stop chain and the shares are the half shares. -/
theorem namedLaw_gfp_not_priced_exactly (hc : 2 < c) :
    let ω := (passChain 1).pricingOutput (passCharge c) halfShares
      ((passChain 1).chargedPhiAtShares (passCharge c) halfShares).gfp
    (passChain 1).IsPositiveCharge (passCharge c) ∧ (∀ n b, passCharge c n b ≤ 1) ∧
      ¬ (passChain 1).HasChargeFloor (passCharge c) ∧ (∀ n b, ω n b ≠ 0) ∧
      (∀ n, ∑' τ : (passChain 1).Derivation n, (passChain 1).derivMass ω τ * τ.nodeCount ≠ ⊤) ∧
      ∃ (h0 : ∀ n, (passChain 1).extinctionVector ω n ≠ 0)
        (htop : ∀ n, (passChain 1).extinctionVector ω n ≠ ⊤),
        ((passChain 1).namedLaw ω h0 htop).rows = ω ∧
        ¬ ∃ m, ((passChain 1).IsShareProfile m ∧ (passChain 1).IsExactProfile (passCharge c) m) ∧
          (passChain 1).chart (passCharge c) m = ((passChain 1).namedLaw ω h0 htop).rows := by
  intro ω
  have hc0 : c ≠ 0 := (lt_trans (by norm_num) hc).ne'
  have hc1 : 1 < c := lt_trans (by norm_num) hc
  have hg := isSolvedCharge_greatest (bs := 1) hc0
  have hfin : (passChain 1).IsFinishing ω := isFinishing_pricingOutput_gfp hc0
  have hγ : (passChain 1).IsPositiveCharge (passCharge c) := passCharge_pos hc0
  have hrow : (passChain 1).extinctionDualRows ω = ω :=
    (extinctionDualRows_eq_rows_iff_isFinishing hg.pricedLaw).2 hfin
  refine ⟨hγ, fun n b => ?_, ?_, fun n b => ?_, fun n => ?_, fun n => ?_, fun n => ?_, hrow, ?_⟩
  · cases b
    · simp [passCharge]
    · simpa [passCharge] using pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hc1.le)
  · rintro ⟨a, ha, hle⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha (inv_lt_one_of_one_lt₀ hc1)
    exact absurd (hle n true) (not_le.2 (by simpa [passCharge] using hn))
  · exact (hg.isPositiveLaw_pricedLaw halfShares_pos_ne_top n b).ne'
  · refine ne_top_of_le_ne_top (expectedSize_pricingOutput_gfp_ne_top hc0 n) ?_
    have h := tsum_derivMass_mul_accumulatedCharge_le (passChain 1).unitCharge (Q := ω) hfin.le n
    simp only [Derivation.accumulatedCharge_unitCharge] at h
    exact h.trans_eq (congrFun (expectedCharge_unitCharge hg.pricedLaw) n)
  · rw [congrFun hfin n]; exact one_ne_zero
  · rw [congrFun hfin n]; exact ENNReal.one_ne_top
  · rw [namedLaw_rows, hrow]
    exact not_exists_exact_chart_eq_pricedLaw_gfp hc

end SolvedChargeContinuumWitness

end CountableSkeleton

end PricedGrammars
