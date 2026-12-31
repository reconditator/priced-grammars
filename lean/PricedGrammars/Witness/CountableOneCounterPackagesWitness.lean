/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ReadOff
public import PricedGrammars.Witness.CountableOneCounterFinishingWitness
public import PricedGrammars.Witness.CountableOneCounterWitness

/-!
# One-counter witnesses: an unproductive boundary, the climb's share series, the up-drift class

Three witness facts on one-counter patterns with one rule per level and boundary `n_∂ = 1`.

* **The self-loop boundary** `R_0 → ⟨R_0⟩`, `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 1`). Every interior rule has
  a terminal production, but `R_0` is not productive: at every share profile and every positive
  charge the expected charge `Γ̄(R_0)` is infinite, so the pricing is not bounded. The productivity
  hypothesis of `OneCounterPattern.oneCounter_pricing_of_interior_terminal` cannot be dropped.
* **The doubling climb** `OneCounterPattern.OneCounterWitness.climb`: at every share profile its
  share series is `shr(𝔷) = 1/(2𝔷)`.
* **The up-drift law** `OneCounterPattern.OneCounterFinishingWitness.upDriftLaw` on the killed walk:
  productive skeleton, strictly positive, law-homogeneous, irreducible mean matrix, degenerate
  interior; and `√21/5 < 1`.

## Main definitions

* `OneCounterPattern.OneCounterWitness.selfLoopBoundary` — the self-loop boundary pattern.

## Main results

* `OneCounterPattern.OneCounterWitness.selfLoopBoundary_witness` — an interior terminal
  production, not productive, and `Γ̄(R_0) = ∞` with no bounded pricing at every share profile and
  positive charge.
* `OneCounterPattern.OneCounterWitness.climb_shareHarmonic` — `shr(𝔷) = 1/(2𝔷)` on the climb.
* `OneCounterPattern.OneCounterFinishingWitness.upDriftLaw_class` — the up-drift law's class facts.

## Modeling decisions

* In the self-loop boundary the interior production `true` is `⟨R_{n+1}⟩`, `false` is `a`. At
  `𝔷 = 0` the climb's identity reads `0 = 0` (real division by zero).

## Scope

* Witnesses only, at the stated patterns and laws.

## Tags

witness, one-counter pattern, productive, bounded pricing, share series
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace OneCounterPattern

namespace OneCounterWitness

open CountableSkeleton

/-- **The self-loop boundary** `R_0 → ⟨R_0⟩`, `R_n → a | ⟨R_{n+1}⟩` (`n ≥ 1`): boundary `1`, one
rule per level; interior production `true` is `⟨R_{n+1}⟩`, `false` is `a`. -/
abbrev selfLoopBoundary : OneCounterPattern.{0} Unit where
  nBd := 1
  one_le_nBd := le_rfl
  BoundaryProduction _ _ := Unit
  InteriorProduction _ := Bool
  boundaryFinite _ _ := inferInstance
  boundaryNonempty _ _ _ := inferInstance
  interiorFintype _ := inferInstance
  interiorNonempty _ := inferInstance
  boundaryMult _ _ _ := Finsupp.single (0, ()) 1
  interiorMult _ b := if b then Finsupp.single (1, ()) 1 else 0
  neg_nBd_le_shift _ b y hy := by
    cases b
    · simp at hy
    · simp only [if_true, Finsupp.single_apply_ne_zero] at hy
      rw [hy.1]
      norm_num

/-- The one production `⟨R_0⟩` of `R_0` in the self-loop boundary pattern. -/
theorem selfLoopBoundary_production_zero (p : (oneCounter selfLoopBoundary).Production (0, ())) :
    p = ⟨Sum.inl (), by simp⟩ := by
  obtain ⟨_ | b, h⟩ := p
  · rfl
  · simp at h

/-- **An unproductive boundary breaks the bounded pricing**: the self-loop boundary has an interior
terminal production and is not productive, and at every positive charge and share profile
`Γ̄(R_0) = ∞`, so the profile is not of bounded charge. -/
theorem selfLoopBoundary_witness :
    (∃ e : selfLoopBoundary.InteriorProduction (), selfLoopBoundary.interiorMult () e = 0) ∧
      ¬ (oneCounter selfLoopBoundary).Productive ∧
      ∀ (γ : ∀ R, (oneCounter selfLoopBoundary).Production R → ℝ≥0)
        (sp : ∀ R, (oneCounter selfLoopBoundary).Production R → ℝ≥0∞),
        (oneCounter selfLoopBoundary).IsPositiveCharge γ →
          (oneCounter selfLoopBoundary).IsShareProfile sp →
          (oneCounter selfLoopBoundary).chargedLfp γ sp (0, ()) = ⊤ ∧
            sp ∉ (oneCounter selfLoopBoundary).boundedChargeProfiles γ := by
  set b₀ : (oneCounter selfLoopBoundary).Production (0, ()) := ⟨Sum.inl (), by simp⟩
  have hbody : (oneCounter selfLoopBoundary).mult (0, ()) b₀ = Finsupp.single (0, ()) 1 := rfl
  have htop : ∀ (γ : ∀ R, (oneCounter selfLoopBoundary).Production R → ℝ≥0)
      (sp : ∀ R, (oneCounter selfLoopBoundary).Production R → ℝ≥0∞),
      (oneCounter selfLoopBoundary).IsPositiveCharge γ →
        (oneCounter selfLoopBoundary).IsShareProfile sp →
        (oneCounter selfLoopBoundary).chargedLfp γ sp (0, ()) = ⊤ := by
    intro γ sp hγ hsp
    set x := (oneCounter selfLoopBoundary).chargedLfp γ sp
    have hfix := congrFun (OrderHom.map_lfp ((oneCounter selfLoopBoundary).chargedPhiAtShares γ sp))
      (0, ())
    have hsum : ∀ g : (oneCounter selfLoopBoundary).Production (0, ()) → ℝ≥0∞,
        ∑' p, g p = g b₀ :=
      fun g => tsum_eq_single b₀ fun p hp => (hp (selfLoopBoundary_production_zero p)).elim
    have hs : sp (0, ()) b₀ = 1 := by
      have := hsp.2 (0, ())
      rwa [shareScale, hsum] at this
    rw [chargedPhiAtShares_apply, hsum, hs, prodCharge, hbody] at hfix
    simp only [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, Nat.cast_one, one_mul, one_div, inv_inv] at hfix
    change (γ (0, ()) b₀ : ℝ≥0∞) + x (0, ()) = x (0, ()) at hfix
    by_contra hx
    have h0 : (γ (0, ()) b₀ : ℝ≥0∞) = 0 := by
      rw [← (ENNReal.add_left_inj hx).mp (hfix.trans (zero_add _).symm)]
    exact (hγ (0, ()) b₀).ne' (by exact_mod_cast h0)
  refine ⟨⟨false, rfl⟩, fun hG => ?_, fun γ sp hγ hsp => ⟨htop γ sp hγ hsp, fun hb => ?_⟩⟩
  · have key : ∀ R, (oneCounter selfLoopBoundary).IsProductive R → R ≠ (0, ()) := by
      intro R h
      induction h with
      | @step R p _ ih =>
        rintro rfl
        rw [selfLoopBoundary_production_zero p] at ih
        exact ih (0, ()) (by rw [hbody]; simp) rfl
    exact key _ (hG (0, ())) rfl
  · have := hb.2
    rw [← top_le_iff.mp (htop γ sp hγ hsp ▸
      le_iSup (fun R => (oneCounter selfLoopBoundary).chargedLfp γ sp R) (0, ()))] at this
    exact lt_irrefl _ this

/-- **The share series of the doubling climb**: at every share profile, `shr(𝔷) = 1/(2𝔷)`. -/
theorem climb_shareHarmonic {sp : ∀ R, (oneCounter climb).Production R → ℝ≥0∞}
    (hsp : (oneCounter climb).IsShareProfile sp) (z : ℝ) :
    climb.shareHarmonic sp () z = 1 / (2 * z) := by
  have hone : climb.interiorRow sp () () = 1 := by
    have := hsp.2 (climb.nBd, ())
    rw [shareScale, tsum_eq_single (climb.interiorProd le_rfl ())] at this
    · exact this
    · rintro ⟨_ | _, h⟩ hp
      · simp at h
      · exact (hp rfl).elim
  have hshp : climb.shiftPolynomial (φ := ()) () z = 2 * z := by
    simp [shiftPolynomial]
  rw [shareHarmonic, Fintype.sum_unique, hshp, hone, ENNReal.toReal_one]

end OneCounterWitness

namespace OneCounterFinishingWitness

open CountableSkeleton OneCounterWalkWitness

/-- **The up-drift law is in the class of the finishing criterion**: the skeleton is productive, the
law is strictly positive and law-homogeneous with an irreducible mean matrix, the interior is
degenerate, and `√21/5 < 1`. -/
theorem upDriftLaw_class :
    (oneCounter killedWalkPattern).Productive ∧ IsPositiveLaw upDriftLaw ∧
      killedWalkPattern.IsLawHomogeneous upDriftLaw ∧
      ((oneCounter killedWalkPattern).meanMatrix upDriftLaw.rows).IsIrreducible ∧
      killedWalkPattern.IsDegenerateInterior ∧ √21 / 5 < 1 :=
  ⟨productive_killedWalkPattern, isPositiveLaw_walkLaw_half seven_tenths_pos seven_tenths_lt_one,
    isLawHomogeneous_pmLaw, isIrreducible_walkLaw_half seven_tenths_pos seven_tenths_lt_one,
    isDegenerateInterior_pm, sqrt_twentyOne_div_five_lt_one⟩

end OneCounterFinishingWitness

end OneCounterPattern

end PricedGrammars
