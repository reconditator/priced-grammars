/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.EscapeEquation
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# A test for exactness that solves nothing: the root-choice law

At shares `m` of share scale one at every rule, the *root-choice law* reads the shares themselves
as a law; its finishing probabilities `q^sp` are the least fixed point of the tree system
`T(s)(R) = Σ_p m_p Π_S s(S)^{c_p(S)}`. At every solved charge `x` (any fixed point of the charged
operator finite and positive at every rule, at any charge, with or without a floor), the spine at
`x` escapes no more often than the root-choice law survives: `esc(R) ≤ 1 − q^sp(R)`. So a finishing
root-choice law makes the shares exact at every solved charge, and finishing from a start
suffices on the rules the start reaches. The test reads the shares only, never `x`.

## Main results

All at a solved charge `x` (`IsSolvedCharge γ m x`), at every charge, on every countable
skeleton, at share scale one at every rule (`IsClosedShareProfile m`).

* `CountableSkeleton.IsSolvedCharge.meanMatrix_pow_smul_div_add_iterate_le_one` — the spine's
  survival after `n` steps, `(M_x^n x)(R)/x(R)`, plus the mass `T^n(0)(R)` of the root-choice
  law's derivations of height at most `n`, is at most one.
* `CountableSkeleton.IsSolvedCharge.escapeProbability_le_one_sub_extinctionVector` —
  `esc(R) ≤ 1 − q^sp(R)` at every rule.
* `CountableSkeleton.IsSolvedCharge.isExactAt_of_isFinishing` — if the root-choice law finishes
  (`q^sp ≡ 1`), the shares are exact at `x`.
* `CountableSkeleton.IsSolvedCharge.harmonicPart_eq_zero_of_reach` — at a share profile, if the
  root-choice law finishes from a start `s`, the harmonic part vanishes at every rule `s`
  reaches.

With no solved charge, on a skeleton whose productions reference at most one rule
(`RefsBoundedBy 1`), at shares of share scale one:
* `CountableSkeleton.extinctionVector_eq_one_of_tendsto_iSup_prod_terminalShare` — if from every
  rule the largest product `Π_{i<n}(1 − sp_term(R_i))` over the reference paths `R_0 … R_n` tends
  to zero, the root-choice law finishes (and the shares are then exact at every solved charge, by
  `CountableSkeleton.IsSolvedCharge.isExactAt_of_isFinishing`).

## Modeling decisions

* **The root-choice law's finishing probabilities are `extinctionVector m`.** At a share profile
  `sp` they are the finishing probabilities of `IsShareProfile.rootChoiceLaw` (whose rows are the
  shares, by `IsShareProfile.rootChoiceLaw_rows`); the statements read them from the shares
  directly, so they also cover shares with zero entries of share scale one.
* **The comparison is by induction on the iterates**, with no coupling space: the spine's
  survival after `n` steps and the tree system's iterate `T^n(0)` (the mass of derivations of
  height at most `n`) are compared through `1 − Π_S s(S)^{c_p(S)} ≥` every sub-convex combination
  of the `1 − s(S)` over the references of `p`.
* **Linear skeletons** are those with `RefsBoundedBy 1`: a production references at most one
  rule, once. A reference path of length `n` from `R` is `ρ : ℕ → V` with `ρ 0 = R` and
  `Refs (ρ i) (ρ (i+1))` for `i < n`.

## Scope

The test is sufficient, not necessary, for exactness
(`CountableSkeleton.ExactnessTestWitness.isExactProfile`,
`CountableSkeleton.ExactnessTestWitness.not_isFinishing`). Exactness is not uniqueness: without a
floor several exact solved charges may share one profile
(`CountableSkeleton.SolvedChargeContinuumWitness.isExactAt`,
`CountableSkeleton.SolvedChargeContinuumWitness.chargedLfp_ne_gfp`). The comparison at a finite core
rule set and the chain statements are not covered. Reaching from a start uses strictly positive
shares (`IsShareProfile`). On linear skeletons the strictness of the terminal-share test and its
incomparability with the test on branching skeletons are not formalised.

## Tags

countable skeleton, exact profile, root-choice law, finishing probabilities, escape probability,
spine, tree system
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {γ : ∀ R, G.Production R → ℝ≥0}
  {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞}

/-- At share scale one at every rule, the root-choice finishing probabilities are at most one. -/
theorem IsClosedShareProfile.extinctionVector_le_one (hm : G.IsClosedShareProfile m) (R : V) :
    G.extinctionVector m R ≤ 1 :=
  CountableSkeleton.extinctionVector_le_one (⟨hm.toPMF⟩ : G.ProperLaw) R

/-- **The spine survives no longer than the root-choice law's short derivations allow**: at a
solved charge of share scale one at every rule, for every `n` and rule `R`, the spine's survival
after `n` steps plus the root-choice law's mass of derivations of height at most `n` is at most
one: `(M_x^n x)(R)/x(R) + T^n(0)(R) ≤ 1`. -/
theorem IsSolvedCharge.meanMatrix_pow_smul_div_add_iterate_le_one (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (n : ℕ) (R : V) :
    (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R / x R +
      (G.generatingMap m)^[n] 0 R ≤ 1 := by
  set M := G.meanMatrix (G.pricingOutput γ m x)
  have ht1 : ∀ k S, (G.generatingMap m)^[k] 0 S ≤ 1 := fun k S =>
    (iterate_generatingMap_zero_le m k S).trans (hm.extinctionVector_le_one S)
  induction n generalizing R with
  | zero =>
    rw [pow_zero, one_smul, ENNReal.div_self (hx.pos R).ne' (hx.ne_top R),
      Function.iterate_zero_apply, Pi.zero_apply, add_zero]
  | succ n ih =>
    set u : V → ℝ≥0∞ := fun S => (M ^ n • x) S / x S
    set t := (G.generatingMap m)^[n] 0
    have hux : ∀ S, (M ^ n • x) S = u S * x S := fun S =>
      (ENNReal.div_mul_cancel (hx.pos S).ne' (hx.ne_top S)).symm
    -- the bound at one production
    have hprod : ∀ p : G.Production R,
        G.pricingOutput γ m x R p *
            (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (M ^ n • x) S) / x R +
          m R p * (G.mult R p).prod (fun S k => t S ^ k) ≤ m R p := by
      intro p
      by_cases hm0 : m R p = 0
      · simp [pricingOutput_apply, hm0]
      set B := ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (M ^ n • x) S
      have hγ0 := hx.prodCharge_ne_zero hm0
      have hγt := prodCharge_ne_top γ hx.ne_top p
      have hfirst : G.pricingOutput γ m x R p * B / x R = m R p * (B / G.prodCharge γ x p) := by
        rw [pricingOutput_apply]
        simp only [div_eq_mul_inv]
        calc m R p * x R * (G.prodCharge γ x p)⁻¹ * B * (x R)⁻¹
            = m R p * (B * (G.prodCharge γ x p)⁻¹) * (x R * (x R)⁻¹) := by ring
          _ = m R p * (B * (G.prodCharge γ x p)⁻¹) := by
            rw [ENNReal.mul_inv_cancel (hx.pos R).ne' (hx.ne_top R), mul_one]
      rw [hfirst, ← mul_add]
      refine mul_le_of_le_one_right' ?_
      rcases (G.mult R p).support.eq_empty_or_nonempty with hemp | hne
      · simp [B, Finsupp.prod, hemp]
      obtain ⟨S₀, hS₀, hmax⟩ := Finset.exists_max_image _ u hne
      have hB : B ≤ G.prodCharge γ x p * u S₀ := by
        calc B ≤ ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S * u S₀ := by
              refine Finset.sum_le_sum fun S hS => ?_
              rw [hux, mul_comm (u S), ← mul_assoc]
              exact mul_le_mul_right (hmax S hS) _
          _ = (∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * x S) * u S₀ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ G.prodCharge γ x p * u S₀ := mul_le_mul_left le_add_self _
      have hprodt : (G.mult R p).prod (fun S k => t S ^ k) ≤ t S₀ := by
        classical
        rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hS₀]
        refine (mul_le_of_le_one_right' (Finset.prod_le_one' fun S _ =>
          pow_le_one₀ zero_le (ht1 n S))).trans ?_
        exact pow_le_of_le_one zero_le (ht1 n S₀) (Finsupp.mem_support_iff.mp hS₀)
      calc B / G.prodCharge γ x p + (G.mult R p).prod (fun S k => t S ^ k)
          ≤ u S₀ + t S₀ := add_le_add (ENNReal.div_le_of_le_mul' hB) hprodt
        _ ≤ 1 := ih S₀
    rw [(NonnegKernel.pow_succ_smul M n x).2, meanMatrix_smul_apply, Function.iterate_succ_apply',
      generatingMap_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans (hm R).le
    simpa only [div_eq_mul_inv] using hprod p

/-- **The spine escapes no more often than the root-choice law survives**: at a solved charge of
share scale one at every rule, `esc(R) ≤ 1 − q^sp(R)` at every rule. -/
theorem IsSolvedCharge.escapeProbability_le_one_sub_extinctionVector
    (hx : G.IsSolvedCharge γ m x) (hm : G.IsClosedShareProfile m) (R : V) :
    G.escapeProbability γ m x R ≤ 1 - G.extinctionVector m R := by
  have hesc : ∀ n, G.escapeProbability γ m x R ≤
      (G.meanMatrix (G.pricingOutput γ m x) ^ n • x) R / x R := fun n => by
    rw [escapeProbability_apply, harmonicPart_apply]
    exact ENNReal.div_le_div_right (iInf_le _ n) _
  have hsum : G.escapeProbability γ m x R + G.extinctionVector m R ≤ 1 := by
    rw [extinctionVector_apply_eq_iSup, ENNReal.add_iSup]
    exact iSup_le fun n => (add_le_add (hesc n) le_rfl).trans
      (hx.meanMatrix_pow_smul_div_add_iterate_le_one hm n R)
  exact ENNReal.le_sub_of_add_le_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hm.extinctionVector_le_one R)) hsum

/-- **The test**: at a solved charge of share scale one at every rule, if the root-choice law
finishes from every rule (`q^sp ≡ 1`), the shares are exact at `x`. -/
theorem IsSolvedCharge.isExactAt_of_isFinishing (hx : G.IsSolvedCharge γ m x)
    (hm : G.IsClosedShareProfile m) (hq : G.IsFinishing m) : G.IsExactAt γ m x := by
  rw [isExactAt_iff]
  funext R
  rw [Pi.zero_apply, ← hx.escapeProbability_eq_zero_iff, ← nonpos_iff_eq_zero]
  have := hx.escapeProbability_le_one_sub_extinctionVector hm R
  rwa [show G.extinctionVector m R = 1 from congrFun hq R, tsub_self] at this

/-- **Finishing from the start suffices on its reach**: at a share profile and a solved charge,
if the root-choice law finishes from `s`, the harmonic part vanishes at every rule `s`
reaches. -/
theorem IsSolvedCharge.harmonicPart_eq_zero_of_reach (hx : G.IsSolvedCharge γ m x)
    (hsp : G.IsShareProfile m) {s : V} (hs : G.extinctionVector m s = 1) {R : V}
    (hR : G.Reach s R) : G.harmonicPart γ m x R = 0 := by
  have hq : G.extinctionVector m R = 1 := by
    induction hR with
    | refl => exact hs
    | tail _ hRS ih =>
      obtain ⟨p, hp⟩ := hRS
      exact extinctionVector_eq_one_of_mem_support hsp.rootChoiceLaw ih
        (p := p) (hsp.1 _ p).1.ne' (Finsupp.mem_support_iff.mpr hp)
  rw [← hx.escapeProbability_eq_zero_iff, ← nonpos_iff_eq_zero]
  have := hx.escapeProbability_le_one_sub_extinctionVector hsp.isClosedShareProfile R
  rwa [hq, tsub_self] at this

/-- On a skeleton with at most one reference per production, a production that is not terminal
references exactly one rule, once. -/
theorem mult_eq_single_of_refsBoundedBy_one (hlin : G.RefsBoundedBy 1) {R : V}
    (p : G.Production R) (hp : ¬ G.IsTerminal p) : ∃ S, G.mult R p = Finsupp.single S 1 := by
  classical
  obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.mpr hp
  have hdeg : ∑ T ∈ (G.mult R p).support, G.mult R p T ≤ 1 := hlin R p
  have hle : ∀ T ∈ (G.mult R p).support, G.mult R p T ≤ ∑ T ∈ (G.mult R p).support,
      G.mult R p T := fun T hT => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hT
  refine ⟨S, Finsupp.ext fun T => ?_⟩
  by_cases hTS : T = S
  · subst hTS
    rw [Finsupp.single_eq_same]
    exact le_antisymm ((hle T hS).trans hdeg) (Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hS))
  · rw [Finsupp.single_eq_of_ne hTS]
    by_contra hT
    have hT' : T ∈ (G.mult R p).support := Finsupp.mem_support_iff.mpr hT
    have h2 : G.mult R p T + G.mult R p S ≤ ∑ T ∈ (G.mult R p).support, G.mult R p T := by
      rw [← Finset.sum_pair hTS]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset hT' (Finset.singleton_subset_iff.mpr
        hS))
    have := Nat.one_le_iff_ne_zero.mpr hT
    have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hS)
    omega

/-- **On a linear skeleton the root-choice law survives no longer than the products allow**: at
shares of share scale one, for every `n` and rule `R`, the mass `T^n(0)(R)` of the root-choice
law's derivations of height at most `n`, plus the largest product `Π_{i<n}(1 − sp_term(R_i))`
over the reference paths `R_0 … R_n` from `R`, is at least one. -/
theorem one_le_iterate_add_iSup_prod_terminalShare {m : ∀ R, G.Production R → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hlin : G.RefsBoundedBy 1) (n : ℕ) (R : V) :
    1 ≤ (G.generatingMap m)^[n] 0 R + ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))),
        ∏ i ∈ Finset.range n, (1 - G.terminalShare m (ρ i)) := by
  classical
  induction n generalizing R with
  | zero =>
    refine le_add_left (le_iSup_of_le (fun _ => R) (le_iSup_of_le rfl
      (le_iSup_of_le (fun i hi => absurd hi (Nat.not_lt_zero i)) ?_)))
    simp
  | succ n ih =>
    set t := (G.generatingMap m)^[n] 0
    set W : V → ℝ≥0∞ := fun S => ⨆ (ρ : ℕ → V) (_ : ρ 0 = S)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))), ∏ i ∈ Finset.range n, (1 - G.terminalShare m (ρ i))
    set w := ⨆ S, ⨆ (_ : G.Refs R S), W S
    -- the terminal share and the rest
    set f : G.Production R → ℝ≥0∞ := fun p => if G.IsTerminal p then m R p else 0
    set g : G.Production R → ℝ≥0∞ := fun p => if G.IsTerminal p then 0 else m R p
    have hfg : ∀ p, m R p = f p + g p := fun p => by
      by_cases hp : G.IsTerminal p <;> simp [f, g, hp]
    have hterm : G.terminalShare m R = ∑' p, f p := by
      rw [terminalShare]
      refine (tsum_subtype {p : G.Production R | G.IsTerminal p} (m R)).trans
        (tsum_congr fun p => ?_)
      by_cases hp : G.IsTerminal p <;> simp [f, hp, Set.indicator]
    have hsplit : ∑' p, g p = 1 - G.terminalShare m R := by
      have h1 : ∑' p, f p + ∑' p, g p = 1 := by
        rw [← ENNReal.tsum_add, ← hm R, shareScale_apply]
        exact tsum_congr fun p => (hfg p).symm
      rw [hterm]
      exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
        (h1 ▸ le_self_add)) (by rw [add_comm]; exact h1)
    -- each production
    have hp : ∀ p, m R p ≤ m R p * (G.mult R p).prod (fun S k => t S ^ k) + g p * w := by
      intro p
      by_cases hpt : G.IsTerminal p
      · simp [show G.mult R p = 0 from hpt]
      obtain ⟨S, hS⟩ := mult_eq_single_of_refsBoundedBy_one hlin p hpt
      have hRS : G.Refs R S := ⟨p, by rw [hS]; simp⟩
      have hWS : W S ≤ w := le_iSup₂_of_le (f := fun S (_ : G.Refs R S) => W S) S hRS le_rfl
      simp only [g, hpt, if_false, hS]
      rw [Finsupp.prod_single_index (by simp), pow_one]
      calc m R p = m R p * 1 := (mul_one _).symm
        _ ≤ m R p * (t S + W S) := mul_le_mul_right (ih S) _
        _ ≤ m R p * (t S + w) := by gcongr
        _ = m R p * t S + m R p * w := mul_add _ _ _
    have hW : (1 - G.terminalShare m R) * w ≤ ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
        (_ : ∀ i < n + 1, G.Refs (ρ i) (ρ (i + 1))),
          ∏ i ∈ Finset.range (n + 1), (1 - G.terminalShare m (ρ i)) := by
      simp only [w, W, ENNReal.mul_iSup]
      refine iSup_le fun S => iSup_le fun hRS => iSup_le fun σ => iSup_le fun hσ0 =>
        iSup_le fun hσ => ?_
      let ρ : ℕ → V := fun i => Nat.casesOn i R σ
      refine le_iSup_of_le ρ (le_iSup_of_le rfl (le_iSup_of_le ?_ ?_))
      · intro i hi
        rcases i with _ | i
        · change G.Refs R (σ 0)
          rw [hσ0]
          exact hRS
        · exact hσ i (by omega)
      · rw [Finset.prod_range_succ']
        rw [mul_comm]
        rfl
    calc (1 : ℝ≥0∞) = ∑' p, m R p := (hm R).symm
      _ ≤ ∑' p, (m R p * (G.mult R p).prod (fun S k => t S ^ k) + g p * w) :=
          ENNReal.tsum_le_tsum hp
      _ = (G.generatingMap m)^[n + 1] 0 R + (1 - G.terminalShare m R) * w := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, hsplit, Function.iterate_succ_apply',
            generatingMap_apply]
      _ ≤ _ := add_le_add le_rfl hW

/-- **The terminal-share condition gives finishing on linear skeletons**: on a skeleton whose
productions reference at most one rule, at shares of share scale one at every rule, if from every
rule the largest product `Π_{i<n}(1 − sp_term(R_i))` over the reference paths `R_0 … R_n` from it
tends to zero, the root-choice law of the shares finishes from every rule. -/
theorem extinctionVector_eq_one_of_tendsto_iSup_prod_terminalShare
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsClosedShareProfile m) (hlin : G.RefsBoundedBy 1)
    (hunif : ∀ R, Tendsto (fun n => ⨆ (ρ : ℕ → V) (_ : ρ 0 = R)
      (_ : ∀ i < n, G.Refs (ρ i) (ρ (i + 1))),
        ∏ i ∈ Finset.range n, (1 - G.terminalShare m (ρ i))) atTop (𝓝 0)) :
    G.IsFinishing m := by
  funext R
  refine le_antisymm (hm.extinctionVector_le_one R) ?_
  have hlim := (hunif R).const_add (G.extinctionVector m R)
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  exact (one_le_iterate_add_iSup_prod_terminalShare hm hlin n R).trans
    (add_le_add (iterate_generatingMap_zero_le m n R) le_rfl)

end CountableSkeleton

end PricedGrammars

end
