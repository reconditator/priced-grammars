/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CoreRuleSet
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Classical.Probability.GaltonWatson.SurvivalMaximumPrinciple
import PricedGrammars.Countable.CoreRuleSetLocalRates
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FinishingCertificates

/-!
# Finishing from a superharmonic function with finite sublevel sets

Let `V₀` be a finite set of rules of a productive countable skeleton with finitely many productions
at each rule, and `Q` a strictly positive law on it. If off `V₀` a positive finite function `W` with
finitely many rules in each sublevel set dominates its mean under `Q` over the references outside
`V₀`, then the blocks at `V₀` are proper from every rule, and `Q` finishes iff `ρ_loc ≤ 1` on `V₀`.
The productions may have any number of references: the proof compares the unfinished mass with `W`
by the maximum principle `GaltonWatson.eq_zero_or_exists_closed_of_superharmonic`.

## Main results

* `CountableSkeleton.rowMass_eq_one_of_superharmonic` — the row mass at `V₀` is one at every rule.
* `CountableSkeleton.isFinishing_iff_localRate_of_superharmonic` — the law finishes iff
  `ρ_loc ≤ 1` on `V₀`.

## Modeling decisions

* The mean over the references outside `V₀` is the taboo kernel of the mean matrix at `V₀` applied
  to `W`; nothing is asked of `W` on `V₀`.
* Finitely many productions at each rule are used to attain equalities production by production.

## Scope

* The existence of `W` is sufficient for proper blocks; that it is necessary is not claimed.

## Tags

finishing, superharmonic function, Lyapunov function, core rule set, local rate, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **Proper blocks from a superharmonic function**: productive skeleton with finitely many
productions at each rule, strictly positive law; `W` positive and finite off `V₀`, with finitely
many rules off `V₀` in each sublevel set, and mean over the references outside `V₀` at most its
value off `V₀`. Then the row mass at `V₀` is one at every rule. -/
theorem rowMass_eq_one_of_superharmonic (hfinP : G.HasFiniteProductions) (hG : G.Productive)
    {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (V₀ : Set V) {W : V → ℝ≥0∞}
    (hW0 : ∀ R ∉ V₀, W R ≠ 0) (hWT : ∀ R ∉ V₀, W R ≠ ⊤)
    (hfin : ∀ r : ℝ≥0∞, r ≠ ⊤ → {R | R ∉ V₀ ∧ W R ≤ r}.Finite)
    (hW : ∀ R ∉ V₀, ((G.meanMatrix Q.rows).taboo V₀ • W) R ≤ W R) (R : V) :
    G.rowMass Q.rows V₀ R = 1 := by
  classical
  have := fun R => @Fintype.ofFinite _ (hfinP R)
  set ρ := G.rowMass Q.rows V₀ with hρ
  have hρ1 : ∀ R, ρ R ≤ 1 := rowMass_le_one Q V₀
  have hρT : ∀ R, ρ R ≠ ⊤ := fun R => ne_top_of_le_ne_top ENNReal.one_ne_top (hρ1 R)
  have hQT : ∀ R p, Q.rows R p ≠ ⊤ := fun R p => (Q.productionLaw R).apply_ne_top p
  set x : V → ℝ := fun R => if R ∈ V₀ then 0 else 1 - (ρ R).toReal with hx
  have hx01 : ∀ R, 0 ≤ x R ∧ x R ≤ 1 := fun R => by
    simp only [hx]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨sub_nonneg.2 (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hρ1 R)),
        sub_le_self _ ENNReal.toReal_nonneg⟩
  have hw1 : ∀ R, ∑ p, (Q.rows R p).toReal = 1 := fun R => by
    rw [← ENNReal.toReal_sum fun p _ => hQT R p, ← tsum_fintype (L := .unconditional _),
      Q.tsum_rows, ENNReal.toReal_one]
  have hfix : ∀ R, ρ R =
      G.generatingMap Q.rows (fun T => if T ∈ V₀ then 1 else ρ T) R := fun R => by
    rw [hρ, rowMass_eq_extinctionVector, ← generatingMap_killedRegion_eq,
      generatingMap_extinctionVector]
  -- outside `V₀` it is enough that the unfinished mass vanishes
  suffices h : ∀ R ∈ V₀ᶜ, x R = 0 by
    refine rowMass_eq_one_of_forall Q V₀ fun p T _ hT => ?_
    have h1 := h T hT
    simp only [hx, if_neg hT] at h1
    exact (ENNReal.toReal_eq_one_iff _).1 (by linarith)
  have key := GaltonWatson.eq_zero_or_exists_closed_of_superharmonic (P := G.Production)
      (w := fun R p => (Q.rows R p).toReal) (c := fun R p => G.mult R p) (child := fun _ S => S)
      (x := x) (W := fun R => (W R).toReal) (A := V₀ᶜ)
      (fun R p => ENNReal.toReal_pos (hQ R p).ne' (hQT R p)) hw1 hx01
      (fun R hR => ENNReal.toReal_pos (hW0 R hR) (hWT R hR))
      (fun r => (hfin (ENNReal.ofReal r) ENNReal.ofReal_ne_top).subset fun R hR =>
        ⟨hR.1, (ENNReal.le_ofReal_iff_toReal_le (hWT R hR.1) (ENNReal.toReal_nonneg.trans hR.2)).2
          hR.2⟩)
      (fun R _ p S _ hS => if_pos (not_not.1 hS)) (fun R hR => ?_) (fun R hR => ?_)
  · rcases key with h | ⟨N, hNA, ⟨R₀, hR₀⟩, m, -, hN⟩
    · exact h
    · -- on a closed set every production would lead on for ever
      exfalso
      have h0 : (G.killedRegion V₀).extinctionVector Q.rows R₀ = 0 := by
        rw [extinctionVector_apply_eq_iSup, ENNReal.iSup_eq_zero]
        intro k
        induction k generalizing R₀ with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', generatingMap_apply, ENNReal.tsum_eq_zero]
          intro p
          obtain ⟨S, h1, h2, -⟩ := (hN R₀ hR₀).2 p
          have h3 : (G.killedRegion V₀).mult R₀ p S = 1 := by
            rw [killedRegion_mult_apply, if_neg (hNA h2), h1]
          rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (by rw [h3]; simp))
            (by rw [ih S h2, h3, pow_one]), mul_zero]
      exact (extinctionVector_pos (G := G.killedRegion V₀) (fun R p => (hQ R p).ne')
        ((hG R₀).killedRegion V₀)).ne' h0
  · -- the unfinished mass solves the survival recursion
    simp only [hx, if_neg (show R ∉ V₀ from hR)]
    have h1 := congrArg ENNReal.toReal (hfix R)
    have hs : ∀ S, (if S ∈ V₀ then 1 else ρ S) ≠ ⊤ := fun S => by
      split_ifs
      · exact ENNReal.one_ne_top
      · exact hρT S
    rw [generatingMap_apply, tsum_fintype] at h1
    simp only [Finsupp.prod] at h1
    rw [ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top (hQT R p)
      (ENNReal.prod_ne_top fun S _ => ENNReal.pow_ne_top (hs S))] at h1
    rw [h1]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
    refine le_of_eq (congrArg _ (Finset.sum_congr rfl fun p _ => ?_))
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun S _ => ?_
    rw [ENNReal.toReal_pow]
    congr 1
    split_ifs <;> simp
  · -- the mean of `W`
    have h1 := ENNReal.toReal_mono (hWT R hR) (hW R hR)
    refine le_trans (le_of_eq ?_) h1
    have h2 : ((G.meanMatrix Q.rows).taboo V₀ • W) R = ∑ p, Q.rows R p *
        ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * (if S ∈ V₀ᶜ then W S else 0) := by
      have e : ((G.meanMatrix Q.rows).taboo V₀ • W) =
          (G.meanMatrix Q.rows • fun S => if S ∈ V₀ᶜ then W S else 0) := by
        funext T
        rw [NonnegKernel.smul_apply, NonnegKernel.smul_apply]
        refine tsum_congr fun S => ?_
        by_cases hS : S ∈ V₀
        · rw [NonnegKernel.taboo_apply_of_mem _ hS, if_neg fun h : S ∈ V₀ᶜ => h hS,
            zero_mul, mul_zero]
        · rw [NonnegKernel.taboo_apply_of_notMem _ hS,
            if_pos (show S ∈ V₀ᶜ from hS)]
      rw [e, meanMatrix_smul_apply, tsum_fintype]
    have hT : ∀ S, (if S ∈ V₀ᶜ then W S else 0) ≠ ⊤ := fun S => by
      split_ifs with hS
      · exact hWT S hS
      · exact ENNReal.zero_ne_top
    rw [h2, ENNReal.toReal_sum fun p _ => ENNReal.mul_ne_top (hQT R p)
      (ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hT S))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun S _ =>
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hT S)]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    congr 1
    split_ifs <;> simp

/-- **Finishing from a superharmonic function off a finite set of rules**: on a productive skeleton
with finitely many productions at each rule, let `Q` be a strictly positive law, `V₀` finite and `W`
positive and finite off `V₀`, with finitely many rules off `V₀` in each sublevel set and mean under
`Q` over the references outside `V₀` at most its value off `V₀`. Then `Q` finishes iff `ρ_loc ≤ 1`
at every rule of `V₀`. -/
theorem isFinishing_iff_localRate_of_superharmonic (hfinP : G.HasFiniteProductions)
    (hG : G.Productive) {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (V₀ : Set V) [Finite V₀]
    {W : V → ℝ≥0∞} (hW0 : ∀ R ∉ V₀, W R ≠ 0) (hWT : ∀ R ∉ V₀, W R ≠ ⊤)
    (hfin : ∀ r : ℝ≥0∞, r ≠ ⊤ → {R | R ∉ V₀ ∧ W R ≤ r}.Finite)
    (hW : ∀ R ∉ V₀, ((G.meanMatrix Q.rows).taboo V₀ • W) R ≤ W R) :
    G.IsFinishing Q.rows ↔ ∀ R ∈ V₀, G.localRate Q.rows R ≤ 1 :=
  (isFinishing_iff_rowMass_and_localRate hG hQ V₀).trans
    (and_iff_right (rowMass_eq_one_of_superharmonic hfinP hG hQ V₀ hW0 hWT hfin hW))

end CountableSkeleton

end PricedGrammars
