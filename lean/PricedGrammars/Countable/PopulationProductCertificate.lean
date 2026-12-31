/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
public import PricedGrammars.Countable.PopulationCertificate
import PricedGrammars.Classical.NonnegKernel.ScaledRadius
import PricedGrammars.Classical.Order.MonomialBounds
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.CountableTypeSurvival
import PricedGrammars.Countable.DerivationLaw

/-!
# Product certificates force a spectral radius below one

A *product certificate* of a law is a vector `s` on the rules whose product form
`pop ↦ Π_R s(R)^{pop(R)}` is a population Lyapunov certificate
(`CountableSkeleton.IsProductCertificate`). On finitely many rules, at a law where every rule can
finish, a product certificate forces the spectral radius of the mean matrix below one. Hence
product forms exist at no finite law with spectral radius one at which every rule can finish,
although such a law can finish: the law `(1/2, 1/2)` on `R → a | ⟨R⟩⟨R⟩` finishes, has spectral
radius one and no product certificate
(`CountableSkeleton.CriticalBinaryWitness.isFinishing_and_not_isProductCertificate`), so product
forms are incomplete certificates for finishing.

The route: a certificate has `s > 𝟙` and `T_Q(s) ≤ s`; with `d = s − 𝟙`, Bernoulli's inequality
`Π_S (1 + d_S)^{b_S} ≥ 1 + ⟨b, d⟩` (`Finsupp.one_add_tsum_mul_le_prod_pow`; strict at productions
with at least two references) gives `M_Q d ≤ d`. A left Perron vector `u` at a spectral radius at
least one then forces equality on the support `C` of `u`: there every production of positive
probability has exactly one reference, inside `C`, so `C` never finishes.

## Main results

* `CountableSkeleton.IsProductCertificate.realRadius_lt_one` — finitely many rules, a law with
  `q > 0` at every rule, a product certificate: `ρ(M_Q) < 1`.
* `CountableSkeleton.not_isProductCertificate_of_realRadius_eq_one` — the same hypotheses on the
  law and `ρ(M_Q) = 1`: no product certificate.

## Modeling decisions

* `ρ(M_Q)` is `Matrix.realRadius` of `NonnegKernel.toMatrix (meanMatrix Q.rows)`, on a finite rule
  type with decidable equality; the entries of `M_Q` take values in `[0, ∞]`, and at a product
  certificate the proof shows them finite.
* "Every rule can finish" is `q(R) > 0` at every rule.

## Scope

* The hypothesis "every rule can finish" cannot be dropped: the loop `R → ⟨R⟩ | a` at `(1, 0)` has
  `q = 0`, spectral radius one and the product certificate `2^{pop(R)}`
  (`CountableSkeleton.PopulationLoopWitness.extinctionVector_loopLaw`,
  `CountableSkeleton.PopulationLoopWitness.realRadius_loopLaw`,
  `CountableSkeleton.PopulationLoopWitness.isProductCertificate_loopLaw`).
* Only one direction is proved: nothing is stated on the existence of a product certificate at
  `ρ(M_Q) < 1`.
* Finitely many rules are assumed; on countably many rules no statement is made here.

## Tags

countable skeleton, population, product form, Lyapunov function, spectral radius, Perron vector
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- A row of `M_Q d` plus one, as the sum over the productions of `1 + ⟨mult, d⟩`. -/
private theorem one_add_meanMatrix_smul_apply_eq_tsum (Q : G.ProperLaw)
    (d : V → ℝ≥0∞) (R : V) :
    1 + (G.meanMatrix Q.rows • d) R =
      ∑' p, Q.rows R p * (1 + ∑' S, (G.mult R p S : ℝ≥0∞) * d S) := by
  simp only [mul_add, mul_one, ENNReal.tsum_add, Q.tsum_rows, NonnegKernel.smul_apply,
    meanMatrix_apply]
  congr 1
  exact ENNReal.tsum_tsum_mul_assoc _ _ _

/-- **The excess of a product certificate over `𝟙`**: a product certificate
is `s = 1 + d` with `0 < d < ∞` and `1 + M_Q d ≤ T_Q(s) ≤ s`, so `M_Q d ≤ d`. -/
private theorem IsProductCertificate.exists_eq_one_add {Q : G.ProperLaw}
    {s : V → ℝ≥0∞} (hs : G.IsProductCertificate Q.rows s) :
    ∃ d : V → ℝ≥0∞, (∀ R, 0 < d R) ∧ (∀ R, d R ≠ ⊤) ∧ (s = fun R => 1 + d R) ∧
      (∀ R, 1 + (G.meanMatrix Q.rows • d) R ≤ G.generatingMap Q.rows s R) ∧
      (∀ R, G.generatingMap Q.rows s R ≤ s R) ∧ ∀ R, (G.meanMatrix Q.rows • d) R ≤ d R := by
  classical
  set M := G.meanMatrix Q.rows with hMdef
  set T := G.generatingMap Q.rows with hTdef
  -- the certificate at one-rule populations
  have hsingle : ∀ (R : V) (t : V → ℝ≥0∞),
      ((Finsupp.single R 1 : V →₀ ℕ).prod fun S k => t S ^ k) = t R := fun R t => by
    rw [Finsupp.prod_single_index (by simp), pow_one]
  have hs_top : ∀ R, s R ≠ ⊤ := fun R => by
    simpa [hsingle] using hs.ne_top (Finsupp.single R 1)
  have hTs : ∀ R, T s R ≤ s R := fun R => by
    have h := hs.step_le (Finsupp.single R 1) (Finsupp.single_ne_zero.2 one_ne_zero)
    rwa [NonnegKernel.smul_apply, tsum_populationStep_mul_prod_pow, hsingle, hsingle] at h
  have hs_one : ∀ R, 1 < s R := by
    intro R
    by_contra hle
    push Not at hle
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Finsupp.single R n)
      (Finsupp.single_injective R) (fun n => ?_) (hs.finite_sublevel 1 ENNReal.one_ne_top)
    simp only [Set.mem_ofPred_eq]
    rw [Finsupp.prod_single_index (by simp)]
    exact pow_le_one₀ zero_le hle
  set d : V → ℝ≥0∞ := fun R => s R - 1 with hddef
  have hd_pos : ∀ R, 0 < d R := fun R => tsub_pos_of_lt (hs_one R)
  have hd_top : ∀ R, d R ≠ ⊤ := fun R => ne_top_of_le_ne_top (hs_top R) tsub_le_self
  have hsd : s = fun R => 1 + d R := funext fun R => (add_tsub_cancel_of_le (hs_one R).le).symm
  have hTexp : ∀ R, T s R =
      ∑' p, Q.rows R p * (G.mult R p).prod fun S k => (1 + d S) ^ k := by
    intro R
    rw [hTdef, generatingMap_apply, hsd]
  have hle : ∀ R, 1 + (M • d) R ≤ T s R := fun R => by
    rw [hMdef, one_add_meanMatrix_smul_apply_eq_tsum, hTexp]
    exact ENNReal.tsum_le_tsum fun p =>
      mul_le_mul_right (Finsupp.one_add_tsum_mul_le_prod_pow _ _) _
  have hsR : ∀ R, s R = 1 + d R := fun R => congrFun hsd R
  have hMd : ∀ R, (M • d) R ≤ d R := fun R =>
    (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1
      ((hle R).trans ((hTs R).trans (hsR R).le))
  exact ⟨d, hd_pos, hd_top, hsd, hle, hTs, hMd⟩

/-- **At a left fixed vector with at most one reference, exactly one**: let `u` be a finite
vector with `u M_Q = u` such that every production of positive probability of every rule of the
support `C` of `u` has at most one reference. Then each such production has exactly one
reference, and it lies in `C`. -/
private theorem degree_eq_one_and_pos_of_left_fixed [Fintype V] {Q : G.ProperLaw}
    {u : V → ℝ≥0∞} (hu : ∀ R, u R ≠ ⊤) (hcol : ∀ S, ∑ R, u R * G.meanMatrix Q.rows R S = u S)
    (hdeg_le : ∀ R, 0 < u R → ∀ p, Q.rows R p ≠ 0 → (G.mult R p).degree ≤ 1) :
    ∀ R, 0 < u R → ∀ p, Q.rows R p ≠ 0 →
      (G.mult R p).degree = 1 ∧ ∀ S, G.mult R p S ≠ 0 → 0 < u S := by
  classical
  set M := G.meanMatrix Q.rows with hMdef
  set C : Set V := {R | 0 < u R} with hCdef
  -- the row sums on `C` are one, so no terminal production has positive probability there
  have hrow : ∀ R, ∑ S, M R S = ∑' p, Q.rows R p * ((G.mult R p).degree : ℝ≥0∞) := by
    intro R
    simp only [hMdef, meanMatrix_apply]
    have h1 : ∑ S, ∑' p, Q.rows R p * (G.mult R p S : ℝ≥0∞) =
        ∑' S, ∑' p, Q.rows R p * (G.mult R p S : ℝ≥0∞) := (tsum_fintype _).symm
    rw [h1, ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    rw [ENNReal.tsum_mul_left, Finsupp.tsum_natCast_eq_degree]
  have hrow_le : ∀ R ∈ C, ∑ S, M R S ≤ 1 := by
    intro R hR
    rw [hrow, ← Q.tsum_rows R]
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases hp : Q.rows R p = 0
    · rw [hp, zero_mul]
    · exact mul_le_of_le_one_right zero_le (by exact_mod_cast hdeg_le R hR p hp)
  have hue_C : ∀ R, R ∉ C → u R = 0 := fun R hR => by
    simpa only [hCdef, Set.mem_ofPred_eq, pos_iff_ne_zero, not_not] using hR
  have hrow_eq : ∀ R ∈ C, ∑ S, M R S = 1 := by
    intro R hR
    by_contra hne
    have hlt : u R * ∑ S, M R S < u R * 1 :=
      (ENNReal.mul_lt_mul_iff_right hR.ne' (hu _)).2
        (lt_of_le_of_ne (hrow_le R hR) hne)
    have hle' : ∀ R', u R' * ∑ S, M R' S ≤ u R' * 1 := by
      intro R'
      by_cases hR' : R' ∈ C
      · exact mul_le_mul_right (hrow_le R' hR') _
      · simp [hue_C R' hR']
    have hone : ∑ R, u R ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => hu _
    have h := ENNReal.tsum_lt_tsum (f := fun R' => u R' * ∑ S, M R' S)
      (g := fun R' => u R' * 1)
      (by
        rw [tsum_fintype]
        refine ne_top_of_le_ne_top ?_ (Finset.sum_le_sum fun R' _ => hle' R')
        simp only [mul_one]
        exact hone) hle' hlt
    rw [tsum_fintype, tsum_fintype] at h
    have hswap : ∑ R', u R' * ∑ S, M R' S = ∑ R', u R' * 1 := by
      simp only [Finset.mul_sum, mul_one]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => hcol S
    exact absurd hswap (ne_of_lt h)
  have hdeg_eq : ∀ R ∈ C, ∀ p, Q.rows R p ≠ 0 → (G.mult R p).degree = 1 := by
    intro R hR p hp
    refine le_antisymm (hdeg_le R hR p hp) (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    have hle' : ∀ p', Q.rows R p' * ((G.mult R p').degree : ℝ≥0∞) ≤ Q.rows R p' := by
      intro p'
      by_cases hp' : Q.rows R p' = 0
      · rw [hp', zero_mul]
      · exact mul_le_of_le_one_right zero_le (by exact_mod_cast hdeg_le R hR p' hp')
    have hlt : Q.rows R p * ((G.mult R p).degree : ℝ≥0∞) < Q.rows R p := by
      rw [h0, Nat.cast_zero, mul_zero]
      exact pos_iff_ne_zero.2 hp
    have h := ENNReal.tsum_lt_tsum (by rw [← hrow]; exact hrow_eq R hR ▸ ENNReal.one_ne_top)
      hle' hlt
    rw [← hrow, hrow_eq R hR, Q.tsum_rows R] at h
    exact lt_irrefl _ h
  -- no reference leaves `C`
  have hclosed : ∀ R ∈ C, ∀ S, S ∉ C → ∀ p, Q.rows R p ≠ 0 → G.mult R p S = 0 := by
    intro R hR S hS p hp
    have h0 : ∑ R', u R' * M R' S = 0 := by rw [hcol S, hue_C S hS]
    have hRS : u R * M R S = 0 := (Finset.sum_eq_zero_iff.1 h0) R (Finset.mem_univ R)
    have hM : M R S = 0 := by
      rcases mul_eq_zero.1 hRS with h | h
      · exact absurd h hR.ne'
      · exact h
    rw [hMdef, meanMatrix_apply] at hM
    have := ENNReal.tsum_eq_zero.1 hM p
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp
    · exact_mod_cast h
  refine fun R hR p hp => ⟨hdeg_eq R hR p hp, fun S hS => ?_⟩
  by_contra hSC
  exact hS (hclosed R hR S hSC p hp)

/-- **A product certificate forces a spectral radius below one**: on finitely many rules, at a law
where every rule can finish, a product certificate gives `ρ(M_Q) < 1`. -/
theorem IsProductCertificate.realRadius_lt_one [Fintype V] [DecidableEq V] {Q : G.ProperLaw}
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {s : V → ℝ≥0∞}
    (hs : G.IsProductCertificate Q.rows s) :
    (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius < 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact (Matrix.realRadius_lt_iff_exists_pos_mulVec_lt (fun _ _ => ENNReal.toReal_nonneg)
      zero_lt_one).2 ⟨0, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  set M := G.meanMatrix Q.rows with hMdef
  set T := G.generatingMap Q.rows with hTdef
  obtain ⟨d, hd_pos, hd_top, hsd, hle, hTs, hMd⟩ := hs.exists_eq_one_add
  have hsR : ∀ R, s R = 1 + d R := fun R => congrFun hsd R
  -- the two expansions of a row
  have hexp : ∀ R, 1 + (M • d) R =
      ∑' p, Q.rows R p * (1 + ∑' S, (G.mult R p S : ℝ≥0∞) * d S) :=
    one_add_meanMatrix_smul_apply_eq_tsum Q d
  have hTexp : ∀ R, T s R =
      ∑' p, Q.rows R p * (G.mult R p).prod fun S k => (1 + d S) ^ k := by
    intro R
    rw [hTdef, generatingMap_apply, hsd]
  -- a left Perron vector
  by_contra hρ
  push Not at hρ
  obtain ⟨u, hu_top, ⟨R₀, hR₀⟩, hcol, hterm⟩ :=
    NonnegKernel.exists_left_fixed_of_smul_le_of_one_le_realRadius hd_pos hd_top hMd hρ
  -- equality on the support of the Perron vector
  set C : Set V := {R | 0 < u R} with hCdef
  have hdeg_le : ∀ R ∈ C, ∀ p, Q.rows R p ≠ 0 → (G.mult R p).degree ≤ 1 := by
    intro R hR p hp
    have heq : T s R = 1 + (M • d) R :=
      le_antisymm ((hTs R).trans (by rw [hsR R, hterm R hR])) (hle R)
    by_contra hdeg
    push Not at hdeg
    have hlt := Finsupp.one_add_tsum_mul_lt_prod_pow (b := G.mult R p) (d := d) hdeg
      (fun i _ => hd_pos i) hd_top
    have hfin : ∑' p, Q.rows R p * (1 + ∑' S, (G.mult R p S : ℝ≥0∞) * d S) ≠ ⊤ := by
      rw [← hexp]
      exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ne_top_of_le_ne_top (hd_top R) (hMd R)⟩
    have h := ENNReal.tsum_lt_tsum hfin
      (fun p => mul_le_mul_right (Finsupp.one_add_tsum_mul_le_prod_pow _ _) _)
      ((ENNReal.mul_lt_mul_iff_right hp (ne_top_of_le_ne_top ENNReal.one_ne_top
        (by rw [← Q.tsum_rows R]; exact ENNReal.le_tsum p))).2 hlt)
    rw [← hexp, ← hTexp, heq] at h
    exact lt_irrefl _ h
  -- every production of positive probability on `C` references a rule of `C`
  have hclosed : ∀ R ∈ C, ∀ p, Q.rows R p ≠ 0 → ∃ S ∈ C, G.mult R p S ≠ 0 := by
    intro R hR p hp
    obtain ⟨hdeg, hmem⟩ := degree_eq_one_and_pos_of_left_fixed hu_top hcol hdeg_le R hR p hp
    obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.2 (show G.mult R p ≠ 0 from fun h => by
      rw [h, map_zero] at hdeg
      exact zero_ne_one hdeg)
    exact ⟨S, hmem S (Finsupp.mem_support_iff.1 hS), Finsupp.mem_support_iff.1 hS⟩
  exact (hq R₀).ne' (extinctionVector_eq_zero_of_closed hclosed hR₀)

/-- **No product form at spectral radius one**: on finitely many rules, at a law where every rule
can finish and `ρ(M_Q) = 1`, no vector is a product certificate. -/
theorem not_isProductCertificate_of_realRadius_eq_one [Fintype V] [DecidableEq V]
    {Q : G.ProperLaw} (hq : ∀ R, 0 < G.extinctionVector Q.rows R)
    (hρ : (NonnegKernel.toMatrix (G.meanMatrix Q.rows)).realRadius = 1) (s : V → ℝ≥0∞) :
    ¬ G.IsProductCertificate Q.rows s := fun hs =>
  (hs.realRadius_lt_one hq).ne hρ

end CountableSkeleton

end PricedGrammars
