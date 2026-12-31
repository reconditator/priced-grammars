/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterion
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.ExtinctionCriterionKernel
public import PricedGrammars.Countable.BranchingProcess
public import PricedGrammars.Countable.Components
public import PricedGrammars.Countable.LawRates
import PricedGrammars.Countable.FinishingCertificates

/-!
# Finishing at finitely many rules: the spectral radius at most one

On a countable skeleton with finitely many rules (each rule may have countably many productions), a
proper strictly positive law on a productive skeleton finishes from every rule exactly when the
spectral radius of its mean matrix is at most one, with the radius read as `∞` at a component
carrying an infinite mean between two of its rules; equivalently, when its local rate is at most one
at every rule. An infinite mean inside a component forces survival from every rule reaching that
component (and makes the share scale along the family of the law infinite at every finite
positive vector: `CountableSkeleton.shareScale_lawFamily_eq_top_of_meanMatrix_eq_top`).

## Main results

* `CountableSkeleton.isFinishing_iff_forall_localRate_le_one` — finitely many rules, `G`
  productive, `Q` a strictly positive law: `q ≡ 1` iff `ρ_loc(R) ≤ 1` at every rule.
  `CountableSkeleton.isFinishing_iff_forall_localRate_le_one_of_pos` needs only `q > 0`.
* `CountableSkeleton.isFinishing_iff_spectralRadius_le_one` — the same in two clauses: for any
  nonnegative real matrix `M` equal to the mean matrix where it is finite and positive where it
  is infinite, `q ≡ 1` iff no infinite mean lies inside a component and `ρ(M) ≤ 1`.
* `CountableSkeleton.extinctionVector_lt_one_of_meanMatrix_eq_top` — finitely many rules, `Q`
  strictly positive: an infinite mean `M_Q(a, b) = ∞` with `b` reaching `a` gives `q(i) < 1` at
  every rule `i` reaching `a`.
* `CountableSkeleton.reach_iff_exists_pow_pos` — for a nonnegative real matrix with the positivity
  pattern of the references, reaching is a positive power entry.

## Modeling decisions

* **The branching process is read through the offspring law** (`ProperLaw.offspringMeasure`):
  its extinction vector consists of the finishing probabilities read in `ℝ`, its mean matrix the
  mean matrix of the law, and the multitype criterion of `MultitypeGaltonWatson` applies with no
  hypothesis on the moments of the rows.
* **The radius convention.** A real matrix cannot hold an infinite mean. The two-clause form
  takes any real `M` equal to `M_Q` where `M_Q` is finite and positive where it is infinite; the
  value at an infinite mean is a placeholder only its positivity is read through. The one-clause
  form reads the local rates `limsup ((M_Q^n)(R, R))^{1/n}`, which are infinite at the rules of
  a component carrying an infinite mean.
* **Every rule can finish.** At a strictly positive law on a productive skeleton the finishing
  probabilities are positive at every rule (`CountableSkeleton.extinctionVector_pos`), which rules
  out a final set of the offspring laws.

## Scope

* Finitely many rules wherever the criterion is read.
* `q ≡ 1` is finishing from every rule; the start is not distinguished, and preconditioning is
  not used.

## Tags

countable skeleton, finishing, extinction, spectral radius, local rate, infinite mean, share scale
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Reaching and positive powers -/

/-- **Reaching is a positive power entry**: for a nonnegative real matrix whose positive entries
are exactly the references, `R` reaches `S` iff some power has a positive `(R, S)` entry. -/
theorem reach_iff_exists_pow_pos [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM0 : ∀ i j, 0 ≤ M i j) (hpat : ∀ i j, 0 < M i j ↔ G.Refs i j) {i j : V} :
    G.Reach i j ↔ ∃ k, 0 < (M ^ k) i j := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | tail _ hjl ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      refine lt_of_lt_of_le (mul_pos hk ((hpat _ _).2 hjl)) ?_
      exact Finset.single_le_sum (f := fun m => (M ^ k) i m * M m _)
        (fun m _ => mul_nonneg (Matrix.pow_apply_nonneg hM0 k i m) (hM0 m _)) (Finset.mem_univ _)
  · rintro ⟨k, hk⟩
    induction k generalizing i with
    | zero =>
      rw [pow_zero, Matrix.one_apply] at hk
      split_ifs at hk with hij
      · exact hij ▸ Relation.ReflTransGen.refl
      · exact absurd hk (lt_irrefl 0)
    | succ k ih =>
      rw [pow_succ', Matrix.mul_apply] at hk
      obtain ⟨m, -, hm⟩ := Finset.exists_lt_of_sum_lt
        (by simpa using hk : (∑ _m : V, (0 : ℝ)) < ∑ m, M i m * (M ^ k) m j)
      have hpos := (pos_and_pos_or_neg_and_neg_of_mul_pos hm).resolve_right
        fun h' => absurd h'.1 (not_lt.2 (hM0 i m))
      exact Relation.ReflTransGen.head ((hpat i m).1 hpos.1) (ih hpos.2)

/-- A real matrix carrying the finite means of a strictly positive law, positive at the infinite
ones, has the positivity pattern of the references. -/
theorem pos_iff_refs_of_meanMatrix {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {M : Matrix V V ℝ}
    (hMfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ →
      G.meanMatrix Q.rows R S = ENNReal.ofReal (M R S))
    (hMtop : ∀ R S, G.meanMatrix Q.rows R S = ⊤ → 0 < M R S) (R S : V) :
    0 < M R S ↔ G.Refs R S := by
  rw [← meanMatrix_ne_zero_iff_refs hQ]
  by_cases h : G.meanMatrix Q.rows R S = ⊤
  · rw [h]
    exact ⟨fun _ => ENNReal.top_ne_zero, fun _ => hMtop R S h⟩
  · rw [hMfin R S h, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-! ### The criterion at finitely many rules -/

variable [Finite V]

omit [Finite V] in
/-- The finishing probabilities are `𝟙` exactly when the extinction vector of the offspring laws
is. -/
theorem isFinishing_iff_extinctionVector_offspringMeasure [Fintype V] (Q : G.ProperLaw) :
    G.IsFinishing Q.rows ↔ MultitypeGaltonWatson.extinctionVector Q.offspringMeasure = 1 := by
  rw [Q.extinctionVector_offspringMeasure, IsFinishing]
  constructor
  · intro h
    funext R
    simp [h]
  · intro h
    funext R
    have h1 := congrFun h R
    simp only [Pi.one_apply] at h1
    rw [Pi.one_apply, ← ENNReal.ofReal_toReal (extinctionVector_ne_top Q R), h1,
      ENNReal.ofReal_one]

/-- The mean matrix of the offspring laws is the mean matrix of the law. -/
theorem meanMatrix_offspringMeasure (Q : G.ProperLaw) :
    MultitypeGaltonWatson.meanKernel Q.offspringMeasure = G.meanMatrix Q.rows :=
  NonnegKernel.ext fun R S => by
    rw [MultitypeGaltonWatson.meanKernel_apply, Q.lmeanMatrix_offspringMeasure]

/-- Finishing probabilities positive at every rule leave the offspring laws no final set. -/
theorem not_isFinalSet_offspringMeasure (Q : G.ProperLaw)
    (hpos : ∀ R, 0 < G.extinctionVector Q.rows R) (C : Finset V) :
    ¬ MultitypeGaltonWatson.IsFinalSet Q.offspringMeasure C :=
  have := Fintype.ofFinite V
  MultitypeGaltonWatson.not_isFinalSet_of_pos (fun R => by
    rw [Q.extinctionVector_offspringMeasure]
    exact ENNReal.toReal_pos (hpos R).ne' (extinctionVector_ne_top Q R)) C

/-- **Finishing is local rate at most one, where every rule can finish**: at finitely many rules,
a law whose finishing probabilities are positive at every rule finishes from every rule iff its
local rate is at most one at every rule. -/
theorem isFinishing_iff_forall_localRate_le_one_of_pos (Q : G.ProperLaw)
    (hpos : ∀ R, 0 < G.extinctionVector Q.rows R) :
    G.IsFinishing Q.rows ↔ ∀ R, G.localRate Q.rows R ≤ 1 := by
  have := Fintype.ofFinite V
  rw [isFinishing_iff_extinctionVector_offspringMeasure,
    MultitypeGaltonWatson.extinctionVector_eq_one_iff_convergenceNorm
      (not_isFinalSet_offspringMeasure Q hpos), meanMatrix_offspringMeasure]
  simp only [localRate_eq]

/-- **Finishing is local rate at most one** (finitely many rules): on a productive skeleton, a
strictly positive law finishes from every rule iff its local rate is at most one at every rule. -/
theorem isFinishing_iff_forall_localRate_le_one (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) : G.IsFinishing Q.rows ↔ ∀ R, G.localRate Q.rows R ≤ 1 :=
  isFinishing_iff_forall_localRate_le_one_of_pos Q fun R =>
    extinctionVector_pos (fun R p => (hQ R p).ne') (hG R)

section TwoClause

variable [Fintype V] [DecidableEq V]

/-- **Finishing is spectral radius at most one** (finitely many rules, the two-clause form): on a
productive skeleton, for a strictly positive law and any nonnegative real matrix `M` equal to the
mean matrix where it is finite and positive where it is infinite, the law finishes from every rule
iff no infinite mean lies between two rules of one component and `ρ(M) ≤ 1`. -/
theorem isFinishing_iff_spectralRadius_le_one (hG : G.Productive) {Q : G.ProperLaw}
    (hQ : IsPositiveLaw Q) {M : Matrix V V ℝ} (hM0 : ∀ R S, 0 ≤ M R S)
    (hMfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ →
      G.meanMatrix Q.rows R S = ENNReal.ofReal (M R S))
    (hMtop : ∀ R S, G.meanMatrix Q.rows R S = ⊤ → 0 < M R S) :
    G.IsFinishing Q.rows ↔ (∀ R S, G.meanMatrix Q.rows R S = ⊤ → S ∉ G.component R) ∧
      spectralRadius ℂ (M.map Complex.ofReal) ≤ 1 := by
  have hMM : MultitypeGaltonWatson.HasMeanMatrixWhereFinite Q.offspringMeasure M :=
    ⟨hM0, fun R S h => by
      rw [Q.lmeanMatrix_offspringMeasure] at h ⊢
      exact hMfin R S h, fun R S h => by
      rw [Q.lmeanMatrix_offspringMeasure] at h
      exact hMtop R S h⟩
  have hpos : ∀ R, 0 < G.extinctionVector Q.rows R := fun R =>
    extinctionVector_pos (fun R p => (hQ R p).ne') (hG R)
  have hpat := pos_iff_refs_of_meanMatrix hQ hMfin hMtop
  rw [isFinishing_iff_extinctionVector_offspringMeasure,
    MultitypeGaltonWatson.extinctionVector_eq_one_iff hMM (not_isFinalSet_offspringMeasure Q hpos)]
  refine and_congr ?_ Iff.rfl
  simp only [Q.lmeanMatrix_offspringMeasure]
  refine forall₂_congr fun a b => imp_congr_right fun htop => ?_
  have hab : G.Reach a b := Relation.ReflTransGen.single ((hpat a b).1 (hMtop a b htop))
  constructor
  · intro h hmem
    obtain ⟨k, hk⟩ := (reach_iff_exists_pow_pos hM0 hpat).1 ((mem_component_iff).1 hmem).2
    exact hk.ne' (h k)
  · intro h k
    by_contra hk
    exact h ((mem_component_iff).2 ⟨hab, (reach_iff_exists_pow_pos hM0 hpat).2
      ⟨k, lt_of_le_of_ne (Matrix.pow_apply_nonneg hM0 k b a) (Ne.symm hk)⟩⟩)

end TwoClause

/-- **An infinite mean inside a component forces survival** (finitely many rules): for a strictly
positive law, if `M_Q(a, b) = ∞` and `b` reaches `a`, the finishing probabilities are below one at
every rule reaching `a`. -/
theorem extinctionVector_lt_one_of_meanMatrix_eq_top {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    {a b : V} (htop : G.meanMatrix Q.rows a b = ⊤) (hba : G.Reach b a) {i : V}
    (hia : G.Reach i a) : G.extinctionVector Q.rows i < 1 := by
  classical
  have := Fintype.ofFinite V
  set M : Matrix V V ℝ := fun R S =>
    if G.meanMatrix Q.rows R S = ⊤ then 1 else (G.meanMatrix Q.rows R S).toReal with hMdef
  have hM0 : ∀ R S, 0 ≤ M R S := fun R S => by
    simp only [hMdef]; split_ifs
    · exact zero_le_one
    · exact ENNReal.toReal_nonneg
  have hMfin : ∀ R S, G.meanMatrix Q.rows R S ≠ ⊤ →
      G.meanMatrix Q.rows R S = ENNReal.ofReal (M R S) := fun R S h => by
    simp only [hMdef, if_neg h, ENNReal.ofReal_toReal h]
  have hMtop : ∀ R S, G.meanMatrix Q.rows R S = ⊤ → 0 < M R S := fun R S h => by
    simp only [hMdef, if_pos h, zero_lt_one]
  have hMM : MultitypeGaltonWatson.HasMeanMatrixWhereFinite Q.offspringMeasure M :=
    ⟨hM0, fun R S h => by
      rw [Q.lmeanMatrix_offspringMeasure] at h ⊢
      exact hMfin R S h, fun R S h => by
      rw [Q.lmeanMatrix_offspringMeasure] at h
      exact hMtop R S h⟩
  have hpat := pos_iff_refs_of_meanMatrix hQ hMfin hMtop
  have h := MultitypeGaltonWatson.extinctionVector_lt_one_of_lmeanMatrix_eq_top hMM
    (by rw [Q.lmeanMatrix_offspringMeasure]; exact htop)
    ((reach_iff_exists_pow_pos hM0 hpat).1 hba) ((reach_iff_exists_pow_pos hM0 hpat).1 hia)
  rw [Q.extinctionVector_offspringMeasure] at h
  rw [← ENNReal.ofReal_toReal (extinctionVector_ne_top Q i), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 h

end CountableSkeleton

end PricedGrammars

end
