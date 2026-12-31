/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.Classical.Probability.RandomLimits
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.BlockProcess
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalTailOrderResidues
import PricedGrammars.DerivationLaw.Growth.RuleCountOrder

/-!
# The order of the count of one rule, by the walks that arrive

`Q` is a proper law on a grammar with mean matrix `M`, `R` and `S` two rules. The count of `S` in
generation `n` of the derivations from `R` is fed by the walks of length `n` from `R` to `S`. Along
a residue class of `n` its order is `n ^ (d - 1) θ ^ n` when `θ > 1`, where `θ` is the greatest
radius of a class that such a walk meets and `d` the greatest number of classes of radius `θ` that
one of them meets. This module states the three cases of the count with these two maxima in the
statement.

## Main results

* `classWalk_greatest_order_cases` — the three cases for the walks of a residue class: none; all in
  classes of radius at most one; a greatest radius above one, with a greatest number.
* `exists_forall_ruleCount_greatest` — every common multiple `H ≥ 1` of the periods of the classes
  serves every pair of rules and every residue, and there is one: the count is almost surely zero,
  or the walks meet only classes of radius at most one, or the count over `n ^ (d - 1) θ ^ n` has a
  random limit of positive mean.

## Modeling decisions

* A walk meets a class when one of its rules, the first and the last included, lies in it. The
  number of classes of radius `θ` on a walk is read by `HasClassWalk` at `θ⁻¹ M`, whose
  critical classes are the classes of `M` of radius `θ`.
* The exponent `d - 1` is written `j`, with `d = j + 1`.
* The modulus is any `H ≥ 1` with `IsClassPeriodMultiple`, fixed before the rules and the residue.

## Scope

* In the second case nothing is said of the order of the count.

## Tags

branching process, growth rate, period, strongly connected class
-/

@[expose] public section

open Matrix MeasureTheory MultitypeGaltonWatson PricedGrammars.DepthTail

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The three cases for the walks from `R` to `S` of a residue class**: there is none; there are
some, and they meet only classes of radius at most one; or the greatest radius `θ` of a class that
they meet is above one, and there is a greatest number `j + 1 ≥ 1` of classes of radius `θ` that one
of them meets. Here `M` is nonnegative. -/
theorem classWalk_greatest_order_cases {M : Matrix V V ℝ} (hM : ∀ i j, 0 ≤ M i j) (H : ℕ) (R S : V)
    (r : ℕ) :
    (∀ n, n % H = r % H → (M ^ n) R S = 0) ∨
    ((∃ n, n % H = r % H ∧ 0 < (M ^ n) R S) ∧
      ∀ C, M.IsClass C → ∀ T ∈ C, ∀ a b, 0 < (M ^ a) R T → 0 < (M ^ b) T S →
        (a + b) % H = r % H → (M.blockOn C).realRadius ≤ 1) ∨
    ∃ (θ : ℝ) (j : ℕ), 1 < θ ∧
      IsGreatest {x : ℝ | ∃ C, M.IsClass C ∧ (M.blockOn C).realRadius = x ∧ ∃ T ∈ C, ∃ a b,
        0 < (M ^ a) R T ∧ 0 < (M ^ b) T S ∧ (a + b) % H = r % H} θ ∧
      IsGreatest {k : ℕ | ∃ n, n % H = r % H ∧ HasClassWalk (θ⁻¹ • M) k n R S} (j + 1) := by
  rcases classWalk_order_cases hM H R S r with h | h | ⟨θ, j, hθ, h1, ⟨n, hn, hw⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · have hθ0 : 0 < θ := one_pos.trans hθ
    have hA := inv_smul_apply_nonneg hM hθ0
    refine Or.inr (Or.inr ⟨θ, j, hθ, ⟨?_, ?_⟩, ⟨⟨n, hn, hw⟩, ?_⟩⟩)
    · obtain ⟨w, w0, wn, hstep, s, hs, hsC⟩ := hw
      obtain ⟨C, hC⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨hCc, i, hi, hiC⟩ := hsC C hC
      obtain ⟨hCl, hrad⟩ := (isCriticalClass_inv_smul_iff hM hθ0 C).1 hCc
      have h4 := pow_pos_of_walk hA hstep (Nat.zero_le i) hi
      have h5 := pow_pos_of_walk hA hstep hi le_rfl
      rw [inv_smul_pow_apply, div_pos_iff_of_pos_right (pow_pos hθ0 _)] at h4 h5
      rw [w0, Nat.sub_zero] at h4
      rw [wn] at h5
      exact ⟨C, hCl, hrad, w i, hiC, i, n - i, h4, h5, by rw [Nat.add_sub_cancel' hi]; exact hn⟩
    · rintro x ⟨C, hC, rfl, T, hT, a, b, ha, hb, hab⟩
      exact h1 C hC T hT a b ha hb hab
    · rintro k ⟨m, hm, hk⟩
      by_contra hlt
      exact h3 m hm (hk.mono (by omega))

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The count of every rule at its own order, in every residue class, the order read on the walks
that arrive.** `Q` is a proper law on the skeleton `G` with mean matrix `M`; nothing else. Let
`H ≥ 1` be a common multiple of the periods of the classes of `M`; there is one. For all rules `R`
and `S` and every residue `r`, one of three things holds for the count of `S` in the generations
`n = H m + r` of the derivations from `R`:

* no walk from `R` to `S` has a length congruent to `r` modulo `H`, and almost surely these counts
  are all zero;
* some do, and they meet only classes of radius at most one;
* with `θ > 1` the greatest radius of a class that one of them meets, and `j + 1` the greatest
  number of classes of radius `θ` that one of them meets, the count of `S` divided by `n ^ j θ ^ n`
  converges, almost surely and in mean square, to a random limit of mean `κ > 0`. Almost surely the
  limit is not zero exactly when every generation `n` holds a rule from which a walk of some length
  `k`, with `n + k ≡ r` modulo `H`, goes to `S` and meets `j + 1` classes of radius `θ`. -/
theorem exists_forall_ruleCount_greatest {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q) :
    haveI : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
      MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
        (Skeleton.isProbabilistic_offspringSystem hQ)
    (∃ H : ℕ, 0 < H ∧ IsClassPeriodMultiple (G.meanMatrix Q) H) ∧
    ∀ H : ℕ, 0 < H → IsClassPeriodMultiple (G.meanMatrix Q) H → ∀ (R S : V) (r : ℕ),
      ((∀ n, n % H = r % H → (G.meanMatrix Q ^ n) R S = 0) ∧
        ∀ᵐ ω ∂offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure, ∀ m : ℕ,
          generationVector (Pi.single R 1) (H * m + r) ω S = 0) ∨
      ((∃ n, n % H = r % H ∧ 0 < (G.meanMatrix Q ^ n) R S) ∧
        ∀ C, (G.meanMatrix Q).IsClass C → ∀ T ∈ C, ∀ a b, 0 < (G.meanMatrix Q ^ a) R T →
          0 < (G.meanMatrix Q ^ b) T S → (a + b) % H = r % H →
          ((G.meanMatrix Q).blockOn C).realRadius ≤ 1) ∨
      ∃ (θ : ℝ) (j : ℕ), 1 < θ ∧
        IsGreatest {x : ℝ | ∃ C, (G.meanMatrix Q).IsClass C ∧
          ((G.meanMatrix Q).blockOn C).realRadius = x ∧ ∃ T ∈ C, ∃ a b,
            0 < (G.meanMatrix Q ^ a) R T ∧ 0 < (G.meanMatrix Q ^ b) T S ∧
              (a + b) % H = r % H} θ ∧
        IsGreatest {k : ℕ | ∃ n, n % H = r % H ∧
          HasClassWalk (θ⁻¹ • G.meanMatrix Q) k n R S} (j + 1) ∧
        ∃ κ : ℝ, 0 < κ ∧ HasRandomLimit
          (offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)
          (fun (m : ℕ) ω => (generationVector (Pi.single R 1) (H * m + r) ω S : ℝ) /
            (((H * m + r : ℕ) : ℝ) ^ j * θ ^ (H * m + r))) κ
          {ω | ∀ n, ∃ T, (∃ k, (n + k) % H = r % H ∧
              HasClassWalk (θ⁻¹ • G.meanMatrix Q) (j + 1) k T S) ∧
            generationVector (Pi.single R 1) n ω T ≠ 0} := by
  have hi : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _
      (Skeleton.isProbabilistic_offspringSystem hQ)
  have hm := Skeleton.meanMatrix_offspringSystem Q hQ.1
  have hMnn : ∀ i j, 0 ≤ (G.meanMatrix Q) i j := by
    rw [← hm]
    exact (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  refine ⟨exists_isClassPeriodMultiple hMnn, fun H hH hper R S r => ?_⟩
  rcases classWalk_greatest_order_cases hMnn H R S r with h | h | ⟨θ, j, hθ, h1, h2⟩
  · refine Or.inl ⟨h, ?_⟩
    have h4 := ae_pow_pos_of_generationVector_ne_zero (G.offspringSystem Q hQ.1) (Pi.single R 1)
    rw [hm] at h4
    filter_upwards [h4] with ω hω m
    by_contra hne
    obtain ⟨R', hR', hp⟩ := hω _ _ hne
    have e : R' = R := by_contra fun h => hR' (Pi.single_eq_of_ne h 1)
    rw [e, h _ (Nat.mul_add_mod H m r)] at hp
    exact lt_irrefl 0 hp
  · exact Or.inr (Or.inl h)
  · obtain ⟨κ, hκ, -, hpos⟩ := hasRuleCountLimitAt_of_residue Q hQ hθ hH
      (hper.isPeriodMultiple_inv_smul hMnn hH (one_pos.trans hθ)) (fun C hC T hT a b ha hb hab =>
        h1.2 ⟨C, hC, rfl, T, hT, a, b, ha, hb, hab⟩) h2.1
      fun n hn hw => absurd (h2.2 ⟨n, hn, hw⟩) (by omega)
    exact Or.inr (Or.inr ⟨θ, j, hθ, h1, h2, κ, hpos.2 h2.1, hκ⟩)

end PricedGrammars.Skeleton
