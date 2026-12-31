/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.MixedFactorialMoment
public import PricedGrammars.Countable.TreeSystem

/-!
# The count-vector law of a row, and finishing read from factorial moments

For a row function `Q` on a countable skeleton and a rule `R`, the *count-vector law* of the row
at `R` is the mass the row puts on each reference multiset: `n ↦ Σ_{p ∈ out(R) : c_p = n} Q(p|R)`, a
function on count vectors `V →₀ ℕ`. The tree system `T_Q(s)(R) = Σ_p Q(p|R) Π_S s(S)^{c_p(S)}` reads
the row only through it, so two row functions (on two skeletons over the same rules) with the same
count-vector law at every rule have the same tree system and the same tree total. With
at most `bd` references per production, the mixed factorial moments of order at most `bd` of a row
of finite mass fix its count-vector law (`Finsupp.eq_of_mixedFactorialMoment_eq`), hence the tree
system, the tree total `q` and whether the law finishes.

## Main definitions

* `CountableSkeleton.countVectorLaw Q R` — the count-vector law of the row of `Q` at `R`.

## Main results

* `CountableSkeleton.tsum_countVectorLaw_mul` — `Σ_n cv(n) f(n) = Σ_p Q(p|R) f(c_p)`; no
  hypothesis.
* `CountableSkeleton.generatingMap_apply_eq_tsum_countVectorLaw` — the tree system through the
  count-vector law.
* `CountableSkeleton.extinctionVector_eq_of_countVectorLaw_eq` — equal count-vector laws at every
  rule give equal tree totals; any row functions, two skeletons over the same rules.
* `CountableSkeleton.countVectorLaw_eq_of_mixedFactorialMoment_eq` — at most `bd` references per
  production on both skeletons, finite mass of the first row: equal mixed factorial moments of order
  at most `bd` give equal count-vector laws.
* `CountableSkeleton.generatingMap_eq_of_mixedFactorialMoment_eq`,
  `CountableSkeleton.extinctionVector_eq_of_mixedFactorialMoment_eq`,
  `CountableSkeleton.isFinishing_iff_of_mixedFactorialMoment_eq` — the same hypotheses fix the tree
  system, the tree total and finishing.

## Modeling decisions

* The count-vector law is a law that is read off the row; nothing is installed. It is a function
  to `[0, ∞]` defined for every row function; for a law its total mass is one.
* The mixed factorial moments of a row are written directly on the row,
  `Σ_p Q(p|R) Π_S (c_p(S))_{(α S)}`, which is the moment of its count-vector law
  (`CountableSkeleton.mixedFactorialMoment_countVectorLaw`).
* The two row functions may live on different skeletons over the same rules: only the reference
  multisets and their masses enter.

## Scope

* The moments are read at orders up to the bound `bd` on the references per production; nothing is
  said of rows with unboundedly many references.
* Finite mass is asked of the first row function only (the moment of order `0` passes it to the
  second); a law satisfies it.
* Nothing here decides finishing from the mean matrix alone.

## Tags

countable skeleton, count vector, factorial moment, tree system, tree total
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The count-vector law** of the row of `Q` at `R`: the mass of the productions of `R` whose
reference multiset is the count vector `n`. -/
def countVectorLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : (V →₀ ℕ) → ℝ≥0∞ :=
  fun n => ∑' p, ({p | G.mult R p = n} : Set (G.Production R)).indicator (Q R) p

variable {G}

/-- **Sums against the count-vector law** are sums over the productions:
`Σ_n cv(n) f(n) = Σ_p Q(p|R) f(c_p)`. -/
theorem tsum_countVectorLaw_mul (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (f : (V →₀ ℕ) → ℝ≥0∞) :
    ∑' n, G.countVectorLaw Q R n * f n = ∑' p, Q R p * f (G.mult R p) := by
  classical
  simp only [countVectorLaw, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun p => ?_
  rw [tsum_eq_single (G.mult R p) fun n hn => ?_]
  · rw [Set.indicator_of_mem (by rfl)]
  · rw [Set.indicator_of_notMem (by exact fun h => hn h.symm), zero_mul]

/-- The total mass of the count-vector law is the mass of the row. -/
theorem tsum_countVectorLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    ∑' n, G.countVectorLaw Q R n = ∑' p, Q R p := by
  simpa using tsum_countVectorLaw_mul Q R fun _ => 1

/-- The mixed factorial moments of the count-vector law are those of the row. -/
theorem mixedFactorialMoment_countVectorLaw (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V)
    (α : V →₀ ℕ) :
    Finsupp.mixedFactorialMoment (G.countVectorLaw Q R) α =
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) :=
  tsum_countVectorLaw_mul Q R _

/-- With at most `bd` references per production, the count-vector law vanishes at totals above
`bd`. -/
theorem countVectorLaw_eq_zero_of_refsBoundedBy {bd : ℕ} (hG : G.RefsBoundedBy bd)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) {n : V →₀ ℕ} (hn : bd < n.degree) :
    G.countVectorLaw Q R n = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun p => Set.indicator_of_notMem (fun h => ?_) _
  have h' : G.mult R p = n := h
  have := hG R p
  rw [refCount, h'] at this
  omega

/-- **The tree system reads the row only through its count-vector law.** -/
theorem generatingMap_apply_eq_tsum_countVectorLaw (Q : ∀ R, G.Production R → ℝ≥0∞)
    (s : V → ℝ≥0∞) (R : V) :
    G.generatingMap Q s R = ∑' n, G.countVectorLaw Q R n * n.prod fun S k => s S ^ k := by
  rw [generatingMap_apply, tsum_countVectorLaw_mul]

/-- Equal count-vector laws at every rule give the same tree system, on two skeletons over the
same rules. -/
theorem generatingMap_eq_of_countVectorLaw_eq {G' : CountableSkeleton V}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (h : ∀ R, G.countVectorLaw Q R = G'.countVectorLaw Q' R) :
    G.generatingMap Q = G'.generatingMap Q' := by
  ext s R
  rw [generatingMap_apply_eq_tsum_countVectorLaw, generatingMap_apply_eq_tsum_countVectorLaw, h]

/-- **Equal count-vector laws give equal tree totals**, for any row functions on two
skeletons over the same rules. -/
theorem extinctionVector_eq_of_countVectorLaw_eq {G' : CountableSkeleton V}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (h : ∀ R, G.countVectorLaw Q R = G'.countVectorLaw Q' R) :
    G.extinctionVector Q = G'.extinctionVector Q' := by
  rw [extinctionVector, extinctionVector, generatingMap_eq_of_countVectorLaw_eq h]

/-- **Mixed factorial moments of bounded order fix the count-vector law.** With at most `bd`
references per production on both skeletons and a row of finite mass at `R`, equal mixed factorial
moments of every order of total at most `bd` give equal count-vector laws at `R`. -/
theorem countVectorLaw_eq_of_mixedFactorialMoment_eq {G' : CountableSkeleton V} {bd : ℕ}
    (hG : G.RefsBoundedBy bd) (hG' : G'.RefsBoundedBy bd)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞} {R : V}
    (hfin : ∑' p, Q R p ≠ ⊤)
    (h : ∀ α : V →₀ ℕ, α.degree ≤ bd →
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) =
        ∑' p, Q' R p * ((α.prod fun S k => (G'.mult R p S).descFactorial k : ℕ) : ℝ≥0∞)) :
    G.countVectorLaw Q R = G'.countVectorLaw Q' R := by
  refine Finsupp.eq_of_mixedFactorialMoment_eq
    (fun n hn => countVectorLaw_eq_zero_of_refsBoundedBy hG Q R hn)
    (fun n hn => countVectorLaw_eq_zero_of_refsBoundedBy hG' Q' R hn)
    (by rwa [tsum_countVectorLaw]) fun α hα => ?_
  rw [mixedFactorialMoment_countVectorLaw, mixedFactorialMoment_countVectorLaw]
  exact h α hα

/-- **Mixed factorial moments of bounded order fix the tree system.** Two row functions on skeletons
over the same rules, with at most `bd` references per production on both, the first with rows of
finite mass, have the same tree system if their rows have equal mixed factorial moments of every
order of total at most `bd` at every rule. -/
theorem generatingMap_eq_of_mixedFactorialMoment_eq {G' : CountableSkeleton V} {bd : ℕ}
    (hG : G.RefsBoundedBy bd) (hG' : G'.RefsBoundedBy bd)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hfin : ∀ R, ∑' p, Q R p ≠ ⊤)
    (h : ∀ R, ∀ α : V →₀ ℕ, α.degree ≤ bd →
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) =
        ∑' p, Q' R p * ((α.prod fun S k => (G'.mult R p S).descFactorial k : ℕ) : ℝ≥0∞)) :
    G.generatingMap Q = G'.generatingMap Q' :=
  generatingMap_eq_of_countVectorLaw_eq fun R =>
    countVectorLaw_eq_of_mixedFactorialMoment_eq hG hG' (hfin R) (h R)

/-- **Mixed factorial moments of bounded order fix the tree total**: with at most `bd`
references per production and rows of finite mass, the rows' mixed factorial moments of order at
most `bd` determine `q`. -/
theorem extinctionVector_eq_of_mixedFactorialMoment_eq {G' : CountableSkeleton V} {bd : ℕ}
    (hG : G.RefsBoundedBy bd) (hG' : G'.RefsBoundedBy bd)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hfin : ∀ R, ∑' p, Q R p ≠ ⊤)
    (h : ∀ R, ∀ α : V →₀ ℕ, α.degree ≤ bd →
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) =
        ∑' p, Q' R p * ((α.prod fun S k => (G'.mult R p S).descFactorial k : ℕ) : ℝ≥0∞)) :
    G.extinctionVector Q = G'.extinctionVector Q' :=
  extinctionVector_eq_of_countVectorLaw_eq fun R =>
    countVectorLaw_eq_of_mixedFactorialMoment_eq hG hG' (hfin R) (h R)

/-- **Finishing is decided by the mixed factorial moments of bounded order**: with at most `bd`
references per production and rows of finite mass, two row functions whose rows share their mixed
factorial moments of order at most `bd` both finish or both do not. -/
theorem isFinishing_iff_of_mixedFactorialMoment_eq {G' : CountableSkeleton V} {bd : ℕ}
    (hG : G.RefsBoundedBy bd) (hG' : G'.RefsBoundedBy bd)
    {Q : ∀ R, G.Production R → ℝ≥0∞} {Q' : ∀ R, G'.Production R → ℝ≥0∞}
    (hfin : ∀ R, ∑' p, Q R p ≠ ⊤)
    (h : ∀ R, ∀ α : V →₀ ℕ, α.degree ≤ bd →
      ∑' p, Q R p * ((α.prod fun S k => (G.mult R p S).descFactorial k : ℕ) : ℝ≥0∞) =
        ∑' p, Q' R p * ((α.prod fun S k => (G'.mult R p S).descFactorial k : ℕ) : ℝ≥0∞)) :
    G.IsFinishing Q ↔ G'.IsFinishing Q' := by
  rw [IsFinishing, IsFinishing, extinctionVector_eq_of_mixedFactorialMoment_eq hG hG' hfin h]

end CountableSkeleton

end PricedGrammars
