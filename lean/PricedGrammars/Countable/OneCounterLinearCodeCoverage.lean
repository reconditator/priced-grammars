/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.FractionCode
public import PricedGrammars.Countable.OneCounterLinearCode
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Convex.IntegerDriftAlternative
import PricedGrammars.Countable.ExactnessTest
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# Every linear one-counter law with rational values has a code

A linear one-counter pattern with `m` rules per level, with a law that is the same at every interior
level and has rational values, has a code with the same mean matrix, up to the numbering of the
indices. The code therefore finishes iff the law does and has the same expected size at every rule,
so that the decisions on codes are decisions on these laws.

## Main results

* `LinearOneCounterCode.exists_rowCode` — a finite rational law on productions with at most one
  reference each has a row code with the same means.
* `LinearOneCounterCode.exists_code` — the code of a pattern and its law: the two mean matrices
  agree on every function of the rule.
* `LinearOneCounterCode.exists_code_isFinishing_iff` — a code that finishes iff the law finishes,
  has finite expected size iff the law has, and has the same expected size at every rule.

## Modeling decisions

* The indices of the pattern are numbered by a bijection with `Fin m`; one rule per level is
  `m = 1`.
* Rational values are values named by fraction codes. Productions of probability zero are allowed.
* The interior row of the code is the row of the rules at the level `n_∂`, whose references are at
  the levels `k ≥ 0` that a code stores.

## Scope

* The existence of a code is stated; the code depends on the chosen order of the productions and on
  a chosen common denominator, and it is not claimed to be computed from the pattern.
* The derivations of the pattern and of the code are not compared, only the mean matrices.

## Tags

one-counter pattern, probabilistic one-counter automaton, code, rational law, mean matrix
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u v

namespace PricedGrammars

open CountableSkeleton

namespace OneCounterPattern

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ}

/-- **The mean matrix `d` levels higher**: at a law-homogeneous law and a level `n ≥ n_∂`,
`(M f)(n + d, φ)` is the value at `(n, φ)` of `M` on `f` read `d` levels higher. -/
theorem meanMatrix_smul_add_level {Q : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hQ : O.IsLevelHomogeneous Q) {n : ℕ} (hn : O.nBd ≤ n) (d : ℕ) (φ : Φ)
    (f : ℕ × Φ → ℝ≥0∞) :
    ((oneCounter O).meanMatrix Q • f) (n + d, φ) =
      ((oneCounter O).meanMatrix Q • fun T => f (T.1 + d, T.2)) (n, φ) := by
  rw [meanMatrix_smul_interior hQ (hn.trans (Nat.le_add_right n d)),
    meanMatrix_smul_interior hQ hn]
  refine Finset.sum_congr rfl fun p _ => congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
  have h := O.toNat_add_shift hn (Finsupp.mem_support_iff.1 hy)
  have e : (((n + d : ℕ) : ℤ) + y.1).toNat = ((n : ℤ) + y.1).toNat + d := by
    push_cast
    omega
  rw [e]

end OneCounterPattern

namespace LinearOneCounterCode

variable {m : ℕ}

/-- **A finite rational law on productions with at most one reference has a row code** with the same
mean of every function of the reference. -/
theorem exists_rowCode {ι : Type*} [Fintype ι] {Q : ι → ℝ≥0∞} (hQ : ∑ p, Q p = 1)
    (hc : ∀ p, ∃ c : FracCode, Q p = ENNReal.ofFracCode c) (ref : ι → Option (ℕ × Fin m)) :
    ∃ r : LinearRowCode m, ∀ F : Option (ℕ × Fin m) → ℝ≥0∞,
      (r.toList.map fun e => (e.1 : ℝ≥0∞) / r.total * F e.2).sum = ∑ p, Q p * F (ref p) := by
  classical
  have hQ1 : ∀ p, Q p ≠ ⊤ := fun p => ne_top_of_le_ne_top ENNReal.one_ne_top
    (hQ ▸ Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ p))
  have hg : ∀ p, ∃ g : ℚ, 0 ≤ g ∧ (Q p).toReal = g := fun p => by
    obtain ⟨c, h⟩ := hc p
    rcases c with _ | ⟨a, b⟩
    · exact absurd h (hQ1 p)
    · refine ⟨a / (b + 1), by positivity, ?_⟩
      rw [h, ENNReal.ofFracCode_some]
      simp [ENNReal.toReal_div, ENNReal.toReal_add]
  choose g hg0 hg using hg
  obtain ⟨N, hN, w, hw⟩ := DriftAlternative.exists_nat_mul_eq g hg0
  have hwQ : ∀ p, (w p : ℝ≥0∞) = N * Q p := fun p => by
    rw [← ENNReal.ofReal_toReal (hQ1 p), hg p, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    exact_mod_cast hw p
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast hN.ne'
  have hsum : ((∑ p, w p : ℕ) : ℝ≥0∞) = N := by
    push_cast
    simp only [hwQ, ← Finset.mul_sum, hQ, mul_one]
  obtain ⟨p₀, hp₀⟩ : ∃ p, w p ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun p _ => h p, Nat.cast_zero] at hsum
    exact hN0 hsum.symm
  let r : LinearRowCode m := ((w p₀ - 1, ref p₀),
    (Finset.univ.erase p₀).toList.map fun p => (w p, ref p))
  have hr : r.toList =
      (w p₀, ref p₀) :: (Finset.univ.erase p₀).toList.map fun p => (w p, ref p) := by
    simp only [r, LinearRowCode.toList]
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hp₀)]
  have key : ∀ {M : Type} [AddCommMonoid M] (H : ℕ × Option (ℕ × Fin m) → M),
      (r.toList.map H).sum = ∑ p, H (w p, ref p) := fun H => by
    rw [hr, List.map_cons, List.sum_cons, List.map_map,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
      ← Finset.sum_map_toList]
    rfl
  have ht : (r.total : ℝ≥0∞) = N := by
    rw [LinearRowCode.total, key, hsum]
  refine ⟨r, fun F => ?_⟩
  rw [key, ht]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only
  rw [hwQ, mul_comm (N : ℝ≥0∞), ENNReal.mul_div_cancel_right hN0 (ENNReal.natCast_ne_top _)]

variable (c : LinearOneCounterCode m)

/-- The mean matrix of a coded law, read on the entries of a rule. -/
theorem meanMatrix_smul_eq (f : ℕ × Fin m → ℝ≥0∞) (R : ℕ × Fin m) :
    ((oneCounter c.pattern).meanMatrix c.law.rows • f) R =
      ((c.entries R).map fun e => (e.1 : ℝ≥0∞) / ((c.entries R).map Prod.fst).sum *
        e.2.elim 0 f).sum := by
  obtain ⟨g, t, -, rfl, h⟩ := c.exists_productionEquiv R
  rw [meanMatrix_smul_apply, ← g.symm.tsum_eq, tsum_fintype, ← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h _).1, (h _).2, Equiv.apply_symm_apply]
  congr 1
  rw [List.get_eq_getElem]
  rcases ((c.entries R)[(i : ℕ)]).2 with _ | S <;> simp

variable {Φ : Type v} {O : OneCounterPattern.{u} Φ} {Q : (oneCounter O).ProperLaw}

/-- **Every linear one-counter law with rational values has a code**: for a linear pattern with `m`
rules per level, the indices numbered by `e`, and a law-homogeneous law with values named by
fraction codes, some code has the same mean matrix, read on functions of the rule. -/
theorem exists_code (e : Φ ≃ Fin m) (hlin : (oneCounter O).RefsBoundedBy 1)
    (hQ : O.IsLawHomogeneous Q) (hc : ∀ R p, ∃ q : FracCode, Q.rows R p = ENNReal.ofFracCode q) :
    ∃ c : LinearOneCounterCode m, ∀ (f : ℕ × Fin m → ℝ≥0∞) (R : ℕ × Φ),
      ((oneCounter O).meanMatrix Q.rows • fun T => f (T.1, e T.2)) R =
        ((oneCounter c.pattern).meanMatrix c.law.rows • f) (R.1, e R.2) := by
  classical
  -- a row code for every rule
  have hrow : ∀ (n : ℕ) (ψ : Fin m), ∃ r : LinearRowCode m, ∀ f : ℕ × Fin m → ℝ≥0∞,
      (r.toList.map fun x => (x.1 : ℝ≥0∞) / r.total * x.2.elim 0 f).sum =
        ((oneCounter O).meanMatrix Q.rows • fun T => f (T.1, e T.2)) (n, e.symm ψ) := by
    intro n ψ
    have hfin : Finite ((oneCounter O).Production (n, e.symm ψ)) := inferInstance
    have : Fintype ((oneCounter O).Production (n, e.symm ψ)) := Fintype.ofFinite _
    have href : ∀ p : (oneCounter O).Production (n, e.symm ψ), ∃ o : Option (ℕ × Fin m),
        ∀ f : ℕ × Fin m → ℝ≥0∞, ∑ S ∈ ((oneCounter O).mult _ p).support,
          ((oneCounter O).mult _ p S : ℝ≥0∞) * f (S.1, e S.2) = o.elim 0 f := fun p => by
      by_cases hp : (oneCounter O).IsTerminal p
      · have : (oneCounter O).mult _ p = 0 := hp
        exact ⟨none, fun f => by rw [this]; simp⟩
      · obtain ⟨S, hS⟩ := mult_eq_single_of_refsBoundedBy_one hlin p hp
        refine ⟨some (S.1, e S.2), fun f => ?_⟩
        rw [hS, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
          Finsupp.single_eq_same, Nat.cast_one, one_mul]
        rfl
    choose ref href using href
    obtain ⟨r, hr⟩ := exists_rowCode (m := m) (Q := Q.rows (n, e.symm ψ))
      ((tsum_fintype _).symm.trans (Q.tsum_rows _)) (hc _) ref
    refine ⟨r, fun f => (hr fun o => o.elim 0 f).trans ?_⟩
    rw [meanMatrix_smul_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun p _ => by rw [href p f]
  choose r hr using hrow
  let c : LinearOneCounterCode m :=
    ((r 0, (List.range (O.nBd - 1)).map fun i => r (i + 1)), r O.nBd)
  have hnBd : c.nBd = O.nBd := by
    have := O.one_le_nBd
    simp only [c, nBd, List.length_map, List.length_range]
    omega
  have hentries : ∀ n ≤ O.nBd, ∀ ψ, c.entries (n, ψ) = (r n ψ).toList := fun n hn ψ => by
    rcases hn.lt_or_eq with hn | rfl
    · rw [entries, if_pos (by rw [hnBd]; exact hn)]
      congr 1
      simp only [boundaryRow, c]
      rcases n with _ | n
      · rfl
      · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by omega)]
        rfl
    · rw [c.entries_of_le hnBd.le, hnBd, Nat.sub_self]
      refine (List.map_congr_left (g := id) fun x _ => ?_).trans (List.map_id _)
      rcases x with ⟨w, _ | S⟩ <;> simp
  have hlow : ∀ n ≤ O.nBd, ∀ (φ : Φ) (f : ℕ × Fin m → ℝ≥0∞),
      ((oneCounter O).meanMatrix Q.rows • fun T => f (T.1, e T.2)) (n, φ) =
        ((oneCounter c.pattern).meanMatrix c.law.rows • f) (n, e φ) := fun n hn φ f => by
    rw [c.meanMatrix_smul_eq, hentries n hn]
    exact ((hr n (e φ) f).trans (by rw [Equiv.symm_apply_apply])).symm
  refine ⟨c, fun f R => ?_⟩
  obtain ⟨n, φ⟩ := R
  by_cases hn : n ≤ O.nBd
  · exact hlow n hn φ f
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hn).le
    have h1 := O.meanMatrix_smul_add_level hQ le_rfl d φ fun T => f (T.1, e T.2)
    have h2 := c.pattern.meanMatrix_smul_add_level c.isLawHomogeneous_law
      (n := O.nBd) hnBd.le d (e φ) f
    exact h1.trans ((hlow _ le_rfl φ fun T => f (T.1 + d, T.2)).trans h2.symm)

/-- **A code decides a law**: for a linear pattern with `m` rules per level and a law-homogeneous
law with rational values, some code finishes iff the law finishes, has finite expected size iff the
law has, and has the same expected size at every rule. -/
theorem exists_code_isFinishing_iff (e : Φ ≃ Fin m) (hlin : (oneCounter O).RefsBoundedBy 1)
    (hQ : O.IsLawHomogeneous Q) (hc : ∀ R p, ∃ q : FracCode, Q.rows R p = ENNReal.ofFracCode q) :
    ∃ c : LinearOneCounterCode m,
      ((oneCounter O).IsFinishing Q.rows ↔ (oneCounter c.pattern).IsFinishing c.law.rows) ∧
      ((oneCounter O).HasFiniteExpectedSize Q.rows ↔
        (oneCounter c.pattern).HasFiniteExpectedSize c.law.rows) ∧
      ∀ n φ, (oneCounter O).expectedSize Q.rows (n, φ) =
        (oneCounter c.pattern).expectedSize c.law.rows (n, e φ) := by
  obtain ⟨c, h⟩ := exists_code e hlin hQ hc
  have hpow : ∀ (k : ℕ) (R : ℕ × Φ),
      ((oneCounter O).meanMatrix Q.rows ^ k • (1 : ℕ × Φ → ℝ≥0∞)) R =
        ((oneCounter c.pattern).meanMatrix c.law.rows ^ k • (1 : ℕ × Fin m → ℝ≥0∞))
          (R.1, e R.2) := by
    intro k
    induction k with
    | zero => intro R; simp
    | succ k ih =>
      intro R
      rw [(NonnegKernel.pow_succ_smul _ k _).2, (NonnegKernel.pow_succ_smul _ k _).2, ← h _ R]
      exact congrFun (congrArg _ (funext ih)) R
  have hsize : ∀ n φ, (oneCounter O).expectedSize Q.rows (n, φ) =
      (oneCounter c.pattern).expectedSize c.law.rows (n, e φ) := fun n φ => by
    rw [expectedSize, expectedSize, NonnegKernel.potential_apply, NonnegKernel.potential_apply]
    exact tsum_congr fun k => hpow k (n, φ)
  refine ⟨c, ?_, ⟨fun H R => ?_, fun H R => ?_⟩, hsize⟩
  · rw [isFinishing_iff_harmonicPart_one_eq_zero hlin,
      isFinishing_iff_harmonicPart_one_eq_zero c.refsBoundedBy_one]
    have hh : ∀ n φ, ((oneCounter O).meanMatrix Q.rows).harmonicPart 1 (n, φ) =
        ((oneCounter c.pattern).meanMatrix c.law.rows).harmonicPart 1 (n, e φ) := fun n φ => by
      rw [NonnegKernel.harmonicPart_apply, NonnegKernel.harmonicPart_apply]
      exact iInf_congr fun k => hpow k (n, φ)
    constructor
    · intro H
      funext R
      have := hh R.1 (e.symm R.2)
      rw [H, Equiv.apply_symm_apply] at this
      exact this.symm
    · intro H
      funext R
      exact (hh R.1 R.2).trans (by rw [H]; rfl)
  · have := hsize R.1 (e.symm R.2)
    rw [Equiv.apply_symm_apply] at this
    exact this ▸ H _
  · exact (hsize R.1 R.2) ▸ H _

end LinearOneCounterCode

end PricedGrammars

end
