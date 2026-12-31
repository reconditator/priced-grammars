/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PricedGrammars.Classical.InformationTheory.EntropyCharacterization
import PricedGrammars.Classical.InformationTheory.FaddeevCharacterization

/-!
# The entropy from the two-outcome index: continuity at two outcomes suffices

An *index* of finite probability vectors is a family `ψ n : (Fin n → ℝ) → ℝ`. This module shows that
once the two-outcome index is the entropy, permutation invariance and the pairwise recursion
(merging the last two outcomes) carry the entropy to every arity; and that, under the same two
requirements, continuity of the two-outcome index on its simplex, with the calibration
`ψ n (uniform) = log n` at every arity, already makes the two-outcome index the entropy. No
continuity at any other arity is asked.

## Main results

* `Faddeev.negMulLog_add_negMulLog_eq` — the entropy obeys the pairwise recursion: for
  `0 < x + y`, `−x log x − y log y` is the merged term plus `x + y` times the entropy of the
  proportions `(x / (x + y), y / (x + y))`.
* `Faddeev.eq_sum_negMulLog_of_two` — an index symmetric at probability vectors and obeying the
  pairwise recursion, which equals `Σ_i −p_i log p_i` at every two-outcome probability vector,
  equals it at every probability vector of every arity. No continuity and no calibration is asked.
* `Faddeev.eq_sum_negMulLog_of_continuousOn_two` — an index symmetric at probability vectors,
  obeying the pairwise recursion, continuous on the two-outcome simplex, and worth `log n` on the
  uniform law of every arity `n > 0`, equals `Σ_i −p_i log p_i` at every probability vector of
  every arity.

## Modeling decisions

* The hypotheses are those of `Faddeev.eq_sum_negMulLog_of_faddeev_on_simplex` with the
  continuity requirement cut down to the two-outcome index: `ContinuousOn (ψ 2)` on the simplex
  `{p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`. Symmetry is asked only at probability vectors, the
  recursion only at probability vectors whose merged pair has positive mass.
* The two-outcome case reads the index through `Faddeev.simplexRetraction`: the composite agrees
  with the index on the simplex, is symmetric on the whole space and has a continuous two-outcome
  member, which is what `Faddeev.eq_entropy_of_uniformGrouping` asks at the one arity two.
* The other arities follow by induction on the arity through the recursion; symmetry first moves
  a positive coordinate to the last place, so the merged pair always has positive mass.
* The entropy is written `∑ i, Real.negMulLog (p i)`, in natural logarithms.

## Scope

The calibration `ψ n (uniform) = log n` is a hypothesis at EVERY arity in
`Faddeev.eq_sum_negMulLog_of_continuousOn_two`; Faddeev's theorem asks it at two outcomes only,
and that reduction is not made here. The conclusions concern probability vectors only; off the
simplex nothing is said. No witness shows any hypothesis indispensable.

## References

* D. K. Faddeev, *On the concept of entropy of a finite probabilistic scheme*, Uspekhi Mat. Nauk
  11 (1956), no. 1, 227–231 (the theorem with calibration at two outcomes).

## Tags

entropy, Faddeev, grouping axiom, recursion, characterization, uniqueness, negMulLog
-/

@[expose] public section

open scoped BigOperators

namespace Faddeev

/-- **The entropy obeys the pairwise recursion.** Splitting a mass `x + y > 0` into `x` and `y`
adds `x + y` times the entropy of the proportions. -/
theorem negMulLog_add_negMulLog_eq {x y : ℝ} (hxy : 0 < x + y) :
    Real.negMulLog x + Real.negMulLog y
      = Real.negMulLog (x + y)
        + (x + y) * (Real.negMulLog (x / (x + y)) + Real.negMulLog (y / (x + y))) := by
  set s := x + y with hs
  have hx : x = s * (x / s) := by field_simp
  have hy : y = s * (y / s) := by field_simp
  conv_lhs => rw [hx, hy, Real.negMulLog_mul, Real.negMulLog_mul]
  have h1 : x / s + y / s = 1 := by rw [← add_div, div_self hxy.ne']
  linear_combination Real.negMulLog s * h1

/-- **The two-outcome index decides every arity.** An index symmetric at probability vectors,
obeying the pairwise recursion, and equal to `Σ_i −p_i log p_i` at every two-outcome probability
vector equals it at every probability vector of every arity. -/
theorem eq_sum_negMulLog_of_two (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (htwo : ∀ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ψ 2 p = ∑ i, Real.negMulLog (p i))
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) := by
  have hone : ψ 1 (fun _ => (1 : ℝ)) = 0 := by
    have h := hgroup 0 Fin.elim0 1 0 (fun i => i.elim0) zero_le_one le_rfl (by norm_num)
      (by simp)
    have e1 : (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) (1 : ℝ)) (0 : ℝ) : Fin 2 → ℝ)
        = ![1 / (1 + 0), 0 / (1 + 0)] := by
      funext i
      fin_cases i <;> simp [Fin.snoc]
    have e2 : (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) ((1 : ℝ) + 0) : Fin 1 → ℝ) = fun _ => 1 := by
      funext i
      fin_cases i
      simp [Fin.snoc]
    rw [e1, e2] at h
    linarith
  have main : ∀ (k : ℕ) (p : Fin (k + 1) → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ψ (k + 1) p = ∑ i, Real.negMulLog (p i) := by
    intro k
    induction k with
    | zero =>
      intro p hp hsum
      have hp1 : p = fun _ => 1 := by
        funext i
        fin_cases i
        simpa using hsum
      subst hp1
      simp [hone]
    | succ k ih =>
      intro p hp hsum
      obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
        by_contra h
        simp only [not_exists, not_lt] at h
        have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
        linarith
      set σ := Equiv.swap i (Fin.last (k + 1)) with hσ
      set q := p ∘ σ with hqdef
      have hq : ∀ j, 0 ≤ q j := fun j => hp _
      have hqsum : ∑ j, q j = 1 := by
        rw [hqdef, ← hsum]
        exact Equiv.sum_comp σ p
      have hqlast : 0 < q (Fin.last (k + 1)) := by
        simp [hqdef, hσ, Equiv.swap_apply_right, hi]
      rw [← hsym _ σ p hp hsum,
        show ∑ j, Real.negMulLog (p j) = ∑ j, Real.negMulLog (q j) from
          (Equiv.sum_comp σ fun j => Real.negMulLog (p j)).symm]
      clear_value q
      set r : Fin k → ℝ := Fin.init (Fin.init q) with hr
      set x : ℝ := Fin.init q (Fin.last k) with hx
      set y : ℝ := q (Fin.last (k + 1)) with hy
      have hqe : q = Fin.snoc (Fin.snoc r x) y := by
        rw [hr, hx, hy, Fin.snoc_init_self, Fin.snoc_init_self]
      clear_value r x y
      subst hqe
      have hr0 : ∀ j, 0 ≤ r j := fun j => by
        simpa using hq (Fin.castSucc (Fin.castSucc j))
      have hx0 : 0 ≤ x := by simpa using hq (Fin.castSucc (Fin.last k))
      have hy0 : 0 ≤ y := hqlast.le
      have hxy : 0 < x + y := by linarith
      have hs : (∑ j, r j) + (x + y) = 1 := by
        rw [sum_snoc, sum_snoc] at hqsum
        linarith
      rw [← hqdef, hgroup k r x y hr0 hx0 hy0 hxy hs]
      rw [ih (Fin.snoc r (x + y)) ?_ (by rw [sum_snoc]; exact hs)]
      · rw [htwo ![x / (x + y), y / (x + y)] ?_ ?_]
        · have e1 : ∑ j, Real.negMulLog ((Fin.snoc (Fin.snoc r x) y : Fin (k + 2) → ℝ) j)
              = ∑ j, Real.negMulLog (r j) + Real.negMulLog x + Real.negMulLog y := by
            simp [Fin.sum_univ_castSucc]
          have e2 : ∑ j, Real.negMulLog ((Fin.snoc r (x + y) : Fin (k + 1) → ℝ) j)
              = ∑ j, Real.negMulLog (r j) + Real.negMulLog (x + y) := by
            simp [Fin.sum_univ_castSucc]
          rw [e1, e2, Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          linear_combination -negMulLog_add_negMulLog_eq hxy
        · intro j
          fin_cases j <;> simp [div_nonneg, hx0, hy0, hxy.le]
        · simp [Fin.sum_univ_two, ← add_div, div_self hxy.ne']
      · intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp [hxy.le]
        · simp [hr0 j]
  rcases n with _ | k
  · simp at hsum
  · exact main k p hp hsum

/-- **Continuity at two outcomes suffices.** An index symmetric at probability vectors,
continuous on the two-outcome simplex, obeying the pairwise recursion and worth `log n` on the
uniform law of every arity `n > 0` equals `Σ_i −p_i log p_i` at every probability vector of every
arity. The two-outcome case comes from the block-splitting clause read through the retraction
onto the simplex; the other arities by induction through the recursion. -/
theorem eq_sum_negMulLog_of_continuousOn_two (ψ : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (hsym : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) →
      ∑ i, p i = 1 → ψ n (p ∘ σ) = ψ n p)
    (hcont : ContinuousOn (ψ 2) {p : Fin 2 → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1})
    (hgroup : ∀ (n : ℕ) (r : Fin n → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      ψ (n + 2) (Fin.snoc (Fin.snoc r x) y)
        = ψ (n + 1) (Fin.snoc r (x + y)) + (x + y) * ψ 2 ![x / (x + y), y / (x + y)])
    (hcal : ∀ n : ℕ, 0 < n → ψ n (fun _ => ((n : ℝ))⁻¹) = Real.log n)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ψ n p = ∑ i, Real.negMulLog (p i) := by
  refine eq_sum_negMulLog_of_two ψ hsym hgroup (fun q hq hqs => ?_) n p hp hsum
  set χ : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n q => ψ n (simplexRetraction q) with hχ
  have hfix : ∀ {m : ℕ} (q : Fin m → ℝ), (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → χ m q = ψ m q :=
    fun q hq hs => by simp only [hχ, simplexRetraction_of_mem hq hs]
  have hsymχ : ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)) (q : Fin m → ℝ), χ m (q ∘ σ) = χ m q := by
    intro m σ q
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact congrArg _ (Subsingleton.elim _ _)
    · obtain ⟨h0, h1⟩ := simplexRetraction_mem hm q
      simp only [hχ, simplexRetraction_comp_perm]
      exact hsym m σ _ h0 h1
  have hcalχ : ∀ m : ℕ, 0 < m → χ m (fun _ => ((m : ℝ))⁻¹) = Real.log m := by
    intro m hm
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [hfix _ (fun _ => inv_nonneg.mpr hm'.le) (by simp [hm'.ne'])]
    exact hcal m hm
  have honeχ : χ 1 (fun _ => (1 : ℝ)) = 0 := by simpa using hcalχ 1 Nat.one_pos
  have hrecχ : ∀ (m : ℕ) (r : Fin m → ℝ) (x y : ℝ), (∀ i, 0 ≤ r i) → 0 ≤ x → 0 ≤ y →
      0 < x + y → (∑ i, r i) + (x + y) = 1 →
      χ (m + 2) (Fin.snoc (Fin.snoc r x) y)
        = χ (m + 1) (Fin.snoc r (x + y)) + (x + y) * χ 2 ![x / (x + y), y / (x + y)] := by
    intro m r x y hr hx hy hxy hs
    rw [hfix _ ?_ ?_, hfix _ ?_ ?_, hfix _ ?_ ?_]
    · exact hgroup m r x y hr hx hy hxy hs
    · intro i
      fin_cases i <;> simp [div_nonneg, hx, hy, hxy.le]
    · simp [Fin.sum_univ_two, ← add_div, div_self hxy.ne']
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hxy.le]
      · simp [hr j]
    · rw [sum_snoc]
      exact hs
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hy]
      · refine Fin.lastCases ?_ (fun k => ?_) j
        · simp [hx]
        · simp [hr k]
    · rw [sum_snoc, sum_snoc]
      linarith
  have hcontχ : Continuous (χ 2) :=
    hcont.comp_continuous (continuous_simplexRetraction 2)
      fun q => simplexRetraction_mem (by norm_num) q
  rw [← hfix q hq hqs,
    eq_entropy_of_uniformGrouping hcontχ hcalχ
      (fun l N a ha hN => uniformGrouping_of_faddeev hsymχ honeχ hrecχ l N a ha hN) q hq hqs]
  rfl

end Faddeev
