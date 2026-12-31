/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.RungForcing
import Mathlib.Algebra.Order.Star.Real

/-!
# Monotonicity of the rung average: in its entries on [−1, 0], and in its index

`PricedGrammars.lehmerOf` is the rung average

    `lehmerOf r v = (Σ_i v_i ^ (r+1)) / (Σ_i v_i ^ r)`,

the Lehmer mean of index `r + 1`, and `IsMonotoneRung r` says that raising entries of a strictly
positive vector never lowers it (both from `PricedGrammars.Pricing.RungForcing`, where
monotonicity is shown to fail strictly below `r = −1`). This module settles monotonicity in the
entries on the whole rung line — every rung in `[−1, 0]` is monotone, no positive rung is, so the
monotone rungs are exactly `[−1, 0]` — and proves that the whole family is monotone in its index.

## Main results

### Monotonicity in the entries

* `isMonotoneRung_of_mem_Icc` — **every rung in `[−1, 0]` is monotone**: at every production
  count, raising entries of a strictly positive vector never lowers `lehmerOf r`.
* `lehmerOf_update_mono` — the single-coordinate form: raising one entry of a strictly
  positive vector never lowers the rung average, for `r ∈ [−1, 0]`.
* `lehmerOf_pair_lt_of_pos` — the explicit two-production instance: at `r > 0`, with
  `c = 2^r` and `T = 3c/(c − 1) + 1`, `L_r(2, T) < L_r(1, T)`, so raising a production
  charge strictly lowers the rung average.
* `not_isMonotoneRung_of_pos` — **no positive rung is monotone.**
* `isMonotoneRung_iff` — **the monotone rungs are exactly `[−1, 0]`**, on the whole rung line.

### Monotonicity in the index

* `sum_rpow_mul_sum_rpow_le` — the symmetrised finite-sum inequality, for a strictly positive
  vector and `d ≥ 0` (any finite index type, any real `a`): writing `S_t = Σ_i v_i ^ t`,

      `2·(S_{a+d+1}·S_a − S_{a+1}·S_{a+d})
         = Σ_{i,j} v_i^a v_j^a (v_i − v_j)(v_i^d − v_j^d) ≥ 0`,

  each summand nonnegative because `v_i − v_j` and `v_i^d − v_j^d` carry the same sign.
* `lehmerOf_mono_index` — **the rung average is monotone in its index**: on a strictly positive
  vector over a nonempty finite index type, `r ≤ r'` gives `lehmerOf r v ≤ lehmerOf r' v`.

## Modeling decisions

* **The objects are vectors of positive reals.** `lehmerOf` and `IsMonotoneRung` are stated for
  an arbitrary strictly positive vector (indexed by `Fin n` at every `n` for `IsMonotoneRung`, by
  any `Fintype` for the index monotonicity); reading the entries as the production charges of a
  rule is an interpretation, and nothing here asks for a unit charge per
  production, so the results read the same at every charge whose production charges are
  positive. No grammar enters.
* Real powers are `Real.rpow`, which is why strict positivity (not mere nonnegativity) is
  assumed.
* Monotonicity is the order-theoretic statement (pointwise `v ≤ v'` gives
  `lehmerOf r v ≤ lehmerOf r v'`), not a derivative sign.
* **The counterexample at a positive rung** is a single explicit pair of two-entry vectors per
  rung, with an explicit threshold rather than an asymptotic one. The mechanism: at a positive
  rung the large value `T` is over-represented in the rung law `∝ v^r`, so adding mass at the
  small value moves the rung law, and the loss on the rung law beats the gain on the raised
  coordinate once `T` is large.

## Scope

* Monotonicity, in the entries and in the index, is weak (`≤`); no strict-increase statement is
  made, in particular none for a non-constant vector.
* Every statement needs strict positivity of the vector; vectors with zero entries are not
  covered.
* The failure at `r > 0` is shown at production count two only; that suffices to refute
  `IsMonotoneRung r`, which quantifies over every production count. Nothing is claimed about
  which vectors of a given larger production count are counterexamples, nor about the size of the
  decrease at a positive rung.
* No comparison with the geometric mean, and no rule-level statement, is made here.

## Implementation notes

The route on `[−1, 0]` is derivative-free: raise one coordinate at a time
(`lehmerOf_update_mono`), each step a two-block fraction comparison (`lehmer_frac_mono`), and
telescope over the coordinates. At a positive rung, with `c = 2^r > 1` the witness is
`T = 3c/(c − 1) + 1`, for which `T·(c − 1) = 4c − 1`. Production count two is the smallest at
which monotonicity can fail: at one production the rung average is the entry itself.

## Tags

witness, Lehmer mean, power mean, harmonic mean, geometric mean, monotonicity, rung, counterexample
-/

@[expose] public section
section IndexMonotone

open scoped BigOperators

namespace PricedGrammars

/-! ### The symmetrised finite-sum inequality -/

/-- **The ladder inequality, in finite-sum form.** For a strictly positive
vector and `d ≥ 0`,
`(Σ v^{a+1})·(Σ v^{a+d}) ≤ (Σ v^{a+d+1})·(Σ v^a)`. Symmetrising the difference
of the two double sums leaves `½ Σ_{i,j} v_i^a v_j^a (v_i − v_j)(v_i^d − v_j^d)`,
whose summands are nonnegative because the two differences carry the same
sign. -/
theorem sum_rpow_mul_sum_rpow_le {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {a d : ℝ} (hd : 0 ≤ d) :
    (∑ i, (v i) ^ (a + 1)) * (∑ j, (v j) ^ (a + d))
      ≤ (∑ i, (v i) ^ (a + d + 1)) * (∑ j, (v j) ^ a) := by
  have e1 : ∀ i, (v i) ^ (a + 1) = (v i) ^ a * v i := fun i =>
    Real.rpow_add_one (hv i).ne' a
  have ed : ∀ i, (v i) ^ (a + d) = (v i) ^ a * (v i) ^ d := fun i =>
    Real.rpow_add (hv i) a d
  have ed1 : ∀ i, (v i) ^ (a + d + 1) = (v i) ^ a * (v i) ^ d * v i := fun i => by
    rw [Real.rpow_add_one (hv i).ne' (a + d), Real.rpow_add (hv i) a d]
  set F : ι → ι → ℝ := fun i j =>
    (v i) ^ a * (v j) ^ a * v i * ((v i) ^ d - (v j) ^ d) with hF
  have hsym : ∑ i, ∑ j, F i j = ∑ i, ∑ j, F j i := Finset.sum_comm
  have hnn : 0 ≤ ∑ i, ∑ j, (F i j + F j i) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hkey : F i j + F j i
        = (v i) ^ a * (v j) ^ a * ((v i - v j) * ((v i) ^ d - (v j) ^ d)) := by
      simp only [hF]; ring
    have hprod : 0 ≤ (v i - v j) * ((v i) ^ d - (v j) ^ d) := by
      rcases le_total (v i) (v j) with h | h
      · have hdd : (v i) ^ d ≤ (v j) ^ d := Real.rpow_le_rpow (hv i).le h hd
        nlinarith
      · have hdd : (v j) ^ d ≤ (v i) ^ d := Real.rpow_le_rpow (hv j).le h hd
        nlinarith
    rw [hkey]
    exact mul_nonneg (mul_pos (Real.rpow_pos_of_pos (hv i) a)
      (Real.rpow_pos_of_pos (hv j) a)).le hprod
  have hsplit : ∑ i, ∑ j, (F i j + F j i)
      = (∑ i, ∑ j, F i j) + ∑ i, ∑ j, F j i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have hexp : ∑ i, ∑ j, F i j
      = (∑ i, (v i) ^ a * (v i) ^ d * v i) * (∑ j, (v j) ^ a)
        - (∑ i, (v i) ^ a * v i) * (∑ j, (v j) ^ a * (v j) ^ d) := by
    rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hF]; ring
  rw [hsplit, ← hsym, hexp] at hnn
  simp only [e1, ed, ed1]
  linarith

/-! ### The ladder -/

/-- **The rung ladder is monotone in its index.** On a strictly positive
vector, raising the rung never lowers the rung average. -/
theorem lehmerOf_mono_index {ι : Type*} [Fintype ι] [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {r r' : ℝ} (hrr' : r ≤ r') :
    lehmerOf r v ≤ lehmerOf r' v := by
  have hSr : (0 : ℝ) < ∑ i, (v i) ^ r :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hv i) r) Finset.univ_nonempty
  have hSr' : (0 : ℝ) < ∑ i, (v i) ^ r' :=
    Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hv i) r') Finset.univ_nonempty
  have h := sum_rpow_mul_sum_rpow_le (v := v) hv (a := r) (d := r' - r) (by linarith)
  rw [show r + (r' - r) + 1 = r' + 1 by ring, show r + (r' - r) = r' by ring] at h
  rw [lehmerOf, lehmerOf, div_le_div_iff₀ hSr hSr']
  exact h

end PricedGrammars

end IndexMonotone

section EntryMonotone

open scoped BigOperators

namespace PricedGrammars

/-- **The single-coordinate step.** For `−1 ≤ r ≤ 0`, `A, B ≥ 0` and `0 < x ≤ y`, raising the moving
coordinate does not lower the two-block Lehmer fraction:
`(x^{r+1} + A)/(x^r + B) ≤ (y^{r+1} + A)/(y^r + B)`. -/
lemma lehmer_frac_mono {r A B x y : ℝ} (hr1 : -1 ≤ r) (hr0 : r ≤ 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 < x) (hxy : x ≤ y) :
    (x ^ (r + 1) + A) / (x ^ r + B) ≤ (y ^ (r + 1) + A) / (y ^ r + B) := by
  have hx0 : (0 : ℝ) < x := hx
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hx0 hxy
  have hxr : (0 : ℝ) < x ^ r := Real.rpow_pos_of_pos hx0 r
  have hyr : (0 : ℝ) < y ^ r := Real.rpow_pos_of_pos hy0 r
  have hdx : (0 : ℝ) < x ^ r + B := by linarith
  have hdy : (0 : ℝ) < y ^ r + B := by linarith
  rw [div_le_div_iff₀ hdx hdy]
  have h1 : y ^ r ≤ x ^ r := Real.rpow_le_rpow_of_nonpos hx0 hxy hr0
  have h2 : x ^ (r + 1) ≤ y ^ (r + 1) :=
    Real.rpow_le_rpow hx0.le hxy (by linarith)
  have hxr1 : x ^ (r + 1) = x ^ r * x := Real.rpow_add_one hx0.ne' r
  have hyr1 : y ^ (r + 1) = y ^ r * y := Real.rpow_add_one hy0.ne' r
  have h3 : x ^ r * y ^ r * (x - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hxr hyr).le (by linarith)
  have ha' : A * y ^ r ≤ A * x ^ r := mul_le_mul_of_nonneg_left h1 hA
  have hb' : B * x ^ (r + 1) ≤ B * y ^ (r + 1) :=
    mul_le_mul_of_nonneg_left h2 hB
  rw [hxr1, hyr1] at hb' ⊢
  nlinarith [ha', hb', h3]

/-- Raising a single coordinate of a strictly positive vector of production charges never lowers the
Lehmer average, at every rung in `[−1, 0]`. -/
lemma lehmerOf_update_mono {r : ℝ} (hr1 : -1 ≤ r) (hr0 : r ≤ 0) {n : ℕ}
    {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (i : Fin n) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) :
    lehmerOf r (Function.update w i x) ≤ lehmerOf r (Function.update w i y) := by
  have hsum : ∀ (t c : ℝ), ∑ j, (Function.update w i c j) ^ t
      = c ^ t + ∑ j ∈ Finset.univ.erase i, (w j) ^ t := by
    intro t c
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj =>
      by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hA : 0 ≤ ∑ j ∈ Finset.univ.erase i, (w j) ^ (r + 1) :=
    Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (hw j) _).le
  have hB : 0 ≤ ∑ j ∈ Finset.univ.erase i, (w j) ^ r :=
    Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (hw j) _).le
  rw [lehmerOf, lehmerOf, hsum (r + 1) x, hsum r x, hsum (r + 1) y, hsum r y]
  exact lehmer_frac_mono hr1 hr0 hA hB hx hxy

/-- **Sufficiency: every rung in `[−1, 0]` is monotone.** Raising the
production charges never lowers the Lehmer average at any rung between the
harmonic and the arithmetic one — the sufficiency half of the forcing pair, at
every production count, by a one-coordinate-at-a-time telescope. -/
theorem isMonotoneRung_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 0) :
    IsMonotoneRung r := by
  obtain ⟨hr1, hr0⟩ := hr
  intro n v v' hv hle
  classical
  have hkey : ∀ s : Finset (Fin n),
      lehmerOf r v ≤ lehmerOf r (fun j => if j ∈ s then v' j else v j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      set w : Fin n → ℝ := fun j => if j ∈ s then v' j else v j with hwdef
      have hw1 : ∀ j, 0 < w j := by
        intro j
        simp only [hwdef]
        split
        · exact lt_of_lt_of_le (hv j) (hle j)
        · exact hv j
      have hnew : (fun j => if j ∈ insert i s then v' j else v j)
          = Function.update w i (v' i) := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [Function.update_self, Finset.mem_insert]
        · simp [hwdef, Finset.mem_insert, hji]
      have hold : w = Function.update w i (v i) := by
        funext j
        by_cases hji : j = i
        · subst hji
          simp [Function.update_self, hwdef, his]
        · simp [Function.update_of_ne hji]
      have hstep : lehmerOf r w ≤ lehmerOf r (Function.update w i (v' i)) := by
        have h := lehmerOf_update_mono hr1 hr0 hw1 i (hv i) (hle i)
        rwa [← hold] at h
      rw [hnew]
      exact le_trans ih hstep
  have hfin := hkey Finset.univ
  simpa using hfin

end PricedGrammars

end EntryMonotone

section PositiveRungFailure

open scoped BigOperators

namespace PricedGrammars

/-- **The explicit failure of monotonicity at a positive rung.** Fix `r > 0`,
put `c = 2^r`, and take `T = 3c/(c − 1) + 1`. Then the pointwise larger pair
`(2, T)` has the strictly smaller rung average:
`L_r(2, T) < L_r(1, T)`. -/
theorem lehmerOf_pair_lt_of_pos {r : ℝ} (hr : 0 < r) :
    lehmerOf r ![2, 3 * (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) + 1]
      < lehmerOf r ![1, 3 * (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) + 1] := by
  set c : ℝ := (2 : ℝ) ^ r with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) r
  have hc1 : 1 < c := by
    rw [hc]
    exact (Real.one_lt_rpow_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num, hr⟩)
  set T : ℝ := 3 * c / (c - 1) + 1 with hT
  have hcm : 0 < c - 1 := by linarith
  have hfrac : 0 < 3 * c / (c - 1) := div_pos (by linarith) hcm
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  -- `T·(c − 1) = 4c − 1`, the threshold the cross-multiplied inequality needs
  have hTthr : T * (c - 1) = 4 * c - 1 := by
    rw [hT, add_mul, div_mul_cancel₀ _ hcm.ne']
    ring
  set u : ℝ := T ^ r with hu
  have hupos : 0 < u := Real.rpow_pos_of_pos hTpos r
  have hu1 : 1 ≤ u := Real.one_le_rpow hT1 hr.le
  have hs : T ^ (r + 1) = u * T := Real.rpow_add_one hTpos.ne' r
  have h2 : (2 : ℝ) ^ (r + 1) = c * 2 := Real.rpow_add_one (by norm_num) r
  have hden1 : 0 < c + u := by linarith
  have hden2 : 0 < 1 + u := by linarith
  rw [lehmerOf_pair, lehmerOf_pair, Real.one_rpow, Real.one_rpow, hs, h2,
    div_lt_div_iff₀ hden1 hden2]
  -- goal: `(c·2 + u·T)·(1 + u) < (1 + u·T)·(c + u)`
  nlinarith [mul_pos hupos hTpos, mul_le_mul_of_nonneg_left hc1.le hupos.le,
    mul_pos hcpos hupos, hTthr, mul_pos hupos hcm]

/-- **No positive rung is monotone.** At every `r > 0` there is a pair of vectors of production
charges, one pointwise above the other, whose rung averages run the wrong way. -/
theorem not_isMonotoneRung_of_pos {r : ℝ} (hr : 0 < r) : ¬ IsMonotoneRung r := by
  intro hm
  set T : ℝ := 3 * (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) + 1 with hT
  have hc1 : 1 < (2 : ℝ) ^ r :=
    (Real.one_lt_rpow_iff_of_pos (by norm_num)).mpr (Or.inl ⟨by norm_num, hr⟩)
  have hT1 : 1 ≤ T := by
    rw [hT]
    have : 0 < 3 * (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 1) :=
      div_pos (by linarith [Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) r])
        (by linarith)
    linarith
  have hT0 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT1
  have hmono := hm 2 ![1, T] ![2, T]
    (fun i => by
      fin_cases i
      · norm_num
      · simpa using hT0)
    (fun i => by fin_cases i <;> norm_num)
  exact absurd hmono (not_le.mpr (lehmerOf_pair_lt_of_pos hr))

/-- **The monotone rungs, exactly.** Raising the production charges never
lowers the Lehmer average precisely on the closed interval from the harmonic
rung to the arithmetic one. -/
theorem isMonotoneRung_iff {r : ℝ} : IsMonotoneRung r ↔ r ∈ Set.Icc (-1 : ℝ) 0 := by
  refine ⟨fun h => ⟨neg_one_le_of_isMonotoneRung h, ?_⟩, isMonotoneRung_of_mem_Icc⟩
  by_contra hlt
  exact not_isMonotoneRung_of_pos (lt_of_not_ge hlt) h

end PricedGrammars

end PositiveRungFailure
