/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# What forces the rung

Two properties of the rung average `lehmerOf r` — monotonicity in the production charges, and
boundedness along a divergent ray beside a frozen entry — cut the rung line from opposite
sides: the witness bound holds exactly at and below the harmonic rung `r = −1`, and
monotonicity forces `−1 ≤ r`. So `r = −1` is the only rung that can carry both. The statements
are about the averaging operator on strictly positive vectors and carry no grammar
hypothesis.

## Main definitions

* `lehmerOf` — the Lehmer average at rung `r` of a positive vector of production charges.
* `IsMonotoneRung` — raising the production charges does not lower the
  average.
* `IsWitnessBounded` — in a two-entry vector, freezing one production charge and sending the
  other above it leaves the average bounded.

Both properties are stated over **strictly positive** vectors. Nothing
below asks a production to carry at least a unit of charge, so the two
constraints — and hence the rung they cut out — read the same however the
productions are charged.

## Main results

Subcriticality and the derivation semantics hold across the coherent mean-shape component
(`Skeleton.meanShapeOp_fixedPoint_coherent`, in
`PricedGrammars.Pricing.MeanShapeFixedPoints`), so they do not pick out a rung. Two OTHER
properties of the averaging operator do, and they cut the rung line from opposite sides.

* **Monotonicity** (`IsMonotoneRung`) — raising the production charges must
  not lower the average; this is the property a Kleene least-fixed-point argument uses. It
  **fails below `r = −1`** (`not_isMonotoneRung_of_lt_neg_one`): past that rung the average
  overshoots its own limit along a divergent ray and then falls back. Hence monotonicity forces
  `−1 ≤ r` (`neg_one_le_of_isMonotoneRung`).
* **The witness bound** (`IsWitnessBounded`) — holding one of two production charges fixed at
  some `a > 0` and sending the other up from `a` must leave the average bounded; this is the
  property that keeps a depth induction local. It holds **exactly at and below `r = −1`**
  (`isWitnessBounded_iff`).

Together, a rung both monotone and witness-bounded is `r = −1`, the harmonic rung; this
combination is not stated as a separate theorem here, and that `r = −1` is monotone is
`PricedGrammars.isMonotoneRung_of_mem_Icc` of `RungMonotone`.

## Modeling decisions

* **The averaging operator is the Lehmer average**
  `lehmerOf r v = Σ_i v_i^{r+1} / Σ_i v_i^r` of a positive vector of production charges — the
  expectation of the production charge under the rung weighting `∝ v^r`. The rung weighting is a
  row computed from the production charges; it is not installed as a law.
* **Scale-free.** Both properties are stated over strictly positive vectors, with no unit
  charge per production, so they read the same however the productions are charged.
* **Shapes.** `IsMonotoneRung` quantifies over vectors of every finite length `n`;
  `IsWitnessBounded` over two-entry vectors `![a, T]` with `T ≥ a`: the divergent entry runs
  above the fixed one, which is what the bound `2a` at and below `r = −1` uses.

## Scope

* **Monotonicity is settled only partly here.** It is refuted for every `r < −1`; for the rungs
  at and above `−1` nothing is claimed in this file (the exact monotone range is
  `isMonotoneRung_iff`).
* **The witness bound is a two-entry statement.** Longer vectors with several divergent
  entries are not treated.
* The results are about the averaging operator on positive vectors; they do not state that a
  grammar's fixed-point iteration fails at another rung, only that one of the two properties
  does.

## Tags

Lehmer mean, harmonic mean, rung, monotonicity, fixed point, skeleton
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

/-! ### The rung average -/

/-- The **Lehmer average at rung `r`** of a vector of production charges:
`Σ_i v_i^{r+1} / Σ_i v_i^r`, the expectation of the production charge under the rung
weighting `∝ v^r`. The rung `r = −1` is the harmonic mean and `r = 0` the
arithmetic mean. -/
noncomputable def lehmerOf {ι : Type*} [Fintype ι] (r : ℝ) (v : ι → ℝ) : ℝ :=
  (∑ i, (v i) ^ (r + 1)) / ∑ i, (v i) ^ r

/-- The rung average of a two-entry vector, written out. -/
lemma lehmerOf_pair (r a b : ℝ) :
    lehmerOf r ![a, b] = (a ^ (r + 1) + b ^ (r + 1)) / (a ^ r + b ^ r) := by
  rw [lehmerOf, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-! ### The two operator properties -/

/-- A rung is **monotone** when raising the production charges never lowers
the rung average. The production charges are only asked to be strictly positive: the rung reading
does not depend on a unit charge per production, so the property is scale-free and reads the same at
every charge. -/
def IsMonotoneRung (r : ℝ) : Prop :=
  ∀ (n : ℕ) (v v' : Fin n → ℝ), (∀ i, 0 < v i) → (∀ i, v i ≤ v' i) →
    lehmerOf r v ≤ lehmerOf r v'

/-- A rung is **witness-bounded** when holding one production charge fixed and sending another to
infinity leaves the rung average bounded. The fixed production charge is only asked to be strictly
positive (no unit charge), and the divergent one runs above it. -/
def IsWitnessBounded (r : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ T : ℝ, a ≤ T → lehmerOf r ![a, T] ≤ C

/-! ### The witness bound holds exactly at and below the harmonic rung -/

/-- **Sufficiency.** At and below `r = −1` the rung average along a divergent
ray is bounded: the exponent `r + 1` is nonpositive, so the numerator cannot
grow, while the fixed production charge alone bounds the denominator from below. -/
theorem isWitnessBounded_of_le_neg_one {r : ℝ} (hr : r ≤ -1) :
    IsWitnessBounded r := by
  intro a ha
  have har : (0 : ℝ) < a ^ r := Real.rpow_pos_of_pos ha r
  have hs : r + 1 ≤ 0 := by linarith
  refine ⟨2 * a, fun T hT => ?_⟩
  have hTp : (0 : ℝ) < T := lt_of_lt_of_le ha hT
  have hTr : (0 : ℝ) < T ^ r := Real.rpow_pos_of_pos hTp r
  have hTs : T ^ (r + 1) ≤ a ^ (r + 1) := Real.rpow_le_rpow_of_nonpos ha hT hs
  have has : a ^ (r + 1) = a ^ r * a := Real.rpow_add_one ha.ne' r
  have hden : (0 : ℝ) < a ^ r + T ^ r := by linarith
  rw [lehmerOf_pair, div_le_iff₀ hden]
  nlinarith [mul_pos ha hTr]

/-- **Necessity.** Above `r = −1` the ray average is unbounded: the numerator's
exponent is positive, so the average grows without bound however the
denominator is normalized. -/
theorem not_isWitnessBounded_of_neg_one_lt {r : ℝ} (hr : -1 < r) :
    ¬ IsWitnessBounded r := by
  intro hb
  obtain ⟨C, hC⟩ := hb 1 one_pos
  have hs : (0 : ℝ) < r + 1 := by linarith
  set e : ℝ := min 1 (r + 1) with he
  have hepos : (0 : ℝ) < e := lt_min one_pos hs
  -- along `a = 1` the ray average dominates `T^e/2`, with `e > 0`
  have hkey : ∀ T : ℝ, 1 ≤ T → T ^ e / 2 ≤ lehmerOf r ![1, T] := by
    intro T hT
    have hTp : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
    have hTr : (0 : ℝ) < T ^ r := Real.rpow_pos_of_pos hTp r
    have hTs : (0 : ℝ) < T ^ (r + 1) := Real.rpow_pos_of_pos hTp (r + 1)
    have hmul : T ^ (r + 1) = T ^ r * T := Real.rpow_add_one hTp.ne' r
    have hden : (0 : ℝ) < 1 + T ^ r := by linarith
    rw [lehmerOf_pair, Real.one_rpow, Real.one_rpow,
      div_le_div_iff₀ (by norm_num) hden]
    rcases le_or_gt 0 r with hr0 | hr0
    · -- `T^r ≥ 1`: the denominator is at most `2·T^r` and the average is `≥ T/2`
      have hemin : e = 1 := by rw [he]; exact min_eq_left (by linarith)
      have h1 : (1 : ℝ) ≤ T ^ r := Real.one_le_rpow hT hr0
      rw [hemin, Real.rpow_one]
      nlinarith [mul_le_mul_of_nonneg_right h1 hTp.le]
    · -- `T^r ≤ 1`: the denominator is at most `2` and the average is `≥ T^{r+1}/2`
      have hemin : e = r + 1 := by rw [he]; exact min_eq_right (by linarith)
      have h1 : T ^ r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT hr0.le
      rw [hemin]
      nlinarith [mul_le_mul_of_nonneg_left h1 hTs.le]
  have hlim : Tendsto (fun T : ℝ => T ^ e / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) (tendsto_rpow_atTop hepos)
  obtain ⟨T, hTC, hT1⟩ :=
    ((hlim.eventually_gt_atTop C).and (eventually_ge_atTop (1 : ℝ))).exists
  exact absurd (le_trans (hkey T hT1) (hC T hT1)) (not_le.mpr hTC)

/-- **The witness bound, exactly.** A rung is witness-bounded if and only if it
is at or below the harmonic rung. -/
theorem isWitnessBounded_iff {r : ℝ} : IsWitnessBounded r ↔ r ≤ -1 := by
  refine ⟨fun h => ?_, isWitnessBounded_of_le_neg_one⟩
  by_contra hlt
  exact not_isWitnessBounded_of_neg_one_lt (lt_of_not_ge hlt) h

/-! ### Monotonicity fails below the harmonic rung -/

/-- **Necessity for monotonicity.** Below `r = −1` the rung average of `(1, u)`
exceeds `1` at every `u > 1` yet tends to `1` as `u → ∞`, so it must fall
somewhere: monotonicity fails. -/
theorem not_isMonotoneRung_of_lt_neg_one {r : ℝ} (hr : r < -1) :
    ¬ IsMonotoneRung r := by
  intro hm
  have hr0 : r < 0 := by linarith
  have hs0 : r + 1 < 0 := by linarith
  set L : ℝ → ℝ := fun u => (1 + u ^ (r + 1)) / (1 + u ^ r) with hL
  have hval : ∀ u : ℝ, 1 ≤ u → lehmerOf r ![1, u] = L u := by
    intro u _
    rw [lehmerOf_pair, Real.one_rpow, Real.one_rpow]
  -- the value at `u = 2` is strictly above the limit
  have h2 : 1 < L 2 := by
    have hlt : (2 : ℝ) ^ r < (2 : ℝ) ^ (r + 1) :=
      Real.rpow_lt_rpow_left_iff (by norm_num) |>.mpr (by linarith)
    have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ r := by
      have := Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) r
      linarith
    rw [hL, lt_div_iff₀ hpos]
    linarith
  -- the limit along the ray is `1`
  have hnum : Tendsto (fun u : ℝ => 1 + u ^ (r + 1)) atTop (𝓝 1) := by
    have := tendsto_rpow_neg_atTop (y := -(r + 1)) (by linarith)
    simp only [neg_neg] at this
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add this
  have hden : Tendsto (fun u : ℝ => 1 + u ^ r) atTop (𝓝 1) := by
    have := tendsto_rpow_neg_atTop (y := -r) (by linarith)
    simp only [neg_neg] at this
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).add this
  have hlim : Tendsto L atTop (𝓝 1) := by
    have hdiv : Tendsto (fun u : ℝ => (1 + u ^ (r + 1)) / (1 + u ^ r)) atTop
        (𝓝 ((1 : ℝ) / 1)) := hnum.div hden one_ne_zero
    rw [hL]
    simpa using hdiv
  obtain ⟨u, huL, hu2⟩ :=
    ((hlim.eventually_lt_const h2).and (eventually_ge_atTop (2 : ℝ))).exists
  -- monotonicity would force the average not to fall
  have hmono := hm 2 ![1, 2] ![1, u]
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by
      fin_cases i
      · norm_num
      · simpa using hu2)
  rw [hval 2 (by norm_num), hval u (by linarith)] at hmono
  exact absurd hmono (not_le.mpr huL)

/-- Monotonicity forces the rung to be at or above the harmonic rung. -/
theorem neg_one_le_of_isMonotoneRung {r : ℝ} (h : IsMonotoneRung r) : -1 ≤ r := by
  by_contra hlt
  exact not_isMonotoneRung_of_lt_neg_one (lt_of_not_ge hlt) h

/-! ### The intersection is a point -/

/-! ### The rung average is the rung operator's value -/

end PricedGrammars
