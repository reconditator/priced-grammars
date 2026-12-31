/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import PricedGrammars.Classical.NonnegKernel.Riesz
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The action of a nonnegative kernel on real vectors

A nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) acts on functions with values in
`[0, ∞]` with no hypothesis. On a real vector `z : ι → ℝ`, of either sign, the action
`(K z) i = ∑' j, (K i j).toReal * z j` is meaningful when the entries of `K` are finite and every
row series converges (absolutely: in `ℝ` a summable series is absolutely summable). This module
packages that hypothesis as a predicate, proves linearity under it, defines real harmonic and
superharmonic vectors (with the summability built in) and their `s`-scaled forms, and ties them to
the `[0, ∞]` action: for a kernel with finite entries and finite `x`, `y` with `K • x`, `K • y`
finite, the real difference `x - y` is (super)harmonic exactly when `K • x + y = x + K • y`
(respectively `≤`) holds in `[0, ∞]`.

## Main definitions

* `NonnegKernel.RealSummable K z` — finite entries and a summable row series at every index.
* `NonnegKernel.realAction K z` — the real action `fun i => ∑' j, (K i j).toReal * z j`.
* `NonnegKernel.IsRealHarmonic`, `NonnegKernel.IsRealSuperharmonic` — `K z = z`, `K z ≤ z`,
  with `RealSummable K z`.
* `NonnegKernel.IsRealScaledHarmonic`, `NonnegKernel.IsRealScaledSuperharmonic` — `K z = s • z`,
  `K z ≤ s • z`, with `RealSummable K z`.

## Main results

* `NonnegKernel.realSummable_iff` — for finite entries, `RealSummable K z` iff the `[0, ∞]`
  action on `|z|` is finite at every index.
* `NonnegKernel.realAction_add`, `NonnegKernel.realAction_sub`, `NonnegKernel.realAction_smul` —
  linearity under `RealSummable`.
* `NonnegKernel.realAction_toReal` — for `K • y` finite at every index, the real action on
  `toReal ∘ y` is `toReal ∘ (K • y)`; `NonnegKernel.realSummable_toReal` — with finite entries
  and `y`, `K • y` finite at every index, `toReal ∘ y` is `RealSummable`.
* `NonnegKernel.isRealScaledHarmonic_toReal_sub_iff`,
  `NonnegKernel.isRealScaledSuperharmonic_toReal_sub_iff` — for finite entries, `x`, `y`,
  `K • x`, `K • y` finite at every index and `s` finite: `toReal ∘ x - toReal ∘ y` is real
  `s.toReal`-harmonic (superharmonic) iff `K • x + s • y = s • x + K • y` (`≤`) at every index;
  `NonnegKernel.isRealHarmonic_toReal_sub_iff`, `NonnegKernel.isRealSuperharmonic_toReal_sub_iff`
  at `s = 1`.
* `NonnegKernel.isRealHarmonic_toReal_iff`, `NonnegKernel.isRealSuperharmonic_toReal_iff`,
  `NonnegKernel.isRealScaledHarmonic_toReal_iff` — for a finite `h` with `K • h` finite and finite
  entries: `toReal ∘ h` is real harmonic, superharmonic, `s.toReal`-harmonic iff `h` is harmonic,
  excessive, `s`-harmonic (`s` finite).
* `NonnegKernel.isRealHarmonic_toReal_sub_iff_of_le`,
  `NonnegKernel.isRealSuperharmonic_toReal_sub_iff_of_le` — for finite entries, `y ≤ x` and `x`,
  `K • x` finite at every index, the real difference is (super)harmonic iff `x - y` is harmonic
  (excessive) in `[0, ∞]`.
* `NonnegKernel.ne_top_of_smul_ne_top` — an entry `K i j` is finite where `(K • x) i` is finite
  and `x j ≠ 0`.

## Modeling decisions

* Real readings go through `ENNReal.toReal`, which sends `∞` to `0`; every statement reading an
  entry or a value as a real number carries the finiteness that makes the reading faithful.
* The summability predicate asks for finite entries at every index, not only where `z j ≠ 0`:
  it is the hypothesis under which `(K i j).toReal` is the entry itself.
* The predicates `IsRealHarmonic` and its relatives include the summability, so that "the real
  vector `z` is harmonic" never holds by a junk value of a divergent series.

## Scope

* Only the action on real vectors and its link to the `[0, ∞]` action are given: no theory of
  signed harmonic functions (decomposition, uniqueness) is developed here.
* The bridges assume `x`, `y`, `K • x`, `K • y` finite at every index and the entries finite; the
  identity `NonnegKernel.realAction_toReal` alone needs only `K • y` finite.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 6.

## Tags

nonnegative kernel, real action, harmonic vector, superharmonic vector, summability

-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace ENNReal

/-- The real reading of an identity between finite numbers of `[0, ∞]`. -/
theorem toReal_sub_eq_mul_sub_iff {a b c d s : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) (hs : s ≠ ⊤) :
    a.toReal - b.toReal = s.toReal * (c.toReal - d.toReal) ↔ a + s * d = s * c + b := by
  rw [mul_sub, sub_eq_sub_iff_add_eq_add, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_add ha (ENNReal.mul_ne_top hs hd),
    ← ENNReal.toReal_add (ENNReal.mul_ne_top hs hc) hb,
    ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top hs hd⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hs hc, hb⟩)]

/-- The real reading of an inequality between finite numbers of `[0, ∞]`. -/
theorem toReal_sub_le_mul_sub_iff {a b c d s : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) (hs : s ≠ ⊤) :
    a.toReal - b.toReal ≤ s.toReal * (c.toReal - d.toReal) ↔ a + s * d ≤ s * c + b := by
  rw [mul_sub, sub_le_sub_iff, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_add ha (ENNReal.mul_ne_top hs hd),
    ← ENNReal.toReal_add (ENNReal.mul_ne_top hs hc) hb,
    ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨ha, ENNReal.mul_ne_top hs hd⟩)
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hs hc, hb⟩)]

end ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-! ## The real action -/

/-- The real action of `K` on `z` is meaningful: every entry of `K` is finite and every row
series `∑' j, (K i j).toReal * z j` is summable (hence absolutely summable, in `ℝ`). -/
def RealSummable (K : NonnegKernel ι) (z : ι → ℝ) : Prop :=
  ∀ i, (∀ j, K i j ≠ ⊤) ∧ Summable fun j => (K i j).toReal * z j

/-- The **real action** of a kernel on a real vector: `(K z) i = ∑' j, (K i j).toReal * z j`
(a junk value where `RealSummable K z` fails). -/
def realAction (K : NonnegKernel ι) (z : ι → ℝ) : ι → ℝ := fun i => ∑' j, (K i j).toReal * z j

/-- A real vector is **harmonic** for `K`: the real action is meaningful and `K z = z`. -/
def IsRealHarmonic (K : NonnegKernel ι) (z : ι → ℝ) : Prop :=
  RealSummable K z ∧ realAction K z = z

/-- A real vector is **superharmonic** for `K`: the real action is meaningful and `K z ≤ z`. -/
def IsRealSuperharmonic (K : NonnegKernel ι) (z : ι → ℝ) : Prop :=
  RealSummable K z ∧ realAction K z ≤ z

/-- A real vector is **`s`-harmonic** for `K`: the real action is meaningful and `K z = s • z`. -/
def IsRealScaledHarmonic (K : NonnegKernel ι) (s : ℝ) (z : ι → ℝ) : Prop :=
  RealSummable K z ∧ realAction K z = s • z

/-- A real vector is **`s`-superharmonic** for `K`: the real action is meaningful and
`K z ≤ s • z`. -/
def IsRealScaledSuperharmonic (K : NonnegKernel ι) (s : ℝ) (z : ι → ℝ) : Prop :=
  RealSummable K z ∧ realAction K z ≤ s • z

theorem realAction_apply (K : NonnegKernel ι) (z : ι → ℝ) (i : ι) :
    realAction K z i = ∑' j, (K i j).toReal * z j := rfl

theorem isRealHarmonic_iff_scaled {K : NonnegKernel ι} {z : ι → ℝ} :
    IsRealHarmonic K z ↔ IsRealScaledHarmonic K 1 z := by
  simp [IsRealHarmonic, IsRealScaledHarmonic]

theorem isRealSuperharmonic_iff_scaled {K : NonnegKernel ι} {z : ι → ℝ} :
    IsRealSuperharmonic K z ↔ IsRealScaledSuperharmonic K 1 z := by
  simp [IsRealSuperharmonic, IsRealScaledSuperharmonic]

/-- With finite entries, the real action on `z` is meaningful iff the `[0, ∞]` action on `|z|`
is finite at every index. -/
theorem realSummable_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) {z : ι → ℝ} :
    RealSummable K z ↔ ∀ i, (K • fun j => ENNReal.ofReal |z j|) i ≠ ⊤ := by
  have hterm : ∀ i j, ENNReal.ofReal |(K i j).toReal * z j| = K i j * ENNReal.ofReal |z j| := by
    intro i j
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hK i j)]
  refine ⟨fun h i => ?_, fun h i => ⟨hK i, ?_⟩⟩
  · rw [smul_apply, ← tsum_congr (hterm i), ← ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _)
      ((summable_abs_iff).2 (h i).2)]
    exact ENNReal.ofReal_ne_top
  · have hs := ENNReal.summable_toReal (h i)
    simp only [← hterm i, ENNReal.toReal_ofReal (abs_nonneg _)] at hs
    exact (summable_abs_iff).1 hs

theorem RealSummable.add {K : NonnegKernel ι} {z w : ι → ℝ} (hz : RealSummable K z)
    (hw : RealSummable K w) : RealSummable K (z + w) := fun i =>
  ⟨(hz i).1, by simpa [mul_add] using (hz i).2.add (hw i).2⟩

theorem RealSummable.sub {K : NonnegKernel ι} {z w : ι → ℝ} (hz : RealSummable K z)
    (hw : RealSummable K w) : RealSummable K (z - w) := fun i =>
  ⟨(hz i).1, by simpa [mul_sub] using (hz i).2.sub (hw i).2⟩

theorem RealSummable.const_smul {K : NonnegKernel ι} {z : ι → ℝ} (hz : RealSummable K z)
    (c : ℝ) : RealSummable K (c • z) := fun i =>
  ⟨(hz i).1, by simpa [mul_left_comm] using (hz i).2.mul_left c⟩

/-- The real action is additive on meaningful vectors. -/
theorem realAction_add {K : NonnegKernel ι} {z w : ι → ℝ} (hz : RealSummable K z)
    (hw : RealSummable K w) : realAction K (z + w) = realAction K z + realAction K w := by
  funext i
  simp only [realAction_apply, Pi.add_apply, mul_add]
  exact (hz i).2.tsum_add (hw i).2

/-- The real action commutes with differences of meaningful vectors. -/
theorem realAction_sub {K : NonnegKernel ι} {z w : ι → ℝ} (hz : RealSummable K z)
    (hw : RealSummable K w) : realAction K (z - w) = realAction K z - realAction K w := by
  funext i
  simp only [realAction_apply, Pi.sub_apply, mul_sub]
  exact (hz i).2.tsum_sub (hw i).2

/-- The real action is homogeneous (no hypothesis). -/
theorem realAction_smul (K : NonnegKernel ι) (c : ℝ) (z : ι → ℝ) :
    realAction K (c • z) = c • realAction K z := by
  funext i
  simp only [realAction_apply, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  exact tsum_congr fun j => by ring

/-! ## The bridge to the `[0, ∞]` action -/

/-- An entry is finite where the action on `x` is finite and `x` does not vanish. -/
theorem ne_top_of_smul_ne_top {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {i j : ι}
    (h : (K • x) i ≠ ⊤) (hx : x j ≠ 0) : K i j ≠ ⊤ := by
  intro hK
  have hle : K i j * x j ≤ (K • x) i := ENNReal.le_tsum (f := fun j => K i j * x j) j
  rw [hK, ENNReal.top_mul hx] at hle
  exact h (top_le_iff.1 hle)

/-- The real action on `toReal ∘ y` is `toReal` of the `[0, ∞]` action, wherever the latter is
finite. -/
theorem realAction_toReal {K : NonnegKernel ι} {y : ι → ℝ≥0∞} (hKy : ∀ i, (K • y) i ≠ ⊤) :
    realAction K (fun j => (y j).toReal) = fun i => ((K • y) i).toReal := by
  funext i
  rw [realAction_apply, smul_apply, ENNReal.tsum_toReal_eq]
  · exact tsum_congr fun j => (ENNReal.toReal_mul).symm
  · intro j
    exact ne_top_of_le_ne_top (hKy i) (ENNReal.le_tsum (f := fun j => K i j * y j) j)

/-- With finite entries, `toReal ∘ y` is a meaningful argument of the real action when `y` and
`K • y` are finite at every index. -/
theorem realSummable_toReal {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤) {y : ι → ℝ≥0∞}
    (hy : ∀ i, y i ≠ ⊤) (hKy : ∀ i, (K • y) i ≠ ⊤) :
    RealSummable K (fun j => (y j).toReal) := by
  rw [realSummable_iff hK]
  intro i
  have h : (fun j => ENNReal.ofReal |(y j).toReal|) = y := by
    funext j
    rw [abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hy j)]
  rw [h]
  exact hKy i

/-- The real action on a difference `toReal ∘ x - toReal ∘ y` of finite functions whose images
under `K` are finite, with finite entries: it is meaningful and equals
`toReal ∘ (K • x) - toReal ∘ (K • y)`. -/
theorem realAction_toReal_sub {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) (hy : ∀ i, y i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤)
    (hKy : ∀ i, (K • y) i ≠ ⊤) :
    RealSummable K (fun i => (x i).toReal - (y i).toReal) ∧
      realAction K (fun i => (x i).toReal - (y i).toReal) =
        fun i => ((K • x) i).toReal - ((K • y) i).toReal := by
  have hsx := realSummable_toReal hK hx hKx
  have hsy := realSummable_toReal hK hy hKy
  refine ⟨hsx.sub hsy, ?_⟩
  have h := realAction_sub hsx hsy
  rw [realAction_toReal hKx, realAction_toReal hKy] at h
  exact h

/-- **The bridge, `s`-harmonic form.** For finite entries, finite `x`, `y` with `K • x`, `K • y`
finite and finite `s`: `toReal ∘ x - toReal ∘ y` is real `s.toReal`-harmonic iff
`K • x + s • y = s • x + K • y` at every index. -/
theorem isRealScaledHarmonic_toReal_sub_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) (hy : ∀ i, y i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤)
    (hKy : ∀ i, (K • y) i ≠ ⊤) {s : ℝ≥0∞} (hs : s ≠ ⊤) :
    IsRealScaledHarmonic K s.toReal (fun i => (x i).toReal - (y i).toReal) ↔
      ∀ i, (K • x) i + s * y i = s * x i + (K • y) i := by
  obtain ⟨hsum, hact⟩ := realAction_toReal_sub hK hx hy hKx hKy
  simp only [IsRealScaledHarmonic, hsum, hact, true_and, funext_iff, Pi.smul_apply, smul_eq_mul]
  exact forall_congr' fun i =>
    ENNReal.toReal_sub_eq_mul_sub_iff (hKx i) (hKy i) (hx i) (hy i) hs

/-- **The bridge, `s`-superharmonic form.** For finite entries, finite `x`, `y` with `K • x`,
`K • y` finite and finite `s`: `toReal ∘ x - toReal ∘ y` is real `s.toReal`-superharmonic iff
`K • x + s • y ≤ s • x + K • y` at every index. -/
theorem isRealScaledSuperharmonic_toReal_sub_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) (hy : ∀ i, y i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤)
    (hKy : ∀ i, (K • y) i ≠ ⊤) {s : ℝ≥0∞} (hs : s ≠ ⊤) :
    IsRealScaledSuperharmonic K s.toReal (fun i => (x i).toReal - (y i).toReal) ↔
      ∀ i, (K • x) i + s * y i ≤ s * x i + (K • y) i := by
  obtain ⟨hsum, hact⟩ := realAction_toReal_sub hK hx hy hKx hKy
  simp only [IsRealScaledSuperharmonic, hsum, hact, true_and, Pi.le_def, Pi.smul_apply,
    smul_eq_mul]
  exact forall_congr' fun i =>
    ENNReal.toReal_sub_le_mul_sub_iff (hKx i) (hKy i) (hx i) (hy i) hs

/-- **The bridge, harmonic form**: for a kernel with finite entries and `x`, `y`, `K • x`, `K • y`
finite at every index, `toReal ∘ x - toReal ∘ y` is real harmonic iff `K • x + y = x + K • y` at
every index. -/
theorem isRealHarmonic_toReal_sub_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) (hy : ∀ i, y i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤)
    (hKy : ∀ i, (K • y) i ≠ ⊤) :
    IsRealHarmonic K (fun i => (x i).toReal - (y i).toReal) ↔
      ∀ i, (K • x) i + y i = x i + (K • y) i := by
  rw [isRealHarmonic_iff_scaled, ← ENNReal.toReal_one,
    isRealScaledHarmonic_toReal_sub_iff hK hx hy hKx hKy ENNReal.one_ne_top]
  simp only [one_mul]

/-- **The bridge, superharmonic form**: for a kernel with finite entries and `x`, `y`, `K • x`, `K •
y` finite at every index, `toReal ∘ x - toReal ∘ y` is real superharmonic iff `K • x + y ≤ x + K •
y` at every index. -/
theorem isRealSuperharmonic_toReal_sub_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hx : ∀ i, x i ≠ ⊤) (hy : ∀ i, y i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤)
    (hKy : ∀ i, (K • y) i ≠ ⊤) :
    IsRealSuperharmonic K (fun i => (x i).toReal - (y i).toReal) ↔
      ∀ i, (K • x) i + y i ≤ x i + (K • y) i := by
  rw [isRealSuperharmonic_iff_scaled, ← ENNReal.toReal_one,
    isRealScaledSuperharmonic_toReal_sub_iff hK hx hy hKx hKy ENNReal.one_ne_top]
  simp only [one_mul]

/-! ## Nonnegative vectors -/

/-- For finite `h` with `K • h` finite and finite entries, `toReal ∘ h` is real `s.toReal`-harmonic
iff `h` is `s`-harmonic (`s` finite). -/
theorem isRealScaledHarmonic_toReal_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {h : ι → ℝ≥0∞} (hh : ∀ i, h i ≠ ⊤) (hKh : ∀ i, (K • h) i ≠ ⊤) {s : ℝ≥0∞} (hs : s ≠ ⊤) :
    IsRealScaledHarmonic K s.toReal (fun i => (h i).toReal) ↔ IsScaledHarmonic K s h := by
  have e : (fun i => (h i).toReal) = fun i => (h i).toReal - ((0 : ι → ℝ≥0∞) i).toReal := by
    simp
  rw [e, isRealScaledHarmonic_toReal_sub_iff hK hh (y := 0) (fun _ => ENNReal.zero_ne_top)
    hKh (by simp) hs]
  simp [IsScaledHarmonic, funext_iff, smul_apply]

/-- For finite `h` with `K • h` finite and finite entries, `toReal ∘ h` is real harmonic iff `h`
is harmonic. -/
theorem isRealHarmonic_toReal_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {h : ι → ℝ≥0∞} (hh : ∀ i, h i ≠ ⊤) (hKh : ∀ i, (K • h) i ≠ ⊤) :
    IsRealHarmonic K (fun i => (h i).toReal) ↔ IsHarmonic K h := by
  have e : (fun i => (h i).toReal) = fun i => (h i).toReal - ((0 : ι → ℝ≥0∞) i).toReal := by
    simp
  rw [e, isRealHarmonic_toReal_sub_iff hK hh (y := 0) (fun _ => ENNReal.zero_ne_top)
    hKh (by simp)]
  simp [IsHarmonic, funext_iff, smul_apply]

/-- For finite `h` with `K • h` finite and finite entries, `toReal ∘ h` is real superharmonic iff
`h` is excessive. -/
theorem isRealSuperharmonic_toReal_iff {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {h : ι → ℝ≥0∞} (hh : ∀ i, h i ≠ ⊤) (hKh : ∀ i, (K • h) i ≠ ⊤) :
    IsRealSuperharmonic K (fun i => (h i).toReal) ↔ IsExcessive K h := by
  have e : (fun i => (h i).toReal) = fun i => (h i).toReal - ((0 : ι → ℝ≥0∞) i).toReal := by
    simp
  rw [e, isRealSuperharmonic_toReal_sub_iff hK hh (y := 0) (fun _ => ENNReal.zero_ne_top)
    hKh (by simp)]
  simp [IsExcessive, Pi.le_def, smul_apply]

/-- For `y ≤ x`, both finite, with `K • x` finite and finite entries, the real difference
`toReal ∘ x - toReal ∘ y` is real harmonic iff `x - y` is harmonic in `[0, ∞]`. -/
theorem isRealHarmonic_toReal_sub_iff_of_le {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hyx : y ≤ x) (hx : ∀ i, x i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤) :
    IsRealHarmonic K (fun i => (x i).toReal - (y i).toReal) ↔ IsHarmonic K (x - y) := by
  have h : (fun i => (x i).toReal - (y i).toReal) = fun i => ((x - y) i).toReal := by
    funext i
    rw [Pi.sub_apply, ENNReal.toReal_sub_of_le (hyx i) (hx i)]
  rw [h]
  exact isRealHarmonic_toReal_iff hK (fun i => ne_top_of_le_ne_top (hx i) tsub_le_self)
    (fun i => ne_top_of_le_ne_top (hKx i) (smul_mono_right K (fun j => tsub_le_self) i))

/-- For `y ≤ x`, both finite, with `K • x` finite and finite entries, the real difference
`toReal ∘ x - toReal ∘ y` is real superharmonic iff `x - y` is excessive in `[0, ∞]`. -/
theorem isRealSuperharmonic_toReal_sub_iff_of_le {K : NonnegKernel ι} (hK : ∀ i j, K i j ≠ ⊤)
    {x y : ι → ℝ≥0∞} (hyx : y ≤ x) (hx : ∀ i, x i ≠ ⊤) (hKx : ∀ i, (K • x) i ≠ ⊤) :
    IsRealSuperharmonic K (fun i => (x i).toReal - (y i).toReal) ↔ IsExcessive K (x - y) := by
  have h : (fun i => (x i).toReal - (y i).toReal) = fun i => ((x - y) i).toReal := by
    funext i
    rw [Pi.sub_apply, ENNReal.toReal_sub_of_le (hyx i) (hx i)]
  rw [h]
  exact isRealSuperharmonic_toReal_iff hK (fun i => ne_top_of_le_ne_top (hx i) tsub_le_self)
    (fun i => ne_top_of_le_ne_top (hKx i) (smul_mono_right K (fun j => tsub_le_self) i))

end NonnegKernel
