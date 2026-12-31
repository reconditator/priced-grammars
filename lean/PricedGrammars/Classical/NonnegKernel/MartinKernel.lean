/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.Subinvariant
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# The Martin kernel of a nonnegative kernel at a reference measure

For a nonnegative kernel `K` on a type `ι` (`NonnegKernel`) with Green kernel `G`, and a
*reference measure* `π : ι → [0, ∞]`, the *Green measure* of `π` is `(π G)(y) = ∑' o, π o * G(o, y)`
and the *Martin kernel* is `K_π(x, y) = G(x, y) / (π G)(y)`. The reference is a *Martin reference*
when `(π G)(y)` is positive and finite at every `y`: every state is reached from `π`, and `K` is
transient along `π`. This module proves the first-passage inequality of the Green kernel, the
bound of the Martin kernel that it gives, the normalisation and the equation of each column, the
existence of a positive finite excessive function and of a positive Martin reference, the
point-reference and irreducible cases, and the finiteness of excessive functions along
reachability.

## Main definitions

* `NonnegKernel.refGreen K π` — the Green measure `y ↦ ∑' o, π o * G(o, y)` of `π`.
* `NonnegKernel.IsMartinReference K π` — `(π G)(y)` is positive and finite at every `y`.
* `NonnegKernel.martinKernel K π` — the Martin kernel `G(x, y) / (π G)(y)`.

## Main results

* `NonnegKernel.green_apply_mul_green_apply_le` — **the first-passage inequality**
  `G(o, x) · G(x, y) ≤ G(o, y) · G(x, x)`, with no hypothesis;
  `NonnegKernel.refGreen_mul_green_le` — its sum against `π`, with no hypothesis;
  `NonnegKernel.green_apply_le_green_apply_self` — `G(x, y) ≤ G(y, y)` when every row of `K` has
  mass at most one.
* `NonnegKernel.green_eq_one_add_of_mul_self_eq_zero` — a kernel with `K * K = 0` has Green kernel
  `1 + K`.
* `NonnegKernel.IsMartinReference.green_apply_self_ne_top` — under a Martin reference, `G(x, x)`
  is finite at every `x`; `NonnegKernel.IsMartinReference.apply_ne_top` — `π` is finite.
* `NonnegKernel.martinKernel_le` — **the bound of the Martin kernel**: under a Martin reference,
  `K_π(x, y) ≤ G(x, x) / (π G)(x)`, finite and independent of `y`
  (`NonnegKernel.martinKernel_ne_top`); `NonnegKernel.green_apply_le_mul_refGreen` — the same
  bound as `G(x, y) ≤ G(x, x) / (π G)(x) · (π G)(y)`.
* `NonnegKernel.tsum_mul_martinKernel` — under a Martin reference, every column has reference
  mass one: `∑' o, π o * K_π(o, y) = 1`.
* `NonnegKernel.martinKernel_col_eq` — **the equation of a column**: `K_π(·, y)` solves
  `u = d + K • u` with `d` the point mass `(π G)(y)⁻¹` at `y`, with no hypothesis; hence
  `NonnegKernel.isExcessive_martinKernel_col` (excessive),
  `NonnegKernel.martinKernel_col_eq_potential` (the potential of that point mass) and
  `NonnegKernel.smul_martinKernel_col_apply_of_ne` (harmonic off `y`).
* `NonnegKernel.exists_isExcessive_pos` — on a countable index, under a Martin reference, a
  positive finite excessive function exists; `NonnegKernel.exists_isMartinReference_pos` — on a
  countable index, a Martin reference positive at every state lies above any Martin reference.
  `NonnegKernel.exists_isMartinReference_le_tsum_ne_top` — on a countable index, below every Martin
  reference there is a Martin reference of finite total mass.
* `NonnegKernel.refGreen_single`, `NonnegKernel.isMartinReference_single_iff` — at the point mass
  `Pi.single o 1` the Green measure is the row `G(o, ·)`;
  `NonnegKernel.isMartinReference_single` — a point reaching every state with the row `G(o, ·)`
  finite is a Martin reference; `NonnegKernel.IsIrreducible.isMartinReference_single` — every
  point `o` of an irreducible kernel with `G(o, o)` finite is one;
  `NonnegKernel.martinKernel_single_apply_self` — there `K_π(o, ·) = 1`;
  `NonnegKernel.tsum_single_mul` — the reference mass at `Pi.single o 1` is the value at `o`.
* `NonnegKernel.IsExcessive.ne_top_of_reflTransGen` — an excessive function finite at `o` is
  finite at every state reached from `o`; `NonnegKernel.IsExcessive.forall_ne_top_iff` — at a
  point reaching every state, an excessive (in particular a harmonic) function is finite
  everywhere exactly when it is finite at that point;
  `NonnegKernel.IsExcessive.ne_top_of_tsum_mul_ne_top` — an excessive function with
  `∑' o, π o * h o` finite is finite wherever `(π G)` is positive.

## Modeling decisions

* **A reference measure, not a reference point.** The theory is built at a function
  `π : ι → [0, ∞]`; a reference point `o` is the point mass `Pi.single o 1`. No irreducibility
  is assumed anywhere: what the Martin kernel needs is that `π` reaches every state and that `K`
  is transient along `π`, which is `NonnegKernel.IsMartinReference`; irreducibility enters only
  through the named corollary `NonnegKernel.IsIrreducible.isMartinReference_single`.
* **Values in `[0, ∞]`.** Entries, rows, the Green kernel and `π` may be infinite; the division
  is the one of `[0, ∞]` (`a / 0 = ∞` for `a ≠ 0`, `a / ∞ = 0`), so the Martin kernel is defined
  for every `π`, and its properties are stated under `NonnegKernel.IsMartinReference` where the
  normalisation matters.
* **First passage at value one.** The first-passage mass from `o` into `x` is
  `NonnegKernel.firstPassageVector K x 1 o` (one at `o = x`); the inequality
  `G(o, x) · G(x, y) ≤ G(o, y) · G(x, x)` is the product form of
  `G(o, x) = F(o, x) · G(x, x)` and `F(o, x) · G(x, y) ≤ G(o, y)`, which holds with no division
  and no finiteness.

## Scope

* At a point reference the hypothesis is that the row `G(o, ·)` is finite. That finiteness of
  `G(y, y)` at every `y` would suffice is not claimed: the statements here take the finite row
  (an irreducible kernel needs only `G(o, o)` finite).
* The three existence results `NonnegKernel.exists_isExcessive_pos`,
  `NonnegKernel.exists_isMartinReference_pos` and
  `NonnegKernel.exists_isMartinReference_le_tsum_ne_top` assume `ι` countable; no other statement
  here does. The second holds on every index
  (`PricedGrammars.Classical.NonnegKernel.MartinReferencePositive`).
* The compactification, the boundary and the representation of harmonic functions are not built
  here.

## References

J. L. Doob, *Discrete potential theory and boundaries*, J. Math. Mech. 8 (1959);
G. A. Hunt, *Markoff chains and Martin boundaries*, Illinois J. Math. 4 (1960);
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 7.

## Tags

nonnegative kernel, Green kernel, Martin kernel, reference measure, first passage, excessive
function, transience
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open PowerSeries

namespace NonnegKernel

variable {ι : Type*}

/-! ## The first-passage inequality of the Green kernel -/

/-- **First passage into `x`**: the Green kernel into `x` from `o` is the first-passage mass from
`o` to `x` (one at `o = x`) times the Green kernel at `(x, x)`. -/
theorem green_apply_eq_firstPassageVector_mul (K : NonnegKernel ι) (o x : ι) :
    green K o x = firstPassageVector K x 1 o * green K x x := by
  by_cases h : o = x
  · subst h
    rw [firstPassageVector_self, one_mul]
  · rw [firstPassageVector_of_ne K h, ← evalENNReal_transitionSeries_one,
      ← evalENNReal_transitionSeries_one, ← evalENNReal_mul,
      ← transitionSeries_eq_firstPassageSeries_mul K h]

/-- **The Green kernel into a state is largest at that state** when every row of `K` has mass at
most one: `G(x, y) ≤ G(y, y)`, the first-passage mass into `y` being at most one. -/
theorem green_apply_le_green_apply_self {K : NonnegKernel ι} (hK : ∀ i, ∑' j, K i j ≤ 1)
    (x y : ι) : green K x y ≤ green K y y := by
  rw [green_apply_eq_firstPassageVector_mul]
  refine mul_le_of_le_one_left zero_le ?_
  by_cases h : x = y
  · rw [h, firstPassageVector_self]
  rw [firstPassageVector_of_ne _ h]
  have hle := evalENNReal_firstPassageSeries_mul_le K y (z := 1) (y := fun _ => 1)
    (fun i => by simpa [smul_apply] using hK i) x
  simpa using hle

/-- A column of the Green kernel is excessive: `K • G(·, y) ≤ G(·, y)`. -/
theorem smul_green_col_le (K : NonnegKernel ι) (y : ι) :
    K • (fun i => green K i y) ≤ fun i => green K i y := by
  intro i
  have h := congrFun (congrFun (green_eq_one_add_mul_green K) i) y
  rw [add_apply, mul_apply] at h
  change ∑' j, K i j * green K j y ≤ green K i y
  rw [h]
  exact le_add_self

/-- **Paths through `x`**: the first-passage mass from `o` to `x` times the Green kernel from `x`
to `y` is at most the Green kernel from `o` to `y`. -/
theorem firstPassageVector_mul_green_le (K : NonnegKernel ι) (o x y : ι) :
    firstPassageVector K x 1 o * green K x y ≤ green K o y := by
  by_cases h : o = x
  · subst h
    rw [firstPassageVector_self, one_mul]
  · rw [firstPassageVector_of_ne K h]
    exact evalENNReal_firstPassageSeries_mul_le K x
      (fun i => by rw [one_mul]; exact smul_green_col_le K y i) o

/-- **The first-passage inequality of the Green kernel**:
`G(o, x) · G(x, y) ≤ G(o, y) · G(x, x)`, with no hypothesis. -/
theorem green_apply_mul_green_apply_le (K : NonnegKernel ι) (o x y : ι) :
    green K o x * green K x y ≤ green K o y * green K x x := by
  rw [green_apply_eq_firstPassageVector_mul K o x, mul_right_comm]
  gcongr
  exact firstPassageVector_mul_green_le K o x y

/-! ## The reference measure and the Martin kernel -/

/-- The **Green measure of a reference measure** `π`: `y ↦ ∑' o, π o * G(o, y)`, the total mass
that the paths of `K` started from `π` bring to `y`. -/
def refGreen (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : ι → ℝ≥0∞ := fun y => ∑' o, π o * green K o y

/-- A **Martin reference** of `K`: a reference measure `π` whose Green measure is positive and
finite at every state (`π` reaches every state, and `K` is transient along `π`). -/
def IsMartinReference (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : Prop :=
  ∀ y, refGreen K π y ≠ 0 ∧ refGreen K π y ≠ ⊤

/-- The **Martin kernel** of `K` at the reference measure `π`:
`(x, y) ↦ G(x, y) / (π G)(y)`, the Green kernel with each column divided by the Green measure of
`π` at that column. -/
def martinKernel (K : NonnegKernel ι) (π : ι → ℝ≥0∞) : NonnegKernel ι :=
  fun x y => green K x y / refGreen K π y

theorem refGreen_apply (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    refGreen K π y = ∑' o, π o * green K o y := rfl

theorem martinKernel_apply (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (x y : ι) :
    martinKernel K π x y = green K x y / refGreen K π y := rfl

/-- The reference mass at a state is at most its Green measure. -/
theorem le_refGreen (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) : π y ≤ refGreen K π y := by
  calc π y = π y * 1 := (mul_one _).symm
    _ ≤ π y * green K y y := by
        gcongr
        rw [green_apply]
        calc (1 : ℝ≥0∞) = (K ^ 0) y y := by rw [pow_zero, one_apply_self]
          _ ≤ _ := ENNReal.le_tsum 0
    _ ≤ refGreen K π y := ENNReal.le_tsum (f := fun o => π o * green K o y) y

/-- **The first-passage inequality against a reference measure**:
`(π G)(x) · G(x, y) ≤ (π G)(y) · G(x, x)`, with no hypothesis. -/
theorem refGreen_mul_green_le (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (x y : ι) :
    refGreen K π x * green K x y ≤ refGreen K π y * green K x x := by
  simp only [refGreen_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_le_tsum fun o => by
    gcongr π o * ?_
    exact green_apply_mul_green_apply_le K o x y

namespace IsMartinReference

variable {K : NonnegKernel ι} {π : ι → ℝ≥0∞}

theorem refGreen_ne_zero (hπ : IsMartinReference K π) (y : ι) : refGreen K π y ≠ 0 :=
  (hπ y).1

theorem refGreen_ne_top (hπ : IsMartinReference K π) (y : ι) : refGreen K π y ≠ ⊤ :=
  (hπ y).2

/-- A Martin reference is finite at every state. -/
theorem apply_ne_top (hπ : IsMartinReference K π) (y : ι) : π y ≠ ⊤ :=
  ne_top_of_le_ne_top (hπ.refGreen_ne_top y) (le_refGreen K π y)

/-- **Transience at every state**: under a Martin reference, `G(x, x)` is finite. -/
theorem green_apply_self_ne_top (hπ : IsMartinReference K π) (x : ι) : green K x x ≠ ⊤ := by
  intro htop
  obtain ⟨o, ho⟩ : ∃ o, π o * green K o x ≠ 0 := by
    by_contra h
    push Not at h
    exact hπ.refGreen_ne_zero x (ENNReal.tsum_eq_zero.2 h)
  have hF : firstPassageVector K x 1 o ≠ 0 := by
    intro h0
    rw [green_apply_eq_firstPassageVector_mul, h0, zero_mul, mul_zero] at ho
    exact ho rfl
  have hG : green K o x = ⊤ := by
    rw [green_apply_eq_firstPassageVector_mul, htop, ENNReal.mul_top hF]
  have hπo : π o ≠ 0 := left_ne_zero_of_mul ho
  apply hπ.refGreen_ne_top x
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = π o * green K o x := by rw [hG, ENNReal.mul_top hπo]
    _ ≤ refGreen K π x := ENNReal.le_tsum (f := fun o => π o * green K o x) o

end IsMartinReference

/-- **The Green kernel against the reference**: under a Martin reference,
`G(x, y) ≤ G(x, x) / (π G)(x) · (π G)(y)`. -/
theorem green_apply_le_mul_refGreen {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x y : ι) :
    green K x y ≤ green K x x / refGreen K π x * refGreen K π y := by
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl (hπ.refGreen_ne_zero x))
    (Or.inl (hπ.refGreen_ne_top x)), mul_comm, mul_comm (green K x x)]
  exact refGreen_mul_green_le K π x y

/-- **The bound of the Martin kernel**: under a Martin reference,
`K_π(x, y) ≤ G(x, x) / (π G)(x)`, a bound independent of `y`. -/
theorem martinKernel_le {K : NonnegKernel ι} {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (x y : ι) : martinKernel K π x y ≤ green K x x / refGreen K π x := by
  rw [martinKernel_apply, ENNReal.div_le_iff_le_mul (Or.inl (hπ.refGreen_ne_zero y))
    (Or.inl (hπ.refGreen_ne_top y))]
  exact green_apply_le_mul_refGreen hπ x y

/-- The bound of the Martin kernel is finite under a Martin reference. -/
theorem green_apply_self_div_refGreen_ne_top {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) (x : ι) : green K x x / refGreen K π x ≠ ⊤ :=
  ENNReal.div_ne_top (hπ.green_apply_self_ne_top x) (hπ.refGreen_ne_zero x)

/-- **The Martin kernel is finite** under a Martin reference. -/
theorem martinKernel_ne_top {K : NonnegKernel ι} {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (x y : ι) : martinKernel K π x y ≠ ⊤ :=
  ne_top_of_le_ne_top (green_apply_self_div_refGreen_ne_top hπ x) (martinKernel_le hπ x y)

/-! ## The columns of the Martin kernel -/

/-- **The reference mass of a column is one**: under a Martin reference,
`∑' o, π o * K_π(o, y) = 1` at every `y`. -/
theorem tsum_mul_martinKernel {K : NonnegKernel ι} {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π)
    (y : ι) : ∑' o, π o * martinKernel K π o y = 1 := by
  simp only [martinKernel_apply, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right, ← refGreen_apply,
    ENNReal.mul_inv_cancel (hπ.refGreen_ne_zero y) (hπ.refGreen_ne_top y)]

/-- **The equation of a column**: the column `K_π(·, y)` solves `u = d + K • u` with the source
`d` the point mass `(π G)(y)⁻¹` at `y`; with no hypothesis. -/
theorem martinKernel_col_eq (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    (fun x => martinKernel K π x y) =
      (fun x => (1 : NonnegKernel ι) x y * (refGreen K π y)⁻¹) +
        K • fun x => martinKernel K π x y := by
  funext x
  have h := congrFun (congrFun (green_eq_one_add_mul_green K) x) y
  rw [add_apply, mul_apply] at h
  simp only [martinKernel_apply, div_eq_mul_inv, Pi.add_apply, smul_apply]
  rw [h, add_mul, ← ENNReal.tsum_mul_right]
  simp only [mul_assoc]

/-- **A column is a potential**: `K_π(·, y)` is the potential of the point mass `(π G)(y)⁻¹` at
`y`; with no hypothesis. -/
theorem martinKernel_col_eq_potential (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    (fun x => martinKernel K π x y) =
      potential K (fun x => (1 : NonnegKernel ι) x y * (refGreen K π y)⁻¹) := by
  funext x
  rw [potential_apply, martinKernel_apply, div_eq_mul_inv, green_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n => ?_
  rw [smul_column, mul_one]

/-- A column of the Martin kernel is excessive. -/
theorem isExcessive_martinKernel_col (K : NonnegKernel ι) (π : ι → ℝ≥0∞) (y : ι) :
    IsExcessive K fun x => martinKernel K π x y :=
  isExcessive_of_eq (martinKernel_col_eq K π y)

/-- A column of the Martin kernel is harmonic off its own index:
`(K • K_π(·, y))(x) = K_π(x, y)` for `x ≠ y`. -/
theorem smul_martinKernel_col_apply_of_ne (K : NonnegKernel ι) (π : ι → ℝ≥0∞) {x y : ι}
    (h : x ≠ y) : (K • fun z => martinKernel K π z y) x = martinKernel K π x y := by
  conv_rhs => rw [show martinKernel K π x y = (fun z => martinKernel K π z y) x from rfl,
    martinKernel_col_eq K π y]
  rw [Pi.add_apply, one_apply_of_ne h, zero_mul, zero_add]

/-! ## A positive finite excessive function and a positive reference -/

/-- **A positive finite excessive function exists under a Martin reference** on a countable
index: a potential `G f` with `f` positive and `∑' y, (π G)(y) * f y < 1`. -/
theorem exists_isExcessive_pos [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    ∃ h : ι → ℝ≥0∞, IsExcessive K h ∧ (∀ i, h i ≠ 0) ∧ ∀ i, h i ≠ ⊤ := by
  obtain ⟨δ, hδpos, hδsum⟩ :=
    ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (refGreen K π) hπ.refGreen_ne_top
  set f : ι → ℝ≥0∞ := fun i => (δ i : ℝ≥0∞)
  have hf : ∀ i, f i ≤ potential K f i := fun i => by
    rw [potential_eq K f, Pi.add_apply]
    exact le_self_add
  refine ⟨potential K f, isExcessive_of_eq (potential_eq K f), fun i => ?_, fun i => ?_⟩
  · exact ne_of_gt ((ENNReal.coe_pos.2 (hδpos i)).trans_le (hf i))
  · rw [← green_smul, smul_apply]
    refine ne_top_of_le_ne_top (b := green K i i / refGreen K π i * 1) ?_ ?_
    · exact ENNReal.mul_ne_top (green_apply_self_div_refGreen_ne_top hπ i) ENNReal.one_ne_top
    · calc ∑' j, green K i j * f j
          ≤ ∑' j, green K i i / refGreen K π i * (refGreen K π j * f j) :=
            ENNReal.tsum_le_tsum fun j => by
              rw [← mul_assoc]
              gcongr
              exact green_apply_le_mul_refGreen hπ i j
        _ = green K i i / refGreen K π i * ∑' j, refGreen K π j * f j := ENNReal.tsum_mul_left
        _ ≤ green K i i / refGreen K π i * 1 := by gcongr

/-- **A Martin reference positive at every state exists** on a countable index as soon as a Martin
reference exists: it lies above the given one. -/
theorem exists_isMartinReference_pos [Countable ι] {K : NonnegKernel ι} {π : ι → ℝ≥0∞}
    (hπ : IsMartinReference K π) :
    ∃ π' : ι → ℝ≥0∞, π ≤ π' ∧ (∀ i, π' i ≠ 0) ∧ IsMartinReference K π' := by
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun o => green K o o / refGreen K π o) (green_apply_self_div_refGreen_ne_top hπ)
  refine ⟨π + fun i => (δ i : ℝ≥0∞), fun i => le_self_add, fun i => ?_, fun y => ⟨?_, ?_⟩⟩
  · exact ne_of_gt ((ENNReal.coe_pos.2 (hδpos i)).trans_le le_add_self)
  · refine ne_of_gt ((pos_iff_ne_zero.2 (hπ.refGreen_ne_zero y)).trans_le ?_)
    exact ENNReal.tsum_le_tsum fun o => by gcongr; exact le_self_add
  · have hsplit : refGreen K (π + fun i => (δ i : ℝ≥0∞)) y =
        refGreen K π y + ∑' o, (δ o : ℝ≥0∞) * green K o y := by
      simp only [refGreen_apply, Pi.add_apply, add_mul]
      exact ENNReal.tsum_add
    rw [hsplit]
    refine ENNReal.add_ne_top.2 ⟨hπ.refGreen_ne_top y, ne_top_of_le_ne_top
      (b := (∑' o, green K o o / refGreen K π o * δ o) * refGreen K π y) ?_ ?_⟩
    · exact ENNReal.mul_ne_top (ne_top_of_lt hδsum) (hπ.refGreen_ne_top y)
    · rw [← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun o => ?_
      calc (δ o : ℝ≥0∞) * green K o y
          ≤ δ o * (green K o o / refGreen K π o * refGreen K π y) := by
            gcongr
            exact green_apply_le_mul_refGreen hπ o y
        _ = green K o o / refGreen K π o * δ o * refGreen K π y := by ring

/-- **A Martin reference of finite total mass below a given one**: on a countable index, below
every Martin reference `π` there is a Martin reference `π' ≤ π` with `∑' i, π' i < ∞`. -/
theorem exists_isMartinReference_le_tsum_ne_top [Countable ι] {K : NonnegKernel ι}
    {π : ι → ℝ≥0∞} (hπ : IsMartinReference K π) :
    ∃ π', π' ≤ π ∧ IsMartinReference K π' ∧ ∑' i, π' i ≠ ⊤ := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero π
    hπ.apply_ne_top
  set π' : ι → ℝ≥0∞ := fun i => π i * min (δ i : ℝ≥0∞) 1 with hπ'
  have hle : π' ≤ π := fun i => mul_le_of_le_one_right' (min_le_right _ _)
  refine ⟨π', hle, fun y => ⟨?_, ?_⟩, ?_⟩
  · have h0 := hπ.refGreen_ne_zero y
    rw [refGreen_apply, Ne, ENNReal.tsum_eq_zero] at h0 ⊢
    push Not at h0 ⊢
    obtain ⟨o, ho⟩ := h0
    refine ⟨o, ?_⟩
    have hmin : min (δ o : ℝ≥0∞) 1 ≠ 0 := by
      simp [hδ o |>.ne']
    change π o * min (δ o : ℝ≥0∞) 1 * green K o y ≠ 0
    rw [mul_comm (π o), mul_assoc]
    exact mul_ne_zero hmin ho
  · exact ne_top_of_le_ne_top (hπ.refGreen_ne_top y)
      (ENNReal.tsum_le_tsum fun o => mul_le_mul_left (hle o) _)
  · refine ne_top_of_le_ne_top (ne_top_of_lt (hsum.trans ENNReal.one_lt_top)) ?_
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (min_le_left _ _) _

/-! ## Point references -/

/-- The Green measure of the point mass at `o` is the row of the Green kernel at `o`. -/
theorem refGreen_single [DecidableEq ι] (K : NonnegKernel ι) (o : ι) :
    refGreen K (Pi.single o 1) = green K o := by
  funext y
  rw [refGreen_apply, tsum_eq_single o fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul],
    Pi.single_eq_same, one_mul]

/-- The point mass at `o` is a Martin reference exactly when the row `G(o, ·)` is positive and
finite. -/
theorem isMartinReference_single_iff [DecidableEq ι] (K : NonnegKernel ι) (o : ι) :
    IsMartinReference K (Pi.single o 1) ↔ ∀ y, green K o y ≠ 0 ∧ green K o y ≠ ⊤ := by
  simp only [IsMartinReference, refGreen_single]

/-- A kernel whose square vanishes has Green kernel `1 + K`. -/
theorem green_eq_one_add_of_mul_self_eq_zero {K : NonnegKernel ι} (h : K * K = 0) :
    green K = 1 + K := by
  ext i j
  rw [green_apply, tsum_eq_sum (s := Finset.range 2) fun n hn => ?_]
  · simp [Finset.sum_range_succ]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 :=
      ⟨n - 2, by rw [Finset.mem_range, not_lt] at hn; omega⟩
    rw [pow_add, sq, h, mul_zero, zero_apply]

/-- The reference mass at the point reference `Pi.single o 1` is the value at `o`. -/
theorem tsum_single_mul [DecidableEq ι] (o : ι) (h : ι → ℝ≥0∞) :
    ∑' i, (Pi.single o 1 : ι → ℝ≥0∞) i * h i = h o := by
  rw [tsum_eq_single o fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul], Pi.single_eq_same,
    one_mul]

/-- **At a point reference the Martin kernel is one on its row**: `K_{δ_o}(o, y) = 1` for every
`y`, when the point mass at `o` is a Martin reference. -/
theorem martinKernel_single_apply_self [DecidableEq ι] {K : NonnegKernel ι} {o : ι}
    (hπ : IsMartinReference K (Pi.single o 1)) (y : ι) :
    martinKernel K (Pi.single o 1) o y = 1 := by
  have h := tsum_mul_martinKernel hπ y
  rwa [tsum_eq_single o fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul], Pi.single_eq_same,
    one_mul] at h

/-- **A point reference reaching every state** is a Martin reference when the row `G(o, ·)` is
finite. -/
theorem isMartinReference_single [DecidableEq ι] {K : NonnegKernel ι} {o : ι}
    (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y)
    (ht : ∀ y, green K o y ≠ ⊤) : IsMartinReference K (Pi.single o 1) :=
  (isMartinReference_single_iff K o).2 fun y => ⟨(green_apply_ne_zero_iff K o y).2 (hr y), ht y⟩

/-- **Every point of an irreducible transient kernel is a Martin reference**: for irreducible
`K` with `G(o, o)` finite, the point mass at `o` is a Martin reference. -/
theorem IsIrreducible.isMartinReference_single [DecidableEq ι] {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {o : ι} (ht : green K o o ≠ ⊤) :
    IsMartinReference K (Pi.single o 1) :=
  NonnegKernel.isMartinReference_single (fun y => (hK o y).to_reflTransGen)
    fun y h => ht ((hK.green_eq_top_iff o y o o).1 h)

/-! ## Finiteness of excessive functions along reachability -/

/-- An excessive function controls its values along the paths of `K`:
`K^n(o, y) · h(y) ≤ h(o)`. -/
theorem IsExcessive.pow_apply_mul_le {K : NonnegKernel ι} {h : ι → ℝ≥0∞}
    (hh : IsExcessive K h) (n : ℕ) (o y : ι) : (K ^ n) o y * h y ≤ h o := by
  have h1 : (K ^ n • h) o ≤ (K ^ 0 • h) o := hh.antitone_pow_smul (Nat.zero_le n) o
  rw [pow_zero, one_smul] at h1
  exact (ENNReal.le_tsum (f := fun j => (K ^ n) o j * h j) y).trans h1

/-- **An excessive function finite at `o` is finite at every state reached from `o`.** -/
theorem IsExcessive.ne_top_of_reflTransGen {K : NonnegKernel ι} {h : ι → ℝ≥0∞}
    (hh : IsExcessive K h) {o y : ι} (ho : h o ≠ ⊤)
    (hr : Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) : h y ≠ ⊤ := by
  obtain ⟨n, hn⟩ := (exists_pow_apply_ne_zero_iff K o y).2 hr
  intro hy
  apply ho
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = (K ^ n) o y * h y := by rw [hy, ENNReal.mul_top hn]
    _ ≤ h o := hh.pow_apply_mul_le n o y

/-- **At a point reaching every state**, an excessive function (a harmonic one in particular) is
finite at every state exactly when it is finite at that point. -/
theorem IsExcessive.forall_ne_top_iff {K : NonnegKernel ι} {h : ι → ℝ≥0∞}
    (hh : IsExcessive K h) {o : ι} (hr : ∀ y, Relation.ReflTransGen (fun a b => K a b ≠ 0) o y) :
    (∀ y, h y ≠ ⊤) ↔ h o ≠ ⊤ :=
  ⟨fun h' => h' o, fun ho y => hh.ne_top_of_reflTransGen ho (hr y)⟩

/-- **An excessive function of finite reference mass is finite** at every state where the Green
measure of the reference is positive: `∑' o, π o * h o ≠ ⊤` and `(π G)(y) ≠ 0` give `h y ≠ ⊤`. -/
theorem IsExcessive.ne_top_of_tsum_mul_ne_top {K : NonnegKernel ι} {h π : ι → ℝ≥0∞}
    (hh : IsExcessive K h) (hm : ∑' o, π o * h o ≠ ⊤) {y : ι} (hy : refGreen K π y ≠ 0) :
    h y ≠ ⊤ := by
  obtain ⟨o, ho⟩ : ∃ o, π o * green K o y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy (ENNReal.tsum_eq_zero.2 hc)
  have hπo : π o ≠ 0 := left_ne_zero_of_mul ho
  have hho : h o ≠ ⊤ := fun htop => hm (top_le_iff.1 (by
    calc (⊤ : ℝ≥0∞) = π o * h o := by rw [htop, ENNReal.mul_top hπo]
      _ ≤ ∑' o, π o * h o := ENNReal.le_tsum (f := fun o => π o * h o) o))
  exact hh.ne_top_of_reflTransGen hho ((green_apply_ne_zero_iff K o y).1 (right_ne_zero_of_mul ho))

end NonnegKernel
