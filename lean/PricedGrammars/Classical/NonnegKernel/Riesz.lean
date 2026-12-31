/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Potential
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Harmonic and excessive functions of a nonnegative kernel; the Riesz decomposition

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`) a function `h : ι → [0, ∞]`
is *harmonic* when `K • h = h` and *excessive* (superharmonic) when `K • h ≤ h`. The *harmonic part*
of a function `x` is the infimum `⨅ n, K ^ n • x`; for an excessive `x` it is a decreasing limit.
This module proves the Riesz decomposition of a solution `x = d + K • x` into the potential `G d`
and the harmonic part, identifies the harmonic part of an excessive `x` with `K • x` finite as the
greatest harmonic function below `x`, describes the finite solutions as a cone over the finite
harmonic functions, and gives uniqueness criteria for the system `y = d + K • y`.

## Main definitions

* `NonnegKernel.IsHarmonic K h` — `K • h = h`.
* `NonnegKernel.IsExcessive K h` — `K • h ≤ h`.
* `NonnegKernel.IsScaledHarmonic K s h` — `K • h = s • h` (`s`-harmonic).
* `NonnegKernel.harmonicPart K x` — the infimum `⨅ n, K ^ n • x`.

## Main results

* `NonnegKernel.potential_add_harmonicPart` — **the Riesz decomposition**: every solution of
  `x = d + K • x` in `[0, ∞]` is `x = G d + harmonicPart K x`, with no finiteness hypothesis.
* `NonnegKernel.isHarmonic_harmonicPart` — for `x` excessive with `K • x` finite at every
  index, the harmonic part is harmonic; `NonnegKernel.isGreatest_harmonicPart` — it is then the
  greatest harmonic function below `x`.
* `NonnegKernel.riesz_decomposition` — for a solution `x` finite at every index: the harmonic
  part is harmonic, finite, and `G d + harmonicPart K x = x`.
* `NonnegKernel.potential_sub_add_harmonicPart` — the excessive form: an excessive `x` is
  `G (x - K • x) + harmonicPart K x`, with no finiteness hypothesis.
* `NonnegKernel.harmonicPart_eq_zero_iff_tendsto` — for excessive `x`, the harmonic part
  vanishes iff `K ^ n • x → 0` at every index; `NonnegKernel.harmonicPart_eq_zero_iff_eq_potential`
  — for a finite solution, iff `x = G d`.
* `NonnegKernel.image_potential_add_eq` — when `G d` is finite at every index, the finite
  solutions of `y = d + K • y` are exactly the functions `G d + h` with `h` finite harmonic, and
  `NonnegKernel.harmonicPart_potential_add` recovers any harmonic `h` from `G d + h` (again with
  `G d` finite).
* `NonnegKernel.forall_eq_potential_iff` — the finite solutions all equal `G d` iff the only
  harmonic function below a finite solution is `0`.
* `NonnegKernel.eq_potential_of_le_smul` — a solution dominated by `c • x`, `c` finite, with
  `K ^ n • x → 0` at every index, equals `G d`;
  `NonnegKernel.tendsto_pow_smul_zero_of_le_smul` — `K • x ≤ r • x` with `r < 1` and `x` finite
  gives `K ^ n • x → 0`; `NonnegKernel.eq_potential_of_le_smul_of_lt_one` combines the two.
* `NonnegKernel.isScaledHarmonic_iff` — for `s` positive and finite, `s`-harmonic for `K` is
  harmonic for `s⁻¹ • K`.

## Modeling decisions

* The harmonic part is defined for every function as `⨅ n, K ^ n • x` (coordinatewise); it is a
  decreasing limit exactly when `x` is excessive, which is the case for every solution of
  `x = d + K • x`.
* Functions take values in `[0, ∞]`; finiteness at every index (`∀ i, x i ≠ ∞`) is a hypothesis
  of each statement that needs it, never built into the objects.
* The excessive form uses truncated subtraction `x - K • x`; it is exact because `K • x ≤ x`.

## Scope

* Harmonicity of the harmonic part needs `K • x` finite at every index: an infimum of a
  decreasing sequence passes through the kernel's sums only from a finite first term
  (`NonnegKernel.smul_iInf_apply`). The decomposition identity itself needs no finiteness.
* The cone description and `harmonicPart_eq_zero_iff_eq_potential` assume finiteness (of `G d`,
  respectively of the solution), used to cancel `G d` from a sum.
* No Martin boundary, no integral representation of harmonic functions, no recurrence or
  transience classification and no `R`-theory (convergence parameter) are developed; there is no
  probabilistic reading of the harmonic part here (see
  `PricedGrammars/Classical/NonnegKernel/DoobTransform.lean` for the transformed kernel).

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 6;
W. Woess, *Denumerable Markov Chains*, EMS 2009, ch. 6;
J. G. Kemeny, J. L. Snell, A. W. Knapp, *Denumerable Markov Chains*, 2nd ed., Springer 1976
(the Riesz decomposition of an excessive function).

## Tags

nonnegative kernel, harmonic function, excessive function, superharmonic, Riesz decomposition,
potential, uniqueness

-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-! ## Harmonic and excessive functions -/

/-- A function `h` is **harmonic** for `K` when `K • h = h`. -/
def IsHarmonic (K : NonnegKernel ι) (h : ι → ℝ≥0∞) : Prop := K • h = h

/-- A function `h` is **excessive** (superharmonic) for `K` when `K • h ≤ h`. -/
def IsExcessive (K : NonnegKernel ι) (h : ι → ℝ≥0∞) : Prop := K • h ≤ h

/-- A function `h` is **`s`-harmonic** for `K` when `K • h = s • h`: in classical terms an
`s`-harmonic function, a right eigenfunction of the kernel at the eigenvalue `s`, or (for a
nonnegative matrix on a countable set) Vere-Jones's `s`-invariant vector. -/
def IsScaledHarmonic (K : NonnegKernel ι) (s : ℝ≥0∞) (h : ι → ℝ≥0∞) : Prop := K • h = s • h

/-- The **harmonic part** of `x`: the coordinatewise infimum `⨅ n, K ^ n • x`, the mass of `x`
that the powers of `K` never dissipate. -/
def harmonicPart (K : NonnegKernel ι) (x : ι → ℝ≥0∞) : ι → ℝ≥0∞ := ⨅ n, K ^ n • x

theorem harmonicPart_apply (K : NonnegKernel ι) (x : ι → ℝ≥0∞) (i : ι) :
    harmonicPart K x i = ⨅ n, (K ^ n • x) i := by
  rw [harmonicPart, iInf_apply]

theorem IsHarmonic.isExcessive {K : NonnegKernel ι} {h : ι → ℝ≥0∞} (hh : IsHarmonic K h) :
    IsExcessive K h :=
  le_of_eq hh

theorem IsHarmonic.pow_smul {K : NonnegKernel ι} {h : ι → ℝ≥0∞} (hh : IsHarmonic K h)
    (n : ℕ) : K ^ n • h = h := by
  induction n with
  | zero => rw [pow_zero, one_smul]
  | succ n ih => rw [(pow_succ_smul K n h).1, hh, ih]

/-- A solution of `x = d + K • x` is excessive. -/
theorem isExcessive_of_eq {K : NonnegKernel ι} {d x : ι → ℝ≥0∞} (hx : x = d + K • x) :
    IsExcessive K x := by
  intro i
  conv_rhs => rw [hx]
  exact le_add_self

/-- The powers of `K` applied to an excessive function decrease. -/
theorem IsExcessive.antitone_pow_smul {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) : Antitone fun n => K ^ n • x :=
  antitone_nat_of_succ_le fun n => by
    rw [(pow_succ_smul K n x).1]
    exact smul_mono_right _ hx

theorem harmonicPart_le (K : NonnegKernel ι) (x : ι → ℝ≥0∞) : harmonicPart K x ≤ x := by
  have h := iInf_le (fun n => K ^ n • x) 0
  rwa [pow_zero, one_smul] at h

theorem harmonicPart_le_pow_smul (K : NonnegKernel ι) (x : ι → ℝ≥0∞) (n : ℕ) :
    harmonicPart K x ≤ K ^ n • x :=
  iInf_le (fun n => K ^ n • x) n

/-- Every harmonic function below `x` lies below the harmonic part of `x`. -/
theorem le_harmonicPart {K : NonnegKernel ι} {g x : ι → ℝ≥0∞} (hg : IsHarmonic K g)
    (hgx : g ≤ x) : g ≤ harmonicPart K x :=
  le_iInf fun n => by
    rw [← hg.pow_smul n]
    exact smul_mono_right _ hgx

/-- **The harmonic part is harmonic** for an excessive `x` whose image `K • x` is finite at every
index. -/
theorem isHarmonic_harmonicPart {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hx : IsExcessive K x)
    (hfin : ∀ i, (K • x) i ≠ ⊤) : IsHarmonic K (harmonicPart K x) := by
  have hT := hx.antitone_pow_smul
  funext i
  rw [harmonicPart, smul_iInf_apply K hT i (by rw [pow_zero, one_smul]; exact hfin i)]
  calc ⨅ n, (K • K ^ n • x) i = ⨅ n, (K ^ (n + 1) • x) i :=
        iInf_congr fun n => by rw [(pow_succ_smul K n x).2]
    _ = (⨅ n, K ^ (n + 1) • x) i := by rw [iInf_apply]
    _ = (⨅ n, K ^ n • x) i := by rw [hT.iInf_nat_add 1]

/-- The harmonic part of an excessive `x` with `K • x` finite is the **greatest harmonic
function below `x`**. -/
theorem isGreatest_harmonicPart {K : NonnegKernel ι} {x : ι → ℝ≥0∞} (hx : IsExcessive K x)
    (hfin : ∀ i, (K • x) i ≠ ⊤) :
    IsGreatest {g | IsHarmonic K g ∧ g ≤ x} (harmonicPart K x) :=
  ⟨⟨isHarmonic_harmonicPart hx hfin, harmonicPart_le K x⟩, fun _ hg => le_harmonicPart hg.1 hg.2⟩

/-! ## The Riesz decomposition -/

/-- **The Riesz decomposition of a solution.** Every solution of `x = d + K • x` in `[0, ∞]` is
the potential of `d` plus its harmonic part: `G d + harmonicPart K x = x`. No finiteness is
needed. -/
theorem potential_add_harmonicPart {K : NonnegKernel ι} {d x : ι → ℝ≥0∞}
    (hx : x = d + K • x) : potential K d + harmonicPart K x = x := by
  funext i
  have hS : ∀ n, (∑ k ∈ Finset.range n, (K ^ k • d) i) + (K ^ n • x) i = x i := fun n => by
    have h := congrFun (sum_range_add_pow_smul_eq K hx n) i
    rwa [Pi.add_apply, Finset.sum_apply] at h
  rw [Pi.add_apply, potential_apply, ENNReal.tsum_eq_iSup_nat, harmonicPart_apply]
  refine le_antisymm ?_ ?_
  · rw [ENNReal.iSup_add]
    exact iSup_le fun n => le_trans (add_le_add le_rfl (iInf_le _ n)) (hS n).le
  · rw [ENNReal.add_iInf]
    exact le_iInf fun n => le_trans (hS n).ge (add_le_add (le_iSup (fun m =>
      ∑ k ∈ Finset.range m, (K ^ k • d) i) n) le_rfl)

/-- **The Riesz decomposition of a finite solution.** For a solution of `x = d + K • x` finite at
every index, the harmonic part is harmonic and finite, and `x = G d + harmonicPart K x`, `G d` the
potential of `d`. -/
theorem riesz_decomposition {K : NonnegKernel ι} {d x : ι → ℝ≥0∞} (hx : x = d + K • x)
    (hfin : ∀ i, x i ≠ ⊤) :
    IsHarmonic K (harmonicPart K x) ∧ (∀ i, harmonicPart K x i ≠ ⊤) ∧
      potential K d + harmonicPart K x = x :=
  ⟨isHarmonic_harmonicPart (isExcessive_of_eq hx)
      (fun i => ne_top_of_le_ne_top (hfin i) (isExcessive_of_eq hx i)),
    fun i => ne_top_of_le_ne_top (hfin i) (harmonicPart_le K x i),
    potential_add_harmonicPart hx⟩

/-- **The Riesz decomposition of an excessive function**: `x = G (x - K • x) + harmonicPart K x`
for every excessive `x`, with no finiteness hypothesis. -/
theorem potential_sub_add_harmonicPart {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) : potential K (x - K • x) + harmonicPart K x = x :=
  potential_add_harmonicPart (funext fun i => (tsub_add_cancel_of_le (hx i)).symm)

/-- For an excessive `x`, the harmonic part vanishes iff `K ^ n • x → 0` at every index. -/
theorem harmonicPart_eq_zero_iff_tendsto {K : NonnegKernel ι} {x : ι → ℝ≥0∞}
    (hx : IsExcessive K x) :
    harmonicPart K x = 0 ↔ ∀ i, Tendsto (fun n => (K ^ n • x) i) atTop (𝓝 0) := by
  have hlim : ∀ i, Tendsto (fun n => (K ^ n • x) i) atTop (𝓝 (harmonicPart K x i)) := by
    intro i
    rw [harmonicPart_apply]
    exact tendsto_atTop_iInf fun m n hmn => hx.antitone_pow_smul hmn i
  constructor
  · intro h i
    simpa [h] using hlim i
  · intro h
    funext i
    exact tendsto_nhds_unique (hlim i) (h i)

/-- For a solution of `x = d + K • x` finite at every index, the harmonic part vanishes iff `x` is
the potential `G d` of `d`. -/
theorem harmonicPart_eq_zero_iff_eq_potential {K : NonnegKernel ι} {d x : ι → ℝ≥0∞}
    (hx : x = d + K • x) (hfin : ∀ i, x i ≠ ⊤) :
    harmonicPart K x = 0 ↔ x = potential K d := by
  have hdec := potential_add_harmonicPart hx
  constructor
  · intro h
    rw [h, add_zero] at hdec
    exact hdec.symm
  · intro h
    funext i
    have hi := congrFun hdec i
    have hGfin : potential K d i ≠ ⊤ := by rw [← h]; exact hfin i
    rw [Pi.add_apply] at hi
    have h2 : potential K d i + harmonicPart K x i = potential K d i + 0 := by
      rw [add_zero, hi]
      exact congrFun h i
    exact (ENNReal.add_right_inj hGfin).1 h2

/-! ## The cone of solutions -/

/-- `G d + h` solves `y = d + K • y` for every harmonic `h`, `G d` the potential of `d`. -/
theorem potential_add_eq_of_isHarmonic (K : NonnegKernel ι) (d : ι → ℝ≥0∞)
    {h : ι → ℝ≥0∞} (hh : IsHarmonic K h) :
    potential K d + h = d + K • (potential K d + h) := by
  rw [smul_add, hh, ← add_assoc, ← potential_eq]

/-- When the potential `G d` of `d` is finite at every index, the harmonic part of `G d + h` is `h`
for every harmonic `h`. -/
theorem harmonicPart_potential_add {K : NonnegKernel ι} {d h : ι → ℝ≥0∞}
    (hG : ∀ i, potential K d i ≠ ⊤) (hh : IsHarmonic K h) :
    harmonicPart K (potential K d + h) = h := by
  have hdec := potential_add_harmonicPart (potential_add_eq_of_isHarmonic K d hh)
  funext i
  have hi := congrFun hdec i
  rw [Pi.add_apply, Pi.add_apply] at hi
  exact (ENNReal.add_right_inj (hG i)).1 hi

/-- **The cone of finite solutions.** When the potential `G d` is finite at every index, the
solutions of `y = d + K • y` finite at every index are exactly the functions `G d + h` with `h`
harmonic and finite at every index. -/
theorem image_potential_add_eq {K : NonnegKernel ι} {d : ι → ℝ≥0∞}
    (hG : ∀ i, potential K d i ≠ ⊤) :
    (potential K d + ·) '' {h | IsHarmonic K h ∧ ∀ i, h i ≠ ⊤} =
      {y | y = d + K • y ∧ ∀ i, y i ≠ ⊤} := by
  ext y
  constructor
  · rintro ⟨h, ⟨hh, hfin⟩, rfl⟩
    exact ⟨potential_add_eq_of_isHarmonic K d hh,
      fun i => ENNReal.add_ne_top.2 ⟨hG i, hfin i⟩⟩
  · rintro ⟨hy, hfin⟩
    obtain ⟨hh, hhfin, hdec⟩ := riesz_decomposition hy hfin
    exact ⟨harmonicPart K y, ⟨hh, hhfin⟩, hdec⟩

/-- The parametrisation of the solution cone by harmonic functions is injective when the potential
`G d` of `d` is finite at every index. -/
theorem injective_potential_add {K : NonnegKernel ι} {d : ι → ℝ≥0∞}
    (hG : ∀ i, potential K d i ≠ ⊤) : Function.Injective (potential K d + ·) := by
  intro h₁ h₂ h
  funext i
  exact (ENNReal.add_right_inj (hG i)).1 (congrFun h i)

/-! ## Uniqueness criteria -/

/-- **Uniqueness criterion.** All solutions of `y = d + K • y` finite at every index equal the
potential `G d` of `d` iff every harmonic function lying below such a solution is `0`. -/
theorem forall_eq_potential_iff {K : NonnegKernel ι} {d : ι → ℝ≥0∞} :
    (∀ y, y = d + K • y → (∀ i, y i ≠ ⊤) → y = potential K d) ↔
      ∀ y, y = d + K • y → (∀ i, y i ≠ ⊤) → ∀ g, IsHarmonic K g → g ≤ y → g = 0 := by
  constructor
  · intro H y hy hfin g hg hgy
    have h0 := (harmonicPart_eq_zero_iff_eq_potential hy hfin).2 (H y hy hfin)
    exact le_antisymm (h0 ▸ le_harmonicPart hg hgy) bot_le
  · intro H y hy hfin
    obtain ⟨hh, -, -⟩ := riesz_decomposition hy hfin
    exact (harmonicPart_eq_zero_iff_eq_potential hy hfin).1
      (H y hy hfin _ hh (harmonicPart_le K y))

/-- **Uniqueness under domination.** A solution of `y = d + K • y` lying below `c • x` for a finite
constant `c`, where `K ^ n • x → 0` at every index, equals the potential `G d` of `d`. -/
theorem eq_potential_of_le_smul {K : NonnegKernel ι} {d x y : ι → ℝ≥0∞}
    (hy : y = d + K • y) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hyx : y ≤ c • x)
    (hx : ∀ i, Tendsto (fun n => (K ^ n • x) i) atTop (𝓝 0)) : y = potential K d := by
  have hzero : harmonicPart K y = 0 := by
    funext i
    have hlim : Tendsto (fun n => c * (K ^ n • x) i) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hx i) (Or.inr hc)
    refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)) bot_le
    calc harmonicPart K y i ≤ (K ^ n • y) i := harmonicPart_le_pow_smul K y n i
      _ ≤ (K ^ n • (c • x)) i := smul_mono_right _ hyx i
      _ = c * (K ^ n • x) i := by rw [← smul_comm c (K ^ n) x, Pi.smul_apply, smul_eq_mul]
  have hdec := potential_add_harmonicPart hy
  rw [hzero, add_zero] at hdec
  exact hdec.symm

/-- **Geometric decay.** If `K • x ≤ r • x` with `r < 1` and `x` finite at every index, then
`K ^ n • x ≤ r ^ n • x`, so `K ^ n • x → 0` at every index. -/
theorem tendsto_pow_smul_zero_of_le_smul {K : NonnegKernel ι} {x : ι → ℝ≥0∞} {r : ℝ≥0∞}
    (hr : r < 1) (hx : K • x ≤ r • x) (hfin : ∀ i, x i ≠ ⊤) (i : ι) :
    Tendsto (fun n => (K ^ n • x) i) atTop (𝓝 0) := by
  have hle : ∀ n, K ^ n • x ≤ r ^ n • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc K ^ (n + 1) • x = K ^ n • (K • x) := (pow_succ_smul K n x).1
        _ ≤ K ^ n • (r • x) := smul_mono_right _ hx
        _ = r • (K ^ n • x) := (smul_comm r (K ^ n) x).symm
        _ ≤ r • (r ^ n • x) := fun i => by
          simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact ih i
        _ = r ^ (n + 1) • x := by rw [smul_smul, pow_succ']
  have hlim : Tendsto (fun n => r ^ n * x i) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (hfin i))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => hle n i)

/-- **Uniqueness from a contracting function.** If `K • x ≤ r • x` with `r < 1` and `x` finite at
every index, every solution of `y = d + K • y` lying below a finite multiple of `x` equals the
potential `G d` of `d`. -/
theorem eq_potential_of_le_smul_of_lt_one {K : NonnegKernel ι} {d x y : ι → ℝ≥0∞} {r : ℝ≥0∞}
    (hr : r < 1) (hx : K • x ≤ r • x) (hfin : ∀ i, x i ≠ ⊤) (hy : y = d + K • y) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hyx : y ≤ c • x) : y = potential K d :=
  eq_potential_of_le_smul hy hc hyx (tendsto_pow_smul_zero_of_le_smul hr hx hfin)

/-- For `s` positive and finite, `s`-harmonic functions of `K` are the harmonic functions of the
scaled kernel `s⁻¹ • K`. -/
theorem isScaledHarmonic_iff {K : NonnegKernel ι} {s : ℝ≥0∞} (hs0 : s ≠ 0) (hs : s ≠ ⊤)
    {h : ι → ℝ≥0∞} : IsScaledHarmonic K s h ↔ IsHarmonic (s⁻¹ • K) h := by
  unfold IsScaledHarmonic IsHarmonic
  rw [smul_assoc]
  constructor
  · intro H
    rw [H, smul_smul, ENNReal.inv_mul_cancel hs0 hs, one_smul]
  · intro H
    conv_rhs => rw [← H, smul_smul, ENNReal.mul_inv_cancel hs0 hs, one_smul]

end NonnegKernel
