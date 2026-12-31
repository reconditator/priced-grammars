/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Riesz
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.TabooAction

/-!
# Extending a harmonic function of the complement to the whole kernel

Let `K` be a nonnegative kernel, `H` a set of states and `h` a function whose restriction to the
complement of `H` is harmonic for `K` restricted there. The mass `e := (K • 1_{Hᶜ}h)|_H` that `h`
sends to `H` in one step has a potential under `K`, and

`𝔥 := potential K (1_H·e) + 1_{Hᶜ}·h`

is harmonic for `K` on every state. On `H` it is the potential of `e` under the first-entrance
kernel of `H`. If `H` is finite, `𝔥` is finite on `H`, `h` is finite off `H`, and `K` has an
excessive function finite and positive at every state, then `𝔥` is finite at every state, by the
maximum principle for potentials of functions carried by `H`.

## Main definitions

* `NonnegKernel.extendHarmonic` — the function `𝔥`.

## Main results

* `NonnegKernel.isHarmonic_extendHarmonic` — `𝔥` is harmonic for `K`.
* `NonnegKernel.extendHarmonic_apply_mem` — on `H` it is `potential (K^H) e`, `K^H` the
  first-entrance kernel.
* `NonnegKernel.potential_indicator_le_of_le` — the maximum principle: the potential of a function
  carried by `H` lies below an excessive function as soon as it does so on `H`.
* `NonnegKernel.extendHarmonic_ne_top` — finiteness.

## Modeling decisions

* `h` is a function on all states, read off `H` only; harmonicity off `H` is
  `(K.restrict Hᶜ).IsHarmonic`.

## Scope

No uniqueness of the extension is stated, and nothing is said at an infinite `H` about finiteness.

## Tags

nonnegative kernel, harmonic function, first-entrance kernel, potential, maximum principle
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **The extension of `h` from the complement of `H`**: `h` off `H` plus the potential of the mass
`h` sends into `H` in one step. -/
def extendHarmonic (K : NonnegKernel ι) (H : Set ι) (h : ι → ℝ≥0∞) : ι → ℝ≥0∞ :=
  potential K (H.indicator (K • Hᶜ.indicator h)) + Hᶜ.indicator h

/-- **The extension is harmonic** for the whole kernel when `h` is harmonic off `H`. -/
theorem isHarmonic_extendHarmonic (K : NonnegKernel ι) (H : Set ι) {h : ι → ℝ≥0∞}
    (hh : (K.restrict Hᶜ).IsHarmonic fun i : (Hᶜ : Set ι) => h i) :
    K.IsHarmonic (extendHarmonic K H h) := by
  have hoff : Hᶜ.indicator (K • Hᶜ.indicator h) = Hᶜ.indicator h := by
    funext i
    by_cases hi : i ∈ Hᶜ
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
      refine Eq.trans ?_ (congrFun hh ⟨i, hi⟩)
      rw [smul_apply, smul_apply]
      simp_rw [restrict_apply]
      rw [tsum_subtype (Hᶜ) fun j => K i j * h j]
      refine tsum_congr fun j => ?_
      by_cases hj : j ∈ Hᶜ
      · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]
      · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj, mul_zero]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  have hsplit : K • Hᶜ.indicator h = H.indicator (K • Hᶜ.indicator h) + Hᶜ.indicator h := by
    conv_lhs => rw [← Set.indicator_self_add_compl H (K • Hᶜ.indicator h), hoff]
  set e := H.indicator (K • Hᶜ.indicator h) with he
  calc K • extendHarmonic K H h = K • potential K e + K • Hᶜ.indicator h := smul_add _ _ _
    _ = e + K • potential K e + Hᶜ.indicator h := by rw [hsplit, ← add_assoc, add_comm (K • _)]
    _ = extendHarmonic K H h := by rw [← potential_eq]; rfl

/-- **On `H` the extension is the first-entrance potential** of the mass `h` sends into `H`. -/
theorem extendHarmonic_apply_mem (K : NonnegKernel ι) (H : Set ι) (h : ι → ℝ≥0∞) (i : H) :
    extendHarmonic K H h i =
      (K.firstEntranceKernel H).potential (fun j : H => (K • Hᶜ.indicator h) j) i := by
  have hL : ∀ e : ι → ℝ≥0∞, potential (taboo K H) (H.indicator e) = H.indicator e := fun e =>
    le_antisymm (potential_le_of_le _ (by
      rw [taboo_smul_eq_smul_indicator_compl, Set.indicator_indicator, Set.compl_inter_self,
        Set.indicator_empty]
      exact (by simp : H.indicator e + K • (0 : ι → ℝ≥0∞) = H.indicator e).le))
      (by rw [potential_eq]; exact le_self_add)
  rw [extendHarmonic, Pi.add_apply,
    Set.indicator_of_notMem (show (i : ι) ∉ Hᶜ from fun hi => hi i.2), add_zero,
    potential_apply_eq_potential_firstEntranceKernel, hL]
  congr 2
  funext j
  rw [Set.indicator_of_mem j.2]

/-- **The maximum principle**: if the potential of a function carried by `H` lies below an excessive
function `w` on `H`, it lies below `w` everywhere. -/
theorem potential_indicator_le_of_le (K : NonnegKernel ι) (H : Set ι) (e : ι → ℝ≥0∞)
    {w : ι → ℝ≥0∞} (hw : K • w ≤ w) (hH : ∀ i ∈ H, potential K (H.indicator e) i ≤ w i) :
    potential K (H.indicator e) ≤ w := by
  set u := potential K (H.indicator e) with hu
  refine (potential_le_of_le K (y := u ⊓ w) fun i => ?_).trans inf_le_right
  by_cases hi : i ∈ H
  · rw [Pi.inf_apply, inf_eq_left.2 (hH i hi), Pi.add_apply]
    refine (add_le_add le_rfl (smul_mono_right K inf_le_left i)).trans ?_
    exact (congrFun (potential_eq K (H.indicator e)) i).ge
  · rw [Pi.add_apply, Set.indicator_of_notMem hi, zero_add]
    refine le_inf ((smul_mono_right K inf_le_left i).trans ?_)
      ((smul_mono_right K inf_le_right i).trans (hw i))
    conv_rhs => rw [hu, potential_eq]
    exact le_add_self

/-- **The extension is finite** when `H` is finite, `h` is finite off `H`, the first-entrance
potential is finite on `H`, and some excessive function is finite and positive everywhere. -/
theorem extendHarmonic_ne_top (K : NonnegKernel ι) {H : Set ι} (hfin : H.Finite)
    {h x : ι → ℝ≥0∞} (hx : K • x ≤ x) (hx0 : ∀ i, x i ≠ 0) (hxt : ∀ i, x i ≠ ⊤)
    (hh : ∀ i ∉ H, h i ≠ ⊤)
    (hH : ∀ i : H, (K.firstEntranceKernel H).potential (fun j : H => (K • Hᶜ.indicator h) j) i ≠ ⊤)
    (i : ι) : extendHarmonic K H h i ≠ ⊤ := by
  set u := potential K (H.indicator (K • Hᶜ.indicator h)) with hu
  have huH : ∀ j ∈ H, u j ≠ ⊤ := fun j hj => by
    have h1 := hH ⟨j, hj⟩
    rw [← extendHarmonic_apply_mem] at h1
    exact ne_top_of_le_ne_top h1 le_self_add
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ j ∈ H, u j ≤ c * x j := by
    refine ⟨∑ j ∈ hfin.toFinset, u j / x j, ?_, fun j hj => ?_⟩
    · exact ENNReal.sum_ne_top.2 fun j hj =>
        ENNReal.div_ne_top (huH j (hfin.mem_toFinset.1 hj)) (hx0 j)
    · rw [← ENNReal.div_le_iff (hx0 j) (hxt j)]
      exact Finset.single_le_sum (f := fun j => u j / x j) (fun _ _ => zero_le)
        (hfin.mem_toFinset.2 hj)
  have hle : u ≤ c • x := potential_indicator_le_of_le K H _
    (by rw [smul_comm]; exact fun j => mul_le_mul_right (hx j) c) hcu
  refine ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hc (hxt i)) (hle i), ?_⟩
  by_cases hi : i ∈ H
  · rw [Set.indicator_of_notMem (show i ∉ Hᶜ from fun hc => hc hi)]
    exact ENNReal.zero_ne_top
  · rw [Set.indicator_of_mem hi]
    exact hh i hi

end NonnegKernel
