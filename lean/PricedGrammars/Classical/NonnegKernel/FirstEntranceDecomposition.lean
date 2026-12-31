/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel

/-!
# The potential seen from a set of states

For a nonnegative kernel `K` on an arbitrary type `ι`, a set `H` of states and a function
`d : ι → [0, ∞]`, the potential `G_K d = Σ_n K^n d`, read at the states of `H`, is the potential of
the first-entrance kernel `K^H` applied to the potential of `d` under the taboo kernel at `H` (the
mass accumulated before the next entrance into `H`):
`(G_K d)(i) = (G_{K^H} b)(i)` with `b(j) = (G_{taboo K H} d)(j)`, `i, j ∈ H`. Eliminating the states
outside `H` by their least solution gives the reduced system (Bekić's lemma for the minimal
solution of a linear system in `[0, ∞]`).

## Main results

* `NonnegKernel.potential_apply_eq_potential_firstEntranceKernel` — the identity above, for every
  kernel, every set and every `d`; no hypothesis.
* `NonnegKernel.potential_taboo_add_firstEntranceKernel_smul_le` — a supersolution of
  `y = d + K y` restricted to `H` is a supersolution of the reduced system.
* `NonnegKernel.green_apply_eq_tsum_green_firstEntranceKernel` — the Green kernel from a state of
  `H`: `G_K(i, t) = Σ_{j ∈ H} G_{K^H}(i, j)·G_{taboo K H}(j, t)`; no hypothesis.
* `NonnegKernel.green_apply_eq_green_firstEntranceKernel` — between states of `H`, the Green
  kernel of `K` is the Green kernel of the first-entrance kernel; no hypothesis.
* `NonnegKernel.firstEntranceKernel_firstEntranceKernel` — for `H ⊆ H'`, eliminating to `H'` and
  then to `H` is eliminating to `H`; no hypothesis.

## Modeling decisions

* **Least solutions in `[0, ∞]`.** Every identity is between series in `ℝ≥0∞`; infinite entries
  and infinite potentials are allowed, and the proof compares least supersolutions.

## Scope

Only the reading at the states of `H` is given; nothing is said about the powers of the
first-entrance kernel beyond their sum, or about states outside `H` other than through the Green
kernel identity.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, ch. 5–6;
H. Bekić, *Definable operations in general algebras*, 1969.

## Tags

nonnegative kernel, potential, first entrance, Schur complement, Bekić, Green kernel
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- The action of a kernel splits into the transitions avoiding `H` and those into `H`. -/
theorem smul_eq_taboo_smul_add_smul_indicator (K : NonnegKernel ι) (H : Set ι) (v : ι → ℝ≥0∞) :
    K • v = taboo K H • v + K • H.indicator v := by
  funext i
  rw [Pi.add_apply, smul_apply, smul_apply, smul_apply, ← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases hj : j ∈ H
  · rw [taboo_apply_of_mem K hj, Set.indicator_of_mem hj, zero_mul, zero_add]
  · rw [taboo_apply_of_notMem K hj, Set.indicator_of_notMem hj, mul_zero, add_zero]

/-- The potential is additive in the function. -/
theorem potential_add (K : NonnegKernel ι) (u v : ι → ℝ≥0∞) :
    potential K (u + v) = potential K u + potential K v := by
  rw [← green_smul, smul_add, green_smul, green_smul]

/-- The potential of a function moved by a kernel is the action of the Green kernel times it. -/
theorem potential_smul (K L : NonnegKernel ι) (v : ι → ℝ≥0∞) :
    potential K (L • v) = (green K * L) • v := by
  rw [← green_smul, mul_smul]

/-- From a state of `H`, the action of `green (taboo K H) * K` on a function supported on `H` is
the action of the first-entrance kernel. -/
theorem green_taboo_mul_smul_indicator_apply (K : NonnegKernel ι) (H : Set ι) (w : ι → ℝ≥0∞)
    (i : H) : ((green (taboo K H) * K) • H.indicator w) i =
      (K.firstEntranceKernel H • fun j : H => w j) i := by
  rw [smul_apply, smul_apply, ← tsum_subtype_eq_of_support_subset (s := H)]
  · refine tsum_congr fun j => ?_
    rw [Set.indicator_of_mem j.2]
    rfl
  · intro j hj
    by_contra hjH
    exact hj (by beta_reduce; rw [Set.indicator_of_notMem hjH, mul_zero])

/-- At a state of `H`, the potential under the taboo kernel of `d` plus the transitions into `H`
of a function is the potential of `d` plus the first-entrance kernel acting on the function. -/
theorem potential_taboo_add_smul_indicator_apply (K : NonnegKernel ι) (H : Set ι)
    (d y : ι → ℝ≥0∞) (i : H) :
    potential (taboo K H) (d + K • H.indicator y) i =
      potential (taboo K H) d i + (K.firstEntranceKernel H • fun j : H => y j) i := by
  rw [potential_add, potential_smul, Pi.add_apply, green_taboo_mul_smul_indicator_apply]

/-- **A supersolution seen from a set of states**: if `d + K • y ≤ y`, then at a state of `H`,
`(G_{taboo K H} d)(i) + (K^H y|_H)(i) ≤ y(i)`. -/
theorem potential_taboo_add_firstEntranceKernel_smul_le (K : NonnegKernel ι) (H : Set ι)
    {d y : ι → ℝ≥0∞} (hy : d + K • y ≤ y) (i : H) :
    potential (taboo K H) d i + (K.firstEntranceKernel H • fun j : H => y j) i ≤ y i := by
  rw [← potential_taboo_add_smul_indicator_apply]
  refine potential_le_of_le (taboo K H) ?_ i
  calc d + K • H.indicator y + taboo K H • y = d + K • y := by
        rw [smul_eq_taboo_smul_add_smul_indicator K H y]
        abel
    _ ≤ y := hy

/-- **The potential seen from a set of states**: at a state of `H`, the potential of `d` under
`K` is the potential under the first-entrance kernel of the potential of `d` under the taboo
kernel at `H`. -/
theorem potential_apply_eq_potential_firstEntranceKernel (K : NonnegKernel ι) (H : Set ι)
    (d : ι → ℝ≥0∞) (i : H) :
    potential K d i =
      potential (K.firstEntranceKernel H) (fun j : H => potential (taboo K H) d j) i := by
  classical
  set L := taboo K H
  set b : H → ℝ≥0∞ := fun j => potential L d j
  set KH := K.firstEntranceKernel H
  set y := potential K d
  set z := potential KH b
  -- `y` restricted to `H` is a supersolution of the reduced system
  have hy : y = d + K • y := potential_eq K d
  have hsup : ∀ j : H, b j + (KH • fun k : H => y k) j ≤ y j := by
    have h1 : potential L (d + K • H.indicator y) ≤ y := by
      refine potential_le_of_le L (le_of_eq ?_)
      conv_rhs => rw [hy, smul_eq_taboo_smul_add_smul_indicator K H y]
      rw [add_comm (L • y), ← add_assoc]
    intro j
    have h2 := h1 j
    rw [potential_add, potential_smul, Pi.add_apply,
      green_taboo_mul_smul_indicator_apply] at h2
    exact h2
  have hle : z ≤ fun j : H => y j :=
    potential_le_of_le KH fun j => hsup j
  -- the extension of `z` gives a solution of the full system
  set e : ι → ℝ≥0∞ := fun k => if h : k ∈ H then z ⟨k, h⟩ else 0
  set w : ι → ℝ≥0∞ := potential L (d + K • H.indicator e)
  have hwH : ∀ j : H, w j = z j := by
    intro j
    have hz := congrFun (potential_eq KH b) j
    rw [show w j = b j + (KH • fun k : H => e k) j by
      simp only [w]
      rw [potential_add, potential_smul, Pi.add_apply, green_taboo_mul_smul_indicator_apply]]
    change _ = KH.potential b j
    have he : (fun k : H => e k) = KH.potential b := funext fun k => by
      simp only [e, dif_pos k.2]
      rfl
    rw [hz, Pi.add_apply, he]
  have hind : H.indicator w = H.indicator e := by
    funext k
    by_cases hk : k ∈ H
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, hwH ⟨k, hk⟩]
      simp only [e, dif_pos hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]
  have hw : d + K • w ≤ w := by
    refine le_of_eq ?_
    conv_rhs => rw [show w = (d + K • H.indicator e) + L • w from potential_eq L _]
    rw [smul_eq_taboo_smul_add_smul_indicator K H w, hind]
    abel
  have hge : y i ≤ z i := (potential_le_of_le K hw i).trans_eq (hwH i)
  exact le_antisymm hge (hle i)

/-- A path of positive length of the taboo kernel never ends in `H`. -/
theorem taboo_pow_apply_eq_zero_of_mem (K : NonnegKernel ι) {H : Set ι} {j : ι} (hj : j ∈ H)
    {n : ℕ} (hn : n ≠ 0) (k : ι) : (taboo K H ^ n) k j = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, mul_apply]
  exact ENNReal.tsum_eq_zero.mpr fun l => by rw [taboo_apply_of_mem K hj, mul_zero]

/-- The Green kernel of the taboo kernel at `H` is one on the diagonal of `H`. -/
theorem green_taboo_apply_self (K : NonnegKernel ι) {H : Set ι} {j : ι} (hj : j ∈ H) :
    green (taboo K H) j j = 1 := by
  rw [green_apply, tsum_eq_single 0 fun n hn => taboo_pow_apply_eq_zero_of_mem K hj hn j,
    pow_zero, one_apply_self]

/-- The Green kernel of the taboo kernel at `H` vanishes into `H` off the diagonal. -/
theorem green_taboo_apply_of_ne (K : NonnegKernel ι) {H : Set ι} {j k : ι} (hj : j ∈ H)
    (hk : k ≠ j) : green (taboo K H) k j = 0 := by
  rw [green_apply, tsum_eq_single 0 fun n hn => taboo_pow_apply_eq_zero_of_mem K hj hn k,
    pow_zero, one_apply_of_ne hk]

/-- **The Green kernel from a state of `H`**: `G_K(i, t) = Σ_{j ∈ H} G_{K^H}(i, j)·G_L(j, t)`, with
`L` the taboo kernel at `H`. -/
theorem green_apply_eq_tsum_green_firstEntranceKernel (K : NonnegKernel ι) (H : Set ι) (i : H)
    (t : ι) : green K i t =
      ∑' j : H, green (K.firstEntranceKernel H) i j * green (taboo K H) j t := by
  rw [green_apply_eq_potential K i t, potential_apply_eq_potential_firstEntranceKernel,
    ← green_smul, smul_apply]
  refine tsum_congr fun j => ?_
  rw [green_apply_eq_potential (taboo K H) j t]

/-- **Between states of `H`, the Green kernel is the Green kernel of the first-entrance kernel.** -/
theorem green_apply_eq_green_firstEntranceKernel (K : NonnegKernel ι) (H : Set ι) (i j : H) :
    green K i j = green (K.firstEntranceKernel H) i j := by
  rw [green_apply_eq_tsum_green_firstEntranceKernel, tsum_eq_single j fun k hk => by
    rw [green_taboo_apply_of_ne K j.2 fun h => hk (Subtype.ext h), mul_zero],
    green_taboo_apply_self K j.2, mul_one]

/-! ### Elimination in two steps -/

/-- Deleting the transitions into `H'` after those into `H ⊆ H'` deletes those into `H'`. -/
theorem taboo_taboo_of_subset (K : NonnegKernel ι) {H H' : Set ι} (h : H ⊆ H') :
    taboo (taboo K H) H' = taboo K H' := by
  ext i j
  by_cases hj : j ∈ H'
  · rw [taboo_apply_of_mem _ hj, taboo_apply_of_mem _ hj]
  · rw [taboo_apply_of_notMem _ hj, taboo_apply_of_notMem _ hj,
      taboo_apply_of_notMem _ fun hj' => hj (h hj')]

/-- The first-entrance kernel on `H'` of the taboo kernel at `H ⊆ H'` is the first-entrance kernel
of `K` on `H'` with the transitions into `H` deleted. -/
theorem firstEntranceKernel_taboo_of_subset (K : NonnegKernel ι) {H H' : Set ι} (h : H ⊆ H') :
    (taboo K H).firstEntranceKernel H' =
      taboo (K.firstEntranceKernel H') {k : H' | (k : ι) ∈ H} := by
  ext a b
  rw [firstEntranceKernel, restrict_apply, taboo_taboo_of_subset K h, mul_apply]
  by_cases hb : (b : ι) ∈ H
  · rw [taboo_apply_of_mem _ (show b ∈ {k : H' | (k : ι) ∈ H} from hb)]
    exact ENNReal.tsum_eq_zero.mpr fun k => by rw [taboo_apply_of_mem K hb, mul_zero]
  · rw [taboo_apply_of_notMem _ (show b ∉ {k : H' | (k : ι) ∈ H} from hb)]
    exact tsum_congr fun k => by rw [taboo_apply_of_notMem K hb]

/-- **Eliminating in two steps is eliminating once**: for `H ⊆ H'`, the first-entrance kernel on
`H` (read inside `H'`) of the first-entrance kernel on `H'` is the first-entrance kernel on `H`;
no hypothesis. -/
theorem firstEntranceKernel_firstEntranceKernel (K : NonnegKernel ι) {H H' : Set ι}
    (h : H ⊆ H') (i j : {k : H' | (k : ι) ∈ H}) :
    (K.firstEntranceKernel H').firstEntranceKernel {k : H' | (k : ι) ∈ H} i j =
      K.firstEntranceKernel H ⟨i.1.1, i.2⟩ ⟨j.1.1, j.2⟩ := by
  have lhs : (K.firstEntranceKernel H').firstEntranceKernel {k : H' | (k : ι) ∈ H} i j =
      potential (taboo (K.firstEntranceKernel H') {k : H' | (k : ι) ∈ H})
        (fun k => K.firstEntranceKernel H' k j) i := green_mul_apply_eq_potential _ _ _ _
  have rhs : K.firstEntranceKernel H ⟨i.1.1, i.2⟩ ⟨j.1.1, j.2⟩ =
      potential (taboo K H) (fun k => K k j.1.1) i.1.1 := green_mul_apply_eq_potential _ _ _ _
  rw [lhs, rhs, potential_apply_eq_potential_firstEntranceKernel (taboo K H) H' _ i.1,
    firstEntranceKernel_taboo_of_subset K h, taboo_taboo_of_subset K h]
  congr 1
  funext k
  exact green_mul_apply_eq_potential _ _ _ _

end NonnegKernel

end
