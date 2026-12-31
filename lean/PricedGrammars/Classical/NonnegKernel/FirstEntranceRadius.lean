/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
public import PricedGrammars.Classical.NonnegKernel.Rates
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.GeometricDecay
import PricedGrammars.Classical.NonnegKernel.Subinvariant

/-!
# The first-entrance kernel of an irreducible kernel: irreducibility and the threshold one

For a nonnegative kernel `K` on any index type and a nonempty set `H` of states, the first-entrance
kernel `K^H` (the mass of the paths from a state of `H` to a state of `H` with no visit to `H` in
between) of an irreducible kernel is irreducible, and its convergence norm at a state of `H` is at
most one exactly when the convergence norm of `K` is. Finiteness of `H` is not used.

## Main results

* `NonnegKernel.IsIrreducible.firstEntranceKernel` — the first-entrance kernel of an irreducible
  kernel at any set is irreducible.
* `NonnegKernel.IsIrreducible.convergenceNorm_firstEntranceKernel_le_one_iff` — for an irreducible
  kernel, a state `h` of `H` and any state `o`, the convergence norm of `K^H` at `h` is at most one
  iff that of `K` at `o` is.

## Modeling decisions

* Entries are in `[0, ∞]`; rows may be infinite. Both directions go through positive finite
  superharmonic functions (`NonnegKernel.IsIrreducible.exists_smul_le_self_iff`): one for `K`
  restricts to one for `K^H` (the first-entrance decomposition), and one for `K^H` extends to one
  for `K` by the potential, under the taboo kernel, of its values at the first entrance into `H`.
* The extension is finite off `H` because every state off `H` is entered from a state of `H` by a
  path avoiding `H` (irreducibility), and positive because every state reaches `H`.

## Scope

* Only the threshold one is treated; the equality of the two convergence norms is not stated.

## Tags

nonnegative kernel, first-entrance kernel, taboo kernel, irreducible, convergence norm,
superharmonic function
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- Nonzero entries `A i j` and `B j k` of the factors give a nonzero entry `(A * B) i k` of the
product. -/
theorem mul_apply_ne_zero {A B : NonnegKernel ι} {i j k : ι} (h1 : A i j ≠ 0) (h2 : B j k ≠ 0) :
    (A * B) i k ≠ 0 := by
  rw [mul_apply]
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero h1 h2))
    (ENNReal.le_tsum (f := fun j => A i j * B j k) j))

/-- A first entrance along a power of the taboo kernel gives a nonzero first-entrance entry. -/
theorem firstEntranceKernel_ne_zero_of (K : NonnegKernel ι) (H : Set ι) {i j : H} {n : ℕ}
    (h : (taboo K H ^ n * K) i j ≠ 0) : K.firstEntranceKernel H i j ≠ 0 := by
  rw [firstEntranceKernel_apply]
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 h)
    (ENNReal.le_tsum (f := fun n => (taboo K H ^ n * K) i j) n))

/-- **A path of `K` ending in `H` is a path of `K^H`** from every state of `H` that reaches its
start avoiding `H`. -/
theorem transGen_firstEntranceKernel_of_transGen (K : NonnegKernel ι) (H : Set ι) {a b : ι}
    (hab : Relation.TransGen (fun x y => K x y ≠ 0) a b) (hb : b ∈ H) :
    ∀ (i : H) (n : ℕ), (taboo K H ^ n) i a ≠ 0 →
      Relation.TransGen (fun x y => K.firstEntranceKernel H x y ≠ 0) i ⟨b, hb⟩ := by
  induction hab using Relation.TransGen.head_induction_on with
  | single h =>
    intro i n hn
    exact Relation.TransGen.single (firstEntranceKernel_ne_zero_of K H
      (i := i) (j := ⟨_, hb⟩) (mul_apply_ne_zero hn h))
  | @head a c hac _ ih =>
    intro i n hn
    by_cases hc : c ∈ H
    · refine Relation.TransGen.head (firstEntranceKernel_ne_zero_of K H (i := i) (j := ⟨c, hc⟩)
        (mul_apply_ne_zero hn hac)) (ih ⟨c, hc⟩ 0 ?_)
      rw [pow_zero, one_apply_self]
      exact one_ne_zero
    · refine ih i (n + 1) ?_
      rw [pow_succ]
      exact mul_apply_ne_zero hn (by rwa [taboo_apply_of_notMem K hc])

/-- **The first-entrance kernel of an irreducible kernel is irreducible**, at every set. -/
theorem IsIrreducible.firstEntranceKernel {K : NonnegKernel ι} (hK : K.IsIrreducible)
    (H : Set ι) : (K.firstEntranceKernel H).IsIrreducible := fun i j =>
  transGen_firstEntranceKernel_of_transGen K H (hK i j) j.2 i 0
    (by rw [pow_zero, one_apply_self]; exact one_ne_zero)

/-- **Every state reaching `H` enters it**: a path of `K` from `a` ending in `H`, reached from `i`
avoiding `H`, gives a first entrance from `i` into `H`. -/
theorem exists_taboo_pow_mul_ne_zero (K : NonnegKernel ι) (H : Set ι) {a b : ι}
    (hab : Relation.TransGen (fun x y => K x y ≠ 0) a b) (hb : b ∈ H) :
    ∀ (i : ι) (n : ℕ), (taboo K H ^ n) i a ≠ 0 → ∃ m, ∃ c ∈ H, (taboo K H ^ m * K) i c ≠ 0 := by
  induction hab using Relation.TransGen.head_induction_on with
  | single h => exact fun i n hn => ⟨n, _, hb, mul_apply_ne_zero hn h⟩
  | @head a c hac _ ih =>
    intro i n hn
    by_cases hc : c ∈ H
    · exact ⟨n, c, hc, mul_apply_ne_zero hn hac⟩
    · refine ih i (n + 1) ?_
      rw [pow_succ]
      exact mul_apply_ne_zero hn (by rwa [taboo_apply_of_notMem K hc])

/-- **Every state off `H` reached from `H` is entered from `H` avoiding it**: a path of `K` from a
state of `H` to `c ∉ H` gives a power of the taboo kernel with a nonzero entry from a state of `H`
to `c`. -/
theorem exists_taboo_pow_ne_zero_of_notMem (K : NonnegKernel ι) (H : Set ι) {h₀ c : ι}
    (hh₀ : h₀ ∈ H) (hp : Relation.TransGen (fun x y => K x y ≠ 0) h₀ c) :
    c ∉ H → ∃ h ∈ H, ∃ n, (taboo K H ^ n) h c ≠ 0 := by
  induction hp with
  | single hab =>
    intro hc
    exact ⟨h₀, hh₀, 1, by rw [pow_one, taboo_apply_of_notMem K hc]; exact hab⟩
  | @tail b c _ hbc ih =>
    intro hc
    by_cases hb : b ∈ H
    · exact ⟨b, hb, 1, by rw [pow_one, taboo_apply_of_notMem K hc]; exact hbc⟩
    · obtain ⟨h, hh, n, hn⟩ := ih hb
      exact ⟨h, hh, n + 1, by
        rw [pow_succ]
        exact mul_apply_ne_zero hn (by rwa [taboo_apply_of_notMem K hc])⟩

/-- A nonzero entry against a nonzero value gives a nonzero action. -/
theorem smul_apply_ne_zero {A : NonnegKernel ι} {v : ι → ℝ≥0∞} {i j : ι} (h1 : A i j ≠ 0)
    (h2 : v j ≠ 0) : (A • v) i ≠ 0 := by
  rw [smul_apply]
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero h1 h2))
    (ENNReal.le_tsum (f := fun j => A i j * v j) j))

/-- **The threshold one passes to the first-entrance kernel**: for an irreducible kernel, a state
`h` of `H` and any state `o`, the convergence norm of the first-entrance kernel at `h` is at most
one iff the convergence norm of the kernel at `o` is. -/
theorem IsIrreducible.convergenceNorm_firstEntranceKernel_le_one_iff {K : NonnegKernel ι}
    (hK : K.IsIrreducible) {H : Set ι} (h : H) (o : ι) :
    (K.firstEntranceKernel H).convergenceNorm h ≤ 1 ↔ K.convergenceNorm o ≤ 1 := by
  classical
  constructor
  · intro hF
    obtain ⟨z, hz0, hztop, hz⟩ := ((hK.firstEntranceKernel H).exists_smul_le_self_iff h).2 hF
    set zh : ι → ℝ≥0∞ := fun i => if hi : i ∈ H then z ⟨i, hi⟩ else 0 with hzhdef
    have hind : H.indicator zh = zh := by
      funext i
      by_cases hi : i ∈ H
      · rw [Set.indicator_of_mem hi]
      · rw [Set.indicator_of_notMem hi, hzhdef]
        simp [hi]
    set w := (taboo K H).potential (K • zh) with hwdef
    have hw := potential_eq (taboo K H) (K • zh)
    rw [← hwdef] at hw
    set y : ι → ℝ≥0∞ := fun i => if i ∈ H then zh i else w i with hy
    have hKy : K • y = w := by
      rw [smul_eq_taboo_smul_add_smul_indicator K H y]
      have h1 : taboo K H • y = taboo K H • w := by
        funext i
        rw [smul_apply, smul_apply]
        refine tsum_congr fun j => ?_
        by_cases hj : j ∈ H
        · rw [taboo_apply_of_mem K hj, zero_mul, zero_mul]
        · simp [hy, hj]
      have h2 : H.indicator y = zh := by
        funext i
        by_cases hi : i ∈ H
        · rw [Set.indicator_of_mem hi]
          simp [hy, hi]
        · rw [Set.indicator_of_notMem hi]
          simp [hzhdef, hi]
      rw [h1, h2, add_comm]
      exact hw.symm
    have hwH : ∀ i : H, w i = (K.firstEntranceKernel H • z) i := by
      intro i
      rw [hwdef, potential_smul, ← hind, green_taboo_mul_smul_indicator_apply]
      have hzz : (fun j : H => zh j) = z := funext fun j => by simp [hzhdef, j.2]
      rw [hzz]
    have hsup : K • y ≤ y := by
      rw [hKy]
      intro i
      by_cases hi : i ∈ H
      · have : y i = z ⟨i, hi⟩ := by simp [hy, hzhdef, hi]
        rw [this, hwH ⟨i, hi⟩]
        exact hz ⟨i, hi⟩
      · simp [hy, hi]
    have hpos : ∀ i, y i ≠ 0 := by
      intro i
      by_cases hi : i ∈ H
      · simpa [hy, hzhdef, hi] using hz0 ⟨i, hi⟩
      · simp only [hy, if_neg hi]
        obtain ⟨m, c, hc, hm⟩ := exists_taboo_pow_mul_ne_zero K H (hK i h.1) h.2 i 0
          (by rw [pow_zero, one_apply_self]; exact one_ne_zero)
        have hzc : zh c ≠ 0 := by simpa [hzhdef, hc] using hz0 ⟨c, hc⟩
        have hterm : (taboo K H ^ m • (K • zh)) i ≠ 0 := by
          rw [← mul_smul]
          exact smul_apply_ne_zero hm hzc
        rw [hwdef, potential_apply]
        exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hterm)
          (ENNReal.le_tsum (f := fun n => (taboo K H ^ n • (K • zh)) i) m))
    have htop : ∀ i, y i ≠ ⊤ := by
      intro i
      by_cases hi : i ∈ H
      · simpa [hy, hzhdef, hi] using hztop ⟨i, hi⟩
      · simp only [hy, if_neg hi]
        obtain ⟨h', hh', n, hn⟩ := exists_taboo_pow_ne_zero_of_notMem K H h.2 (hK h.1 i) hi
        have hwh' : w h' ≠ ⊤ := by
          rw [hwH ⟨h', hh'⟩]
          exact ne_top_of_le_ne_top (hztop ⟨h', hh'⟩) (hz ⟨h', hh'⟩)
        have hexc : taboo K H • w ≤ (1 : ℝ≥0∞) • w := by
          rw [one_smul]
          intro j
          rw [congrFun hw j, Pi.add_apply]
          exact le_add_self
        have hpow := pow_smul_le_pow_smul_of_smul_le hexc n h'
        rw [one_pow, one_smul, smul_apply] at hpow
        have hle : (taboo K H ^ n) h' i * w i ≤ w h' :=
          le_trans (ENNReal.le_tsum (f := fun j => (taboo K H ^ n) h' j * w j) i) hpow
        intro hwi
        rw [hwi, ENNReal.mul_top hn] at hle
        exact hwh' (top_le_iff.1 hle)
    exact (hK.exists_smul_le_self_iff o).1 ⟨y, hpos, htop, hsup⟩
  · intro hK1
    obtain ⟨y, hy0, hytop, hy⟩ := (hK.exists_smul_le_self_iff o).2 hK1
    refine convergenceNorm_le_one_of_isExcessive (x := fun j : H => y j) (fun i => ?_)
      (hy0 h) (hytop h)
    have := potential_taboo_add_firstEntranceKernel_smul_le K H (d := 0) (y := y)
      (by simpa using hy) i
    exact le_trans le_add_self this

end NonnegKernel
