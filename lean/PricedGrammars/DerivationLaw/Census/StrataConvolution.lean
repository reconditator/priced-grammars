/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Skeleton.GrammarSkeleton
import PricedGrammars.DerivationLaw.Census.CertificateRounding

/-!
# The stratum recursion in convolution form, its operation count, and its equality with the stratum
  sums

The stratum sums `S^R_n(β) = Σ_{|τ| = n} P(τ)^β` of a row assignment satisfy a recursion in the
size: a derivation of size `n ≥ 1` from `R` is a production `p` of `R` applied to its offspring, one
derivation for each reference of `p` counted with multiplicity, whose sizes add up to `n − 1`.
This module writes that recursion as an explicit array filled by size, folding each production's
offspring in ONE REFERENCE AT A TIME, and counts the sums and products it performs.

* The partial array of a production `p` after its first `j` references, at size `m`, is the sum
  over `m′ ≤ m` of the partial array after `j − 1` references at `m′` times the array value of
  the `j`-th reference at `m − m′`; after no reference it is `1` at size `0` and `0` above.
* A rule's value in the array at size `n ≥ 1` is the sum over its productions of the row power
  `Q(p|R)^β` times the production's full partial array at `n − 1`; at size `0` it is `0`.

It defines the array, the grammar size and the operation count, with their unfolding equations; it
shows that the array satisfies the root recursion of the stratum sums, bounds the operation count by
`2N²` times the grammar size, and proves that the array is exact: at nonnegative rows and every real
order, it equals the stratum sums at every rule and every size up to any `N`.

## Main definitions

* `Skeleton.size` — the total size of the productions: one for each production plus one
  for each occurrence of a rule on its right side.
* `Skeleton.refCount` — the number of references of a production, with multiplicity.
* `Skeleton.refOrder` — a fixed enumeration `Fin (refCount R p) ≃ Σ T, Fin (mult R p T)`
  of the references of a production: the order in which they are folded.
* `Skeleton.offspringConv` — the partial arrays of a production against an arbitrary array of
  rule values (one reference folded at a time).
* `Skeleton.strataConv` — the rule array, by recursion on the size.
* `Skeleton.partialConv` — the partial arrays of a production against the rule array.
* `Skeleton.strataConvOps` — the number of sums and products performed to fill the array
  up to size `N`, each entry computed once.

## Main results

### The array and its recursion

* `Skeleton.strataConv_zero`, `Skeleton.strataConv_succ` — the rule array is `0` at
  size `0`, and at size `n + 1` is the production sum of the row power times the full partial
  array at `n`.
* `Skeleton.offspringConv_congr` — the partial array at size `m` reads the rule values only at
  sizes `≤ m`, so the recursion is well founded on the size.
* `Skeleton.offspringConv_eq_sum_piAntidiag`, `Skeleton.offspringConv_refCount_eq_tsum` — the
  partial array after the first `j` references is the sum over their size profiles of the product
  of the array values; after all references, the profile sum over all the offspring.
* `Skeleton.strataConv_eq_sum_tsum` — at size `n ≥ 1` the rule array satisfies the root
  recursion of the stratum sums with equality.
* `Skeleton.strataConvOps_le` — filling the array to size `N` takes at most `2N²·size`
  sums and products.

### Exactness

* `Skeleton.strataConv_eq_strataSum` — at nonnegative rows and every real order, the
  array equals the stratum sums `Skeleton.strataSum` (of `CensusPressure`) at every rule and
  every size `n ≤ N`.

## Modeling decisions

* **Rows and orders.** `Q : G.ProdFun` is any real row assignment and `β : ℝ` any order; the row
  power is `ENNReal.ofReal (Q R p) ^ β`, the same factor the stratum sums carry in their root
  recursion `SelfLoopCensus.strataSum_root_split`, and the array lives in `[0, ∞]`. No hypothesis on
  `Q` or `β` enters a definition; the equality of the array with the stratum sums asks nonnegative
  rows. Over a fixed total only finitely many size profiles exist, so the profile sums, `tsum`s in
  `[0, ∞]`, are finite sums.
* **The reference order.** The references of a production are the sigma type
  `Σ T, Fin (mult R p T)`; `refOrder` is an arbitrary fixed equivalence with `Fin (refCount R p)`
  (from the finite enumeration). The full partial array does not depend on the order (the
  convolution is commutative and associative), so any fixed order serves.
* **Indices past the last reference.** `offspringConv` is defined at every `j : ℕ`; once `j ≥
  refCount R p` there is no further reference to fold and the partial array stays the full one. Only
  `j ≤ refCount R p` is used by the rule array.
* **Size zero.** The rule array is `0` at size `0` for every rule, as is every stratum
  sum at size `0`.
* **The operation count** is the count of the arithmetic steps of this explicit recursion, each
  sum or product of two numbers counting one step, in exact arithmetic: a partial entry at size
  `m` (after `j ≥ 1` references) costs `m + 1` products and `m` sums; a rule entry at size
  `1 ≤ n ≤ N` costs one product per production and one sum fewer than the number of productions
  (none for a rule with no production). The partial entries needed to fill the rule array to
  size `N` are those at sizes `m ≤ N − 1`, for every production and every `1 ≤ j ≤ refCount`.
  The indicator after no reference costs nothing. It is a count of steps, not a running time:
  no cost of storage, indexing or number size is modelled.
* **Exactness** is obtained from the root recursion of the array and the two one-sided
  comparisons of `PricedGrammars.DerivationLaw.Census.CertificateRounding` applied to the
  exact row powers.

## Scope

* The equality with the stratum sums is stated for nonnegative rows only.
* `strataConvOps_le` is an upper bound only, and a count of arithmetic steps, not a running time.
* No rounding is modelled: the array is computed in exact `[0, ∞]` arithmetic.

## Tags

stratum sum, convolution, recursion, operation count, grammar size, exactness
-/

@[expose] public section
section ConvolutionArray

noncomputable section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The total size of the productions**: one for each production, plus one for each
occurrence of a rule among its references (counted with multiplicity). -/
def size : ℕ := ∑ R : V, ∑ p : G.Production R, (1 + ∑ T : V, G.mult R p T)

/-- The number of references of a production, counted with multiplicity. -/
def refCount (R : V) (p : G.Production R) : ℕ := ∑ T : V, G.mult R p T

/-- The references of a production, with multiplicity, are as many as `refCount`. -/
lemma card_refs (R : V) (p : G.Production R) :
    Fintype.card (Σ T : V, Fin (G.mult R p T)) = G.refCount R p := by
  simp [refCount, Fintype.card_sigma]

/-- **The fold order of the references of a production**: a fixed enumeration of the
references `Σ T, Fin (mult R p T)` by `Fin (refCount R p)`; the `j`-th reference is folded in
`j`-th. -/
def refOrder (R : V) (p : G.Production R) : Fin (G.refCount R p) ≃ Σ T : V, Fin (G.mult R p T) :=
  (Fintype.equivFinOfCardEq (G.card_refs R p)).symm

/-- **The partial arrays of a production against an array of rule values** `S T m`: after no
reference, the indicator of size `0`; after `j + 1` references, the convolution in the size of
the partial array after `j` references with the values of the `(j+1)`-th reference (in the order
`refOrder`). Past the last reference the array stays the full one. -/
def offspringConv (S : V → ℕ → ℝ≥0∞) {R : V} (p : G.Production R) : ℕ → ℕ → ℝ≥0∞
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m =>
    if h : j < G.refCount R p then
      ∑ m' ∈ Finset.range (m + 1),
        offspringConv S p j m' * S (G.refOrder R p ⟨j, h⟩).1 (m - m')
    else offspringConv S p j m

/-- **The stratum array in convolution form**: at size `0` it is `0`; at size `n + 1` it is the
sum over the productions `p` of `R` of the row power `Q(p|R)^β` times the full partial array of
`p` at size `n`, read against the array at the sizes `≤ n` already filled. -/
def strataConv (Q : G.ProdFun) (β : ℝ) : V → ℕ → ℝ≥0∞
  | _, 0 => 0
  | R, n + 1 => ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β *
      G.offspringConv (fun T m => if m ≤ n then strataConv Q β T m else 0) p (G.refCount R p) n
termination_by _ n => n

/-- **The partial arrays of a production against the stratum array**: the array of `p` after
its first `j` references at size `m`. -/
def partialConv (Q : G.ProdFun) (β : ℝ) (R : V) (p : G.Production R) (j m : ℕ) : ℝ≥0∞ :=
  G.offspringConv (G.strataConv Q β) p j m

/-- **The number of sums and products to fill the stratum array up to size `N`**, each entry
computed once: for every rule, every production and every `1 ≤ j ≤ refCount`, a partial entry at
each size `m ≤ N − 1` costing `m + 1` products and `m` sums; and for every rule a rule entry at
each size `1 ≤ n ≤ N` costing one product per production and one sum fewer than the number of
productions (none for a rule with no production). A count of the steps of the recursion, not a
running time. -/
def strataConvOps (N : ℕ) : ℕ :=
  ∑ R : V, ((∑ p : G.Production R, ∑ _j : Fin (G.refCount R p),
      ∑ m ∈ Finset.range N, ((m + 1) + m)) +
    ∑ _n ∈ Finset.Icc 1 N, (G.n R + (G.n R - 1)))

/-! ### Unfolding -/

lemma offspringConv_zero (S : V → ℕ → ℝ≥0∞) {R : V} (p : G.Production R) (m : ℕ) :
    G.offspringConv S p 0 m = if m = 0 then 1 else 0 := by
  rw [offspringConv]

lemma offspringConv_succ (S : V → ℕ → ℝ≥0∞) {R : V} (p : G.Production R) {j : ℕ}
    (hj : j < G.refCount R p) (m : ℕ) :
    G.offspringConv S p (j + 1) m = ∑ m' ∈ Finset.range (m + 1),
      G.offspringConv S p j m' * S (G.refOrder R p ⟨j, hj⟩).1 (m - m') := by
  rw [offspringConv, dif_pos hj]

lemma offspringConv_succ_of_le (S : V → ℕ → ℝ≥0∞) {R : V} (p : G.Production R) {j : ℕ}
    (hj : G.refCount R p ≤ j) (m : ℕ) :
    G.offspringConv S p (j + 1) m = G.offspringConv S p j m := by
  rw [offspringConv, dif_neg (Nat.not_lt.mpr hj)]

/-- The partial array at size `m` reads the rule values only at sizes `≤ m`. -/
lemma offspringConv_congr {S S' : V → ℕ → ℝ≥0∞} {R : V} (p : G.Production R) (j : ℕ) {m : ℕ}
    (h : ∀ T m', m' ≤ m → S T m' = S' T m') :
    G.offspringConv S p j m = G.offspringConv S' p j m := by
  induction j generalizing m with
  | zero => simp only [offspringConv_zero]
  | succ j ih =>
    by_cases hj : j < G.refCount R p
    · rw [G.offspringConv_succ S p hj, G.offspringConv_succ S' p hj]
      refine Finset.sum_congr rfl fun m' hm' => ?_
      have hm'm : m' ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')
      rw [ih fun T k hk => h T k (hk.trans hm'm), h _ _ (Nat.sub_le m m')]
    · rw [G.offspringConv_succ_of_le S p (Nat.not_lt.mp hj),
        G.offspringConv_succ_of_le S' p (Nat.not_lt.mp hj), ih h]

/-- **The stratum array vanishes at size `0`.** -/
lemma strataConv_zero (Q : G.ProdFun) (β : ℝ) (R : V) : G.strataConv Q β R 0 = 0 := by
  rw [strataConv]

/-- **The stratum array at size `n + 1`** is the sum over the productions `p` of `R` of the row
power `Q(p|R)^β` times the full partial array of `p` at size `n`. -/
lemma strataConv_succ (Q : G.ProdFun) (β : ℝ) (R : V) (n : ℕ) :
    G.strataConv Q β R (n + 1) = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β *
      G.partialConv Q β R p (G.refCount R p) n := by
  rw [strataConv]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [partialConv, G.offspringConv_congr p _ fun T m' hm' => if_pos hm']

section

open Finset

/-- **Folding references one at a time is the profile sum over those references.** After the
first `j ≤ refCount R p` references in the fold order, the partial array of a production at size
`m` is the sum, over the assignments of sizes to those references totalling `m`, of the product
of the array values at the assigned sizes. -/
theorem offspringConv_eq_sum_piAntidiag [DecidableEq V] (S : V → ℕ → ℝ≥0∞) {R : V}
    (p : G.Production R) (j : ℕ) (hj : j ≤ G.refCount R p) (m : ℕ) :
    G.offspringConv S p j m =
      ∑ f ∈ piAntidiag ({i | ((G.refOrder R p).symm i : ℕ) < j} : Finset _) m,
        ∏ i ∈ ({i | ((G.refOrder R p).symm i : ℕ) < j} : Finset _), S i.1 (f i) := by
  induction j generalizing m with
  | zero =>
    have h0 : ({i | ((G.refOrder R p).symm i : ℕ) < 0} :
        Finset (Σ T : V, Fin (G.mult R p T))) = ∅ := by
      ext i; simp
    rw [h0, offspringConv_zero, piAntidiag_empty]
    split_ifs <;> simp
  | succ j ih =>
    have hjlt : j < G.refCount R p := hj
    set a := G.refOrder R p ⟨j, hjlt⟩ with ha_def
    set s : Finset (Σ T : V, Fin (G.mult R p T)) :=
      {i | ((G.refOrder R p).symm i : ℕ) < j} with hs_def
    have ha : a ∉ s := by simp [s, a]
    have hs : ({i | ((G.refOrder R p).symm i : ℕ) < j + 1} :
        Finset (Σ T : V, Fin (G.mult R p T))) = cons a s ha := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_cons, s, a]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inr h
        · exact Or.inl ((Equiv.symm_apply_eq _).mp (Fin.ext h))
      · rintro (rfl | h)
        · simp
        · omega
    rw [hs, piAntidiag_cons, sum_disjiUnion, G.offspringConv_succ S p hjlt,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l => G.offspringConv S p j k * S a.1 l), ← Finset.Nat.sum_antidiagonal_swap]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_map, ih hjlt.le, sum_mul]
    refine sum_congr rfl fun f hf => ?_
    have hfa : f a = 0 := by
      by_contra h
      exact ha ((mem_piAntidiag.mp hf).2 a h)
    rw [prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, hfa, zero_add, Prod.snd_swap]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun t ht => ?_
    rw [if_neg (ne_of_mem_of_not_mem ht ha), add_zero]

/-- **The full partial array is the profile sum.** Folding every reference of a production
against an array `S` gives, at size `m`, the sum over the size profiles of the offspring (one size
per reference, with multiplicity, totalling `m`) of the product of the array values. -/
theorem offspringConv_refCount_eq_tsum (S : V → ℕ → ℝ≥0∞) {R : V} (p : G.Production R) (m : ℕ) :
    G.offspringConv S p (G.refCount R p) m =
      ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = m},
        ∏ i, S i.1 (f.val i) := by
  classical
  have huniv : ({i | ((G.refOrder R p).symm i : ℕ) < G.refCount R p} :
      Finset (Σ T : V, Fin (G.mult R p T))) = univ := by
    ext i; simp
  rw [G.offspringConv_eq_sum_piAntidiag S p _ le_rfl m, huniv, ← Finset.tsum_subtype]
  exact (Equiv.tsum_eq
    (Equiv.subtypeEquivRight (p := fun f : (Σ T : V, Fin (G.mult R p T)) → ℕ => ∑ i, f i = m)
      (q := fun f => f ∈ piAntidiag univ m) fun f => by simp)
    (fun f : {f // f ∈ piAntidiag univ m} => ∏ i, S i.1 (f.val i))).symm

/-- **The array satisfies the root recursion of the stratum sums with equality**: at a size
`n ≥ 1`, the sum over the productions of the row power times the profile sum of the array over
the offspring at total `n − 1`. -/
theorem strataConv_eq_sum_tsum (Q : G.ProdFun) (β : ℝ) (R : V) {n : ℕ} (hn : 1 ≤ n) :
    G.strataConv Q β R n = ∑ p : G.Production R, ENNReal.ofReal (Q R p) ^ β *
      ∑' f : {f : (Σ T : V, Fin (G.mult R p T)) → ℕ // ∑ i, f i = n - 1},
        ∏ i, G.strataConv Q β i.1 (f.val i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [strataConv_succ, Nat.add_sub_cancel]
  exact sum_congr rfl fun p _ => by rw [partialConv, offspringConv_refCount_eq_tsum]

/-- **Filling the array to size `N` takes at most `2N²‖G‖` sums and products.** -/
theorem strataConvOps_le {V : Type*} [Fintype V] (G : PricedGrammars.Skeleton V)
    (N : ℕ) : G.strataConvOps N ≤ (2 : ℕ) * N ^ (2 : ℕ) * G.size := by
  have hodd : ∀ N : ℕ, ∑ m ∈ range N, ((m + 1) + m) = N ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; ring
  have hN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  unfold strataConvOps size
  rw [mul_sum]
  refine sum_le_sum fun R _ => ?_
  have hn : G.n R = ∑ _p : G.Production R, 1 := by simp [n]
  simp only [hodd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel]
  have h1 : ∑ p : G.Production R, G.refCount R p * N ^ 2 ≤
      ∑ p : G.Production R, 2 * N ^ 2 * ∑ T : V, G.mult R p T :=
    sum_le_sum fun p _ => by
      rw [refCount, mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ two_pos)
  have h2 : N * (G.n R + (G.n R - 1)) ≤ 2 * N ^ 2 * G.n R := by
    have : G.n R + (G.n R - 1) ≤ 2 * G.n R := by omega
    calc N * (G.n R + (G.n R - 1)) ≤ N * (2 * G.n R) := Nat.mul_le_mul_left _ this
      _ ≤ N ^ 2 * (2 * G.n R) := Nat.mul_le_mul_right _ hN
      _ = 2 * N ^ 2 * G.n R := by ring
  have h3 : 2 * N ^ 2 * ∑ p : G.Production R, (1 + ∑ T : V, G.mult R p T) =
      2 * N ^ 2 * G.n R + ∑ p : G.Production R, 2 * N ^ 2 * ∑ T : V, G.mult R p T := by
    rw [sum_add_distrib, mul_add, ← hn, mul_sum]
  omega

end

end Skeleton

end PricedGrammars

end

end ConvolutionArray

section ArrayExactness

noncomputable section

open scoped BigOperators ENNReal

open Finset

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The convolution array is the stratum sums.** On a grammar, at nonnegative
rows and any real order `β`, the array equals `strataSum` at every rule and every size `n ≤ N`. -/
theorem strataConv_eq_strataSum (Q : G.ProdFun)
    (hQ : ∀ (R : V) (p : G.Production R), 0 ≤ Q R p) {β : ℝ} (N : ℕ) :
    ∀ (R : V) (n : ℕ), n ≤ N → G.strataConv Q β R n = G.strataSum Q R n β := by
  intro R n hn
  exact le_antisymm
    (G.le_strataSum_of_roundedDown Q hQ N _ (fun R p => ENNReal.ofReal (Q R p) ^ β)
      (fun _ _ => le_rfl) (G.strataConv_zero Q β)
      (fun R n h1 _ => (G.strataConv_eq_sum_tsum Q β R h1).le) R n hn)
    (G.strataSum_le_of_roundedUp Q hQ N _ (fun R p => ENNReal.ofReal (Q R p) ^ β)
      (fun _ _ => le_rfl) (fun R n h1 _ => (G.strataConv_eq_sum_tsum Q β R h1).ge) R n hn)

end Skeleton

end PricedGrammars

end

end ArrayExactness
