/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.CommunicatingClass
public import PricedGrammars.Classical.NonnegKernel.FirstEntranceKernel
import PricedGrammars.Classical.NonnegKernel.FirstEntranceDecomposition
import PricedGrammars.Classical.NonnegKernel.FirstEntranceRadius
import PricedGrammars.Classical.NonnegKernel.FirstReturnRadius
import PricedGrammars.Classical.NonnegKernel.GreenSupport
import PricedGrammars.Classical.NonnegKernel.Subinvariant

/-!
# The first-entrance kernel state by state: first returns, classes and the threshold one

For any nonnegative kernel `K` and any set `H` of states, the first-entrance kernel `K^H` (the mass
of the paths from a state of `H` to a state of `H` with no visit to `H` in between) has at each
state `h` of `H` the first-return mass of `K` at `h`. So its convergence norm at `h` is at most one
exactly when that of `K` at `h` is, with no irreducibility. A state of `H` reaches another through
the entries of `K^H` exactly when it does through those of `K`, so the communicating class of `h`
under `K^H` is the part in `H` of its class under `K`.

## Main results

* `NonnegKernel.evalENNReal_firstReturnSeries_firstEntranceKernel` — every `K`, `H` and `h ∈ H`: the
  first-return masses of `K^H` and of `K` at `h` are equal.
* `NonnegKernel.convergenceNorm_firstEntranceKernel_le_one_iff` — every `K`, `H` and `h ∈ H`: the
  convergence norm of `K^H` at `h` is at most one iff that of `K` at `h` is.
* `NonnegKernel.reflTransGen_firstEntranceKernel_iff`,
  `NonnegKernel.communicatingClass_firstEntranceKernel` — reach and classes of `K^H` are those of
  `K`, read on `H`.
* `NonnegKernel.firstEntranceKernel_apply_eq_of_subset` — `H ⊆ H'`, no state of `H' ∖ H` reaching
  `j ∈ H`: `K^H(i, j) = K^{H'}(i, j)`.
* `NonnegKernel.one_lt_convergenceNorm_iff_realRadius` — the class of `o` finite: the convergence
  norm at `o` exceeds one iff an entry between two states of the class is infinite or the spectral
  radius of the class block exceeds one.

## Modeling decisions

* Entries are in `[0, ∞]`; rows may be infinite and `H` may be infinite. The first-return mass is
  the first-return series at one (`NonnegKernel.firstEntranceKernel_singleton_apply_self`).
* The spectral radius is that of the real matrix of the class block, whose infinite entries are read
  as `0`; the infinite entries have their own clause.

## Scope

* Only the threshold one is treated: the value of the convergence norm of `K^H` away from one is not
  compared with that of `K`.

## Tags

nonnegative kernel, first-entrance kernel, first return, communicating class, convergence norm,
spectral radius
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace NonnegKernel

variable {ι : Type*}

/-- **First returns pass to the first-entrance kernel**: at a state `h` of `H`, the first-return
mass of `K^H` is that of `K`. -/
theorem evalENNReal_firstReturnSeries_firstEntranceKernel (K : NonnegKernel ι) (H : Set ι)
    (h : H) :
    ((K.firstEntranceKernel H).firstReturnSeries h).evalENNReal 1 =
      (K.firstReturnSeries h).evalENNReal 1 := by
  have hS : ∀ S : Set H, S = {h} → ∀ hh : h ∈ S,
      (K.firstEntranceKernel H).firstEntranceKernel S ⟨h, hh⟩ ⟨h, hh⟩ =
        (K.firstEntranceKernel H).firstEntranceKernel {h} ⟨h, Set.mem_singleton h⟩
          ⟨h, Set.mem_singleton h⟩ := by
    rintro S rfl hh
    rfl
  rw [← firstEntranceKernel_singleton_apply_self, ← firstEntranceKernel_singleton_apply_self,
    ← hS {k : H | (k : ι) ∈ ({(h : ι)} : Set ι)} (by ext k; simp [Subtype.ext_iff])
      (Set.mem_singleton (h : ι))]
  exact firstEntranceKernel_firstEntranceKernel K (H := {(h : ι)}) (H' := H)
    (Set.singleton_subset_iff.2 h.2) _ _

/-- **The threshold one passes to the first-entrance kernel state by state**: for every kernel,
every set `H` and every state `h` of `H`, the convergence norm of `K^H` at `h` is at most one iff
that of `K` at `h` is. -/
theorem convergenceNorm_firstEntranceKernel_le_one_iff (K : NonnegKernel ι) (H : Set ι) (h : H) :
    (K.firstEntranceKernel H).convergenceNorm h ≤ 1 ↔ K.convergenceNorm h ≤ 1 := by
  rw [← evalENNReal_firstReturnSeries_one_le_one_iff,
    evalENNReal_firstReturnSeries_firstEntranceKernel,
    evalENNReal_firstReturnSeries_one_le_one_iff]

/-- **Reach through the first-entrance kernel is reach**: between states of `H`, along nonzero
entries. -/
theorem reflTransGen_firstEntranceKernel_iff (K : NonnegKernel ι) (H : Set ι) (i j : H) :
    Relation.ReflTransGen (fun a b => K.firstEntranceKernel H a b ≠ 0) i j ↔
      Relation.ReflTransGen (fun a b => K a b ≠ 0) (i : ι) j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
    refine ih.trans ?_
    change K.firstEntranceKernel H a b ≠ 0 at hab
    rw [firstEntranceKernel_apply] at hab
    obtain ⟨n, hn⟩ := not_forall.1 fun h0 => hab (ENNReal.tsum_eq_zero.2 h0)
    refine (exists_pow_apply_ne_zero_iff K a b).1 ⟨n + 1, fun h0 => hn ?_⟩
    refine le_antisymm (le_trans ?_ h0.le) zero_le
    rw [pow_succ, mul_apply, mul_apply]
    exact ENNReal.tsum_le_tsum fun k => mul_le_mul' (pow_le_pow_of_le (taboo_le K H) n _ _) le_rfl
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · rw [Subtype.ext h]
    · exact (transGen_firstEntranceKernel_of_transGen K H h j.2 i 0
        (by rw [pow_zero, one_apply_self]; exact one_ne_zero)).to_reflTransGen

/-- **The class under the first-entrance kernel is the part of the class in `H`.** -/
theorem communicatingClass_firstEntranceKernel (K : NonnegKernel ι) (H : Set ι) (h : H) :
    (K.firstEntranceKernel H).communicatingClass h =
      {k : H | (k : ι) ∈ K.communicatingClass h} := by
  ext k
  simp only [communicatingClass, Set.mem_ofPred_eq, reflTransGen_firstEntranceKernel_iff]

/-- **Killing on states that do not lead to `j` changes nothing at `j`**: if `H ⊆ H'` and no state
of `H' ∖ H` reaches `j ∈ H`, the first-entrance kernels at `H` and at `H'` have one entry from `i`
to `j`. -/
theorem firstEntranceKernel_apply_eq_of_subset (K : NonnegKernel ι) {H H' : Set ι} (h : H ⊆ H')
    (i j : H) (hj : ∀ k ∈ H', k ∉ H → ¬ Relation.ReflTransGen (fun a b => K a b ≠ 0) k j) :
    K.firstEntranceKernel H i j = K.firstEntranceKernel H' ⟨i, h i.2⟩ ⟨j, h j.2⟩ := by
  have key : ∀ (n : ℕ) (a : ι), (taboo K H ^ n * K) a j = (taboo K H' ^ n * K) a j := by
    intro n
    induction n with
    | zero => intro a; rw [pow_zero, pow_zero]
    | succ n ih =>
      intro a
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc, mul_apply, mul_apply]
      refine tsum_congr fun k => ?_
      rw [ih k]
      by_cases hk : k ∈ H
      · rw [taboo_apply_of_mem K hk, taboo_apply_of_mem K (h hk)]
      · by_cases hk' : k ∈ H'
        · have h0 : (taboo K H' ^ n * K) k j = 0 := by
            by_contra hne
            refine hj k hk' hk ((exists_pow_apply_ne_zero_iff K k j).1 ⟨n + 1, fun h0 => hne ?_⟩)
            refine le_antisymm (le_trans ?_ h0.le) zero_le
            rw [pow_succ, mul_apply, mul_apply]
            exact ENNReal.tsum_le_tsum fun k =>
              mul_le_mul' (pow_le_pow_of_le (taboo_le K H') n _ _) le_rfl
          rw [h0, mul_zero, mul_zero]
        · rw [taboo_apply_of_notMem K hk, taboo_apply_of_notMem K hk']
  rw [firstEntranceKernel_apply, firstEntranceKernel_apply]
  exact tsum_congr fun n => key n i

/-- **An infinite entry inside the class of `o` puts the convergence norm above one.** -/
theorem one_lt_convergenceNorm_of_apply_eq_top (K : NonnegKernel ι) {o i j : ι}
    (hi : i ∈ K.communicatingClass o) (hj : j ∈ K.communicatingClass o) (hij : K i j = ⊤) :
    1 < K.convergenceNorm o := by
  have hij0 : K i j ≠ 0 := by rw [hij]; exact ENNReal.top_ne_zero
  have hcyc : Relation.TransGen (fun a b => K a b ≠ 0) o o :=
    (Relation.TransGen.tail' hi.1 hij0).trans_left hj.2
  have hirr := isIrreducible_restrict_communicatingClass hcyc
  rw [← convergenceNorm_restrict_communicatingClass, ← not_le]
  intro hle
  obtain ⟨y, hy0, hytop, hy⟩ := (hirr.exists_smul_le_self_iff _).2 hle
  have h1 := hy ⟨i, hi⟩
  rw [smul_apply] at h1
  have h2 := (ENNReal.le_tsum (f := fun k : K.communicatingClass o =>
    K.restrict (K.communicatingClass o) ⟨i, hi⟩ k * y k) ⟨j, hj⟩).trans h1
  rw [restrict_apply, hij, ENNReal.top_mul (hy0 _)] at h2
  exact hytop _ (top_le_iff.1 h2)

/-- **The threshold one at a finite class is its spectral radius**: with the class of `o` finite,
the convergence norm of `K` at `o` exceeds one iff an entry between two states of the class is
infinite or the spectral radius of the class block exceeds one. -/
theorem one_lt_convergenceNorm_iff_realRadius (K : NonnegKernel ι) (o : ι)
    [Fintype (K.communicatingClass o)] [DecidableEq (K.communicatingClass o)] :
    1 < K.convergenceNorm o ↔ (∃ i j : K.communicatingClass o, K i j = ⊤) ∨
      1 < (toMatrix (K.restrict (K.communicatingClass o))).realRadius := by
  by_cases h : ∃ i j : K.communicatingClass o, K i j = ⊤
  · obtain ⟨i, j, hij⟩ := h
    exact ⟨fun _ => Or.inl ⟨i, j, hij⟩,
      fun _ => one_lt_convergenceNorm_of_apply_eq_top K i.2 j.2 hij⟩
  · rw [or_iff_right h, convergenceNorm_eq_ofReal_realRadius_restrict K o
      fun i j hij => h ⟨i, j, hij⟩, ENNReal.one_lt_ofReal]

end NonnegKernel

end
