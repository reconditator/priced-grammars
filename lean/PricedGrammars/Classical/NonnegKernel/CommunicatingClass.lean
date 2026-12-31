/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.GlobalRate
public import PricedGrammars.Classical.NonnegKernel.MatrixPassage
import PricedGrammars.Classical.NonnegKernel.FiniteIndex
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.GreenSupport

/-!
# The convergence norm is read on the communicating class

For a nonnegative kernel `K` on an arbitrary type `ι` (`NonnegKernel`, entries in `[0, ∞]`) and a
state `o`, the *communicating class* of `o` is the set of states that `o` reaches and that reach
`o` along nonzero entries (paths of length zero included, so `o` belongs to it). A closed path
through `o` never leaves the class, so the powers of `K` between states of the class are the
powers of the restriction of `K` to the class, and the convergence norm at `o` is read on the
restriction. On a finite class with finite entries it is the spectral radius of its
principal submatrix on the class.
The module also records the bounded spectral radius of the identity kernel.

## Main definitions

* `NonnegKernel.communicatingClass K o` — the communicating class of `o`.

## Main results

* `NonnegKernel.pow_apply_eq_restrict_communicatingClass` — between states of the class the
  powers of `K` are those of its restriction to the class; no hypothesis.
* `NonnegKernel.convergenceNorm_restrict_communicatingClass` — the convergence norm at `o` is
  that of the restriction, for every kernel on every index type.
* `NonnegKernel.isIrreducible_restrict_communicatingClass` — when `o` lies on a closed path of
  positive length, the restriction to its class is irreducible.
* `NonnegKernel.convergenceNorm_eq_ofReal_realRadius_restrict` — when the class is finite and
  the entries between its states are finite, the convergence norm at `o` is the spectral radius
  of the restriction of `K` to the class (no finiteness of `ι`, no irreducibility of `K`).
* `NonnegKernel.linftyNorm_one`, `NonnegKernel.boundedSpectralRadius_one` — the identity kernel
  on a nonempty index type has `ℓ∞` norm and bounded spectral radius `1`.

## Modeling decisions

* Reachability is `Relation.ReflTransGen (fun a b => K a b ≠ 0)`, the relation of
  `NonnegKernel.exists_pow_apply_ne_zero_iff`; a state off every closed path has the singleton
  class, on which the restriction is the zero kernel and both sides of the radius identity are
  `0`.
* The class is a `Set ι`; the radius identity takes the `Fintype` and `DecidableEq` instances of
  the class as arguments, so it applies on any index type whose class of `o` is finite.

## Scope

* The radius identity needs finite entries on the class (the real matrix of an infinite entry is not
  defined); with an infinite entry on a closed path through `o` the convergence norm is `∞`
  (`NonnegKernel.IsIrreducible.convergenceNorm_eq_top_of_apply_eq_top`, read on the restriction to
  the class).
* No ordering of the classes (the condensation) is built; the largest convergence norm over a
  finite index is `NonnegKernel.iSup_convergenceNorm_eq_ofReal_realRadius`.
* `NonnegKernel.boundedSpectralRadius_one` needs a nonempty index: on the empty type the norm and
  the radius are `0`.

## References

E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer 1981, §1.2 and ch. 6.

## Tags

nonnegative kernel, communicating class, convergence norm, spectral radius, restriction
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter

namespace NonnegKernel

variable {ι : Type*}

/-- The **communicating class** of `o`: the states that `o` reaches and that reach `o` along
nonzero entries of `K`, paths of length zero included. -/
def communicatingClass (K : NonnegKernel ι) (o : ι) : Set ι :=
  {j | Relation.ReflTransGen (fun a b => K a b ≠ 0) o j ∧
    Relation.ReflTransGen (fun a b => K a b ≠ 0) j o}

theorem self_mem_communicatingClass (K : NonnegKernel ι) (o : ι) :
    o ∈ communicatingClass K o :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- A state on a path between two states of the class lies in the class. -/
theorem mem_communicatingClass_of_reflTransGen {K : NonnegKernel ι} {o i j k : ι}
    (hi : i ∈ communicatingClass K o) (hj : j ∈ communicatingClass K o)
    (hik : Relation.ReflTransGen (fun a b => K a b ≠ 0) i k)
    (hkj : Relation.ReflTransGen (fun a b => K a b ≠ 0) k j) : k ∈ communicatingClass K o :=
  ⟨hi.1.trans hik, hkj.trans hj.2⟩

/-- **Paths between states of the class stay in it**: on the class, the powers of `K` are the
powers of its restriction to the class. -/
theorem pow_apply_eq_restrict_communicatingClass (K : NonnegKernel ι) (o : ι) :
    ∀ (n : ℕ) (i j : communicatingClass K o),
      (K ^ n) i j = (K.restrict (communicatingClass K o) ^ n) i j := by
  intro n
  induction n with
  | zero =>
    intro i j
    by_cases h : i = j
    · subst h
      rw [pow_zero, pow_zero, one_apply_self, one_apply_self]
    · rw [pow_zero, pow_zero, one_apply_of_ne (fun h' => h (Subtype.ext h')), one_apply_of_ne h]
  | succ n ih =>
    intro i j
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    simp only [← ih, restrict_apply]
    symm
    refine tsum_subtype_eq_of_support_subset (f := fun m => (K ^ n) i m * K m j) ?_
    intro m hm
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 hm)
    exact mem_communicatingClass_of_reflTransGen i.2 j.2
      ((exists_pow_apply_ne_zero_iff K i m).1 ⟨n, h1⟩) (Relation.ReflTransGen.single h2)

/-- **The convergence norm is read on the class**, for every kernel. -/
theorem convergenceNorm_restrict_communicatingClass (K : NonnegKernel ι) (o : ι) :
    (K.restrict (communicatingClass K o)).convergenceNorm ⟨o, self_mem_communicatingClass K o⟩ =
      convergenceNorm K o := by
  simp only [convergenceNorm, ← pow_apply_eq_restrict_communicatingClass]

/-- A path of `K` between states of the class is a path of the restriction. -/
theorem reflTransGen_restrict_communicatingClass {K : NonnegKernel ι} {o : ι}
    (i : communicatingClass K o) {y : ι}
    (h : Relation.ReflTransGen (fun a b => K a b ≠ 0) (i : ι) y)
    (hy : y ∈ communicatingClass K o) :
    Relation.ReflTransGen (fun a b => K.restrict (communicatingClass K o) a b ≠ 0) i ⟨y, hy⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hb hbc ih =>
    have hbC := mem_communicatingClass_of_reflTransGen i.2 hy hb (Relation.ReflTransGen.single hbc)
    exact (ih hbC).tail hbc

/-- **A class on a closed path carries an irreducible kernel**: if `o` returns to itself along
a path of positive length, the restriction of `K` to the class of `o` is irreducible. -/
theorem isIrreducible_restrict_communicatingClass {K : NonnegKernel ι} {o : ι}
    (h : Relation.TransGen (fun a b => K a b ≠ 0) o o) :
    (K.restrict (communicatingClass K o)).IsIrreducible := by
  intro i j
  obtain ⟨b, hob, hbo⟩ := Relation.TransGen.tail'_iff.1 h
  have hb : b ∈ communicatingClass K o := ⟨hob, Relation.ReflTransGen.single hbo⟩
  let o' : communicatingClass K o := ⟨o, self_mem_communicatingClass K o⟩
  have h1 := reflTransGen_restrict_communicatingClass i i.2.2 o'.2
  have h2 := reflTransGen_restrict_communicatingClass o' hob hb
  have h3 := reflTransGen_restrict_communicatingClass o' j.2.1 j.2
  have hstep : K.restrict _ ⟨b, hb⟩ o' ≠ 0 := hbo
  exact (Relation.TransGen.tail' (h1.trans h2) hstep).trans_left h3

/-- Off every closed path, the class of `o` is `{o}`. -/
theorem eq_of_mem_communicatingClass {K : NonnegKernel ι} {o j : ι}
    (h : ¬Relation.TransGen (fun a b => K a b ≠ 0) o o) (hj : j ∈ communicatingClass K o) :
    j = o := by
  by_contra hne
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hj.1 with h' | h'
  · exact hne h'
  · exact h (h'.trans_left hj.2)

/-- **The convergence norm at `o` is the spectral radius of the class of `o`**, when the class is
finite and the entries between its states are finite. -/
theorem convergenceNorm_eq_ofReal_realRadius_restrict (K : NonnegKernel ι) (o : ι)
    [Fintype (communicatingClass K o)] [DecidableEq (communicatingClass K o)]
    (hK : ∀ i j : communicatingClass K o, K i j ≠ ⊤) :
    convergenceNorm K o =
      ENNReal.ofReal (toMatrix (K.restrict (communicatingClass K o))).realRadius := by
  rw [← iSup_convergenceNorm_eq_ofReal_realRadius (K := K.restrict _) hK,
    ← convergenceNorm_restrict_communicatingClass]
  refine le_antisymm (le_iSup (fun j => (K.restrict _).convergenceNorm j) _) (iSup_le fun j => ?_)
  by_cases h : Relation.TransGen (fun a b => K a b ≠ 0) o o
  · exact ((isIrreducible_restrict_communicatingClass h).convergenceNorm_eq j _).le
  · have hj : j = ⟨o, self_mem_communicatingClass K o⟩ :=
      Subtype.ext (eq_of_mem_communicatingClass h j.2)
    rw [hj]

/-- The identity kernel on a nonempty index type has `ℓ∞` norm `1`. -/
theorem linftyNorm_one [Nonempty ι] : linftyNorm (1 : NonnegKernel ι) = 1 := by
  refine le_antisymm linftyNorm_one_le ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  calc (1 : ℝ≥0∞) = ∑' j, (1 : NonnegKernel ι) i j * 1 := (tsum_one_mul i fun _ => 1).symm
    _ = ∑' j, (1 : NonnegKernel ι) i j := by simp only [mul_one]
    _ ≤ linftyNorm 1 := tsum_le_linftyNorm 1 i

/-- **The identity kernel on a nonempty index type has bounded spectral radius `1`.** -/
theorem boundedSpectralRadius_one [Nonempty ι] :
    boundedSpectralRadius (1 : NonnegKernel ι) = 1 := by
  rw [boundedSpectralRadius_eq_linftySpectralRadius
    (by rw [linftyNorm_one]; exact ENNReal.one_ne_top)]
  refine linftySpectralRadius_eq_of_tendsto ?_
  simp only [one_pow, linftyNorm_one, ENNReal.one_rpow]
  exact tendsto_const_nhds

end NonnegKernel
