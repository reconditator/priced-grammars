/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.CommunicatingClass
public import PricedGrammars.Classical.NonnegKernel.RClassification

/-!
# Recurrence spreads through a communicating class

A nonnegative kernel recurrent at a state `o` (at its convergence norm) is recurrent at every
state of the communicating class of `o`, when `o` lies on a cycle: on the class the kernel
restricts to an irreducible kernel with the same transition series, and recurrence is a class
property of an irreducible kernel.

## Main results

* `NonnegKernel.IsRRecurrent.of_mem_communicatingClass` — recurrent at `o`, `o` on a cycle, `j` in
  the communicating class of `o`: recurrent at `j`.

## Modeling decisions

* Recurrence is `NonnegKernel.IsRRecurrent` (the transition series diverges at the convergence
  norm); the class is `NonnegKernel.communicatingClass`; the cycle hypothesis makes the restricted
  kernel irreducible (`NonnegKernel.isIrreducible_restrict_communicatingClass`).

## Scope

* The cycle hypothesis is kept: the restricted kernel is irreducible under it
  (`NonnegKernel.isIrreducible_restrict_communicatingClass`).

## Tags

nonnegative kernel, recurrence, communicating class, irreducible
-/

@[expose] public section

namespace NonnegKernel

/-- **Recurrence spreads through a communicating class**: a kernel recurrent at `o` (at its
convergence norm) is recurrent at every state of the communicating class of `o`, when `o` lies on
a cycle. -/
theorem IsRRecurrent.of_mem_communicatingClass {ι : Type*}
    {K : NonnegKernel ι} {o j : ι} (h : K.IsRRecurrent o)
    (hcyc : Relation.TransGen (fun a b => K a b ≠ 0) o o) (hj : j ∈ K.communicatingClass o) :
    K.IsRRecurrent j := by
  have hser : ∀ i : K.communicatingClass o, NonnegKernel.transitionSeries K i i =
      NonnegKernel.transitionSeries (K.restrict (K.communicatingClass o)) i i := fun i => by
    ext n
    simp [NonnegKernel.transitionSeries, K.pow_apply_eq_restrict_communicatingClass o n i i]
  have ho : (K.restrict (K.communicatingClass o)).IsRRecurrent
      ⟨o, K.self_mem_communicatingClass o⟩ := by
    have := h
    rwa [NonnegKernel.IsRRecurrent, NonnegKernel.IsRTransient,
      hser ⟨o, K.self_mem_communicatingClass o⟩] at this
  have hj' := ((NonnegKernel.isIrreducible_restrict_communicatingClass hcyc).isRRecurrent_iff
    ⟨o, K.self_mem_communicatingClass o⟩ ⟨j, hj⟩).1 ho
  rwa [NonnegKernel.IsRRecurrent, NonnegKernel.IsRTransient, ← hser ⟨j, hj⟩] at hj'

end NonnegKernel

end
