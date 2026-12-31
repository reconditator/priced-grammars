/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.RecursiveMarkovChainEveryOutlet

/-!
# How often a call references a vertex, in the skeleton at every outlet

In the vertex skeleton at every outlet a call vertex references its inlet once, and the return
vertex of each outlet by which the called routine can return, once for each such outlet. Two outlets
with one return vertex therefore give two references to it.

## Main results

* `RecursiveMarkovChain.everyOutletMult_call_apply` — the number of references of a call to a
  vertex.
* `RecursiveMarkovChain.two_le_everyOutletMult_of_returnVertex_eq` — two outlets with one return
  vertex are referenced at least twice.

## Modeling decisions

* The reference multiset is `RecursiveMarkovChain.everyOutletMult`, under finitely many returnable
  outlets at every call.

## Scope

* Call vertices only; elsewhere the multiset is the vertex skeleton's.

## Tags

recursive Markov chain, vertex skeleton, outlet, multiplicity
-/

@[expose] public section

namespace PricedGrammars

namespace RecursiveMarkovChain

variable {V Rt : Type*} {𝔠 : RecursiveMarkovChain V Rt}

open scoped Classical in
/-- **The references of a call**: the production of the call vertex `c` references a vertex `w` once
if `w` is its inlet, and once more for every outlet by which a run from the inlet can return and
whose return vertex is `w`. Here every call has finitely many returnable outlets. -/
theorem everyOutletMult_call_apply (h𝔣 : 𝔠.FiniteReturns) {c : V} (hc : 𝔠.kind c = .call)
    (v' w : V) :
    𝔠.everyOutletMult h𝔣 c v' w = (if 𝔠.inlet c = w then 1 else 0) +
      ((h𝔣 c hc).toFinset.filter fun x => 𝔠.returnVertex c x = w).card := by
  rw [everyOutletMult, dif_pos hc]
  rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finset.card_filter]
  simp only [Finsupp.single_apply]

/-- **Two outlets with one return vertex give two references**: if a run from the inlet of the call
`c` can return by the outlets `x ≠ x'` and both have the return vertex `w`, the production of `c`
references `w` at least twice. Here every call has finitely many returnable outlets. -/
theorem two_le_everyOutletMult_of_returnVertex_eq (h𝔣 : 𝔠.FiniteReturns) {c : V}
    (hc : 𝔠.kind c = .call) {x x' w : V} (hxx : x ≠ x')
    (hx : 𝔠.CanReturnBy (𝔠.inlet c) x) (hx' : 𝔠.CanReturnBy (𝔠.inlet c) x')
    (hw : 𝔠.returnVertex c x = w) (hw' : 𝔠.returnVertex c x' = w) (v' : V) :
    2 ≤ 𝔠.everyOutletMult h𝔣 c v' w := by
  classical
  rw [everyOutletMult_call_apply h𝔣 hc]
  refine le_add_left ?_
  rw [← Finset.card_pair hxx]
  refine Finset.card_le_card fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy
  · simp [hx, hw]
  · rw [Finset.mem_singleton.mp hy]
    simp [hx', hw']

end RecursiveMarkovChain

end PricedGrammars
