/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Charge.FamilyContractInvariance
public import PricedGrammars.StructureChange.Merge
import PricedGrammars.Charge.PreconditionAdmissible
import PricedGrammars.StructureChange.BisimulationMergeTransport

/-!
# Which changes of a grammar keep it admissible

A change of a grammar — a duplication, a merge, an annotation by values, a mask — produces a new
skeleton, which is preconditioned at its start before admissibility is read. Admissibility has
charge-free clauses (every rule reachable from the start, every rule productive) and one
charge clause (the charge positive on every active production). This file shows that the
charge-free clauses pass through the changes that cannot lose them, and that a cost family holding
the skeleton ticket on every type of rules then charges the new skeleton admissibly. What a mask
can lose (at an admissible grammar, along every family of productions: the mask is not refused
exactly when the restriction along the family at the start is formed, admissible at the restricted
charge, and keeps every rule the start reaches through productions of the family) is another
module's lemma, `Skeleton.maskSub_precondition_isAdmissibleGrammar_iff` of `MaskGatePricing`.

## Main results

* `UniformCostFamily.HasSkeletonTickets.precondition_isAdmissibleGrammar` — a family with the
  ticket on every type of rules charges the preconditioning of a productive skeleton
  admissibly.
* `Merge.precondition_admissible_of_bisimulation` — the fine side of a bisimulation merge
  onto a productive grammar, preconditioned at its start, is admissible at every
  ticketed family's charge.
* `Merge.admissible_of_bisimulation` — the coarse side of a bisimulation merge of an
  admissible grammar is admissible at the image start, at every ticketed family's charge.

That preconditioning a productive skeleton at any rule passes the charge-free
clauses (`Skeleton.precondition_isPreconditioned_productive`) is proved in
`PricedGrammars.Skeleton.GrammarSkeleton`.

## Modeling decisions

* **Admissibility is read after preconditioning.** A changed skeleton is read on its preconditioning
  at its start, so reachability holds by construction and only the productivity clause, and the
  charge, need an argument. The coarse side of a merge is read as it stands: it is preconditioned at
  the image of the start already (`Merge.admissible_of_bisimulation`).
* **The charge of a changed skeleton is the family's charge on it.** No charge is carried from the
  old grammar; the ticket applied once to the new skeleton gives positivity.
* **A mask inherits the charge.** A positive charge restricts to a positive charge on the kept
  productions, so on a mask only the productivity clause can fail.

## Scope

Only admissibility is proved, and that a local family with the ticket on every type of rules charges
every production of a productive skeleton positively
(`UniformCostFamily.IsLocal.isPositiveCharge_of_hasSkeletonTickets`): nothing here prices the
changed grammar. The merge results need the merge to be a bisimulation (every production map a
bijection) for the transfer of productivity back to the fine side, and read the coarse grammar's
admissibility only through its charge-free clauses. Nothing here proves a criterion for masks.
-/

@[expose] public section

namespace PricedGrammars

universe u

open GrammarCoarsening

/-! ### Preconditioning a productive skeleton -/

namespace Skeleton

end Skeleton

namespace UniformCostFamily

/-- **A ticketed family charges a preconditioned productive skeleton admissibly**: when
the family has the skeleton ticket on every type of rules, the preconditioning of a
productive skeleton at any rule is an admissible grammar at the family's charge on it. -/
theorem HasSkeletonTickets.precondition_isAdmissibleGrammar {𝓕 : UniformCostFamily.{u}}
    (h𝓕 : 𝓕.HasSkeletonTickets) {V : Type u} [Fintype V] [DecidableEq V]
    {G : Skeleton V} (s : V) (hp : G.Productive) :
    (G.precondition s).IsAdmissibleGrammar (G.reachStart s)
      ((𝓕.family _).charge (G.precondition s)) :=
  (h𝓕 _).isAdmissibleGrammar
    (G.precondition_isPreconditioned_productive s hp).1
    (G.precondition_isPreconditioned_productive s hp).2

end UniformCostFamily

/-! ### Bisimulation merges -/

namespace Merge

/-- **The fine side of a bisimulation merge is admissible.** If a bisimulation merge `μ` maps `G'`
onto a productive grammar `G`, then `G'` preconditioned at its start passes the
charge-free clauses, and is an admissible grammar at the charge of every family holding the ticket
on every type of rules. -/
theorem precondition_admissible_of_bisimulation {V' W : Type u} [Fintype V'] [DecidableEq V']
    [Fintype W] {G' : Skeleton V'} {s' : V'} {G : Skeleton W}
    (μ : Merge G' s' G) (hbis : μ.IsBisimulation) (hp : G.Productive) :
    ((G'.precondition s').IsPreconditioned (G'.reachStart s') ∧
        (G'.precondition s').Productive) ∧
      ∀ 𝓕 : UniformCostFamily.{u}, 𝓕.HasSkeletonTickets →
        (G'.precondition s').IsAdmissibleGrammar (G'.reachStart s')
          ((𝓕.family _).charge (G'.precondition s')) :=
  ⟨Skeleton.precondition_isPreconditioned_productive s'
      ((μ.productive_iff hbis).mpr hp),
    fun _ h𝓕 => h𝓕.precondition_isAdmissibleGrammar s'
      ((μ.productive_iff hbis).mpr hp)⟩

/-- **The coarse side of a bisimulation merge of an admissible grammar is admissible.** If `G` is
admissible at `s` (at any charge) and `μ` is a bisimulation merge of `G` onto `H`, then `H` is
preconditioned at the image of the start and is productive, and it is an admissible
grammar there at the charge of every family holding the ticket on every type of rules. -/
theorem admissible_of_bisimulation {V U : Type u} [Fintype V] [Fintype U] [DecidableEq U]
    {G : Skeleton V} {s : V} {H : Skeleton U} (μ : Merge G s H)
    (hbis : μ.IsBisimulation) {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) :
    (H.IsPreconditioned (μ.vmap s) ∧ H.Productive) ∧
      ∀ 𝓕 : UniformCostFamily.{u}, 𝓕.HasSkeletonTickets →
        H.IsAdmissibleGrammar (μ.vmap s) ((𝓕.family U).charge H) :=
  ⟨⟨μ.isPreconditioned_vmap hadm.preconditioned,
      (μ.productive_iff hbis).mp hadm.productive⟩,
    fun _ h𝓕 => (h𝓕 U).isAdmissibleGrammar
      (μ.isPreconditioned_vmap hadm.preconditioned) ((μ.productive_iff hbis).mp hadm.productive)⟩

end Merge

/-! ### The replicating duplication -/

/-! ### Masks -/

open scoped BigOperators in
/-- **A local family with the skeleton ticket charges positively everywhere**: on every
productive skeleton (not necessarily reachable from any one start), the family's charge
is positive on every production. At a rule `R` the charge is the charge on the preconditioning
at `R` (locality), which is admissible by the ticket. -/
theorem UniformCostFamily.IsLocal.isPositiveCharge_of_hasSkeletonTickets
    {F : PricedGrammars.UniformCostFamily} (hF : F.IsLocal) (ht : F.HasSkeletonTickets)
    {V : Type*} [Fintype V] [DecidableEq V] {G : PricedGrammars.Skeleton V}
    (hp : G.Productive) : G.IsPositiveCharge ((F.family V).charge G) := by
  intro R p
  have hadm := ht.precondition_isAdmissibleGrammar R hp
  obtain ⟨-, hp'⟩ := Skeleton.precondition_isPreconditioned_productive R hp
  have h := hF.charge_eq_of_reach hp hp' (G.preconditionAgreement R (G.reachStart R))
    (S := R) CountFlow.UsedReaches.refl p
  rw [← h]
  exact hadm.charge_pos _ _

end PricedGrammars
