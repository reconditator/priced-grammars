/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
import Mathlib.Probability.ProbabilityMassFunction.Monad
import PricedGrammars.Classical.Topology.CompactCertificate

/-!
# Single-vector certificates on a countable skeleton certify closed sets of laws

A *single-vector certificate* for a property of laws on a countable skeleton is one vector
`y : V → Y` with values in a compact space `Y`, together with a closed condition at every rule `R`
that reads the row of `R` and the coordinates of `y` at a set `F R` of rules. The row functions
that have such a `y` form a closed set in the product topology (the projection along the compact
factor `Y^V`). Hence the laws they certify are closed under entrywise limits, and a property that
is not so closed, inside any class of laws containing the limit, has no complete certificate of
this form.

Whether the laws themselves form a closed set of row functions depends on the rows: they do
exactly when every rule has finitely many productions. At a rule with infinitely many productions
the point masses at ever later productions are laws whose rows tend to the zero row.

## Main definitions

* `CountableSkeleton.singleVectorCertified` — the row functions certified by a single-vector
  certificate with conditions `C R` reading the row of `R` and the coordinates `F R` of `y`.

## Main results

* `CountableSkeleton.isClosed_singleVectorCertified` — at a compact `Y` and closed conditions the
  certified row functions are closed in the product topology; every countable skeleton, every
  row size, any coordinate sets.
* `CountableSkeleton.ProperLaw.mem_singleVectorCertified_of_tendsto` — an entrywise limit, along any
  nontrivial filter, of laws eventually certified is certified, at a compact `Y` and closed
  conditions: the certified laws are closed in the product topology on laws.
* `CountableSkeleton.ProperLaw.not_forall_iff_mem_singleVectorCertified_of_tendsto` — if laws of a
  class `K` with a property `P` tend entrywise to a law of `K` without `P`, no compact
  single-vector certificate with closed conditions certifies exactly the laws of `K` with `P`.
* `CountableSkeleton.isClosed_range_rows_iff_hasFiniteProductions` — the rows of the laws form a
  closed set of row functions iff every rule has finitely many productions.
* `CountableSkeleton.isClosed_singleVectorCertified_inter_range_rows` — on a skeleton with finitely
  many productions at every rule, at a compact `Y` and closed conditions, the certified laws are
  closed among all row functions.

## Modeling decisions

* **Row functions and laws.** A certificate is read on row functions
  `∀ R, G.Production R → [0, ∞]` with Mathlib's product topology; the laws enter through
  `ProperLaw.rows`, and convergence of laws is entrywise convergence of their rows (the subspace
  topology), as elsewhere in the countable layer. No topology on laws is defined.
* **The coordinates read.** The condition at `R` reads `y` through its restriction to a set
  `F R` of rules. Closedness uses neither the finiteness of `F R` nor the metrizability of `Y`;
  both are allowed and not required.

## Scope

* Closedness is a necessary condition for completeness, not a construction of a complete
  certificate: no complete certificate is built here for any property.
* At a rule with infinitely many productions the laws are not closed among all row functions
  (`isClosed_range_rows_iff_hasFiniteProductions`); the certified laws are then closed only relative
  to the laws, which is what `ProperLaw.mem_singleVectorCertified_of_tendsto` states.

## Tags

countable skeleton, certificate, compactness, product topology, closed set, finitely many
productions
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The row functions certified by a single-vector certificate**: those `Q` for which one vector
`y : V → Y` meets the condition `C R` at every rule `R`, read on the row `Q R` and the coordinates
of `y` at the rules of `F R`. -/
def singleVectorCertified {Y : Type*} (F : V → Set V)
    (C : ∀ R, Set ((G.Production R → ℝ≥0∞) × (F R → Y))) :
    Set (∀ R, G.Production R → ℝ≥0∞) :=
  {Q | ∃ y : V → Y, ∀ R, (Q R, fun S : F R => y S) ∈ C R}

variable {G}

/-- **A compact single-vector certificate certifies a closed set of row functions**: at a compact
value space and closed conditions, on every countable skeleton. -/
theorem isClosed_singleVectorCertified {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {F : V → Set V} {C : ∀ R, Set ((G.Production R → ℝ≥0∞) × (F R → Y))}
    (hC : ∀ R, IsClosed (C R)) : IsClosed (G.singleVectorCertified F C) :=
  isClosed_setOf_exists_certificate (fun R (Q : ∀ R, G.Production R → ℝ≥0∞) => Q R)
    (fun R => continuous_apply R) F C hC

/-- **The certified laws are closed in the product topology**: at a compact value space and closed
conditions, if laws `Qt` tend entrywise to a law `Q` along a nontrivial filter and are eventually
certified, then `Q` is certified. -/
theorem ProperLaw.mem_singleVectorCertified_of_tendsto {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {F : V → Set V} {C : ∀ R, Set ((G.Production R → ℝ≥0∞) × (F R → Y))}
    (hC : ∀ R, IsClosed (C R)) {β : Type*} {l : Filter β} [l.NeBot] {Qt : β → G.ProperLaw}
    {Q : G.ProperLaw}
    (hconv : ∀ R p, Tendsto (fun t => (Qt t).rows R p) l (𝓝 (Q.rows R p)))
    (hcert : ∀ᶠ t in l, (Qt t).rows ∈ G.singleVectorCertified F C) :
    Q.rows ∈ G.singleVectorCertified F C :=
  (isClosed_singleVectorCertified hC).mem_of_tendsto
    (tendsto_pi_nhds.2 fun R => tendsto_pi_nhds.2 fun p => hconv R p) hcert

/-- **A property not closed under entrywise limits has no complete single-vector certificate**: if
laws of a class `K` with a property `P` tend entrywise to a law of `K` without `P`, then no compact
single-vector certificate with closed conditions certifies exactly the laws of `K` with `P`. -/
theorem ProperLaw.not_forall_iff_mem_singleVectorCertified_of_tendsto {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {F : V → Set V}
    {C : ∀ R, Set ((G.Production R → ℝ≥0∞) × (F R → Y))} (hC : ∀ R, IsClosed (C R))
    {K P : G.ProperLaw → Prop} {β : Type*} {l : Filter β} [l.NeBot] {Qt : β → G.ProperLaw}
    {Q : G.ProperLaw}
    (hconv : ∀ R p, Tendsto (fun t => (Qt t).rows R p) l (𝓝 (Q.rows R p)))
    (hQt : ∀ᶠ t in l, K (Qt t) ∧ P (Qt t)) (hK : K Q) (hP : ¬ P Q) :
    ¬ ∀ Q' : G.ProperLaw, K Q' → (P Q' ↔ Q'.rows ∈ G.singleVectorCertified F C) := by
  intro h
  refine hP ((h Q hK).2 (mem_singleVectorCertified_of_tendsto hC hconv ?_))
  filter_upwards [hQt] with t ht
  exact (h (Qt t) ht.1).1 ht.2

/-- The rows of the laws are the row functions of total mass one at every rule. -/
theorem range_rows_eq :
    Set.range (ProperLaw.rows : G.ProperLaw → ∀ R, G.Production R → ℝ≥0∞) =
      Set.univ.pi fun _ => {f | ∑' p, f p = 1} := by
  ext Q
  simp only [Set.mem_range, Set.mem_univ_pi, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q', rfl⟩ R
    exact Q'.tsum_rows R
  · intro h
    exact ⟨⟨fun R => ⟨Q R, ENNReal.summable.hasSum_iff.mpr (h R)⟩⟩, rfl⟩

/-- **The laws are closed among the row functions exactly where every rule has finitely many
productions**: in the product topology, the rows of the laws form a closed set iff every rule has
finitely many productions. -/
theorem isClosed_range_rows_iff_hasFiniteProductions :
    IsClosed (Set.range (ProperLaw.rows : G.ProperLaw → ∀ R, G.Production R → ℝ≥0∞)) ↔
      G.HasFiniteProductions := by
  rw [range_rows_eq]
  constructor
  · intro hcl R
    classical
    let Q0 : G.ProperLaw := ⟨fun R => PMF.pure (Classical.choice (G.nonempty R))⟩
    have hslice : {f : G.Production R → ℝ≥0∞ | ∑' p, f p = 1} =
        (fun f => Function.update Q0.rows R f) ⁻¹' Set.univ.pi fun _ => {f | ∑' p, f p = 1} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro hf S
        by_cases hS : S = R
        · subst hS
          simpa using hf
        · rw [Function.update_of_ne hS]
          exact Q0.tsum_rows S
      · intro hf
        simpa using hf R
    have hcont : Continuous fun f : G.Production R → ℝ≥0∞ => Function.update Q0.rows R f :=
      continuous_const.update R continuous_id
    exact isClosed_setOf_tsum_eq_one_iff.mp (hslice ▸ hcl.preimage hcont)
  · intro hG
    exact isClosed_set_pi fun R _ => isClosed_setOf_tsum_eq_one_iff.mpr (hG R)

/-- **On a skeleton with finitely many productions at every rule the certified laws are closed among
all row functions**: the certified row functions that are rows of laws form a closed set, at a
compact value space and closed conditions. -/
theorem isClosed_singleVectorCertified_inter_range_rows (hG : G.HasFiniteProductions) {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] {F : V → Set V}
    {C : ∀ R, Set ((G.Production R → ℝ≥0∞) × (F R → Y))} (hC : ∀ R, IsClosed (C R)) :
    IsClosed (G.singleVectorCertified F C ∩ Set.range ProperLaw.rows) :=
  (isClosed_singleVectorCertified hC).inter (isClosed_range_rows_iff_hasFiniteProductions.mpr hG)

end CountableSkeleton

end PricedGrammars

end
