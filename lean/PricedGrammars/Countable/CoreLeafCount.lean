/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.FirstEntrance
public import PricedGrammars.Countable.DerivationTreeLaw
import PricedGrammars.Countable.OpenBlockZeroOne

/-!
# The number of core-rule leaves of the piece

For a proper law `Q`, a core rule set `V₀` and a start rule `R`, the piece of the derivation cut
at `V₀` is the tree of the killed region (the derivation from `R` down to the first `V₀`-nodes on
each line, `CountableSkeleton.isNode_killedRegion_iff`). Its `V₀`-leaves are the
`V₀`-references of the productions at its nodes; their number is a random variable of the
derivation tree. At `V₀ = {o}` and `R = o` it is the number of `o`-leaves of the `o`-block, and
its mean is the
first-return mass of the mean matrix at `o`.

## Main definitions

* `CountableSkeleton.coreLeafCount V₀ R` — the number of `V₀`-leaves of the piece from `R`,
  in `[0, ∞]`, as a function of the production array.

## Main results

* `CountableSkeleton.coreLeafCount_ne_top_iff` — the count is finite exactly on the event that
  finitely many nodes of the piece have a `V₀`-reference.
* `CountableSkeleton.coreLeafCount_singleton_eq_encard` — at `V₀ = {o}` the count is the number
  of first `o`-nodes below the root (the entrance line);
  `CountableSkeleton.lintegral_coreLeafCount_singleton` — on countably many rules,
  `𝔼[number of o-leaves of the o-block] = frm_o(1)`, read from the entrance line's mean.

## Modeling decisions

* The count is a sum over the generations of the killed region's tree of the number of
  `V₀`-references of each node's production; a rule is counted with its multiplicity, and the count
  may be infinite. Its finiteness is the event of
  `CountableSkeleton.measurableSet_finite_coreLeaves`
  (`CountableSkeleton.coreLeafCount_ne_top_iff`).

## Scope

* Higher moments of the count are not expressed through the mean matrix here.

## Tags

countable skeleton, core rule set, piece, leaves, first return, derivation tree
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson
open scoped ENNReal PricedGrammars.CountableSkeleton.ProductionSpace

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

open Classical in
variable (G) in
/-- **The number of core-rule leaves of the piece**: the number of `V₀`-references of the
productions at the nodes of the piece of the derivation from `R` cut at `V₀`, read from the
production array. -/
def coreLeafCount (V₀ : Set V) (R : V) (ω : Sample G.Production) : ℝ≥0∞ :=
  ∑' n, ∑ u ∈ generation (G.killedRegion V₀).mult n R ω,
    (((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree : ℝ≥0∞)

open Classical in
theorem degree_filter_mem_singleton (f : V →₀ ℕ) (o : V) :
    ((f.filter (· ∈ ({o} : Set V))).degree : ℝ≥0∞) = f o := by
  rw [show f.filter (· ∈ ({o} : Set V)) = Finsupp.single o (f o) by
    ext x; by_cases h : x = o <;> simp [h, eq_comm]]
  simp

/-- At a single core rule `o` the count is the number of references to `o` of the productions at the
nodes of the piece. -/
theorem coreLeafCount_singleton (o R : V) (ω : Sample G.Production) :
    G.coreLeafCount {o} R ω = ∑' n, ∑ u ∈ generation (G.killedRegion {o}).mult n R ω,
      (G.mult (typeAt R u) (markAt R ω u) o : ℝ≥0∞) :=
  tsum_congr fun n => Finset.sum_congr rfl fun u _ => by
    convert degree_filter_mem_singleton (G.mult (typeAt R u) (markAt R ω u)) o

open Classical in
/-- **The count is finite exactly when finitely many nodes of the piece have a `V₀`-reference**: the
event of `CountableSkeleton.measurableSet_finite_coreLeaves`. -/
theorem coreLeafCount_ne_top_iff (V₀ : Set V) (R : V) (ω : Sample G.Production) :
    G.coreLeafCount V₀ R ω ≠ ⊤ ↔ {u : Address V | IsNode (G.killedRegion V₀).mult R ω u ∧
      ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree ≠ 0}.Finite := by
  set s : ℕ → ℕ := fun n => ∑ m ∈ Finset.range n, ∑ u ∈ generation (G.killedRegion V₀).mult m R ω,
    ((G.mult (typeAt R u) (markAt R ω u)).filter (· ∈ V₀)).degree with hs
  have hcount : G.coreLeafCount V₀ R ω = ⨆ n, ((s n : ℕ) : ℝ≥0∞) := by
    rw [coreLeafCount, ENNReal.tsum_eq_iSup_nat]
    simp only [hs, Nat.cast_sum]
  rw [finite_setOf_isNode_ne_zero_iff (c := (G.killedRegion V₀).mult)
    (fun T p => ((G.mult T p).filter (· ∈ V₀)).degree) R ω, hcount]
  constructor
  · intro h
    refine ⟨⌊(⨆ n, ((s n : ℕ) : ℝ≥0∞)).toReal⌋₊, fun n => Nat.le_floor ?_⟩
    have h1 : ((s n : ℕ) : ℝ≥0∞) ≤ ⨆ n, ((s n : ℕ) : ℝ≥0∞) :=
      le_iSup (fun n => ((s n : ℕ) : ℝ≥0∞)) n
    have h2 := ENNReal.toReal_mono h h1
    rw [ENNReal.toReal_natCast] at h2
    exact_mod_cast h2
  · rintro ⟨N, hN⟩
    exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top N)
      (iSup_le fun n => by exact_mod_cast hN n)

/-- **At a single core rule the count is the number of first `o`-nodes below the root**: the
cardinality of the entrance line at `{o}` (`MarkedGaltonWatson.entranceLine`). -/
theorem coreLeafCount_singleton_eq_encard (o R : V) (ω : Sample G.Production) :
    G.coreLeafCount {o} R ω = ((entranceLine G.mult {o} R ω).encard : ℝ≥0∞) := by
  rw [coreLeafCount_singleton, entranceLine_eq_setOf_entersAt, encard_entersAt_singleton]
  rfl

/-- **The mean number of `o`-leaves of the `o`-block is the first-return mass** `frm_o(1)`, for a
proper law on countably many rules: the count is the entrance line's cardinality, whose mean is
`CountableSkeleton.lintegral_encard_entranceLine_singleton`. -/
theorem lintegral_coreLeafCount_singleton [Countable V] (Q : G.ProperLaw) (o : V) :
    ∫⁻ ω, G.coreLeafCount {o} o ω ∂Q.productionArrayLaw = G.firstReturnMass Q.rows o := by
  simp_rw [coreLeafCount_singleton_eq_encard]
  exact lintegral_encard_entranceLine_singleton Q o

end CountableSkeleton

end PricedGrammars
