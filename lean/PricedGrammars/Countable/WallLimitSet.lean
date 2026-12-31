/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.FiniteRuleShareScale
public import PricedGrammars.Countable.LawRates

/-!
# The dial limit set and the limit set along safe laws

The read-off of a law `Q` at a rule `R` can approach the wall in two ways, and each gives its own
limit set of rows at `R`:
* *along the uniform share scale*: the read-off at share scale `𝔰`
  (`CountableSkeleton.shareScaleReadOff`) as `𝔰` falls to the global rate `ρ_glob(R)` from above,
  the threshold of the dial at floored charges; its limit set is the set of cluster points of
  this path;
* *along safe laws*: the exact read-offs (`CountableSkeleton.chartInv`) of sequences of safe laws
  converging to `Q` row by row; its limit set is the set of the limits of these sequences.
The first reads one path of the fixed law `Q`, the second every approach to `Q`
from the safe laws, so they are named apart. A *dial limit at `R`* along the uniform share scale
exists when the first set is one point; since the rows at `R` live in the compact space
`[0, ∞]^{out(R)}`, at a finite global rate at `R` that is exactly convergence of the read-off.

## Main definitions

* `CountableSkeleton.dialLimitSet` — the limit set at `R` along the uniform share scale.
* `CountableSkeleton.safeLawLimitSet` — the limit set at `R` along safe laws.

## Main results

* `CountableSkeleton.tendsto_shareScaleReadOff_iff_dialLimitSet_eq_singleton` — at a finite
  global rate at `R`: the read-off at `R` converges to `L` as `𝔰 ↓ ρ_glob(R)` iff the limit set
  along the uniform share scale is `{L}`.
* `CountableSkeleton.dialLimitSet_nonempty` — at a finite global rate the limit set along the
  uniform share scale is nonempty.
* `CountableSkeleton.dialLimitSet_eq_empty_of_globalRate_eq_top` — at an infinite global
  rate it is empty: no share scale lies above the threshold.
* `CountableSkeleton.chartInv_mem_safeLawLimitSet` — a safe law's exact read-off lies in its limit
  set along safe laws.

## Modeling decisions

* **Rows in the product topology.** A row at `R` is a function `out(R) → [0, ∞]`; both limit sets
  are read in the product (entrywise) topology, so the wall is read rule by rule. The read-off is a
  row of `[0, ∞]` values with junk values where `Γ̄^{γ,𝔰}_Q` is `0` or `∞`; the limit sets record
  whatever the path does, and where the read-off must be a probability row, finitely many
  productions at every rule, charges in `[γ_min, γ_max]` and a finite rate are asked
  (`CountableSkeleton.tsum_eq_one_of_mem_dialLimitSet`).
* **The threshold is the global rate at `R`**, `𝔰 ↓ ρ_glob(R)` (`nhdsWithin` of `Set.Ioi`), the
  least share scale at floored charges where every rule has finitely many productions (where it is
  finite, `Γ̄^{γ,𝔰}_Q(R)` is then finite for every finite `𝔰 > ρ_glob(R)` at charges in
  `[γ_min, γ_max]`, `CountableSkeleton.discountedExpectedCharge_ne_top_iff`).
* **Sequences of safe laws.** "Converging row by row" is entrywise convergence of every row of
  `Qₙ` to the row of `Q`; the limit set collects the limits of `chartInv γ Qₙ R` (a cluster point
  of such a sequence is the limit of a subsequence, which converges to `Q` as well).

## Scope

* Nothing here states where either limit set lies (one point, a segment, a hull); those are
  statements about these objects. No uniform topology on profiles is used.

## Tags

countable skeleton, wall, read-off at a share scale, limit set, cluster point, safe law
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Topology

open Filter

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The dial limit set** at a rule `R`, the limit set along the uniform share scale: the cluster
points, in `[0, ∞]^{out(R)}`, of the read-off at share scale `𝔰` at `R` as `𝔰` falls to the global
rate `ρ_glob(R)` from above. -/
def dialLimitSet (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V) :
    Set (G.Production R → ℝ≥0∞) :=
  {L | MapClusterPt L (𝓝[>] G.globalRate Q.rows R) fun s => G.shareScaleReadOff γ s Q R}

/-- **The limit set along safe laws** at a rule `R`: the limits, in `[0, ∞]^{out(R)}`, of the exact
read-offs at `R` of the sequences of safe laws converging to `Q` row by row. -/
def safeLawLimitSet (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (R : V) :
    Set (G.Production R → ℝ≥0∞) :=
  {L | ∃ Qs : ℕ → G.ProperLaw, (∀ n, G.IsSafeLaw (Qs n)) ∧
    (∀ S (p : G.Production S), Tendsto (fun n => (Qs n).rows S p) atTop (𝓝 (Q.rows S p))) ∧
    Tendsto (fun n => G.chartInv γ (Qs n) R) atTop (𝓝 L)}

variable {G}

theorem mem_dialLimitSet {γ : ∀ R, G.Production R → ℝ≥0} {Q : G.ProperLaw} {R : V}
    {L : G.Production R → ℝ≥0∞} :
    L ∈ G.dialLimitSet γ Q R ↔
      MapClusterPt L (𝓝[>] G.globalRate Q.rows R) fun s => G.shareScaleReadOff γ s Q R :=
  Iff.rfl

theorem mem_safeLawLimitSet {γ : ∀ R, G.Production R → ℝ≥0} {Q : G.ProperLaw} {R : V}
    {L : G.Production R → ℝ≥0∞} :
    L ∈ G.safeLawLimitSet γ Q R ↔ ∃ Qs : ℕ → G.ProperLaw, (∀ n, G.IsSafeLaw (Qs n)) ∧
      (∀ S (p : G.Production S), Tendsto (fun n => (Qs n).rows S p) atTop (𝓝 (Q.rows S p))) ∧
      Tendsto (fun n => G.chartInv γ (Qs n) R) atTop (𝓝 L) :=
  Iff.rfl

/-- **A safe law's own exact read-off is in its limit set along safe laws** (the constant
sequence). -/
theorem chartInv_mem_safeLawLimitSet (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw}
    (hQ : G.IsSafeLaw Q) (R : V) : G.chartInv γ Q R ∈ G.safeLawLimitSet γ Q R :=
  ⟨fun _ => Q, fun _ => hQ, fun _ _ => tendsto_const_nhds, tendsto_const_nhds⟩

/-- **At an infinite global rate at `R` the limit set at `R` along the uniform share scale is
empty.** -/
theorem dialLimitSet_eq_empty_of_globalRate_eq_top (γ : ∀ R, G.Production R → ℝ≥0)
    {Q : G.ProperLaw} {R : V} (h : G.globalRate Q.rows R = ⊤) : G.dialLimitSet γ Q R = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun L hL => ?_
  rw [mem_dialLimitSet, h, Set.Ioi_top, nhdsWithin_empty] at hL
  exact (hL.neBot).ne (by rw [map_bot, inf_bot_eq])

/-- **At a finite global rate at `R` the limit set at `R` along the uniform share scale is
nonempty**: the rows at `R` live in a compact space. -/
theorem dialLimitSet_nonempty (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw} {R : V}
    (h : G.globalRate Q.rows R ≠ ⊤) : (G.dialLimitSet γ Q R).Nonempty := by
  have := nhdsGT_neBot_of_exists_gt ⟨⊤, h.lt_top⟩
  obtain ⟨L, hL⟩ := exists_clusterPt_of_compactSpace
    (map (fun s => G.shareScaleReadOff γ s Q R) (𝓝[>] G.globalRate Q.rows R))
  exact ⟨L, hL⟩

/-- **A dial limit along the uniform share scale is a limit**: at a finite global rate at `R`,
the read-off at `R` converges to `L` as `𝔰 ↓ ρ_glob(R)` iff the limit set along the uniform share
scale is `{L}`. -/
theorem tendsto_shareScaleReadOff_iff_dialLimitSet_eq_singleton
    (γ : ∀ R, G.Production R → ℝ≥0) {Q : G.ProperLaw} {R : V} (h : G.globalRate Q.rows R ≠ ⊤)
    (L : G.Production R → ℝ≥0∞) :
    Tendsto (fun s => G.shareScaleReadOff γ s Q R) (𝓝[>] G.globalRate Q.rows R) (𝓝 L) ↔
      G.dialLimitSet γ Q R = {L} := by
  have := nhdsGT_neBot_of_exists_gt ⟨⊤, h.lt_top⟩
  constructor
  · intro hT
    ext L'
    rw [mem_dialLimitSet, Set.mem_singleton_iff]
    constructor
    · intro hL'
      by_contra hne
      exact hL'.ne (le_bot_iff.1 ((inf_le_inf_left _ hT).trans
        (disjoint_nhds_nhds.2 hne).le_bot))
    · rintro rfl
      exact hT.mapClusterPt
  · intro hS
    refine tendsto_nhds_of_unique_mapClusterPt fun L' hL' => ?_
    have : L' ∈ G.dialLimitSet γ Q R := hL'
    rwa [hS] at this

end CountableSkeleton

end PricedGrammars

end
