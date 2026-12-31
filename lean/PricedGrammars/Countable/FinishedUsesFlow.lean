/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.CountSystem
public import PricedGrammars.Countable.Visitation
import PricedGrammars.Countable.Corpus
import PricedGrammars.Countable.FlowsAndUses

/-!
# The flow of the finished uses of a law, and the tree-law visitation's flow

The finished uses of a law `Q` from a start `s` — the sums `Σ_{τ ∈ Der(s)} Q(τ)·N_p(τ)` over the
finished derivations from `s` of the number of uses of each production — conserve flow with root
mass `q(s)·𝟙_s`, the finishing probability at the start: each finished derivation visits a rule once
at its root and once for every reference to it. So a law that finishes from `s` with probability
below one has no finished uses that conserve flow with root mass `𝟙_s` and are finite at `s`; and,
where the tree-law visitation is finite, adding to it a nonzero flow with no root mass gives the
finished uses of no law at all. Separately, a vector with the rows of `Q` whose rule masses are the
tree-law visitation of `Q` conserves flow with root mass `𝟙_s`.

## Main results

* `PricedGrammars.CountableSkeleton.conservesFlow_tsum_derivMass_mul_useCount` — for any rows
  `P` (no normalisation), the finished uses `Σ_τ P(τ)·N_p(τ)` conserve flow with root mass
  `(Σ_τ P(τ))·𝟙_s`.
* `PricedGrammars.CountableSkeleton.not_conservesFlow_tsum_derivMass_mul_useCount` — a law with
  `q(s) < 1` has no finished uses, finite at `s`, that conserve flow with root mass `𝟙_s`.
* `CountableSkeleton.not_exists_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul`
  — when `Gr_Q(s, ·)` is finite and `ϰ ∈ 𝒩_∞(Q)` is nonzero, `(Gr_Q(s, ·) + ϰ)·Q` is the finished
  uses of no law, finishing or not.
* `PricedGrammars.CountableSkeleton.conservesFlow_of_ruleMass_eq_treeLawVisitation` — a vector with
  rows `Q` whose rule masses are the tree-law visitation `Gr_Q(s, ·)` conserves flow with root mass
  `𝟙_s`.

## Modeling decisions

* The finished uses are read from the law's rows by summing over the finished derivations; no row
  is formed from them. Values lie in `[0, ∞]`.
* Finiteness at the start is the hypothesis `ruleMass N s ≠ ⊤`: where the finished uses at `s`
  are infinite, the two root masses cannot be told apart by the flow equation.

## Scope

* The non-conservation statement needs the rule mass at the start finite; it is not claimed
  without it.
* Nothing here is about the tree-law expected uses, which conserve flow with root mass `𝟙_s` at
  every law (`PricedGrammars.CountableSkeleton.conservesFlow_of_ruleMass_eq_treeLawVisitation`).

## Tags

flow conservation, finished derivations, expected uses, tree-law visitation, countable skeleton
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **The finished uses conserve flow with root mass the finished mass**: for any rows `P`, the
vector `p ↦ Σ_{τ ∈ Der(s)} P(τ)·N_p(τ)` has at every rule `R` the rule mass
`[R = s]·Σ_τ P(τ)` plus its counted inflow. -/
theorem conservesFlow_tsum_derivMass_mul_useCount (P : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    open scoped Classical in
    G.ConservesFlow (fun _ p => ∑' τ : G.Derivation s, G.derivMass P τ * τ.useCount p)
      (fun R => if s = R then ∑' τ : G.Derivation s, G.derivMass P τ else 0) := by
  classical
  intro R
  have hmass : G.ruleMass (fun _ p => ∑' τ : G.Derivation s, G.derivMass P τ * τ.useCount p) R =
      ∑' τ : G.Derivation s, G.derivMass P τ * τ.visitCount R := by
    rw [ruleMass_apply, ENNReal.tsum_comm]
    exact tsum_congr fun τ => by rw [ENNReal.tsum_mul_left, Derivation.tsum_useCount]
  have hin : G.countInflow (fun _ p => ∑' τ : G.Derivation s, G.derivMass P τ * τ.useCount p) R =
      ∑' τ : G.Derivation s, G.derivMass P τ * G.countInflow τ.counts R := by
    simp only [countInflow, meanMatrix_apply, Derivation.counts_apply]
    simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun T => ?_
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun q => tsum_congr fun τ => by ring
  rw [hmass, hin]
  simp_rw [Derivation.visitCount_eq_add_countInflow R, mul_add]
  rw [ENNReal.tsum_add]
  congr 1
  split_ifs <;> simp

/-- **A law that does not finish has no finished uses conserving flow with root mass `𝟙_s`**: if
`q(s) < 1`, no vector `N` that is the law's finished uses and has finite rule mass at `s`
conserves flow with root mass `𝟙_s` (its finished uses have root mass `q(s)`). -/
theorem not_conservesFlow_tsum_derivMass_mul_useCount [DecidableEq V] {Q : G.ProperLaw} {s : V}
    (hq : G.extinctionVector Q.rows s < 1) {N : ∀ R, G.Production R → ℝ≥0∞}
    (hN : ∀ R (p : G.Production R),
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.useCount p = N R p)
    (hfin : G.ruleMass N s ≠ ⊤) :
    ¬ G.ConservesFlow N (Pi.single s 1) := by
  intro hc
  have hNeq : N = fun _ p => ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.useCount p :=
    funext fun R => funext fun p => (hN R p).symm
  have h1 := hc s
  have h2 := conservesFlow_tsum_derivMass_mul_useCount Q.rows s s
  rw [← hNeq] at h2
  dsimp only at h2
  rw [if_pos rfl, tsum_derivMass] at h2
  rw [Pi.single_eq_same] at h1
  have hin : G.countInflow N s ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (h1 ▸ le_add_self)
  have : G.extinctionVector Q.rows s = 1 :=
    (ENNReal.add_left_inj hin).1 (h2.symm.trans h1)
  exact hq.ne this

/-- **Adding a nonzero flow with no root mass to the tree-law visitation gives the finished uses of
no law**: if `Gr_Q(s, ·)` is finite and `ϰ ∈ 𝒩_∞(Q)` is nonzero, no proper law, finishing from `s`
or not, has finished uses `(Gr_Q(s, ·) + ϰ)·Q`. -/
theorem not_exists_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul {Q : G.ProperLaw} {s :
    V}
    {ϰ : V → ℝ≥0∞} (hϰ : ϰ ∈ G.invariantMeasureCone Q.rows) (hϰ0 : ϰ ≠ 0)
    (hv : ∀ R, G.treeLawVisitation Q.rows s R ≠ ⊤) :
    ¬ ∃ Q' : G.ProperLaw, ∀ R (p : G.Production R),
      ∑' τ : G.Derivation s, G.derivMass Q'.rows τ * τ.useCount p =
        (G.treeLawVisitation Q.rows s R + ϰ R) * Q.rows R p := by
  classical
  rintro ⟨Q', h⟩
  rcases (extinctionVector_le_one Q' s).lt_or_eq with hq | hq
  · refine not_conservesFlow_tsum_derivMass_mul_useCount hq h ?_
      (conservesFlow_treeLawVisitation_add_mul hϰ)
    rw [ruleMass_apply, ENNReal.tsum_mul_left, Q.tsum_rows, mul_one]
    exact ENNReal.add_ne_top.2 ⟨hv s, hϰ.2 s⟩
  · exact not_forall_tsum_derivMass_mul_useCount_eq_treeLawVisitation_add_mul hq hϰ hϰ0 hv h

/-- **The tree-law visitation's flow**: a vector with rows `Q` whose rule masses are the tree-law
visitation `Gr_Q(s, ·)` of `Q` conserves flow with root mass `𝟙_s`. -/
theorem conservesFlow_of_ruleMass_eq_treeLawVisitation [DecidableEq V] {Q : G.ProperLaw} {s : V}
    {N : ∀ R, G.Production R → ℝ≥0∞} (hN : ∀ R p, N R p = G.ruleMass N R * Q.rows R p)
    (hv : G.ruleMass N = G.treeLawVisitation Q.rows s) : G.ConservesFlow N (Pi.single s 1) := by
  rw [eq_ruleMass_mul_rows hN, conservesFlow_mul_rows_iff, hv]
  exact treeLawVisitation_eq_single_add Q.rows s

end CountableSkeleton

end PricedGrammars
