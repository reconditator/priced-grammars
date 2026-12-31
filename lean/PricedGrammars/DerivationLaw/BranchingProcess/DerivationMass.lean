/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.Census
public import PricedGrammars.Skeleton.Derivations
import PricedGrammars.Classical.Topology.PiTsum


/-!
# The law of a complete derivation

The weight of a terminating rooted tree — the product of the production
probabilities at its internal nodes, as for a derivation of a weighted grammar — and the
branching fixed-point equation its total mass satisfies, for an arbitrary offspring law.

## Main definitions

* `ProperLaw.productionLaw` — the offspring probability of a production, in `ℝ≥0∞`.
* `derivationEquiv` — the one-step unfolding of the tree type.
* `derivMass` — the probability mass of a complete derivation, the product of the production
  probabilities at its internal nodes.
* `mass L R` — the total weight of all complete derivations from `R`;
  probabilistically the probability that the population started at `R` dies out.

## Main results

* `mass_recursion` — the classical one-step equation

  `q R = ∑ p, P(p ∣ R) · ∏ S, (q S) ^ c_p(S)`

  for `q R = mass L R`, `P(p ∣ R)` the probability of the production `p` at `R` and `c_p(S)` the
  number of its references to `S`, obtained by unfolding the tree type one level (`derivationEquiv`)
  and factoring the resulting sum over the offspring (`ENNReal.tsum_pi_prod`).
* `Skeleton.derivationEquiv_fst_eq_iff` — the unfolding's first component is the
  root production.

## Modeling decisions

* A complete derivation is a finite tree (`Skeleton.Derivation`); infinite trees are not
  objects of the type, so `mass L R` is the mass of the terminating trees only.
* Weights and masses are in `ℝ≥0∞`, so the sums over the countable tree type need no
  summability hypothesis.

## Scope

* `mass L R = 1` (almost-sure termination) is **not** proved here; it needs a hypothesis
  on the law, and is proved under subcriticality as
  `PricedGrammars.DerivationLaw.mass_eq_one`.
* The one-step equation is stated; that `mass` is its least solution is not proved in this
  module.

## Tags

branching process, complete derivation, extinction probability, fixed-point equation
-/

@[expose] public section

open scoped ENNReal
open PricedGrammars

namespace PricedGrammars.DerivationLaw

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- One-step unfolding of the tree type: a complete derivation is a
production together with a complete derivation for every reference occurrence. -/
def derivationEquiv (R : V) :
    G.Derivation R ≃ Σ p : G.Production R, ∀ S, Fin (G.mult R p S) → G.Derivation S where
  toFun w := match w with
    | .node p ch => ⟨p, ch⟩
  invFun x := .node x.1 x.2
  left_inv w := by
    cases w with
    | node p ch => rfl
  right_inv x := rfl

/-- The **probability mass** of a complete derivation: the product of the production
probabilities at its internal nodes. -/
noncomputable def derivMass (L : ProperLaw G) : ∀ {R : V}, G.Derivation R → ℝ≥0∞
  | R, .node p ch =>
      L.productionLaw R p * ∏ c : Σ S : V, Fin (G.mult R p S), derivMass L (ch c.1 c.2)

/-- The total weight of all complete derivations from `R` — the probability that the
population started at `R` dies out. -/
noncomputable def mass (L : ProperLaw G) (R : V) : ℝ≥0∞ :=
  ∑' w : G.Derivation R, derivMass L w

omit [DecidableEq V] in
/-- **The branching fixed-point equation.** The extinction mass satisfies the
classical one-step recursion: condition on the root's production, and the
subpopulations founded by its reference occurrences must all die out.

Classically the extinction probability vector is the least solution of this
identity; an almost-sure-termination argument starts from it. -/
theorem mass_recursion (L : ProperLaw G) {R : V} :
    mass L R
      = ∑ p : G.Production R, L.productionLaw R p * ∏ S : V, (mass L S) ^ (G.mult R p S) := by
  classical
  rw [mass, ← (derivationEquiv R).symm.tsum_eq (derivMass L)]
  rw [ENNReal.tsum_sigma
        (fun p ch => derivMass L ((derivationEquiv R).symm ⟨p, ch⟩)), tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (∑' ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
      derivMass L (.node p ch))
    = L.productionLaw R p * ∏ S : V, (mass L S) ^ (G.mult R p S)
  simp only [derivMass]
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [← (Equiv.piCurry
      (fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)).tsum_eq
        (fun ch => ∏ c : Σ S : V, Fin (G.mult R p S), derivMass L (ch c.1 c.2))]
  have hcurry : ∀ c : (∀ x : (Σ i : V, Fin (G.mult R p i)), G.Derivation x.fst),
      (∏ c1 : Σ S : V, Fin (G.mult R p S), derivMass L
          ((Equiv.piCurry fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)
            c c1.fst c1.snd))
        = ∏ c1 : Σ S : V, Fin (G.mult R p S), derivMass L (c c1) :=
    fun c => Finset.prod_congr rfl fun c1 _ => by cases c1; rfl
  simp only [hcurry]
  rw [ENNReal.tsum_pi_prod
      (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
      (fun _ w => derivMass L w)]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ => by simp [mass]

end PricedGrammars.DerivationLaw

namespace PricedGrammars.Skeleton

open MeasureTheory in
open scoped BigOperators in
/-- A derivation from a rule is rooted at `q` exactly when its root production, read through the
one-step unfolding, is `q`. -/
theorem derivationEquiv_fst_eq_iff {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {R : V} (τ : G.Derivation R)
    (q : G.Production R) : ((PricedGrammars.DerivationLaw.derivationEquiv R :
    G.Derivation R → (p : G.Production R) × ((S : V) → Fin (G.mult R p S) → G.Derivation S)) τ).fst
        =
    q ↔ ∃ ch, τ = PricedGrammars.Skeleton.Derivation.node q ch := by
  cases τ with
  | node p ch =>
    constructor
    · rintro rfl
      exact ⟨ch, rfl⟩
    · rintro ⟨ch', h⟩
      exact (Derivation.node.inj h).1

end PricedGrammars.Skeleton
