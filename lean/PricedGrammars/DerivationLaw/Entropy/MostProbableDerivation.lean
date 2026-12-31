/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.DerivationMass
import PricedGrammars.Classical.Order.TsumMax
import PricedGrammars.DerivationLaw.BranchingProcess.Extinction

/-!
# The most-probable-derivation value and its Bellman recursion

For an offspring law `L` on a finite skeleton, the supremum of the probabilities of the complete
derivations from a rule — the most-probable-derivation value — is at most the total mass of the
derivations from that rule, hence at most one, and satisfies a max-product Bellman recursion.

## Main definitions

* `maxMass` — the most-probable-derivation value at a rule,
  `maxMass L R = ⨆ w : G.Derivation R, derivMass L w`.

## Main results

* `weight_le_maxMass`, `maxMass_le_mass`, `maxMass_le_one` — every derivation's probability is
  at most the value, which is at most the total mass of the derivations from the rule, hence at most
  `1`.
* `maxMass_recursion` — **the Bellman recursion** at every rule,

    `maxMass R = ⨆ p, P(p ∣ R) · ∏ S, (maxMass S) ^ c_p(S)`,

  from `iSup_derivation`, a one-step unfolding of a supremum over the tree type for any quantity
  that factors multiplicatively over the offspring into quantities of finite total at each rule (the
  supremum-side companion of `DerivationLaw.tsum_derivation`).

## Modeling decisions

* Derivations are finite trees `G.Derivation R` of a skeleton; the probability of a
  derivation is `DerivationLaw.derivMass L w`, the product of the offspring law's production
  probabilities (`productionLaw`), with values in `ℝ≥0∞`. Unproductive rules
  have no derivation (value `0`, a supremum over the empty type).
* The offspring law `L` is an arbitrary `ProperLaw G` (its rows are given, not derived from
  a pricing).

## Scope

* No complexity bound or executable algorithm is given: "solve" names the value and its
  recursion; no height-truncated iterate, stabilization or bound on the height of a maximizer
  is proved here.
* That a most probable derivation exists is not stated here; only the abstract attainment
  lemma `ENNReal.exists_max_of_tsum_ne_top` is, in
  `PricedGrammars.Classical.Order.TsumMax`.
* Nothing here relates the value to the surprisal of a maximal-mass event or to any other
  ceiling on a divergence.

## Tags

most probable derivation, Viterbi, max-product, Bellman recursion
-/

@[expose] public section

open scoped ENNReal Topology

open PricedGrammars MeasureTheory
open PricedGrammars.DerivationLaw
  Filter

namespace PricedGrammars

namespace MostProbableDerivation

/-! ### Attainment of the supremum -/

/-! ### The max-product value on the derivation type -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The most-probable-derivation value at a rule**: the supremum of the probabilities of the
complete derivations from `R`. -/
noncomputable def maxMass (L : ProperLaw G) (R : V) : ℝ≥0∞ :=
  ⨆ w : G.Derivation R, derivMass L w

omit [DecidableEq V] in
/-- Every derivation's probability is at most the solve's value. -/
theorem weight_le_maxMass (L : ProperLaw G) {R : V} (w : G.Derivation R) :
    derivMass L w ≤ maxMass L R := le_iSup _ w

omit [DecidableEq V] in
/-- The solve's value never exceeds the total mass. -/
theorem maxMass_le_mass (L : ProperLaw G) (R : V) : maxMass L R ≤ mass L R :=
  iSup_le fun w => ENNReal.le_tsum w

omit [DecidableEq V] in
/-- The solve's value is at most `1`. -/
theorem maxMass_le_one (L : ProperLaw G) (R : V) : maxMass L R ≤ 1 :=
  le_trans (maxMass_le_mass L R) (mass_le_one L R)

/-! ### The Bellman recursion -/

omit [DecidableEq V] in
/-- **One-step unfolding of a supremum over the tree type**, for any quantity
that factors multiplicatively over the offspring — the supremum-side companion of
`tsum_derivation`. The finite-mass hypothesis
`hg` enters only through attainment at the referenced rules; for derivation
probabilities it holds by `mass_le_one`. -/
theorem iSup_derivation {R : V}
    (f : G.Derivation R → ℝ≥0∞) (g : ∀ S : V, G.Derivation S → ℝ≥0∞)
    (a : G.Production R → ℝ≥0∞)
    (hg : ∀ S : V, ∑' w : G.Derivation S, g S w ≠ ⊤)
    (hf : ∀ (p : G.Production R) (ch : ∀ S, Fin (G.mult R p S) → G.Derivation S),
      f (.node p ch)
        = a p * ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2)) :
    ⨆ w : G.Derivation R, f w
      = ⨆ p : G.Production R,
          a p * ∏ S : V, (⨆ w : G.Derivation S, g S w) ^ (G.mult R p S) := by
  classical
  rw [← (derivationEquiv R).symm.iSup_comp (g := f), iSup_sigma]
  refine iSup_congr fun p => ?_
  have hnode : (⨆ ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
      f ((derivationEquiv R).symm ⟨p, ch⟩))
      = ⨆ ch : (∀ S, Fin (G.mult R p S) → G.Derivation S),
          a p * ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2) :=
    iSup_congr fun ch => hf p ch
  rw [hnode, ← ENNReal.mul_iSup]
  congr 1
  rw [← (Equiv.piCurry
      (fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)).iSup_comp
        (g := fun ch => ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (ch c.1 c.2))]
  have hcurry : ∀ x : (∀ c : (Σ S : V, Fin (G.mult R p S)), G.Derivation c.1),
      (∏ c : Σ S : V, Fin (G.mult R p S), g c.1
          ((Equiv.piCurry fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S)
            x c.fst c.snd))
        = ∏ c : Σ S : V, Fin (G.mult R p S), g c.1 (x c) :=
    fun x => Finset.prod_congr rfl fun c _ => by cases c; rfl
  simp only [hcurry]
  rw [ENNReal.iSup_pi_prod (β := fun c : (Σ S : V, Fin (G.mult R p S)) => G.Derivation c.1)
      (fun c w => g c.1 w) fun c _ => ENNReal.exists_max_of_tsum_ne_top (hg c.1)]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun S _ => by simp

omit [DecidableEq V] in
/-- **The Bellman recursion of the max-product solve.** The most-probable-
derivation value satisfies the max-product analogue of the branching
fixed-point equation: condition on the root's production, and take the most
probable subderivation at every reference occurrence. -/
theorem maxMass_recursion (L : ProperLaw G) {R : V} :
    maxMass L R
      = ⨆ p : G.Production R, L.productionLaw R p * ∏ S : V, (maxMass L S) ^ (G.mult R p S) :=
  iSup_derivation (derivMass L) (fun _ => derivMass L) (L.productionLaw R)
    (fun S => (lt_of_le_of_lt (mass_le_one L S) ENNReal.one_lt_top).ne)
    (fun _ _ => rfl)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
  {P : Measure Ω}

end MostProbableDerivation

end PricedGrammars
