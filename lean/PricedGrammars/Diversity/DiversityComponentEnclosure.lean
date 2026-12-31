/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Diversity.DiversityPricing
public import PricedGrammars.Pricing.ChargedMagnitudes
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.SolverCalculus
import PricedGrammars.Classical.NonnegMatrix.NeumannBlockComparison
import PricedGrammars.Classical.NonnegMatrix.PrincipalBlockPowers
import PricedGrammars.DerivationLaw.Visitation.ComponentOccupancyClosedForm
import PricedGrammars.Diversity.DiversityExportSolve
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket

/-!
# Enclosing the Diversity base on one component from inexact data

The Diversity base is solved component by component, bottom-up over the components of the skeleton.
This file shows that every quantity of the base on one component `C` can be enclosed from inexact
data: intervals `eff̲ ≤ eff_D ≤ eff̄` for the Diversity export vector at the rules strictly below
`C`, a subsolution `Γ̄^lo` and a supersolution `Γ̄^hi` of the component's system of the cut skeleton
at equal shares. As the data tighten, every enclosure shrinks to the base's value.

1. **Charges.** The charge of a production of `C` is the reciprocal of a product of export values
   strictly below `C`, so it is antitone in the export vector there: `γ_{eff̄} ≤ γ_D ≤ γ_{eff̲}`.
2. **Solved charges.** The cut operator is nondecreasing in the charge, so a subsolution at the
   lower charge is one at `γ_D` and a supersolution at the upper charge is one at `γ_D`; patched to
   the base's solved charges off `C` they become global sub- and supersolutions of the cut
   skeleton, and the comparison gives `Γ̄^lo ≤ Γ̄_D ≤ Γ̄^hi` on `C`.
3. **Rows, stay gains, walk counts, mean matrix.** Each is a monotone formula in the charge
   and the solved charges, so each is enclosed by the formula read at the ends.
4. **Exports.** The logarithm of the Diversity export vector on `C` is the Neumann solve of the
   component's block of the mean matrix at the ledger source `ln N_walk + P·g`; the sign-split
   enclosure of that solve, with the upper block certified by a strictly contracted positive vector,
   encloses the export vector.
5. **Tightening.** Every formula is continuous at the base, the occupancy vector of the component
   certifies the upper block from some step on, and the Neumann solve is jointly continuous.

## Main definitions

* `DiversityEnclosure.BothEndsTendTo` — the lower and the upper ends tend to the same value.
* `DiversityEnclosure.stayGainEnd` — the stay gain read at a charge and a state.
* `DiversityEnclosure.ledgerSourceEnd` — the ledger source read at a row, a charge and two states.
* `DiversityEnclosure.logExportEndLower`, `DiversityEnclosure.logExportEndUpper` — the two ends for
  the logarithm of the Diversity export vector on a set of rules, by the sign-split Neumann solve.

## Main results

* `DiversityEnclosure.diversityCharge_enclosure` — the charges.
* `DiversityEnclosure.le_of_subsolution_on_of_supersolution_on` — a subsolution on the component
  lies below a supersolution there, at a positive charge and positive shares for which the cut
  operator has a nonnegative fixed point.
* `DiversityEnclosure.diversityChargedLfp_enclosure` — the solved charges.
* `DiversityEnclosure.diversityExport_enclosure` — rows, stay gains, walk counts, mean matrix
  and the certified exports.
* `DiversityEnclosure.diversityExport_enclosure_tendsto` — every enclosure shrinks to its point,
  with a certificate from some step on.
* `DiversityEnclosure.const_subsolution_on` — at a share vector of the cut skeleton and a charge
  positive on the component, a constant `0 ≤ c` at most the charge on every production of the
  component is a subsolution of the component system.
* `DiversityEnclosure.max_subsolution_on` — at positive shares and a charge positive on the
  component, the maximum of two nonnegative subsolutions of the component system is a subsolution.
* `DiversityEnclosure.exists_leastCharge_on` — a charge positive on the component has a positive
  least value there, attained at some production.

## Modeling decisions

* **The data are read only where the base reads them**: the intervals of the Diversity export vector
  only strictly below the component, the sub- and supersolutions only on the component; nothing is
  assumed elsewhere.
* **The component's system is the cut skeleton's operator at equal shares, read at the rules of the
  component**; at such a rule it reads the state only on the component and the charge only on the
  rule's productions.
* **Everything is in pricing coordinates**: charges, solved charges and the rows they produce;
  no row of numbers is edited anywhere.
* **Inverses are Neumann solves of principal blocks**, and the positive and negative parts of a
  source are `max b 0` and `max (−b) 0`.

## Scope

The enclosures of the solved charges, rows, stay gains, walk counts, mean matrix and exports, and
the tightening, are stated on a productive skeleton. The tightening statement is the step at one
component; composing it bottom-up over the components is left to the caller, whose conclusions at a
component are the hypotheses of every component above. Beyond the constant subsolution and the
maximum of two subsolutions, nothing here constructs sub- or supersolutions; nothing bounds the
widths of the enclosures or concerns floating-point evaluation.

## Tags

Diversity base, interval enclosure, subsolution, supersolution, Neumann solve, certificate
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace DiversityEnclosure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The charges -/

/-- **The charge on a component is antitone in the export vector strictly below the component.** At
a production of a rule `R` of the component of `R₀`, if `0 < a ≤ b` at every rule strictly below the
component, then `0 < γ_b(p) ≤ γ_a(p)`. -/
theorem charge_le_charge_of_le_strictlyBelow {R₀ R : V} (hR : R ∈ Condensation.component G R₀)
    {a b : V → ℝ} (hab : ∀ S, Condensation.StrictlyBelow G S R₀ → 0 < a S ∧ a S ≤ b S)
    (p : G.Production R) :
    0 < Condensation.charge G b R p ∧ Condensation.charge G b R p ≤ Condensation.charge G a R p
        := by
  have key : ∀ S ∈ Finset.univ.filter (fun S => S ∉ Condensation.component G R),
      0 < a S ^ G.mult R p S ∧ a S ^ G.mult R p S ≤ b S ^ G.mult R p S := by
    intro S hS
    have hSR : S ∉ Condensation.component G R₀ := by
      rw [← Condensation.component_eq_of_mem G hR]
      exact (Finset.mem_filter.1 hS).2
    by_cases hm : G.mult R p S = 0
    · simp only [hm, pow_zero, zero_lt_one, le_refl, and_self]
    · obtain ⟨h0, hle⟩ := hab S (Condensation.strictlyBelow_of_mult_ne_zero G hR hm hSR)
      exact ⟨pow_pos h0 _, pow_le_pow_left₀ h0.le hle _⟩
  have hlo : 0 < Condensation.below G a R p := Finset.prod_pos fun S hS => (key S hS).1
  have hle : Condensation.below G a R p ≤ Condensation.below G b R p :=
    Finset.prod_le_prod (fun S hS => (key S hS).1.le) fun S hS => (key S hS).2
  exact ⟨inv_pos.2 (hlo.trans_le hle), inv_anti₀ hlo hle⟩

/-- At a production of the component, the charge read from a vector at least the Diversity export
vector strictly below the component is positive. -/
theorem charge_pos_of_diversityExportVector_le {R₀ R : V} (hR : R ∈ Condensation.component G R₀)
    {b : V → ℝ} (hb : ∀ S, Condensation.StrictlyBelow G S R₀ → G.diversityExportVector S ≤ b S)
    (p : G.Production R) : 0 < Condensation.charge G b R p :=
  (charge_le_charge_of_le_strictlyBelow G hR
    (fun S hS => ⟨G.diversityExportVector_pos S, hb S hS⟩) p).1

/-- **The charge enclosure.** With intervals `eff̲ ≤ eff_D ≤ eff̄` (positive lower ends) for the
Diversity export vector `eff_D` at every rule strictly below the component of `R₀`, the Diversity
charge `γ_D` satisfies `γ_{eff̄}(p) ≤ γ_D(p) ≤ γ_{eff̲}(p)` on the productions of the component. -/
theorem diversityCharge_enclosure (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S) :
    ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
      Condensation.charge G effHi R p ≤ G.diversityCharge R p ∧
        G.diversityCharge R p ≤ Condensation.charge G effLo R p := fun _ hR p =>
  ⟨(charge_le_charge_of_le_strictlyBelow G hR
      (fun S hS => ⟨G.diversityExportVector_pos S, (hbelow S hS).2.2⟩) p).2,
    (charge_le_charge_of_le_strictlyBelow G hR
      (fun S hS => ⟨(hbelow S hS).1, (hbelow S hS).2.1⟩) p).2⟩

/-! ### The component's system of the cut skeleton -/

/-- The production charge of a production of the cut skeleton at a rule of a component is positive
when the charge is and the state is nonnegative on the component. -/
theorem cutGraph_prodCharge_pos {R₀ R : V} (hR : R ∈ Condensation.component G R₀) {γ : G.ProdFun}
    {x : V → ℝ} (hx : ∀ S ∈ Condensation.component G R₀, 0 ≤ x S) {p : G.Production R} (hγ : 0 < γ R
        p) :
    0 < (Condensation.cutGraph G).prodCharge γ x p := by
  rw [Condensation.prodCharge_cut_eq]
  exact add_pos_of_pos_of_nonneg hγ (inSum_nonneg_of_mem G hR hx p)

/-- The production charge of a production of the cut skeleton at a rule of a component is monotone
in the charge of the production and in the state on the component. -/
theorem cutGraph_prodCharge_le {R₀ R : V} (hR : R ∈ Condensation.component G R₀) {γ γ' : G.ProdFun}
    {u u' : V → ℝ} (hu : ∀ S ∈ Condensation.component G R₀, u S ≤ u' S) {p : G.Production R}
    (hγ : γ R p ≤ γ' R p) :
    (Condensation.cutGraph G).prodCharge γ u p ≤ (Condensation.cutGraph G).prodCharge γ' u' p := by
  rw [Condensation.prodCharge_cut_eq, Condensation.prodCharge_cut_eq]
  exact add_le_add hγ (inSum_le_inSum_of_mem G hR hu p)

/-- **The cut operator at a rule reads the state only on the rule's component.** -/
theorem cutGraph_chargedPhiAtShares_congr {γ m : G.ProdFun} {x x' : V → ℝ} {R : V}
    (h : ∀ S ∈ Condensation.component G R, x S = x' S) :
    (Condensation.cutGraph G).chargedPhiAtShares γ m x R =
      (Condensation.cutGraph G).chargedPhiAtShares γ m x' R :=
  Skeleton.chargedPhiAtShares_congr_on (D := (· ∈ Condensation.component G R)) (fun _ => rfl)
    (fun p _ S hS => by
      by_contra hn
      exact hS (Condensation.cutGraph_mult_of_not_mem G p hn)) h

/-- **The cut operator at a state patched off a component.** At the state equal to `x` on the
component of `R₀` and to `Γ` off it, the cut operator takes at every rule of the component its value
at `x`, and at every other rule its value at `Γ`. -/
theorem cutGraph_chargedPhiAtShares_ite {γ m : G.ProdFun} (x Γ : V → ℝ) (R₀ R : V) :
    (Condensation.cutGraph G).chargedPhiAtShares γ m
        (fun S => if S ∈ Condensation.component G R₀ then x S else Γ S) R =
      if R ∈ Condensation.component G R₀ then (Condensation.cutGraph G).chargedPhiAtShares γ m x R
        else (Condensation.cutGraph G).chargedPhiAtShares γ m Γ R := by
  split_ifs with hR
  · exact cutGraph_chargedPhiAtShares_congr G fun S hS =>
      if_pos (by rwa [← Condensation.component_eq_of_mem G hR])
  · exact cutGraph_chargedPhiAtShares_congr G fun S hS =>
      if_neg (not_mem_of_mem_component_of_not_mem G hR hS)

/-- **A subsolution on a component lies below a supersolution there.** At a positive charge and
positive unnormalised shares for which the cut operator has a nonnegative fixed point: if `x` and
`y` are nonnegative on the component of `R₀`, with `x ≤ Φ(x)` and `Φ(y) ≤ y` at the rules of the
component, for the cut operator `Φ`, then `x ≤ y` on the component. -/
theorem le_of_subsolution_on_of_supersolution_on {γ m : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (hm : ∀ R (p : G.Production R), 0 < m R p)
    {Γ : V → ℝ} (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γ m Γ) (R₀ : V) {x y : V → ℝ}
    (hx : (Condensation.cutGraph G).IsSubsolutionOn γ m (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn γ m (Condensation.component G R₀) y) :
    ∀ R ∈ Condensation.component G R₀, x R ≤ y R := by
  have h0 : ∀ {u : V → ℝ}, (∀ S ∈ Condensation.component G R₀, 0 ≤ u S) →
      ∀ S, 0 ≤ if S ∈ Condensation.component G R₀ then u S else Γ S := fun hu S => by
    split_ifs with hS
    exacts [hu S hS, hΓ.1 S]
  have hsub : (Condensation.cutGraph G).IsSubsolution γ m
      fun S => if S ∈ Condensation.component G R₀ then x S else Γ S := by
    refine ⟨h0 hx.1, fun R => ?_⟩
    rw [cutGraph_chargedPhiAtShares_ite]
    dsimp only
    split_ifs with hR
    exacts [hx.2 R hR, (hΓ.2 R).ge]
  have hsup : (Condensation.cutGraph G).IsSupersolution γ m
      fun S => if S ∈ Condensation.component G R₀ then y S else Γ S := by
    refine ⟨h0 hy.1, fun R => ?_⟩
    rw [cutGraph_chargedPhiAtShares_ite]
    dsimp only
    split_ifs with hR
    exacts [hy.2 R hR, (hΓ.2 R).le]
  intro R hR
  simpa only [if_pos hR] using ChargedSolveBracket.le_of_isSubsolution_of_isSupersolution
    (G := Condensation.cutGraph G) hγ hm hsub hsup R

/-- **A subsolution on a component lies below the fixed point there.** At a positive charge and
positive unnormalised shares, a state nonnegative on the component of `R₀` with `x ≤ Φ(x)` at the
rules of the component, for the cut operator, lies below every nonnegative fixed point of the cut
operator on the component. -/
theorem le_of_subsolution_on {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {Γ : V → ℝ}
    (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γ m Γ) (R₀ : V) {x : V → ℝ}
    (hx : (Condensation.cutGraph G).IsSubsolutionOn γ m (Condensation.component G R₀) x) :
    ∀ R ∈ Condensation.component G R₀, x R ≤ Γ R :=
  le_of_subsolution_on_of_supersolution_on G hγ hm hΓ R₀ hx
    hΓ.isSupersolution.isSupersolutionOn

/-- **A supersolution on a component lies above the fixed point there.** At a positive charge and
positive unnormalised shares, a state `y` nonnegative on the component of `R₀` with `Φ(y) ≤ y` at
the rules of the component, for the cut operator `Φ`, lies above every nonnegative fixed point of
the cut operator on the component. -/
theorem le_of_supersolution_on {γ m : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p)
    (hm : ∀ R (p : G.Production R), 0 < m R p) {Γ : V → ℝ}
    (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γ m Γ) (R₀ : V) {y : V → ℝ}
    (hy : (Condensation.cutGraph G).IsSupersolutionOn γ m (Condensation.component G R₀) y) :
    ∀ R ∈ Condensation.component G R₀, Γ R ≤ y R :=
  le_of_subsolution_on_of_supersolution_on G hγ hm hΓ R₀
    hΓ.isSubsolution.isSubsolutionOn hy

/-- The solved charges of the Diversity base of a productive skeleton are positive. -/
theorem diversityBase_solvedCharge_pos (hG : G.Productive) (R : V) :
    0 < G.diversityBase.solvedCharge R :=
  (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG G.diversityExportVector_pos
    (Skeleton.isShareVector_equalShares (G := G)).1).2 R

/-- A sum over the productions of `R` against the numbers of references to a rule of the component
of `R` is the same in the cut skeleton and in the skeleton. -/
theorem sum_mul_cutGraph_mult {R S : V} (hS : S ∈ Condensation.component G R)
    (r : G.Production R → ℝ) :
    ∑ p : G.Production R, r p * ((Condensation.cutGraph G).mult R p S : ℝ) =
      ∑ p : G.Production R, r p * (G.mult R p S : ℝ) :=
  Finset.sum_congr rfl fun p _ => by rw [Condensation.cutGraph_mult_of_mem G p hS]

/-- **The solved-charge enclosure.** With intervals of positive lower ends for the Diversity export
vector below the component of `R₀`, a subsolution `Γ̄^lo` of the component's system at `γ_{eff̄}`
and a supersolution `Γ̄^hi` at `γ_{eff̲}` are a subsolution and a supersolution at `γ_D`, and `Γ̄^lo
≤ Γ̄_D ≤ Γ̄^hi` on the component. Here `G` is productive and `Γ̄^lo` and `Γ̄^hi` are nonnegative on
the component. -/
theorem diversityChargedLfp_enclosure (hG : G.Productive) (R₀ : V)
    (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y) :
    (Condensation.cutGraph G).IsSubsolutionOn G.diversityCharge G.equalShares
      (Condensation.component G R₀) x ∧
    (Condensation.cutGraph G).IsSupersolutionOn G.diversityCharge G.equalShares
      (Condensation.component G R₀) y ∧
    ∀ R ∈ Condensation.component G R₀,
      x R ≤ G.diversityBase.solvedCharge R ∧ G.diversityBase.solvedCharge R ≤ y R := by
  have hcharge := diversityCharge_enclosure G R₀ effLo effHi hbelow
  have hm : ∀ R (p : G.Production R), 0 < G.equalShares R p := fun _ _ => one_pos
  have h1 : ∀ R ∈ Condensation.component G R₀,
      x R ≤ (Condensation.cutGraph G).chargedPhiAtShares G.diversityCharge G.equalShares x R := by
    intro R hR
    have hp : ∀ p : G.Production R,
        0 < (Condensation.cutGraph G).prodCharge (Condensation.charge G effHi) x p := fun p =>
      cutGraph_prodCharge_pos G hR hx.1
        (charge_pos_of_diversityExportVector_le G hR (fun S hS => (hbelow S hS).2.2) p)
    exact (hx.2 R hR).trans (chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at
      (H := Condensation.cutGraph G) hm (fun p => (hcharge R hR p).1) hp)
  have h2 : ∀ R ∈ Condensation.component G R₀,
      (Condensation.cutGraph G).chargedPhiAtShares G.diversityCharge G.equalShares y R ≤ y R := by
    intro R hR
    have hp : ∀ p : G.Production R, 0 < (Condensation.cutGraph G).prodCharge G.diversityCharge y p
        :=
      fun p => cutGraph_prodCharge_pos G hR hy.1 (G.diversityCharge_pos R p)
    exact (chargedPhiAtShares_le_chargedPhiAtShares_of_charge_le_at (H := Condensation.cutGraph G)
        hm
      (fun p => (hcharge R hR p).2) hp).trans (hy.2 R hR)
  have hfix :=
      (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
          G.diversityExportVector_pos
    (Skeleton.isShareVector_equalShares (G := G)).1).1
  exact ⟨⟨hx.1, h1⟩, ⟨hy.1, h2⟩, fun R hR =>
    ⟨le_of_subsolution_on G G.diversityCharge_pos hm hfix R₀ ⟨hx.1, h1⟩ R hR,
      le_of_supersolution_on G G.diversityCharge_pos hm hfix R₀ ⟨hy.1, h2⟩ R hR⟩⟩

/-! ### Rows, stay gains, walk counts and the mean matrix -/

/-- **The row enclosure.** On the productions of the component of `R₀` the Diversity base's rows lie
between the lower bracket row at `γ_{eff̲}` and the upper bracket row at `γ_{eff̄}` of the cut
skeleton at equal shares, read at the pair `(Γ̄^lo, Γ̄^hi)`. Here `G` is productive, the intervals
`eff̲ ≤ eff_D ≤ eff̄` for the Diversity export vector strictly below the component have positive
lower ends, and, for the cut skeleton's operator at equal shares, `Γ̄^lo` is a nonnegative
subsolution on the component at the charge `γ_{eff̄}` and `Γ̄^hi` a nonnegative supersolution there
at `γ_{eff̲}`. -/
theorem rows_enclosure (hG : G.Productive) (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y) :
    ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
      (Condensation.cutGraph G).bracketLower (Condensation.charge G effLo) G.equalShares x y R p ≤
          G.diversityBase.rows R p ∧
        G.diversityBase.rows R p ≤
          (Condensation.cutGraph G).bracketUpper (Condensation.charge G effHi) G.equalShares x y R p
    := by
  intro R hR p
  have hW := (diversityChargedLfp_enclosure G hG R₀ effLo effHi hbelow x y hx hy).2.2
  have hWpos := diversityBase_solvedCharge_pos G hG
  have hcharge := diversityCharge_enclosure G R₀ effLo effHi hbelow R hR p
  have hlo_pos := charge_pos_of_diversityExportVector_le G hR (fun S hS => (hbelow S hS).2.2) p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hdD : 0
      < (Condensation.cutGraph G).prodCharge G.diversityCharge G.diversityBase.solvedCharge p :=
    cutGraph_prodCharge_pos G hR (fun S _ => (hWpos S).le) (G.diversityCharge_pos R p)
  have hdlo : 0 < (Condensation.cutGraph G).prodCharge (Condensation.charge G effHi) x p :=
    cutGraph_prodCharge_pos G hR hx.1 hlo_pos
  have hrow : G.diversityBase.rows R p = 1 * G.diversityBase.solvedCharge R /
      ((G.n R : ℝ)
          * (Condensation.cutGraph G).prodCharge G.diversityCharge G.diversityBase.solvedCharge p)
      := rfl
  have hlow : (Condensation.cutGraph G).bracketLower (Condensation.charge G effLo) G.equalShares x y
      R p = 1 * x R / ((G.n R : ℝ) *
        (Condensation.cutGraph G).prodCharge (Condensation.charge G effLo) y p) := rfl
  have hup : (Condensation.cutGraph G).bracketUpper (Condensation.charge G effHi) G.equalShares x y
      R p = 1 * y R / ((G.n R : ℝ) *
        (Condensation.cutGraph G).prodCharge (Condensation.charge G effHi) x p) := rfl
  rw [hrow, hlow, hup]
  refine ⟨div_le_div₀ (mul_nonneg zero_le_one (hWpos R).le)
      (mul_le_mul_of_nonneg_left (hW R hR).1 zero_le_one) (mul_pos hn hdD)
      (mul_le_mul_of_nonneg_left
        (cutGraph_prodCharge_le G hR (fun S hS => (hW S hS).2) hcharge.2) hn.le),
    div_le_div₀ (mul_nonneg zero_le_one ((hWpos R).le.trans (hW R hR).2))
      (mul_le_mul_of_nonneg_left (hW R hR).2 zero_le_one) (mul_pos hn hdlo)
      (mul_le_mul_of_nonneg_left
        (cutGraph_prodCharge_le G hR (fun S hS => (hW S hS).1) hcharge.1) hn.le)⟩

/-- **The stay gain at the base through the in-component continuation**:
`g_D(p) = ln(1 + inSum_{Γ̄_D}(p)/γ_D(p))`, with `g_D` the stay gain at the Diversity export vector
and equal shares, `Γ̄_D` the solved charges of the Diversity base, `inSum_{Γ̄_D}(p)` the
in-component continuation of `p` at them and `γ_D` the Diversity charge. -/
theorem stayGain_diversityExportVector_eq (R : V) (p : G.Production R) :
    G.stayGain G.diversityExportVector G.equalShares R p =
      Real.log (1 + Condensation.inSum G G.diversityBase.solvedCharge R p
          / G.diversityCharge R p) := by
  rw [Skeleton.stayGain_apply, Skeleton.diversityProdCharge_eq_charge_add_inSum,
    add_div, div_self (Condensation.charge_pos G _ G.diversityExportVector_pos R p).ne']
  rfl

/-- **The stay gain read at an end**, a charge `γ` and a state `u`: `ln(1 + inSum_u(p)/γ(p))`, with
`inSum_u(p)` the part of the production charge of `p` that stays in the component of its rule. The
lower end of the stay gain takes the upper charge and the lower state, the upper end the lower
charge and the upper state. JUNK VALUES: a quotient by `γ(p) = 0` is `0`; `Real.log` is `0` at `0`
and reads the absolute value of a negative argument. -/
noncomputable def stayGainEnd (γ : G.ProdFun) (u : V → ℝ) : G.ProdFun :=
  fun R p => Real.log (1 + Condensation.inSum G u R p / γ R p)

/-- **The ledger source read at an end**: `ln N_walk(w)(S) + Σ_q P(q)·ln(1 + inSum_u(q)/γ(q))` at a
row `P`, the state `w` of the walk count, and the charge `γ` and state `u` of the stay gain. JUNK
VALUES: `ln N_walk(w)(S)` is `0` where `w S = 0`; those of `stayGainEnd`. -/
noncomputable def ledgerSourceEnd (P γ : G.ProdFun) (w u : V → ℝ) (S : V) : ℝ :=
  Real.log (Condensation.walkCount G w S) + ∑ q : G.Production S, P S q * stayGainEnd G γ u S q

/-- **The stay-gain enclosure.** On the productions of the component of `R₀`,
`ln(1 + inSum_{Γ̄^lo}/γ_{eff̲}) ≤ g_D ≤ ln(1 + inSum_{Γ̄^hi}/γ_{eff̄})`, with `g_D` the stay gain at
the Diversity export vector and equal shares and `inSum` the in-component continuation. Here `G` is
productive, the intervals `eff̲ ≤ eff_D ≤ eff̄` for the Diversity export vector strictly below the
component have positive lower ends, and, for the cut skeleton's operator at equal shares, `Γ̄^lo` is
a nonnegative subsolution on the component at the charge `γ_{eff̄}` and `Γ̄^hi` a nonnegative
supersolution there at `γ_{eff̲}`. -/
theorem stayGain_enclosure (hG : G.Productive) (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y) :
    ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
      stayGainEnd G (Condensation.charge G effLo) x R p ≤
          G.stayGain G.diversityExportVector G.equalShares R p ∧
        G.stayGain G.diversityExportVector G.equalShares R p ≤
          stayGainEnd G (Condensation.charge G effHi) y R p := by
  intro R hR p
  have hW := (diversityChargedLfp_enclosure G hG R₀ effLo effHi hbelow x y hx hy).2.2
  have hWpos := diversityBase_solvedCharge_pos G hG
  have hcharge := diversityCharge_enclosure G R₀ effLo effHi hbelow R hR p
  have hlo_pos := charge_pos_of_diversityExportVector_le G hR (fun S hS => (hbelow S hS).2.2) p
  have hhi_pos : 0 < Condensation.charge G effLo R p :=
    (G.diversityCharge_pos R p).trans_le hcharge.2
  have hsW : 0 ≤ Condensation.inSum G G.diversityBase.solvedCharge R p :=
    inSum_nonneg_of_mem G hR (fun S _ => (hWpos S).le) p
  have hsx : 0 ≤ Condensation.inSum G x R p := inSum_nonneg_of_mem G hR hx.1 p
  have hsy : 0 ≤ Condensation.inSum G y R p := inSum_nonneg_of_mem G hR hy.1 p
  rw [stayGain_diversityExportVector_eq]
  refine ⟨Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg hsx hhi_pos.le))
      (add_le_add le_rfl (div_le_div₀ hsW
        (inSum_le_inSum_of_mem G hR (fun S hS => (hW S hS).1) p)
        (G.diversityCharge_pos R p) hcharge.2)),
    Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg hsW
      (G.diversityCharge_pos R p).le))
      (add_le_add le_rfl (div_le_div₀ hsy
        (inSum_le_inSum_of_mem G hR (fun S hS => (hW S hS).2) p) hlo_pos hcharge.1))⟩

/-- **The walk count enclosure.** On the component of `R₀`,
`n_R/Γ̄^hi(R) ≤ N_walk,D(R) ≤ n_R/Γ̄^lo(R)`, with `N_walk,D` the walk count at the solved charges of
the Diversity base. Here `G` is productive, the intervals `eff̲ ≤ eff_D ≤ eff̄` for the Diversity
export vector strictly below the component have positive lower ends, and, for the cut skeleton's
operator at equal shares, `Γ̄^lo` is a positive subsolution on the component at the charge
`γ_{eff̄}` and `Γ̄^hi` a nonnegative supersolution there at `γ_{eff̲}`. -/
theorem walkCount_enclosure (hG : G.Productive) (R₀ : V)
    (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y)
    (hxpos : ∀ S ∈ Condensation.component G R₀, 0 < x S) :
    ∀ R ∈ Condensation.component G R₀,
      Condensation.walkCount G y R ≤ Condensation.walkCount G
          G.diversityBase.solvedCharge R ∧
        Condensation.walkCount G G.diversityBase.solvedCharge R
            ≤ Condensation.walkCount G x R
            := by
  intro R hR
  have hW := (diversityChargedLfp_enclosure G hG R₀ effLo effHi hbelow x y hx hy).2.2 R hR
  have hWpos := diversityBase_solvedCharge_pos G hG R
  exact ⟨div_le_div_of_nonneg_left (Nat.cast_nonneg _) hWpos hW.2,
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hxpos R hR) hW.1⟩

/-- **The mean-matrix enclosure.** On the component of `R₀`, `M̲ ≤ M_D ≤ M̄` entrywise, with `M_D`
the mean matrix of the Diversity base, `M̲` the lower bracket matrix at `γ_{eff̲}` and `M̄` the
upper bracket matrix at `γ_{eff̄}` of the cut skeleton at equal shares, read at the pair
`(Γ̄^lo, Γ̄^hi)`. Here `G` is productive, the intervals `eff̲ ≤ eff_D ≤ eff̄` for the Diversity
export vector strictly below the component have positive lower ends, and, for the cut skeleton's
operator at equal shares, `Γ̄^lo` is a nonnegative subsolution on the component at the charge
`γ_{eff̄}` and `Γ̄^hi` a nonnegative supersolution there at `γ_{eff̲}`. -/
theorem mean_enclosure (hG : G.Productive) (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y) :
    ∀ R ∈ Condensation.component G R₀, ∀ S ∈ Condensation.component G R₀,
      (Condensation.cutGraph G).bracketMatrixLower (Condensation.charge G effLo) G.equalShares x y
          R S ≤ G.diversityBase.mean R S ∧
        G.diversityBase.mean R S ≤
          (Condensation.cutGraph G).bracketMatrix (Condensation.charge G effHi) G.equalShares x y
            R S := by
  intro R hR S hS
  have hS' : S ∈ Condensation.component G R := by rw [Condensation.component_eq_of_mem G hR]; exact
      hS
  have hrows := rows_enclosure G hG R₀ effLo effHi hbelow x y hx hy R hR
  exact ⟨(sum_mul_cutGraph_mult G hS' _).trans_le (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hrows p).1 (Nat.cast_nonneg _)),
    (Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_right (hrows p).2 (Nat.cast_nonneg _)).trans_eq
      (sum_mul_cutGraph_mult G hS' _).symm⟩

/-- **The lower bracket matrix is nonnegative on the component** of `R₀`: at the charge `γ_{eff̲}`
and equal shares on the cut skeleton, read at the pair `(Γ̄^lo, Γ̄^hi)`, its rows at the rules of
the component are nonnegative. Here the intervals `eff̲ ≤ eff_D ≤ eff̄` for the Diversity export
vector strictly below the component have positive lower ends, and `Γ̄^lo` and `Γ̄^hi` are
nonnegative on the component. -/
theorem bracketMatrixLower_nonneg (R₀ : V) (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    {x y : V → ℝ} (hx0 : ∀ S ∈ Condensation.component G R₀, 0 ≤ x S)
    (hy0 : ∀ S ∈ Condensation.component G R₀, 0 ≤ y S) :
    ∀ R ∈ Condensation.component G R₀, ∀ S : V,
      0 ≤ (Condensation.cutGraph G).bracketMatrixLower (Condensation.charge G effLo)
        G.equalShares x y R S := by
  intro R hR S
  refine Finset.sum_nonneg fun p _ => mul_nonneg (div_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · exact mul_nonneg zero_le_one (hx0 R hR)
  · refine mul_nonneg (Nat.cast_nonneg _) (cutGraph_prodCharge_pos G hR hy0 ?_).le
    exact (G.diversityCharge_pos R p).trans_le
      ((diversityCharge_enclosure G R₀ effLo effHi hbelow R hR p).2)

/-! ### The certified exports -/

/-- The mean matrix of the Diversity base is nonnegative. Here `G` is productive. -/
theorem diversityBase_mean_nonneg (hG : G.Productive) (R S : V) :
    0 ≤ G.diversityBase.mean R S :=
  Skeleton.meanMatrix_nonneg G (fun R p =>
    ((G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
      Skeleton.isShareVector_equalShares).2.1 R p).le) R S

/-- The powers of every principal block of the base's mean matrix are summable: the base's rows are
subcritical. Here `G` is productive. -/
theorem summable_pow_blockOn_diversityBase_mean (hG : G.Productive)
    (C : Finset V) (i j : V) :
    Summable fun k => (G.diversityBase.mean.blockOn (C : Set V) ^ k) i j :=
  Matrix.summable_pow_blockOn_of_forall_mem (diversityBase_mean_nonneg G hG) C
    (fun i _ j _ => Matrix.summable_pow_apply_of_spectralRadius_lt_one
      (G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
        Skeleton.isShareVector_equalShares).2.2.1 i j) i j

/-- **The source enclosure.** The ledger source `ln N_walk,D + P_D·g_D` of the Diversity base at
equal shares (walk count, rows and stay gain) lies on the component of `R₀` between
`ln(n/Γ̄^hi) + P̲·g̲` and `ln(n/Γ̄^lo) + P̄·ḡ`, with `P̲`, `P̄` the ends of the row enclosure and
`g̲`, `ḡ` those of the stay-gain enclosure. Here `G` is productive, the intervals
`eff̲ ≤ eff_D ≤ eff̄` for the Diversity export vector strictly below the component have positive
lower ends, and, for the cut skeleton's operator at equal shares, `Γ̄^lo` is a positive subsolution
on the component at the charge `γ_{eff̄}` and `Γ̄^hi` a nonnegative supersolution there at
`γ_{eff̲}`. -/
theorem source_enclosure (hG : G.Productive) (R₀ : V)
    (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y)
    (hxpos : ∀ S ∈ Condensation.component G R₀, 0 < x S) :
    ∀ S ∈ Condensation.component G R₀,
      ledgerSourceEnd G
          ((Condensation.cutGraph G).bracketLower (Condensation.charge G effLo) G.equalShares x y)
          (Condensation.charge G effLo) y x S ≤
        Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
          ∑ q : G.Production S, G.diversityBase.rows S q *
            G.stayGain G.diversityExportVector G.equalShares S q ∧
      Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
          ∑ q : G.Production S, G.diversityBase.rows S q *
            G.stayGain G.diversityExportVector G.equalShares S q ≤
        ledgerSourceEnd G
          ((Condensation.cutGraph G).bracketUpper (Condensation.charge G effHi) G.equalShares x y)
          (Condensation.charge G effHi) x y S := by
  intro S hS
  have hW := (diversityChargedLfp_enclosure G hG R₀ effLo effHi hbelow x y hx hy).2.2 S hS
  have hWpos := diversityBase_solvedCharge_pos G hG S
  have hn : (0 : ℝ) < G.n S := Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero S))
  have hwc := walkCount_enclosure G hG R₀ effLo effHi hbelow x y hx hy hxpos S hS
  have hrows := rows_enclosure G hG R₀ effLo effHi hbelow x y hx hy S hS
  have hgains := stayGain_enclosure G hG R₀ effLo effHi hbelow x y hx hy S hS
  have hrows0 : ∀ q : G.Production S, 0 ≤ G.diversityBase.rows S q := fun q =>
    ((G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
      Skeleton.isShareVector_equalShares).2.1 S q).le
  have hgLo0 : ∀ q : G.Production S,
      0 ≤ stayGainEnd G (Condensation.charge G effLo) x S q := fun q =>
    Real.log_nonneg (le_add_of_nonneg_right (div_nonneg (inSum_nonneg_of_mem G hS hx.1 q)
      ((G.diversityCharge_pos S q).trans_le
        (diversityCharge_enclosure G R₀ effLo effHi hbelow S hS q).2).le))
  have hwpos : 0 < Condensation.walkCount G G.diversityBase.solvedCharge S := div_pos hn
      hWpos
  have hwy : 0 < Condensation.walkCount G y S := div_pos hn (hWpos.trans_le hW.2)
  exact ⟨add_le_add (Real.log_le_log hwy hwc.1) (Finset.sum_le_sum fun q _ =>
      mul_le_mul (hrows q).1 (hgains q).1 (hgLo0 q) (hrows0 q)),
    add_le_add (Real.log_le_log hwpos hwc.2) (Finset.sum_le_sum fun q _ =>
      mul_le_mul (hrows q).2 (hgains q).2 ((hgLo0 q).trans (hgains q).1)
        ((hrows0 q).trans (hrows q).2))⟩

/-! ### The ends for the logarithm of the export vector -/

/-- **The lower end for the logarithm of the Diversity export vector on a set `C` of rules**, read
from a lower and an upper charge `γlo`, `γhi` and a lower and an upper state `x`, `y`: with `b` the
ledger source at the lower ends (the lower bracket row, the walk count at `y`, the stay gain at
`γhi` and `x`), the Neumann solve of the lower bracket matrix on `C` at `max b 0` minus the Neumann
solve of the upper bracket matrix on `C` at `max (−b) 0`. The brackets are those of the cut
skeleton at equal shares. That its exponential bounds the export vector from below on a component is
`DiversityEnclosure.diversityExport_enclosure`, under the hypotheses there, and no part of the
definition. JUNK VALUES: a Neumann series that does not converge is read as `0`; those of
`ledgerSourceEnd`. -/
noncomputable def logExportEndLower (C : Finset V) (γlo γhi : G.ProdFun) (x y : V → ℝ) (R : V) :
    ℝ :=
  let b : V → ℝ := ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketLower γhi G.equalShares x y) γhi y x
  (((Condensation.cutGraph G).bracketMatrixLower γhi G.equalShares x y).blockOn
      (↑C : Set V)).neumannSolve (fun S => max (b S) 0) R -
    (((Condensation.cutGraph G).bracketMatrix γlo G.equalShares x y).blockOn
      (↑C : Set V)).neumannSolve (fun S => max (-b S) 0) R

/-- **The upper end for the logarithm of the Diversity export vector on a set `C` of rules**, read
from a lower and an upper charge `γlo`, `γhi` and a lower and an upper state `x`, `y`: with `b` the
ledger source at the upper ends (the upper bracket row, the walk count at `x`, the stay gain at
`γlo` and `y`), the Neumann solve of the upper bracket matrix on `C` at `max b 0` minus the Neumann
solve of the lower bracket matrix on `C` at `max (−b) 0`. The brackets are those of the cut
skeleton at equal shares. That its exponential bounds the export vector from above on a component is
`DiversityEnclosure.diversityExport_enclosure`, under the hypotheses there, and no part of the
definition. JUNK VALUES: a Neumann series that does not converge is read as `0`; those of
`ledgerSourceEnd`. -/
noncomputable def logExportEndUpper (C : Finset V) (γlo γhi : G.ProdFun) (x y : V → ℝ) (R : V) :
    ℝ :=
  let b : V → ℝ := ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketUpper γlo G.equalShares x y) γlo x y
  (((Condensation.cutGraph G).bracketMatrix γlo G.equalShares x y).blockOn
      (↑C : Set V)).neumannSolve (fun S => max (b S) 0) R -
    (((Condensation.cutGraph G).bracketMatrixLower γhi G.equalShares x y).blockOn
      (↑C : Set V)).neumannSolve (fun S => max (-b S) 0) R

/-! ### The export enclosure -/

/-- **The export enclosure on a component.** With certified intervals for the Diversity export
vector strictly below the component of `R₀` (positive lower ends), a subsolution `Γ̄^lo > 0` of the
component's system at `γ_{eff̄}` and a supersolution `Γ̄^hi` at `γ_{eff̲}`: the rows, the stay
gains, the walk counts and the component's mean matrix lie between the explicit ends read from the
data; and whenever a vector `z > 0` on the component with `M̄ z < z` there is exhibited, the
sign-split interval inverse encloses the Diversity export vector on the component. Here `G` is
productive and `Γ̄^hi` is nonnegative on the component. -/
theorem diversityExport_enclosure (hG : G.Productive) (R₀ : V)
    (effLo effHi : V → ℝ)
    (hbelow : ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo S ∧ effLo S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi S)
    (x y : V → ℝ)
    (hx : (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G effHi)
      G.equalShares (Condensation.component G R₀) x)
    (hy : (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G effLo)
      G.equalShares (Condensation.component G R₀) y)
    (hxpos : ∀ S ∈ Condensation.component G R₀, 0 < x S) :
    let C := Condensation.component G R₀
    let γlo : G.ProdFun := Condensation.charge G effHi
    let γhi : G.ProdFun := Condensation.charge G effLo
    let meanLo : Matrix V V ℝ :=
      (Condensation.cutGraph G).bracketMatrixLower γhi G.equalShares x y
    let meanHi : Matrix V V ℝ := (Condensation.cutGraph G).bracketMatrix γlo G.equalShares x y
    -- the rows
    (∀ R ∈ C, ∀ p : G.Production R,
      (Condensation.cutGraph G).bracketLower γhi G.equalShares x y R p ≤
          G.diversityBase.rows R p ∧
        G.diversityBase.rows R p ≤
          (Condensation.cutGraph G).bracketUpper γlo G.equalShares x y R p) ∧
    -- the stay gains
    (∀ R ∈ C, ∀ p : G.Production R,
      stayGainEnd G γhi x R p ≤ G.stayGain G.diversityExportVector G.equalShares R p ∧
        G.stayGain G.diversityExportVector G.equalShares R p ≤ stayGainEnd G γlo y R p) ∧
    -- the walk counts
    (∀ R ∈ C,
      Condensation.walkCount G y R ≤ Condensation.walkCount G G.diversityBase.solvedCharge R ∧
        Condensation.walkCount G G.diversityBase.solvedCharge R ≤ Condensation.walkCount G x R) ∧
    -- the component's mean matrix
    (∀ R ∈ C, ∀ S ∈ C,
      meanLo R S ≤ G.diversityBase.mean R S ∧ G.diversityBase.mean R S ≤ meanHi R S) ∧
    -- the certified exports
    ((∃ z : V → ℝ, (∀ S ∈ C, 0 < z S) ∧ ∀ R ∈ C, ∑ S ∈ C, meanHi R S * z S < z R) →
      ∀ R ∈ C,
        Real.exp (logExportEndLower G C γlo γhi x y R) ≤ G.diversityExportVector R ∧
          G.diversityExportVector R ≤ Real.exp (logExportEndUpper G C γlo γhi x y R)) := by
  intro C γlo γhi meanLo meanHi
  let srcLo : V → ℝ := ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketLower γhi G.equalShares x y) γhi y x
  let srcHi : V → ℝ := ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketUpper γlo G.equalShares x y) γlo x y
  have hmean := mean_enclosure G hG R₀ effLo effHi hbelow x y hx hy
  refine ⟨rows_enclosure G hG R₀ effLo effHi hbelow x y hx hy,
    stayGain_enclosure G hG R₀ effLo effHi hbelow x y hx hy,
    walkCount_enclosure G hG R₀ effLo effHi hbelow x y hx hy hxpos, hmean, ?_⟩
  rintro ⟨z, hz0, hz⟩ R hR
  have hlo0 : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ meanLo i j := fun i hi j _ =>
    bracketMatrixLower_nonneg G R₀ effLo effHi hbelow hx.1 hy.1 i hi j
  have hhi0 : ∀ i ∈ C, ∀ j ∈ C, 0 ≤ meanHi i j := fun i hi j hj =>
    (diversityBase_mean_nonneg G hG i j).trans (hmean i hi j hj).2
  have hsrc := source_enclosure G hG R₀ effLo effHi hbelow x y hx hy hxpos
  have hint := Matrix.neumannSolve_blockOn_interval (M := G.diversityBase.mean)
    (b := fun S => Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
      ∑ q : G.Production S, G.diversityBase.rows S q * G.stayGain G.diversityExportVector
          G.equalShares S
          q)
    (blo := srcLo) (bhi := srcHi) hlo0 (fun i hi j hj => (hmean i hi j hj).1)
    (fun i hi j hj => (hmean i hi j hj).2) (summable_pow_blockOn_diversityBase_mean G hG C)
    (Matrix.summable_pow_blockOn_of_mulVec_lt hhi0 hz0 hz)
    (fun S hS => (hsrc S hS).1) (fun S hS => (hsrc S hS).2) hR
  rw [← log_diversityExportVector_eq_neumannSolve_component G hG hR] at hint
  have hF := G.diversityExportVector_pos R
  exact ⟨(Real.exp_le_exp.2 hint.1).trans_eq (Real.exp_log hF),
    (Real.exp_log hF).symm.trans_le (Real.exp_le_exp.2 hint.2)⟩

/-! ### Tightening -/

/-- **Both ends of an interval tend to a value**: along the steps, the lower ends `lo k` and the
upper ends `hi k` tend to the same `c`. Neither the order of the ends nor that they enclose `c` is
part of it. -/
def BothEndsTendTo (lo hi : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto lo atTop (𝓝 c) ∧ Tendsto hi atTop (𝓝 c)

/-- **The charge on a component is continuous in the export vector strictly below the component**:
if the export vectors converge at every rule strictly below the component of `R₀` to a positive
export vector, the charges of the productions of the component converge to their charges at that
export vector. -/
theorem tendsto_charge_of_strictlyBelow {R₀ R : V} (hR : R ∈ Condensation.component G R₀)
    {a : ℕ → V → ℝ} {astar : V → ℝ}
    (ha : ∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => a k S) atTop (𝓝 (astar S)))
    (hastar : ∀ S, 0 < astar S) (p : G.Production R) :
    Tendsto (fun k => Condensation.charge G (a k) R p) atTop
      (𝓝 (Condensation.charge G astar R p)) := by
  unfold Condensation.charge Condensation.below
  refine Tendsto.inv₀ (tendsto_finsetProd _ fun S hS => ?_)
    (Condensation.below_pos G astar hastar R p).ne'
  by_cases hm : G.mult R p S = 0
  · simp only [hm, pow_zero]
    exact tendsto_const_nhds
  · have hSR : S ∉ Condensation.component G R₀ := by
      rw [← Condensation.component_eq_of_mem G hR]
      exact (Finset.mem_filter.1 hS).2
    exact (ha S (Condensation.strictlyBelow_of_mult_ne_zero G hR hm hSR)).pow _

/-- The production charge of a production of the cut skeleton at a rule of a component is continuous
in the production's charge and in the state on the component. -/
theorem tendsto_cutGraph_prodCharge {R₀ R : V} (hR : R ∈ Condensation.component G R₀)
    {γ : ℕ → G.ProdFun} {γstar : G.ProdFun} {u : ℕ → V → ℝ} {ustar : V → ℝ} {p : G.Production R}
    (hγ : Tendsto (fun k => γ k R p) atTop (𝓝 (γstar R p)))
    (hu : ∀ S ∈ Condensation.component G R₀, Tendsto (fun k => u k S) atTop (𝓝 (ustar S))) :
    Tendsto (fun k => (Condensation.cutGraph G).prodCharge (γ k) (u k) p) atTop
      (𝓝 ((Condensation.cutGraph G).prodCharge γstar ustar p)) := by
  simp only [Condensation.prodCharge_cut_eq]
  exact hγ.add (tendsto_inSum G hR hu p)

/-- **Squeeze from a vanishing width.** If `lo k ≤ c ≤ hi k` and `hi k - lo k → 0`, then both
ends tend to `c`. -/
theorem _root_.Filter.tendsto_of_le_of_le_of_tendsto_sub_nhds_zero {α : Type*} {l : Filter α}
    {lo hi : α → ℝ} {c : ℝ} (hlo : ∀ k, lo k ≤ c) (hhi : ∀ k, c ≤ hi k)
    (h : Tendsto (fun k => hi k - lo k) l (𝓝 0)) : Tendsto lo l (𝓝 c) ∧ Tendsto hi l (𝓝 c) := by
  have h1 : Tendsto (fun k => c - (hi k - lo k)) l (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub h
  have h2 : Tendsto (fun k => c + (hi k - lo k)) l (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add h
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun k => by linarith [hhi k]) hlo,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 hhi
      (fun k => by linarith [hlo k])⟩

/-- **Tightening at one component.** Along a sequence of steps, let the intervals of the export
vector strictly below the component of `R₀` shrink to the Diversity export vector, and let the
subsolutions `Γ̄^lo_k` (at `γ_{eff̄_k}`) and supersolutions `Γ̄^hi_k` (at `γ_{eff̲_k}`) of the
component's system satisfy `Γ̄^hi_k − Γ̄^lo_k → 0` on the component. Then both ends of every
enclosure — charges, solved charges, rows, stay gains, walk counts, mean-matrix entries and the
exports of the sign-split interval inverse — converge to the base's value, and from some step on the
component's occupancy vector certifies the upper mean matrix. Here `G` is productive, every interval
has a positive lower end, and `Γ̄^lo_k` and `Γ̄^hi_k` are nonnegative on the component. -/
theorem diversityExport_enclosure_tendsto
    (hG : G.Productive) (R₀ : V) (effLo effHi : ℕ → V → ℝ)
    (hbelow : ∀ k S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo k S ∧ effLo k S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi k S)
    (hbelow_tight : ∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => effHi k S - effLo k S) atTop (𝓝 0))
    (x y : ℕ → V → ℝ)
    (hx : ∀ k, (Condensation.cutGraph G).IsSubsolutionOn (Condensation.charge G (effHi k))
      G.equalShares (Condensation.component G R₀) (x k))
    (hy : ∀ k, (Condensation.cutGraph G).IsSupersolutionOn (Condensation.charge G (effLo k))
      G.equalShares (Condensation.component G R₀) (y k))
    (htight : ∀ R ∈ Condensation.component G R₀, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) :
    let C := Condensation.component G R₀
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    let meanLo : ℕ → Matrix V V ℝ := fun k =>
      (Condensation.cutGraph G).bracketMatrixLower (γhi k) G.equalShares (x k) (y k)
    let meanHi : ℕ → Matrix V V ℝ := fun k =>
      (Condensation.cutGraph G).bracketMatrix (γlo k) G.equalShares (x k) (y k)
    -- the charges
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo (fun k => γlo k R p) (fun k => γhi k R p) (G.diversityCharge R p)) ∧
    -- the solved charges
    (∀ R ∈ C,
      BothEndsTendTo (fun k => x k R) (fun k => y k R) (G.diversityBase.solvedCharge R)) ∧
    -- the rows
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo
        (fun k => (Condensation.cutGraph G).bracketLower (γhi k) G.equalShares (x k) (y k) R p)
        (fun k => (Condensation.cutGraph G).bracketUpper (γlo k) G.equalShares (x k) (y k) R p)
        (G.diversityBase.rows R p)) ∧
    -- the stay gains
    (∀ R ∈ C, ∀ p : G.Production R,
      BothEndsTendTo (fun k => stayGainEnd G (γhi k) (x k) R p)
        (fun k => stayGainEnd G (γlo k) (y k) R p)
        (G.stayGain G.diversityExportVector G.equalShares R p)) ∧
    -- the walk counts
    (∀ R ∈ C,
      BothEndsTendTo (fun k => Condensation.walkCount G (y k) R)
        (fun k => Condensation.walkCount G (x k) R)
        (Condensation.walkCount G G.diversityBase.solvedCharge R)) ∧
    -- the component's mean matrix
    (∀ R ∈ C, ∀ S ∈ C,
      BothEndsTendTo (fun k => meanLo k R S) (fun k => meanHi k R S)
        (G.diversityBase.mean R S)) ∧
    -- a certificate from some step on
    (∀ᶠ k in atTop, ∃ z : V → ℝ, (∀ S ∈ C, 0 < z S) ∧
      ∀ R ∈ C, ∑ S ∈ C, meanHi k R S * z S < z R) ∧
    -- the exports
    ∀ R ∈ C,
      BothEndsTendTo
        (fun k => Real.exp (logExportEndLower G C (γlo k) (γhi k) (x k) (y k) R))
        (fun k => Real.exp (logExportEndUpper G C (γlo k) (γhi k) (x k) (y k) R))
        (G.diversityExportVector R) := by
  intro C γlo γhi meanLo meanHi
  let rowLo : ℕ → G.ProdFun := fun k =>
    (Condensation.cutGraph G).bracketLower (γhi k) G.equalShares (x k) (y k)
  let rowHi : ℕ → G.ProdFun := fun k =>
    (Condensation.cutGraph G).bracketUpper (γlo k) G.equalShares (x k) (y k)
  let gainLo : ℕ → G.ProdFun := fun k => stayGainEnd G (γhi k) (x k)
  let gainHi : ℕ → G.ProdFun := fun k => stayGainEnd G (γlo k) (y k)
  let srcLo : ℕ → V → ℝ := fun k => ledgerSourceEnd G (rowLo k) (γhi k) (y k) (x k)
  let srcHi : ℕ → V → ℝ := fun k => ledgerSourceEnd G (rowHi k) (γlo k) (x k) (y k)
  have hWpos := diversityBase_solvedCharge_pos G hG
  have hn : ∀ R, (0 : ℝ) < G.n R := fun R => Nat.cast_pos.2 (Nat.pos_of_ne_zero (G.n_ne_zero R))
  have hW : ∀ k, ∀ R ∈ C,
      x k R ≤ G.diversityBase.solvedCharge R ∧ G.diversityBase.solvedCharge R ≤ y k R :=
    fun k => (diversityChargedLfp_enclosure G hG R₀ (effLo k) (effHi k) (hbelow
        k) (x k) (y k)
      (hx k) (hy k)).2.2
  have hmean : ∀ k, ∀ R ∈ C, ∀ S ∈ C,
      meanLo k R S ≤ G.diversityBase.mean R S ∧ G.diversityBase.mean R S ≤ meanHi k R S :=
    fun k => mean_enclosure G hG R₀ (effLo k) (effHi k) (hbelow k) (x k) (y k) (hx k) (hy k)
  -- the charges
  have hfield : ∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => effLo k S) atTop (𝓝 (G.diversityExportVector S)) ∧
        Tendsto (fun k => effHi k S) atTop (𝓝 (G.diversityExportVector S)) := fun S hS =>
    Filter.tendsto_of_le_of_le_of_tendsto_sub_nhds_zero (fun k => (hbelow k S hS).2.1)
      (fun k => (hbelow k S hS).2.2) (hbelow_tight S hS)
  have hγ : ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun k => γlo k R p) atTop (𝓝 (G.diversityCharge R p)) ∧
        Tendsto (fun k => γhi k R p) atTop (𝓝 (G.diversityCharge R p)) := fun R hR p =>
    ⟨tendsto_charge_of_strictlyBelow G hR (fun S hS => (hfield S hS).2) G.diversityExportVector_pos
        p,
      tendsto_charge_of_strictlyBelow G hR (fun S hS => (hfield S hS).1) G.diversityExportVector_pos
          p⟩
  -- the solved charges
  have hxy : ∀ R ∈ C, Tendsto (fun k => x k R) atTop (𝓝 (G.diversityBase.solvedCharge R)) ∧
      Tendsto (fun k => y k R) atTop (𝓝 (G.diversityBase.solvedCharge R)) := fun R hR =>
    Filter.tendsto_of_le_of_le_of_tendsto_sub_nhds_zero (fun k => (hW k R hR).1)
      (fun k => (hW k R hR).2) (htight R hR)
  -- the rows
  have hrows : ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun k => rowLo k R p) atTop (𝓝 (G.diversityBase.rows R p)) ∧
        Tendsto (fun k => rowHi k R p) atTop (𝓝 (G.diversityBase.rows R p)) := by
    intro R hR p
    have hd : (G.n R : ℝ) *
        (Condensation.cutGraph G).prodCharge G.diversityCharge G.diversityBase.solvedCharge p ≠ 0
            :=
      (mul_pos (hn R) (cutGraph_prodCharge_pos G hR (fun S _ => (hWpos S).le)
        (G.diversityCharge_pos R p))).ne'
    exact ⟨((tendsto_const_nhds (x := (1 : ℝ))).mul (hxy R hR).1).div
        ((tendsto_const_nhds (x := (G.n R : ℝ))).mul
          (tendsto_cutGraph_prodCharge G hR (hγ R hR p).2 fun S hS => (hxy S hS).2)) hd,
      ((tendsto_const_nhds (x := (1 : ℝ))).mul (hxy R hR).2).div
        ((tendsto_const_nhds (x := (G.n R : ℝ))).mul
          (tendsto_cutGraph_prodCharge G hR (hγ R hR p).1 fun S hS => (hxy S hS).1)) hd⟩
  -- the stay gains
  have hgains : ∀ R ∈ C, ∀ p : G.Production R,
      Tendsto (fun k => gainLo k R p) atTop
          (𝓝 (G.stayGain G.diversityExportVector G.equalShares R p)) ∧
        Tendsto (fun k => gainHi k R p) atTop
          (𝓝 (G.stayGain G.diversityExportVector G.equalShares R p)) := by
    intro R hR p
    rw [stayGain_diversityExportVector_eq]
    have hne : 1 + Condensation.inSum G G.diversityBase.solvedCharge R p
        / G.diversityCharge R p ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (div_nonneg
        (inSum_nonneg_of_mem G hR (fun S _ => (hWpos S).le) p)
        (G.diversityCharge_pos R p).le)).ne'
    exact ⟨((tendsto_const_nhds.add ((tendsto_inSum G hR (fun S hS => (hxy S hS).1) p).div
        (hγ R hR p).2 (G.diversityCharge_pos R p).ne')).log hne),
      ((tendsto_const_nhds.add ((tendsto_inSum G hR (fun S hS => (hxy S hS).2) p).div
        (hγ R hR p).1 (G.diversityCharge_pos R p).ne')).log hne)⟩
  -- the walk counts
  have hwalk : ∀ R ∈ C,
      Tendsto (fun k => Condensation.walkCount G (y k) R) atTop
          (𝓝 (Condensation.walkCount G G.diversityBase.solvedCharge R)) ∧
        Tendsto (fun k => Condensation.walkCount G (x k) R) atTop
          (𝓝 (Condensation.walkCount G G.diversityBase.solvedCharge R)) := fun R hR =>
    ⟨(tendsto_const_nhds (x := (G.n R : ℝ))).div (hxy R hR).2 (hWpos R).ne',
      (tendsto_const_nhds (x := (G.n R : ℝ))).div (hxy R hR).1 (hWpos R).ne'⟩
  -- the component's mean matrix
  have hmeanT : ∀ R ∈ C, ∀ S ∈ C,
      Tendsto (fun k => meanLo k R S) atTop (𝓝 (G.diversityBase.mean R S)) ∧
        Tendsto (fun k => meanHi k R S) atTop (𝓝 (G.diversityBase.mean R S)) := by
    intro R hR S hS
    have hS' : S ∈ Condensation.component G R := by
      rw [Condensation.component_eq_of_mem G hR]; exact hS
    exact ⟨(tendsto_finsetSum _ fun p _ => (hrows R hR p).1.mul_const (G.mult R p S : ℝ)).congr
        fun _ => (sum_mul_cutGraph_mult G hS' _).symm,
      (tendsto_finsetSum _ fun p _ => (hrows R hR p).2.mul_const (G.mult R p S : ℝ)).congr
        fun _ => (sum_mul_cutGraph_mult G hS' _).symm⟩
  -- a certificate from some step on: the component's occupancy vector
  have hM0 := diversityBase_mean_nonneg G hG
  have hsub := (G.diversityRows_isProperLaw_and_summable hG G.diversityExportVector_pos
    Skeleton.isShareVector_equalShares).2.2.1
  have hocc := componentOccupancy_eq_one_add_sum hM0 hsub C
  have hz0 : ∀ S, 0 ≤ componentOccupancy G.diversityBase.mean C S := fun S =>
    Matrix.neumannSolve_nonneg (Matrix.blockOn_nonneg_of_nonneg_on fun i _ j _ => hM0 i j)
      (fun _ => zero_le_one) S
  have hzpos : ∀ S ∈ C, 0 < componentOccupancy G.diversityBase.mean C S := fun S hS => by
    rw [hocc S hS]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun T _ => mul_nonneg (hM0 S T) (hz0 T))
  have hcert : ∀ᶠ k in atTop, ∃ z : V → ℝ, (∀ S ∈ C, 0 < z S) ∧
      ∀ R ∈ C, ∑ S ∈ C, meanHi k R S * z S < z R := by
    have hev : ∀ R ∈ C, ∀ᶠ k in atTop, ∑ S ∈ C, meanHi k R S *
        componentOccupancy G.diversityBase.mean C S <
          componentOccupancy G.diversityBase.mean C R := by
      intro R hR
      have ht : Tendsto (fun k => ∑ S ∈ C, meanHi k R S *
          componentOccupancy G.diversityBase.mean C S) atTop
          (𝓝 (∑ S ∈ C, G.diversityBase.mean R S *
            componentOccupancy G.diversityBase.mean C S)) :=
        tendsto_finsetSum _ fun S hS => (hmeanT R hR S hS).2.mul_const _
      have hlt : ∑ S ∈ C, G.diversityBase.mean R S *
          componentOccupancy G.diversityBase.mean C S <
            componentOccupancy G.diversityBase.mean C R := by
        rw [hocc R hR]
        exact lt_one_add _
      exact ht.eventually_lt_const hlt
    filter_upwards [(Filter.eventually_all_finset C).2 hev] with k hk
    exact ⟨_, hzpos, hk⟩
  -- the exports
  have hsumM := summable_pow_blockOn_diversityBase_mean G hG C
  have hlo0 : ∀ k, ∀ i ∈ C, ∀ j ∈ C, 0 ≤ meanLo k i j := fun k i hi j _ =>
    bracketMatrixLower_nonneg G R₀ (effLo k) (effHi k) (hbelow k) (hx k).1 (hy k).1 i hi j
  have hhi0 : ∀ k, ∀ i ∈ C, ∀ j ∈ C, 0 ≤ meanHi k i j := fun k i hi j hj =>
    (hM0 i j).trans (hmean k i hi j hj).2
  have hsumHi : ∀ᶠ k in atTop, ∀ i j,
      Summable fun n => ((meanHi k).blockOn (C : Set V) ^ n) i j := by
    filter_upwards [hcert] with k hk
    obtain ⟨z, hz0', hz⟩ := hk
    exact Matrix.summable_pow_blockOn_of_mulVec_lt (hhi0 k) hz0' hz
  have hsumLo : ∀ᶠ k in atTop, ∀ i j,
      Summable fun n => ((meanLo k).blockOn (C : Set V) ^ n) i j := by
    filter_upwards [hsumHi] with k hk
    exact Matrix.summable_pow_of_le (Matrix.blockOn_nonneg_of_nonneg_on (hlo0 k))
      (Matrix.blockOn_le_blockOn fun i hi j hj =>
        (hmean k i hi j hj).1.trans (hmean k i hi j hj).2) hk
  have hsrcT : ∀ S ∈ C,
      Tendsto (fun k => srcLo k S) atTop
          (𝓝 (Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
            ∑ q : G.Production S, G.diversityBase.rows S q *
              G.stayGain G.diversityExportVector G.equalShares S q)) ∧
        Tendsto (fun k => srcHi k S) atTop
          (𝓝 (Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
            ∑ q : G.Production S, G.diversityBase.rows S q *
              G.stayGain G.diversityExportVector G.equalShares S q)) := by
    intro S hS
    have hwne : Condensation.walkCount G G.diversityBase.solvedCharge S ≠ 0 :=
      (div_pos (hn S) (hWpos S)).ne'
    exact ⟨((hwalk S hS).1.log hwne).add
        (tendsto_finsetSum _ fun q _ => (hrows S hS q).1.mul (hgains S hS q).1),
      ((hwalk S hS).2.log hwne).add
        (tendsto_finsetSum _ fun q _ => (hrows S hS q).2.mul (hgains S hS q).2)⟩
  refine ⟨hγ, hxy, hrows, hgains, hwalk, hmeanT, hcert, fun R hR => ?_⟩
  have hL := (log_diversityExportVector_eq_neumannSolve_component G hG hR).trans
    (Matrix.neumannSolve_eq_sub hsumM
      (fun S => Real.log (Condensation.walkCount G G.diversityBase.solvedCharge S) +
        ∑ q : G.Production S, G.diversityBase.rows S q *
          G.stayGain G.diversityExportVector G.equalShares S q) R)
  have hlim : ∀ {f : ℕ → ℝ}, Tendsto f atTop (𝓝 (Real.log (G.diversityExportVector R))) →
      Tendsto (fun k => Real.exp (f k)) atTop (𝓝 (G.diversityExportVector R)) := by
    intro f hf
    have h := (Real.continuous_exp.tendsto _).comp hf
    rwa [Real.exp_log (G.diversityExportVector_pos R)] at h
  refine And.intro (hlim ?_) (hlim ?_)
  · rw [hL]
    exact (Matrix.tendsto_neumannSolve_blockOn hsumM hsumLo
        (fun i hi j hj => (hmeanT i hi j hj).1)
        (fun S hS => (hsrcT S hS).1.max tendsto_const_nhds) hR).sub
      (Matrix.tendsto_neumannSolve_blockOn hsumM hsumHi
        (fun i hi j hj => (hmeanT i hi j hj).2)
        (fun S hS => (hsrcT S hS).1.neg.max tendsto_const_nhds) hR)
  · rw [hL]
    exact (Matrix.tendsto_neumannSolve_blockOn hsumM hsumHi
        (fun i hi j hj => (hmeanT i hi j hj).2)
        (fun S hS => (hsrcT S hS).2.max tendsto_const_nhds) hR).sub
      (Matrix.tendsto_neumannSolve_blockOn hsumM hsumLo
        (fun i hi j hj => (hmeanT i hi j hj).1)
        (fun S hS => (hsrcT S hS).2.neg.max tendsto_const_nhds) hR)

open PricedGrammars.Condensation in
/-- **The maximum of two subsolutions of a component system is a subsolution.** At positive
unnormalised shares and a charge positive on the productions of the component `C` of `R₀`: if `x`
and `x'` are subsolutions of the cut skeleton's operator on `C`, so is their pointwise maximum. -/
theorem max_subsolution_on {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R₀ : V) {γ m : G.ProdFun}
    (hm : ∀ (R : V) (p : G.Production R), (0 : ℝ) < m R p)
    (hγ : ∀ R ∈ PricedGrammars.Condensation.component G R₀, ∀ (p : G.Production R), (0 : ℝ)
        < γ
        R p)
    (x x' : V → ℝ)
    (hx : (PricedGrammars.Condensation.cutGraph G).IsSubsolutionOn γ m
      (PricedGrammars.Condensation.component G R₀) x)
    (hx' : (PricedGrammars.Condensation.cutGraph G).IsSubsolutionOn γ m
      (PricedGrammars.Condensation.component G R₀) x') :
    (PricedGrammars.Condensation.cutGraph G).IsSubsolutionOn γ m
      (PricedGrammars.Condensation.component G R₀) fun S => max (x S) (x' S) := by
  refine ⟨fun S hS => (hx.1 S hS).trans (le_max_left _ _), fun R hR => ?_⟩
  set z : V → ℝ := fun S => max (x S) (x' S)
  have key : ∀ u : V → ℝ, (∀ S ∈ component G R₀, 0 ≤ u S) → (∀ S ∈ component G R₀, u S ≤ z S) →
      (cutGraph G).chargedPhiAtShares γ m u R ≤ (cutGraph G).chargedPhiAtShares γ m z R := by
    intro u hu hle
    refine Skeleton.chargedPhiAtShares_le_chargedPhiAtShares_of_prodCharge_le_at
      (H := cutGraph G) hm (fun p => ?_) (fun p => ?_)
    · exact cutGraph_prodCharge_pos G hR hu (hγ R hR p)
    · exact cutGraph_prodCharge_le G hR (γ := γ) (γ' := γ) hle le_rfl
  exact max_le ((hx.2 R hR).trans (key x hx.1 fun S _ => le_max_left _ _))
    ((hx'.2 R hR).trans (key x' hx'.1 fun S _ => le_max_right _ _))

open PricedGrammars.Condensation in
/-- **A constant at most the charge on a component is a subsolution of the component system.** On a
skeleton, at a share vector of the cut skeleton and a charge positive on the productions of the
component `C` of `R₀`: every constant `c ≥ 0` with `c ≤ γ` on every production of every rule of `C`
is a subsolution of the cut skeleton's operator on `C`. -/
theorem const_subsolution_on {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R₀ : V) {γ m : G.ProdFun}
    (hm : (PricedGrammars.Condensation.cutGraph G).IsShareVector m)
    (hγ : ∀ R ∈ PricedGrammars.Condensation.component G R₀, ∀ (p : G.Production R), (0 : ℝ)
        < γ
        R p)
    (c : ℝ) (hc : (0 : ℝ) ≤ c)
    (hcγ : ∀ R ∈ PricedGrammars.Condensation.component G R₀, ∀ (p : G.Production R), c ≤ γ
        R p) :
    (PricedGrammars.Condensation.cutGraph G).IsSubsolutionOn γ m
      (PricedGrammars.Condensation.component G R₀) fun _ => c := by
  refine ⟨fun _ _ => hc, fun R hR => ?_⟩
  have hpay : ∀ p : G.Production R, γ R p ≤ (cutGraph G).prodCharge γ (fun _ => c) p := fun p => by
    rw [prodCharge_cut_eq]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) hc)
  rcases hc.eq_or_lt with rfl | hpos
  · exact (Skeleton.chargedPhiAtShares_pos hm.1
      fun p => (hγ R hR p).trans_le (hpay p)).le
  · exact Skeleton.le_chargedPhiAtShares_of_le_prodCharge hm hpos
      fun p => (hcγ R hR p).trans (hpay p)

open PricedGrammars.Condensation in
/-- **The least charge on a component is positive and attained.** On a skeleton, at a
charge positive on the productions of the component `C` of `R₀`, there is a positive constant at
most the charge on every production of every rule of `C` and equal to it at one of them. -/
theorem exists_leastCharge_on {V : Type*} [Fintype V] [DecidableEq V]
    (G : PricedGrammars.Skeleton V) (R₀ : V) {γ : G.ProdFun}
    (hγ : ∀ R ∈ PricedGrammars.Condensation.component G R₀, ∀ (p : G.Production R), (0 : ℝ)
        < γ
        R p) :
    ∃ c, (0 : ℝ) < c ∧ (∀ R ∈ PricedGrammars.Condensation.component G R₀, ∀ (p :
        G.Production
        R), c ≤ γ
    R p) ∧ ∃ R ∈ PricedGrammars.Condensation.component G R₀, ∃ p, γ R p = c := by
  classical
  let s : Finset (Σ R, G.Production R) := Finset.univ.filter fun q => q.1 ∈ component G R₀
  have hne : s.Nonempty := by
    have h0 : 0 < G.n R₀ := Nat.pos_of_ne_zero (G.n_ne_zero R₀)
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp h0
    exact ⟨⟨R₀, p⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_component_self G R₀⟩⟩
  obtain ⟨q, hq, hmin⟩ := s.exists_min_image (fun q => γ q.1 q.2) hne
  have hqC : q.1 ∈ component G R₀ := (Finset.mem_filter.mp hq).2
  refine ⟨γ q.1 q.2, hγ q.1 hqC q.2, fun R hR p => ?_, q.1, hqC, q.2, rfl⟩
  exact hmin ⟨R, p⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)

end DiversityEnclosure

end PricedGrammars
