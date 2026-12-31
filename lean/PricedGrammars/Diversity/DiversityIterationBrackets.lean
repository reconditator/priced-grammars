/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.Diversity.DiversityComponentEnclosure
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveBracket
import PricedGrammars.Classical.NonnegMatrix.NeumannBlockComparison
import PricedGrammars.Diversity.DiversityPricingTheory
import PricedGrammars.Diversity.DiversityTicket
import PricedGrammars.Pricing.ChargeRescale
import PricedGrammars.Pricing.ChargedLocality
import PricedGrammars.Pricing.ZeroChargeChart

/-!
# Tightening brackets by iterating the cut operator, and composing the component enclosures into the
  whole Diversity base

The Diversity base is enclosed component by component, bottom-up over the components of a productive
skeleton, from interval ends `eff̲ ≤ eff_D ≤ eff̄` for the Diversity export vector and
a bracket `(Γ̄^lo, Γ̄^hi)` — a subsolution and a supersolution of the cut operator at equal shares,
at the charges read from the ends. The enclosure on one component and its tightening along a
sequence of steps are in `DiversityComponentEnclosure`. This module does two things: it composes the
component enclosures over all components, taking the ends and brackets as characterised by their
equations; and it shows that such ends and brackets exist, produced by a synchronous iteration, and
that they tighten.

**Composition.** At every step `k` one nonnegative state `Γ̄^lo_k` carries a subsolution and one
nonnegative state `Γ̄^hi_k` a supersolution of every component's system (the cut operator at a rule
reads the state on its component only), each at the charge read from the interval ends of the same
step. The ends `eff̲_k`, `eff̄_k` of every rule are the exponentials of the sign-split Neumann
enclosure on the rule's component, read from the ends strictly below and from the step-`k` bracket.
If `Γ̄^hi_k − Γ̄^lo_k → 0` at every rule, then every enclosure shrinks to its point, the upper mean
matrix of every component is certified from some step on, and from some step on the ends enclose the
Diversity export vector at every rule.

1. **One component, with data valid from some step on.** Re-indexing every sequence from a common
   threshold turns the data into data valid at every step, where the one-class tightening step
   applies; convergence and eventual facts are read back on the original index.
2. **The enclosure on the component.** From some step on the subsolution is positive on the
   component (it converges to the base's solved charges, which are positive) and the component's
   upper mean matrix is certified, so the one-class export enclosure holds at every such step.
3. **Bottom-up.** By induction over the rules strictly below, the conclusions at the components
   below (convergence of both ends and their eventual enclosure) are the data of the component
   above.

**Iteration brackets.** At step `k` the brackets are `k` synchronous iterations of the cut operator
— from `0` at the lower charge `γ_{eff̄_k}` and from the structural bound at the upper charge
`γ_{eff̲_k}` — and the ends are the exponentials of the sign-split Neumann enclosure on each
rule's component, read from these iterates.

1. **The equations are triangular.** The cut operator at a rule reads the state and the charge
   only on the rule's component, so do its iterates and the structural bound of the cut skeleton;
   the charge on a component reads the ends only strictly below the component; the bracket rows,
   matrices, walk counts and sources on a component read the bracket only on the component. So
   the end map at a rule reads the ends only strictly below it, and a fixed point exists by
   recursion down the condensation.
2. **The iterates converge on a component.** If the charges of a component converge to a positive
   limit, then from some step on they lie within a factor `1 ± ε` of it; the iterates are monotone
   in the charge and the start and scale with the charge, and at the limit charge both iterates
   converge to the fixed point. So both iterates converge to it.
3. **Bottom-up.** If the ends strictly below a component converge to the Diversity export vector,
   the component's charges converge to the Diversity charge, so both iterates converge on the
   component to the base's solved charges, and the one-class tightening step gives convergence and
   eventual enclosure of the ends on the component.

## Main definitions

* `DiversityIterationBrackets.iterateLower`, `DiversityIterationBrackets.iterateUpper` — the lower
  and upper iterates at a step.
* `DiversityIterationBrackets.srcLower`, `DiversityIterationBrackets.srcUpper`,
  `DiversityIterationBrackets.logEndLower`, `DiversityIterationBrackets.logEndUpper` — the
  sign-split sources and the logarithms of the ends on a component.
* `DiversityIterationBrackets.endMap` — the end map at a step, whose fixed point gives the ends.

## Main results

Composition (productive; brackets and ends given by their equations):

* `DiversityEnclosure.diversityExport_enclosure_tendsto_of_eventually` — tightening at one component
  when the intervals below and the brackets are valid from some step on, with the eventual
  enclosure of the Diversity export vector on the component.
* `DiversityEnclosure.ends_tendsto_and_eventually_enclose` — the induction over the components: if
  the bracket closes on a component whenever the ends strictly below it converge to the Diversity
  export vector, the ends converge to it at every rule and enclose it from some step on.
* `DiversityEnclosure.diversityBase_enclosure_tendsto` — the composition over all components: if the
  brackets close at every rule, every enclosure of the whole base converges to the base's value,
  certificates exist at every component from some step on, and the composed ends enclose the
  Diversity export vector at every rule from some step on.

Iteration brackets (productive):

* `DiversityIterationBrackets.diversity_iterationBrackets` — the ends and iteration brackets exist,
  satisfy the equations and the bracket conditions of the composition theorem, and tighten at every
  rule.
* `DiversityIterationBrackets.tendsto_iterates_on_component` — the iterates at converging charges
  converge on a component.
* `DiversityIterationBrackets.exists_eq_of_strictlyBelow` — a map reading each rule only strictly
  below it has a fixed point.
* `DiversityIterationBrackets.iterate_chargedPhiAtShares_le_of_le`,
  `DiversityIterationBrackets.structuralBound_le_of_le_closed` — the iterates, at positive charges
  and positive unnormalised shares, and the structural bound, at nonnegative shares, are monotone in
  the charge (on a closed set, for the bound).

## Modeling decisions

* **The composition reads the ends by their equations.** In the composition theorem the ends are
  characterised, not constructed: at every step and every rule they are the exponentials of the
  sign-split formula on the rule's component. The iteration part then constructs them: at every step
  they are a fixed point of the end map, obtained by well-founded recursion on the relation
  "strictly below".
* **The formula is used at every step**, also before its component is certified; its value there is
  not claimed to enclose anything. Positivity of the subsolution is not assumed either: it holds
  from some step on.
* **The iteration is synchronous** (every rule updated each time), and the number of iterations is
  the step index; the lower iteration starts at `0`, the upper at the structural bound of the cut
  skeleton at the upper charge.
* **Everything is in pricing coordinates**: charges read from ends, solved charges, and the
  rows they produce; no row of numbers is edited.

## Scope

Convergence is qualitative: no rate, no bound on the widths of the enclosures or on the step from
which the enclosure is certified. The certificate and the enclosure hold from some step on,
uniformly over the finitely many components and rules; the sub- and supersolution properties of the
iterates hold at every step. The ends at a step are a fixed point of the end map, which the
recursion down the condensation computes exactly; nothing here concerns floating-point evaluation.

## Tags

Diversity base, synchronous iteration, subsolution, supersolution, bracket, interval enclosure,
condensation, bottom-up composition, certificate
-/

@[expose] public section
section EnclosureComposition

open Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace DiversityIterationBrackets

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The sign-split log ends read from a bracket -/

/-- **The lower ledger source** at a rule, read from a bracket `(x, y)` and the upper charge
`γhi`: `ln N_walk(y) + Σ_q P̲_q · ln(1 + inSum_x(q)/γhi(q))`, `P̲` the lower bracket row of the cut
skeleton at equal shares. JUNK VALUES: `ln N_walk(y)` is `0` where `y S = 0`; a quotient by
`γhi(q) = 0` is `0`. It is `DiversityEnclosure.ledgerSourceEnd` at the lower bracket row, the charge
`γhi` and the states `y` and `x`. -/
noncomputable def srcLower (γhi : G.ProdFun) (x y : V → ℝ) (S : V) : ℝ :=
  DiversityEnclosure.ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketLower γhi G.equalShares x y) γhi y x S

/-- **The upper ledger source** at a rule, read from a bracket `(x, y)` and the lower charge
`γlo`: `ln N_walk(x) + Σ_q P̄_q · ln(1 + inSum_y(q)/γlo(q))`, `P̄` the upper bracket row of the cut
skeleton at equal shares. JUNK VALUES: `ln N_walk(x)` is `0` where `x S = 0`; a quotient by
`γlo(q) = 0` is `0`. It is `DiversityEnclosure.ledgerSourceEnd` at the upper bracket row, the charge
`γlo` and the states `x` and `y`. -/
noncomputable def srcUpper (γlo : G.ProdFun) (x y : V → ℝ) (S : V) : ℝ :=
  DiversityEnclosure.ledgerSourceEnd G
    ((Condensation.cutGraph G).bracketUpper γlo G.equalShares x y) γlo x y S

/-- **The lower log end** at `R`: the sign-split Neumann enclosure on the component of `R`, the
positive part of the lower source through the lower bracket block and its negative part through the
upper bracket block. Both blocks are read from the bracket `(x, y)` on the cut skeleton at equal
shares, the lower at the charge `γhi` and the upper at the charge `γlo`. JUNK VALUE: a Neumann
series that does not converge is read as `0`. It is `DiversityEnclosure.logExportEndLower` on the
component of `R`. -/
noncomputable def logEndLower (γlo γhi : G.ProdFun) (x y : V → ℝ) (R : V) : ℝ :=
  DiversityEnclosure.logExportEndLower G (Condensation.component G R) γlo γhi x y R

/-- **The upper log end** at `R`: the sign-split Neumann enclosure on the component of `R`, the
positive part of the upper source through the upper bracket block and its negative part through the
lower bracket block. Both blocks are read from the bracket `(x, y)` on the cut skeleton at equal
shares, the lower at the charge `γhi` and the upper at the charge `γlo`. JUNK VALUE: a Neumann
series that does not converge is read as `0`. It is `DiversityEnclosure.logExportEndUpper` on the
component of `R`. -/
noncomputable def logEndUpper (γlo γhi : G.ProdFun) (x y : V → ℝ) (R : V) : ℝ :=
  DiversityEnclosure.logExportEndUpper G (Condensation.component G R) γlo γhi x y R

end DiversityIterationBrackets

namespace DiversityEnclosure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **Tightening at one component, from some step on.** As `diversityExport_enclosure_tendsto`, but
the intervals of the Diversity export vector strictly below the component of `R₀` and the sub- and
supersolutions on the component are required only from some step on. Then both ends of every
enclosure converge to the base's value, the component's upper mean matrix is certified from some
step on, and from some step on the sign-split interval inverse encloses the Diversity export vector
on the component. Here `G` is productive and, strictly below the component of `R₀`, the lower and
upper ends `effLo k` and `effHi k` are positive and enclose the Diversity export vector from some
step on, with widths tending to zero. On the component, from some step on, `x_k` is a nonnegative
subsolution of the cut operator at equal shares and the charge of `effHi k`, and `y_k` is a
nonnegative supersolution at the charge of `effLo k`, with `y_k − x_k → 0`. -/
theorem diversityExport_enclosure_tendsto_of_eventually
    (hG : G.Productive) (R₀ : V) (effLo effHi : ℕ → V → ℝ)
    (hbelow : ∀ᶠ k in atTop, ∀ S, Condensation.StrictlyBelow G S R₀ →
      0 < effLo k S ∧ effLo k S ≤ G.diversityExportVector S ∧ G.diversityExportVector S ≤ effHi k S)
    (hbelow_tight : ∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => effHi k S - effLo k S) atTop (𝓝 0))
    (x y : ℕ → V → ℝ)
    (hx : ∀ᶠ k in atTop, (Condensation.cutGraph G).IsSubsolutionOn
      (Condensation.charge G (effHi k)) G.equalShares (Condensation.component G R₀) (x k))
    (hy : ∀ᶠ k in atTop, (Condensation.cutGraph G).IsSupersolutionOn
      (Condensation.charge G (effLo k)) G.equalShares (Condensation.component G R₀) (y k))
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
    -- the enclosure of the Diversity export vector on the component from some step on
    (∀ᶠ k in atTop, ∀ R ∈ C,
      Real.exp (logExportEndLower G C (γlo k) (γhi k) (x k) (y k) R) ≤ G.diversityExportVector R ∧
        G.diversityExportVector R ≤
          Real.exp (logExportEndUpper G C (γlo k) (γhi k) (x k) (y k) R)) ∧
    -- the exports
    ∀ R ∈ C,
      BothEndsTendTo
        (fun k => Real.exp (logExportEndLower G C (γlo k) (γhi k) (x k) (y k) R))
        (fun k => Real.exp (logExportEndUpper G C (γlo k) (γhi k) (x k) (y k) R))
        (G.diversityExportVector R) := by
  intro C γlo γhi meanLo meanHi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hbelow.and (hx.and hy))
  have hN' := fun k => hN (k + N) (Nat.le_add_left N k)
  obtain ⟨hγ, hxy, hrows, hgains, hwalk, hmean, hcert, hexp⟩ :=
    diversityExport_enclosure_tendsto G hG R₀ (fun k => effLo (k + N))
      (fun k => effHi (k + N)) (fun k => (hN' k).1)
      (fun S hS => (tendsto_add_atTop_iff_nat N).2 (hbelow_tight S hS))
      (fun k => x (k + N)) (fun k => y (k + N)) (fun k => (hN' k).2.1) (fun k => (hN' k).2.2)
      (fun R hR => (tendsto_add_atTop_iff_nat N).2 (htight R hR))
  have unshift : ∀ {f : ℕ → ℝ} {c : ℝ}, Tendsto (fun k => f (k + N)) atTop (𝓝 c) →
      Tendsto f atTop (𝓝 c) := (tendsto_add_atTop_iff_nat N).1
  have unshiftEv : ∀ {P : ℕ → Prop}, (∀ᶠ k in atTop, P (k + N)) → ∀ᶠ k in atTop, P k := by
    intro P h
    rw [← map_add_atTop_eq_nat N]
    exact h
  have hWpos := diversityBase_solvedCharge_pos G hG
  have hpos : ∀ᶠ k in atTop, ∀ S ∈ C, 0 < x (k + N) S :=
    (eventually_all_finset C).2 fun S hS => (hxy S hS).1.eventually_const_lt (hWpos S)
  refine ⟨fun R hR p => ⟨unshift (hγ R hR p).1, unshift (hγ R hR p).2⟩,
    fun R hR => ⟨unshift (hxy R hR).1, unshift (hxy R hR).2⟩,
    fun R hR p => ⟨unshift (hrows R hR p).1, unshift (hrows R hR p).2⟩,
    fun R hR p => ⟨unshift (hgains R hR p).1, unshift (hgains R hR p).2⟩,
    fun R hR => ⟨unshift (hwalk R hR).1, unshift (hwalk R hR).2⟩,
    fun R hR S hS => ⟨unshift (hmean R hR S hS).1, unshift (hmean R hR S hS).2⟩,
    unshiftEv hcert, unshiftEv ?_, fun R hR => ⟨unshift (hexp R hR).1, unshift (hexp R hR).2⟩⟩
  filter_upwards [hpos, hcert] with k hk hz
  exact (diversityExport_enclosure G hG R₀ (effLo (k + N)) (effHi (k + N)) (hN' k).1
    (x (k + N)) (y (k + N)) (hN' k).2.1 (hN' k).2.2 hk).2.2.2.2 hz

/-- **The ends converge bottom-up and enclose from some step on.** At every step `k` let the ends
`eff̲_k`, `eff̄_k` at every rule be the exponentials of the sign-split log ends read from a bracket
`(Γ̄^lo_k, Γ̄^hi_k)`, a subsolution at `γ_{eff̄_k}` and a supersolution at `γ_{eff̲_k}` of the cut
operator at equal shares. If the bracket closes on a component whenever the ends strictly below that
component converge to the Diversity export vector, then at every rule both ends converge to the
Diversity export vector, and from some step on they enclose it. Here `G` is productive and `Γ̄^lo_k`
and `Γ̄^hi_k` are nonnegative. -/
theorem ends_tendsto_and_eventually_enclose (hG : G.Productive) (effLo effHi x y : ℕ → V → ℝ)
    (hends : ∀ k R,
      effLo k R = Real.exp (DiversityIterationBrackets.logEndLower G
        (Condensation.charge G (effHi k))
        (Condensation.charge G (effLo k)) (x k) (y k) R) ∧
      effHi k R = Real.exp (DiversityIterationBrackets.logEndUpper G
        (Condensation.charge G (effHi k))
        (Condensation.charge G (effLo k)) (x k) (y k) R))
    (hx : ∀ k, (Condensation.cutGraph G).IsSubsolution
      (Condensation.charge G (effHi k)) G.equalShares (x k))
    (hy : ∀ k, (Condensation.cutGraph G).IsSupersolution
      (Condensation.charge G (effLo k)) G.equalShares (y k))
    (htight : ∀ R₀, (∀ S, Condensation.StrictlyBelow G S R₀ →
        Tendsto (fun k => effLo k S) atTop (𝓝 (G.diversityExportVector S)) ∧
          Tendsto (fun k => effHi k S) atTop (𝓝 (G.diversityExportVector S))) →
      ∀ R ∈ Condensation.component G R₀, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) :
    ∀ R, Tendsto (fun k => effLo k R) atTop (𝓝 (G.diversityExportVector R)) ∧
      Tendsto (fun k => effHi k R) atTop (𝓝 (G.diversityExportVector R)) ∧
      ∀ᶠ k in atTop, effLo k R ≤ G.diversityExportVector R ∧
        G.diversityExportVector R ≤ effHi k R := by
  refine Condensation.strictlyBelow_induction G fun R₀ IH => ?_
  obtain ⟨-, -, -, -, -, -, -, henc, hexp⟩ :=
    diversityExport_enclosure_tendsto_of_eventually G hG R₀ effLo effHi
      (eventually_all.2 fun S => eventually_imp_distrib_left.2 fun hS =>
        (IH S hS).2.2.mono fun k hk => ⟨(hends k S).1 ▸ Real.exp_pos _, hk⟩)
      (fun S hS => by simpa using (IH S hS).2.1.sub (IH S hS).1)
      x y (Eventually.of_forall fun k => (hx k).isSubsolutionOn)
      (Eventually.of_forall fun k => (hy k).isSupersolutionOn)
      (htight R₀ fun S hS => ⟨(IH S hS).1, (IH S hS).2.1⟩)
  have hR₀ := Condensation.mem_component_self G R₀
  refine ⟨(hexp R₀ hR₀).1.congr fun k => (hends k R₀).1.symm,
    (hexp R₀ hR₀).2.congr fun k => (hends k R₀).2.symm, ?_⟩
  filter_upwards [henc] with k hk
  rw [(hends k R₀).1, (hends k R₀).2]
  exact hk R₀ hR₀

/-- **Tightening composed bottom-up over the components.** At every step `k` let `Γ̄^lo_k` be a
subsolution at `γ_{eff̄_k}` and `Γ̄^hi_k` a supersolution at `γ_{eff̲_k}` of every component's
system of the cut skeleton at equal shares, and let the interval ends `eff̲_k`, `eff̄_k` at every
rule be the exponentials of the sign-split Neumann enclosure on the rule's component, read from the
ends at step `k` and the step-`k` bracket. If `Γ̄^hi_k − Γ̄^lo_k → 0` at every rule, then both ends
of every enclosure — charges, solved charges, rows, stay gains, walk counts, the mean matrix of
every component and the Diversity export vector at every rule — converge to the base's value; from
some step on the upper mean matrix of every component is certified by a strictly contracted positive
vector; and from some step on `eff̲_k ≤ eff_D ≤ eff̄_k` at every rule. Here `G` is productive and
the brackets `Γ̄^lo_k` and `Γ̄^hi_k` are nonnegative. -/
theorem diversityBase_enclosure_tendsto (hG : G.Productive)
    (effLo effHi x y : ℕ → V → ℝ) :
    let Gc := Condensation.cutGraph G
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    let meanLo : ℕ → Matrix V V ℝ := fun k =>
      Gc.bracketMatrixLower (γhi k) G.equalShares (x k) (y k)
    let meanHi : ℕ → Matrix V V ℝ := fun k => Gc.bracketMatrix (γlo k) G.equalShares (x k) (y k)
    -- the ends at every rule are those read on its component
    (∀ k R,
      effLo k R = Real.exp
        (DiversityIterationBrackets.logEndLower G (γlo k) (γhi k) (x k) (y k) R) ∧
      effHi k R = Real.exp
        (DiversityIterationBrackets.logEndUpper G (γlo k) (γhi k) (x k) (y k) R)) →
    -- the lower bracket is a subsolution
    (∀ k, Gc.IsSubsolution (γlo k) G.equalShares (x k)) →
    -- the upper bracket is a supersolution
    (∀ k, Gc.IsSupersolution (γhi k) G.equalShares (y k)) →
    -- the component solves tighten
    (∀ R, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) →
    -- the charges
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => γlo k R p) (fun k => γhi k R p) (G.diversityCharge R p)) ∧
    -- the solved charges
    (∀ R, BothEndsTendTo (fun k => x k R) (fun k => y k R) (G.diversityBase.solvedCharge R)) ∧
    -- the rows
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => Gc.bracketLower (γhi k) G.equalShares (x k) (y k) R p)
        (fun k => Gc.bracketUpper (γlo k) G.equalShares (x k) (y k) R p)
        (G.diversityBase.rows R p)) ∧
    -- the stay gains
    (∀ R (p : G.Production R),
      BothEndsTendTo (fun k => stayGainEnd G (γhi k) (x k) R p)
        (fun k => stayGainEnd G (γlo k) (y k) R p)
        (G.stayGain G.diversityExportVector G.equalShares R p)) ∧
    -- the walk counts
    (∀ R,
      BothEndsTendTo (fun k => Condensation.walkCount G (y k) R)
        (fun k => Condensation.walkCount G (x k) R)
        (Condensation.walkCount G G.diversityBase.solvedCharge R)) ∧
    -- the mean matrix of every component
    (∀ R, ∀ S ∈ Condensation.component G R,
      BothEndsTendTo (fun k => meanLo k R S) (fun k => meanHi k R S)
        (G.diversityBase.mean R S)) ∧
    -- a certificate at every component from some step on
    (∀ᶠ k in atTop, ∀ R₀, ∃ z : V → ℝ, (∀ S ∈ Condensation.component G R₀, 0 < z S) ∧
      ∀ R ∈ Condensation.component G R₀,
        ∑ S ∈ Condensation.component G R₀, meanHi k R S * z S < z R) ∧
    -- the ends enclose the Diversity export vector from some step on
    (∀ᶠ k in atTop, ∀ R,
      effLo k R ≤ G.diversityExportVector R ∧ G.diversityExportVector R ≤ effHi k R) ∧
    -- the exports of every rule
    ∀ R, BothEndsTendTo (fun k => effLo k R) (fun k => effHi k R) (G.diversityExportVector R) := by
  intro Gc γlo γhi meanLo meanHi hcomp hx hy htight
  -- the ends converge to the Diversity export vector and enclose it from some step on
  have key := ends_tendsto_and_eventually_enclose G hG effLo effHi x y hcomp hx hy
    fun _ _ R _ => htight R
  -- so the step at one component applies at every component
  have all := fun R₀ : V => diversityExport_enclosure_tendsto_of_eventually G hG R₀ effLo effHi
    ((eventually_all.2 fun S => (key S).2.2).mono fun k hk S _ =>
      ⟨(hcomp k S).1 ▸ Real.exp_pos _, hk S⟩)
    (fun S _ => by simpa using (key S).2.1.sub (key S).1)
    x y (Eventually.of_forall fun k => (hx k).isSubsolutionOn)
    (Eventually.of_forall fun k => (hy k).isSupersolutionOn)
    fun R _ => htight R
  refine ⟨fun R p => ?_, fun R => ?_, fun R p => ?_, fun R p => ?_, fun R => ?_,
    fun R S hS => ?_, eventually_all.2 fun R₀ => ?_, eventually_all.2 fun R => (key R).2.2,
    fun R => ⟨(key R).1, (key R).2.1⟩⟩
  · obtain ⟨h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R) p
  · obtain ⟨-, h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R)
  · obtain ⟨-, -, h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R) p
  · obtain ⟨-, -, -, h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R) p
  · obtain ⟨-, -, -, -, h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R)
  · obtain ⟨-, -, -, -, -, h, -⟩ := all R
    exact h R (Condensation.mem_component_self G R) S hS
  · obtain ⟨-, -, -, -, -, -, h, -⟩ := all R₀
    exact h

end DiversityEnclosure

end PricedGrammars

end EnclosureComposition

section IterationBracketsExist

open Filter Topology
open scoped BigOperators Matrix

namespace PricedGrammars

namespace DiversityIterationBrackets

section General

variable {V : Type*} [Fintype V] {H : Skeleton V}

/-- **The charged operator reads the charge and the state only on a closed set.** If `D` contains
every reference of every production of its rules, charges agreeing on the productions of `D`
and states agreeing on `D` give the same operator at every rule of `D`. -/
theorem chargedPhiAtShares_congr_closed {D : V → Prop}
    (hD : ∀ R, D R → ∀ (p : H.Production R) S, H.mult R p S ≠ 0 → D S)
    {γ γ' m : H.ProdFun} (hγ : ∀ R, D R → ∀ p, γ R p = γ' R p) {x x' : V → ℝ}
    (hx : ∀ S, D S → x S = x' S) {R : V} (hR : D R) :
    H.chargedPhiAtShares γ m x R = H.chargedPhiAtShares γ' m x' R := by
  rw [Skeleton.chargedPhiAtShares_congr_on (D := D) (m' := m) (fun _ => rfl)
    (fun p _ S hS => hD R hR p S hS) hx]
  unfold Skeleton.chargedPhiAtShares Skeleton.prodCharge
  simp only [hγ R hR]

/-- **The iterates of the charged operator read the charge and the start only on a closed set.**
Here a set of rules is closed when it contains every reference of its rules' productions. -/
theorem iterate_chargedPhiAtShares_congr_closed {D : V → Prop}
    (hD : ∀ R, D R → ∀ (p : H.Production R) S, H.mult R p S ≠ 0 → D S)
    {γ γ' m : H.ProdFun} (hγ : ∀ R, D R → ∀ p, γ R p = γ' R p) {x x' : V → ℝ}
    (hx : ∀ S, D S → x S = x' S) (k : ℕ) :
    ∀ R, D R → (H.chargedPhiAtShares γ m)^[k] x R = (H.chargedPhiAtShares γ' m)^[k] x' R := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    intro R hR
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact chargedPhiAtShares_congr_closed hD hγ ih hR

/-- **The structural bound is monotone in the charge on a closed set.** On a productive skeleton,
at nonnegative unnormalised shares, raising the charge on the productions of a set `D` containing
every reference of its rules' productions raises the structural bound at every rule of `D`. -/
theorem structuralBound_le_of_le_closed (hH : H.Productive) {D : V → Prop}
    (hD : ∀ R, D R → ∀ (p : H.Production R) S, H.mult R p S ≠ 0 → D S)
    {γ γ' m : H.ProdFun} (hm : ∀ R p, 0 ≤ m R p) (hγ : ∀ R, D R → ∀ p, γ R p ≤ γ' R p) :
    ∀ R, D R → H.structuralBound γ m R ≤ H.structuralBound γ' m R := by
  suffices h : ∀ n R, H.depth R = n → D R →
      H.structuralBound γ m R ≤ H.structuralBound γ' m R from fun R => h _ R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R hn hR
    rw [H.structuralBound_recursion _ _ hH, H.structuralBound_recursion _ _ hH]
    refine mul_le_mul_of_nonneg_left (add_le_add (hγ R hR _) (Finset.sum_le_sum fun S _ => ?_))
      (div_nonneg (Nat.cast_nonneg _) (hm _ _))
    by_cases hS : H.mult R (H.witnessProduction hH R) S = 0
    · simp [hS]
    · exact mul_le_mul_of_nonneg_left
        (ih _ (hn ▸ H.witnessProduction_spec hH S hS) S rfl (hD R hR _ S hS)) (Nat.cast_nonneg
            _)

/-- **The structural bound reads the charge only on a closed set.** Here `H` is productive, `m` is
nonnegative and the charges `γ` and `γ'` agree at every rule of the closed set, which contains every
reference of its rules' productions. -/
theorem structuralBound_congr_closed (hH : H.Productive) {D : V → Prop}
    (hD : ∀ R, D R → ∀ (p : H.Production R) S, H.mult R p S ≠ 0 → D S)
    {γ γ' m : H.ProdFun} (hm : ∀ R p, 0 ≤ m R p) (hγ : ∀ R, D R → ∀ p, γ R p = γ' R p) :
    ∀ R, D R → H.structuralBound γ m R = H.structuralBound γ' m R := fun R hR =>
  le_antisymm (structuralBound_le_of_le_closed hH hD hm (fun R hR p => (hγ R hR p).le) R hR)
    (structuralBound_le_of_le_closed hH hD hm (fun R hR p => (hγ R hR p).ge) R hR)

/-- **The iterates of the charged operator are monotone in the charge and in the start.** At a
positive charge `γ ≤ γ'`, positive unnormalised shares and nonnegative starts `x ≤ x'`, every
iterate is nonnegative and `Φ_{γ,m}^[k](x) ≤ Φ_{γ',m}^[k](x')`. -/
theorem iterate_chargedPhiAtShares_le_of_le {γ γ' m : H.ProdFun} (hγ0 : ∀ R p, 0 < γ R p)
    (hγ : ∀ R p, γ R p ≤ γ' R p) (hm : ∀ R p, 0 < m R p) {x x' : V → ℝ}
    (hx0 : ∀ S, 0 ≤ x S) (hx : ∀ S, x S ≤ x' S) (k : ℕ) :
    (∀ S, 0 ≤ (H.chargedPhiAtShares γ m)^[k] x S) ∧
      ∀ S, (H.chargedPhiAtShares γ m)^[k] x S ≤ (H.chargedPhiAtShares γ' m)^[k] x' S := by
  induction k with
  | zero => exact ⟨hx0, hx⟩
  | succ k ih =>
    obtain ⟨h0, hle⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hγ'0 : ∀ R p, 0 < γ' R p := fun R p => (hγ0 R p).trans_le (hγ R p)
    refine ⟨Skeleton.chargedPhiAtShares_nonneg (fun R p => (hm R p).le) (fun R p =>
        (hγ0 R p).le)
      h0, fun S => ?_⟩
    exact (Skeleton.chargedPhiAtShares_mono_charge hm hγ
      (fun R p => ZeroCharge.prodCharge_pos_of_charge_pos h0 (hγ0 R p)) S).trans
      (Skeleton.chargedPhiAtShares_mono hm hle (fun R p =>
          ZeroCharge.prodCharge_pos_of_charge_pos h0 (hγ'0 R p)) S)

/-- **Scaling the charge and the start scales every iterate**:
`Φ_{aγ,m}^[k](a·x) = a·Φ_{γ,m}^[k](x)`. -/
theorem iterate_chargedPhiAtShares_smul_smul (γ m : H.ProdFun) (a : ℝ) (x : V → ℝ) (k : ℕ) :
    (H.chargedPhiAtShares (a • γ) m)^[k] (a • x) = a • (H.chargedPhiAtShares γ m)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Skeleton.chargedPhiAtShares_smul_smul, ih]

/-- **A squeeze by relative margins.** If for every `ε ∈ (0, 1)` eventually
`(1 − ε)·a_k ≤ s_k ≤ (1 + ε)·b_k`, and `a_k, b_k → L`, then `s_k → L`. -/
theorem tendsto_of_eventually_one_sub_mul_le {s a b : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 L))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ k in atTop, (1 - ε) * a k ≤ s k ∧ s k ≤ (1 + ε) * b k) :
    Tendsto s atTop (𝓝 L) := by
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · have hc : Tendsto (fun ε : ℝ => (1 - ε) * L) (𝓝[>] 0) (𝓝 L) := by
      have := ((continuous_const.sub continuous_id).mul continuous_const).tendsto (0 : ℝ)
        (f := fun ε : ℝ => (1 - ε) * L)
      simp only [sub_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεl, hε0, hε1⟩ := ((hc.eventually (lt_mem_nhds hl)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [(ha.const_mul (1 - ε)).eventually (lt_mem_nhds hεl), h ε hε0 hε1]
      with k h1 h2
    exact h1.trans_le h2.1
  · have hc : Tendsto (fun ε : ℝ => (1 + ε) * L) (𝓝[>] 0) (𝓝 L) := by
      have := ((continuous_const.add continuous_id).mul continuous_const).tendsto (0 : ℝ)
        (f := fun ε : ℝ => (1 + ε) * L)
      simp only [add_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hεu, hε0, hε1⟩ := ((hc.eventually (gt_mem_nhds hu)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    filter_upwards [(hb.const_mul (1 + ε)).eventually (gt_mem_nhds hεu), h ε hε0 hε1]
      with k h1 h2
    exact h2.2.trans_lt h1

end General

section Cut

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-- **A component is closed in the cut skeleton**: every reference of a production of a rule of
the component of `R₀` in the cut skeleton lies in the component. -/
theorem cutGraph_closed_component (R₀ : V) :
    ∀ R, R ∈ Condensation.component G R₀ → ∀ (p : (Condensation.cutGraph G).Production R) S,
      (Condensation.cutGraph G).mult R p S ≠ 0 → S ∈ Condensation.component G R₀ := by
  intro R hR p S hS
  by_contra hn
  exact hS (Condensation.cutGraph_mult_of_not_mem G p (by
      rwa [Condensation.component_eq_of_mem G hR]))

/-- **A map reading each rule only strictly below it has a fixed point.** If `F e R` depends on
`e` only through its values at the rules strictly below `R`, there is `e` with `e = F e`: the
recursion down the condensation is well founded. -/
theorem exists_eq_of_strictlyBelow {α : Type*} [Nonempty α] (F : (V → α) → V → α)
    (hF : ∀ e e' R, (∀ S, Condensation.StrictlyBelow G S R → e S = e' S) → F e R = F e' R) :
    ∃ e : V → α, ∀ R, e R = F e R := by
  classical
  let d : α := Classical.arbitrary α
  let e : V → α := (Condensation.wellFounded_strictlyBelow G).fix fun R rec =>
    F (fun S => if h : Condensation.StrictlyBelow G S R then rec S h else d) R
  refine ⟨e, fun R => ?_⟩
  rw [show e R = _ from (Condensation.wellFounded_strictlyBelow G).fix_eq _ R]
  exact hF _ _ R fun S hS => by rw [dif_pos hS]

/-- The production charge of a production of a rule of the component of `R` in the cut skeleton
reads the charge only at the rule's productions and the state only on the component. -/
theorem cutGraph_prodCharge_congr {R T : V} (hT : T ∈ Condensation.component G R) {γ γ' : G.ProdFun}
    {u u' : V → ℝ} (hγ : ∀ p : G.Production T, γ T p = γ' T p)
    (hu : ∀ S ∈ Condensation.component G R, u S = u' S) (p : G.Production T) :
    (Condensation.cutGraph G).prodCharge γ u p = (Condensation.cutGraph G).prodCharge γ' u' p := by
  rw [Condensation.prodCharge_cut_eq, Condensation.prodCharge_cut_eq, hγ p,
    Condensation.component_eq_of_mem G hT]
  exact congrArg _ (Finset.sum_congr rfl fun S hS => by rw [hu S hS])

/-- The in-component continuation at a rule of the component of `R` reads the state only on the
component. -/
theorem inSum_congr {R T : V} (hT : T ∈ Condensation.component G R) {u u' : V → ℝ}
    (hu : ∀ S ∈ Condensation.component G R, u S = u' S) (p : G.Production T) :
    Condensation.inSum G u T p = Condensation.inSum G u' T p := by
  unfold Condensation.inSum
  rw [Condensation.component_eq_of_mem G hT]
  exact Finset.sum_congr rfl fun S hS => by rw [hu S hS]

/-- The lower bracket row of the cut skeleton at a rule of the component of `R` reads the charge at
the rule's productions and the pair of states on the component only. -/
theorem cutGraph_bracketLower_congr {R T : V} (hT : T ∈ Condensation.component G R)
    {γ γ' m : G.ProdFun} {x x' y y' : V → ℝ} (hγ : ∀ p : G.Production T, γ T p = γ' T p)
    (hx : ∀ S ∈ Condensation.component G R, x S = x' S) (hy : ∀ S ∈ Condensation.component G R, y S
        = y' S)
    (p : G.Production T) :
    (Condensation.cutGraph G).bracketLower γ m x y T p =
      (Condensation.cutGraph G).bracketLower γ' m x' y' T p := by
  change m T p * x T / (_ * (Condensation.cutGraph G).prodCharge γ y p) =
    m T p * x' T / (_ * (Condensation.cutGraph G).prodCharge γ' y' p)
  rw [cutGraph_prodCharge_congr G hT hγ hy p, hx T hT]

/-- The upper bracket row of the cut skeleton at a rule of the component of `R` reads the charge at
the rule's productions and the pair of states on the component only. -/
theorem cutGraph_bracketUpper_congr {R T : V} (hT : T ∈ Condensation.component G R)
    {γ γ' m : G.ProdFun} {x x' y y' : V → ℝ} (hγ : ∀ p : G.Production T, γ T p = γ' T p)
    (hx : ∀ S ∈ Condensation.component G R, x S = x' S) (hy : ∀ S ∈ Condensation.component G R, y S
        = y' S)
    (p : G.Production T) :
    (Condensation.cutGraph G).bracketUpper γ m x y T p =
      (Condensation.cutGraph G).bracketUpper γ' m x' y' T p := by
  change m T p * y T / (_ * (Condensation.cutGraph G).prodCharge γ x p) =
    m T p * y' T / (_ * (Condensation.cutGraph G).prodCharge γ' x' p)
  rw [cutGraph_prodCharge_congr G hT hγ hx p, hy T hT]

omit [Fintype V] [DecidableEq V] in
/-- Two matrices agreeing on the rows of a set have the same principal block on it. -/
theorem blockOn_congr_rows {A A' : Matrix V V ℝ} {C : Finset V}
    (h : ∀ i ∈ C, ∀ j, A i j = A' i j) : A.blockOn (↑C : Set V) = A'.blockOn (↑C : Set V) := by
  ext i j
  simp only [Matrix.blockOn, Matrix.of_apply]
  split_ifs with hij
  · exact h i (Finset.mem_coe.1 hij.1) j
  · rfl

/-! ### The log ends read a bracket only on the component -/

/-- **The log ends at `R` read the charges and the bracket only on the component of `R`.** -/
theorem logEnd_congr {R : V} {γlo γhi γlo' γhi' : G.ProdFun} {x y x' y' : V → ℝ}
    (hlo : ∀ T ∈ Condensation.component G R, ∀ p : G.Production T, γlo T p = γlo' T p)
    (hhi : ∀ T ∈ Condensation.component G R, ∀ p : G.Production T, γhi T p = γhi' T p)
    (hx : ∀ S ∈ Condensation.component G R, x S = x' S) (hy : ∀ S ∈ Condensation.component G R, y S
        = y' S) :
    logEndLower G γlo γhi x y R = logEndLower G γlo' γhi' x' y' R ∧
      logEndUpper G γlo γhi x y R = logEndUpper G γlo' γhi' x' y' R := by
  have hR := Condensation.mem_component_self G R
  have hL : ((Condensation.cutGraph G).bracketMatrixLower γhi G.equalShares x y).blockOn
        (↑(Condensation.component G R) : Set V) =
      ((Condensation.cutGraph G).bracketMatrixLower γhi' G.equalShares x' y').blockOn
        (↑(Condensation.component G R) : Set V) :=
    blockOn_congr_rows fun T hT S => Finset.sum_congr rfl fun p _ => by
      rw [cutGraph_bracketLower_congr G hT (hhi T hT) hx hy p]
  have hU : ((Condensation.cutGraph G).bracketMatrix γlo G.equalShares x y).blockOn
        (↑(Condensation.component G R) : Set V) =
      ((Condensation.cutGraph G).bracketMatrix γlo' G.equalShares x' y').blockOn
        (↑(Condensation.component G R) : Set V) :=
    blockOn_congr_rows fun T hT S => Finset.sum_congr rfl fun p _ => by
      rw [cutGraph_bracketUpper_congr G hT (hlo T hT) hx hy p]
  have hsL : ∀ S ∈ Condensation.component G R, srcLower G γhi x y S = srcLower G γhi' x' y' S := by
    intro S hS
    unfold srcLower DiversityEnclosure.ledgerSourceEnd DiversityEnclosure.stayGainEnd
      Condensation.walkCount
    rw [hy S hS]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    rw [cutGraph_bracketLower_congr G hS (hhi S hS) hx hy q, inSum_congr G hS hx q, hhi S hS q]
  have hsU : ∀ S ∈ Condensation.component G R, srcUpper G γlo x y S = srcUpper G γlo' x' y' S := by
    intro S hS
    unfold srcUpper DiversityEnclosure.ledgerSourceEnd DiversityEnclosure.stayGainEnd
      Condensation.walkCount
    rw [hx S hS]
    refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
    rw [cutGraph_bracketUpper_congr G hS (hlo S hS) hx hy q, inSum_congr G hS hy q, hlo S hS q]
  constructor
  · change Matrix.neumannSolve _ (fun S => max (srcLower G γhi x y S) 0) R -
        Matrix.neumannSolve _ (fun S => max (-srcLower G γhi x y S) 0) R =
      Matrix.neumannSolve _ (fun S => max (srcLower G γhi' x' y' S) 0) R -
        Matrix.neumannSolve _ (fun S => max (-srcLower G γhi' x' y' S) 0) R
    rw [hL, hU, Matrix.neumannSolve_blockOn_congr _ _
        (d := fun S => max (srcLower G γhi x y S) 0)
        (d' := fun S => max (srcLower G γhi' x' y' S) 0) (fun S hS => by rw [hsL S hS]) hR,
      Matrix.neumannSolve_blockOn_congr _ _
        (d := fun S => max (-srcLower G γhi x y S) 0)
        (d' := fun S => max (-srcLower G γhi' x' y' S) 0) (fun S hS => by rw [hsL S hS]) hR]
  · change Matrix.neumannSolve _ (fun S => max (srcUpper G γlo x y S) 0) R -
        Matrix.neumannSolve _ (fun S => max (-srcUpper G γlo x y S) 0) R =
      Matrix.neumannSolve _ (fun S => max (srcUpper G γlo' x' y' S) 0) R -
        Matrix.neumannSolve _ (fun S => max (-srcUpper G γlo' x' y' S) 0) R
    rw [hL, hU, Matrix.neumannSolve_blockOn_congr _ _
        (d := fun S => max (srcUpper G γlo x y S) 0)
        (d' := fun S => max (srcUpper G γlo' x' y' S) 0) (fun S hS => by rw [hsU S hS]) hR,
      Matrix.neumannSolve_blockOn_congr _ _
        (d := fun S => max (-srcUpper G γlo x y S) 0)
        (d' := fun S => max (-srcUpper G γlo' x' y' S) 0) (fun S hS => by rw [hsU S hS]) hR]

/-! ### The iterates and the triangular ends -/

/-- **The lower iterate** at step `k`: `k` synchronous iterations of the cut operator at equal
shares from `0`, at the charge read from the upper ends `effHi`. -/
noncomputable def iterateLower (k : ℕ) (effHi : V → ℝ) : V → ℝ :=
  ((Condensation.cutGraph G).chargedPhiAtShares (Condensation.charge G effHi) G.equalShares)^[k] 0

/-- **The upper iterate** at step `k`: `k` synchronous iterations of the cut operator at equal
shares from the structural bound, at the charge read from the lower ends `effLo`. -/
noncomputable def iterateUpper (k : ℕ) (effLo : V → ℝ) : V → ℝ :=
  ((Condensation.cutGraph G).chargedPhiAtShares (Condensation.charge G effLo) G.equalShares)^[k]
    ((Condensation.cutGraph G).structuralBound (Condensation.charge G effLo) G.equalShares)

/-- **The end map** at step `k`: from a pair of ends `e = (eff̲, eff̄)`, the exponentials of the
log ends read from the step-`k` iterates at the charges of the ends. -/
noncomputable def endMap (k : ℕ) (e : V → ℝ × ℝ) : V → ℝ × ℝ := fun R =>
  (Real.exp (logEndLower G (Condensation.charge G fun S => (e S).2)
      (Condensation.charge G fun S => (e S).1) (iterateLower G k fun S => (e S).2)
      (iterateUpper G k fun S => (e S).1) R),
    Real.exp (logEndUpper G (Condensation.charge G fun S => (e S).2)
      (Condensation.charge G fun S => (e S).1) (iterateLower G k fun S => (e S).2)
      (iterateUpper G k fun S => (e S).1) R))

/-- **The end map at `R` reads the ends only strictly below `R`.** Here `G` is productive. -/
theorem endMap_congr (hG : G.Productive) (k : ℕ) (e e' : V → ℝ × ℝ) (R : V)
    (h : ∀ S, Condensation.StrictlyBelow G S R → e S = e' S) : endMap G k e R = endMap G k e' R
        := by
  have hc : ∀ (f : ℝ × ℝ → ℝ), ∀ T ∈ Condensation.component G R, ∀ p : G.Production T,
      Condensation.charge G (fun S => f (e S)) T p = Condensation.charge G (fun S => f (e' S)) T p
          :=
    fun f T hT p => Condensation.charge_congr_of_eq_off_component G _ _
      (fun S hS hr => by rw [h S ⟨hr, hS⟩]) hT p
  have hclosed := cutGraph_closed_component G R
  have hm : ∀ (T : V) (p : G.Production T), (0 : ℝ) ≤ G.equalShares T p := fun _ _ => zero_le_one
  have hx : ∀ S ∈ Condensation.component G R,
      iterateLower G k (fun S => (e S).2) S = iterateLower G k (fun S => (e' S).2) S :=
    iterate_chargedPhiAtShares_congr_closed hclosed (hc Prod.snd) (fun _ _ => rfl) k
  have hy : ∀ S ∈ Condensation.component G R,
      iterateUpper G k (fun S => (e S).1) S = iterateUpper G k (fun S => (e' S).1) S :=
    iterate_chargedPhiAtShares_congr_closed hclosed (hc Prod.fst)
      (structuralBound_congr_closed (Condensation.cutGraph_productive G hG) hclosed hm
        (hc Prod.fst)) k
  obtain ⟨h1, h2⟩ := logEnd_congr G (hc Prod.snd) (hc Prod.fst) hx hy
  unfold endMap
  rw [h1, h2]

/-! ### Convergence of the iterates on a component -/

/-- **The iterates at converging charges converge on a component.** Let the charges `γ_k` be
positive and converge on the productions of the component of `R₀` to a positive charge `γ^lim`, and
let `Γ` be a fixed point of the cut operator at `γ^lim` and equal shares. Then on the component the
`k`-th iterate from `0` at `γ_k`, and the `k`-th iterate from the structural bound at `γ_k`, both
converge to `Γ`. The proof squeezes `(1 − ε)γ^lim ≤ γ_k ≤ (1 + ε)γ^lim` on the component, uses that
the iterates are monotone in the charge and the start and scale with the charge, and that at `γ^lim`
both iterates converge. Here `G` is productive and the fixed point `Γ` is nonnegative. -/
theorem tendsto_iterates_on_component (hG : G.Productive) (R₀ : V) {γ : ℕ → G.ProdFun}
    {γs : G.ProdFun} (hγ0 : ∀ k R (p : G.Production R), 0 < γ k R p)
    (hγs : ∀ R (p : G.Production R), 0 < γs R p)
    (hγ : ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R,
      Tendsto (fun k => γ k R p) atTop (𝓝 (γs R p)))
    {Γ : V → ℝ} (hΓ : (Condensation.cutGraph G).IsNonnegFixedPoint γs G.equalShares Γ) :
    ∀ R ∈ Condensation.component G R₀,
      Tendsto (fun k => ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k] 0 R)
        atTop (𝓝 (Γ R)) ∧
      Tendsto (fun k => ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k]
        ((Condensation.cutGraph G).structuralBound (γ k) G.equalShares) R) atTop (𝓝 (Γ R)) := by
  have hm : ∀ R (p : G.Production R), 0 < G.equalShares R p := fun _ _ => one_pos
  have hGcP := Condensation.cutGraph_productive G hG
  have hclosed := cutGraph_closed_component G R₀
  -- the iterates at the limit charge converge
  obtain ⟨-, hlo, hhi⟩ := ChargedSolveBracket.bracket_tendsto (G := Condensation.cutGraph G) hγs hm
    hΓ Skeleton.isFair_const_univ
    (ChargedSolveBracket.isSubsolution_zero (fun R p => (hγs R p).le) (fun R p => (hm R p).le))
    (ChargedSolveBracket.isSupersolution_structuralBound hGcP hγs hm)
  rw [show (Condensation.cutGraph G).chargedIter γs G.equalShares (fun _ => Finset.univ) 0 =
      fun t => ((Condensation.cutGraph G).chargedPhiAtShares γs G.equalShares)^[t] 0 from
    funext (Skeleton.chargedIter_univ_eq_iterate _ _ _ _)] at hlo
  rw [show (Condensation.cutGraph G).chargedIter γs G.equalShares (fun _ => Finset.univ)
      ((Condensation.cutGraph G).structuralBound γs G.equalShares) =
      fun t => ((Condensation.cutGraph G).chargedPhiAtShares γs G.equalShares)^[t]
        ((Condensation.cutGraph G).structuralBound γs G.equalShares) from
    funext (Skeleton.chargedIter_univ_eq_iterate _ _ _ _)] at hhi
  -- the charges patched to `γ^lim` off the component
  let γt : ℕ → G.ProdFun := fun k R p => if R ∈ Condensation.component G R₀ then γ k R p else γs R p
  have hγt0 : ∀ k R (p : G.Production R), 0 < γt k R p := fun k R p => by
    simp only [γt]; split_ifs
    · exact hγ0 k R p
    · exact hγs R p
  have hγtC : ∀ k, ∀ R ∈ Condensation.component G R₀, ∀ p : G.Production R, γ k R p = γt k R p :=
    fun k R hR p => by simp only [γt, if_pos hR]
  have hx_eq : ∀ k, ∀ R ∈ Condensation.component G R₀,
      ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k] 0 R =
        ((Condensation.cutGraph G).chargedPhiAtShares (γt k) G.equalShares)^[k] 0 R := fun k =>
    iterate_chargedPhiAtShares_congr_closed hclosed (hγtC k) (fun _ _ => rfl) k
  have hy_eq : ∀ k, ∀ R ∈ Condensation.component G R₀,
      ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k]
          ((Condensation.cutGraph G).structuralBound (γ k) G.equalShares) R =
        ((Condensation.cutGraph G).chargedPhiAtShares (γt k) G.equalShares)^[k]
          ((Condensation.cutGraph G).structuralBound (γt k) G.equalShares) R := fun k =>
    iterate_chargedPhiAtShares_congr_closed hclosed (hγtC k)
      (structuralBound_congr_closed hGcP hclosed (fun _ _ => zero_le_one) (hγtC k)) k
  -- the patched charges are squeezed
  have hsq : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ k in atTop, ∀ R (p : G.Production R),
      (1 - ε) * γs R p ≤ γt k R p ∧ γt k R p ≤ (1 + ε) * γs R p := by
    intro ε hε0 hε1
    refine eventually_all.2 fun R => eventually_all.2 fun p => ?_
    by_cases hR : R ∈ Condensation.component G R₀
    · have h1 : (1 - ε) * γs R p < γs R p := by nlinarith [hγs R p]
      have h2 : γs R p < (1 + ε) * γs R p := by nlinarith [hγs R p]
      filter_upwards [(hγ R hR p).eventually (Icc_mem_nhds h1 h2)] with k hk
      simp only [γt, if_pos hR]
      exact hk
    · refine Eventually.of_forall fun k => ?_
      simp only [γt, if_neg hR]
      constructor <;> nlinarith [hγs R p]
  -- the bounds by the iterates at the scaled limit charge
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ k in atTop, ∀ R ∈ Condensation.component G R₀,
      (1 - ε) * ((Condensation.cutGraph G).chargedPhiAtShares γs G.equalShares)^[k] 0 R ≤
        ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k] 0 R ∧
      ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k] 0 R ≤
        ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k]
          ((Condensation.cutGraph G).structuralBound (γ k) G.equalShares) R ∧
      ((Condensation.cutGraph G).chargedPhiAtShares (γ k) G.equalShares)^[k]
          ((Condensation.cutGraph G).structuralBound (γ k) G.equalShares) R ≤
        (1 + ε) * ((Condensation.cutGraph G).chargedPhiAtShares γs G.equalShares)^[k]
          ((Condensation.cutGraph G).structuralBound γs G.equalShares) R := by
    intro ε hε0 hε1
    filter_upwards [hsq ε hε0 hε1] with k hk
    intro R hR
    rw [hx_eq k R hR, hy_eq k R hR]
    have hpos : ∀ R (p : G.Production R), 0 < ((1 - ε) • γs) R p := fun R p =>
      mul_pos (by linarith) (hγs R p)
    have hB0 : ∀ S, 0 ≤ (Condensation.cutGraph G).structuralBound (γt k) G.equalShares S :=
      Skeleton.structuralBound_nonneg _ (fun R p => (hγt0 k R p).le)
        (fun R p => (hm R p).le)
    refine ⟨?_, ?_, ?_⟩
    · have h := (iterate_chargedPhiAtShares_le_of_le (H := Condensation.cutGraph G) hpos
        (γ' := γt k) (fun R p => (hk R p).1) hm (x := 0) (x' := 0)
        (fun _ => le_rfl) (fun _ => le_rfl) k).2 R
      have e :=
          congrFun (ChargeRescale.iterate_chargedPhiAtShares_smul_zero (Condensation.cutGraph G) γs
        G.equalShares (1 - ε) k) R
      exact e.symm.trans_le h
    · exact (iterate_chargedPhiAtShares_le_of_le (H := Condensation.cutGraph G) (hγt0 k)
        (fun _ _ => le_rfl) hm (x := 0) (fun _ => le_rfl) hB0 k).2 R
    · have hBle : ∀ S, (Condensation.cutGraph G).structuralBound (γt k) G.equalShares S ≤
          (Condensation.cutGraph G).structuralBound ((1 + ε) • γs) G.equalShares S := fun S =>
        structuralBound_le_of_le_closed (D := fun _ => True) hGcP (fun _ _ _ _ _ => trivial)
          (fun _ _ => zero_le_one) (fun R _ p => (hk R p).2) S trivial
      have h := (iterate_chargedPhiAtShares_le_of_le (H := Condensation.cutGraph G) (hγt0 k)
        (γ' := (1 + ε) • γs) (fun R p => (hk R p).2) hm hB0 hBle k).2 R
      have e1 := Skeleton.structuralBound_smul (Condensation.cutGraph G) γs G.equalShares
        (1 + ε)
      have e2 := congrFun (iterate_chargedPhiAtShares_smul_smul (H := Condensation.cutGraph G) γs
        G.equalShares (1 + ε) ((Condensation.cutGraph G).structuralBound γs G.equalShares) k) R
      rw [← e1] at e2
      exact h.trans_eq e2
  intro R hR
  have ha := tendsto_pi_nhds.1 hlo R
  have hb := tendsto_pi_nhds.1 hhi R
  exact ⟨tendsto_of_eventually_one_sub_mul_le ha hb fun ε h0 h1 => (key ε h0 h1).mono
      fun k hk => ⟨(hk R hR).1, (hk R hR).2.1.trans (hk R hR).2.2⟩,
    tendsto_of_eventually_one_sub_mul_le ha hb fun ε h0 h1 => (key ε h0 h1).mono
      fun k hk => ⟨(hk R hR).1.trans (hk R hR).2.1, (hk R hR).2.2⟩⟩

/-! ### The iteration brackets -/

/-- **Tightening solves exist, by synchronous iteration.** On a productive skeleton there are
interval ends `eff̲, eff̄` and brackets `x, y` such that at step `k` the brackets are `k`
synchronous iterations of the cut operator at equal shares — from `0` at the lower charge
`γ̲_k = γ_{eff̄_k}`, and from the structural bound at the upper charge `γ̄_k = γ_{eff̲_k}` — the
ends are the exponentials of the sign-split Neumann enclosure on each rule's component read from the
brackets, the brackets are a subsolution at `γ̲_k` and a supersolution at `γ̄_k`, and
`y_k − x_k → 0` at every rule.

The ends are constructed by recursion down the condensation (the end map at a rule reads the ends
only strictly below it); the tightening is proved component by component, bottom-up: the ends below
converge to the Diversity export vector, so the charges of the component converge to the Diversity
charge, so both iterates converge on the component to the base's solved charges. -/
theorem diversity_iterationBrackets (hG : G.Productive) :
    ∃ effLo effHi x y : ℕ → V → ℝ,
    let Gc := Condensation.cutGraph G
    let γlo : ℕ → G.ProdFun := fun k => Condensation.charge G (effHi k)
    let γhi : ℕ → G.ProdFun := fun k => Condensation.charge G (effLo k)
    -- the lower bracket is `k` iterations from `0` at the step's own lower charge
    (∀ k, x k = (Gc.chargedPhiAtShares (γlo k) G.equalShares)^[k] 0) ∧
    -- the upper bracket is `k` iterations from the structural bound at the step's own upper charge
    (∀ k, y k = (Gc.chargedPhiAtShares (γhi k) G.equalShares)^[k]
      (Gc.structuralBound (γhi k) G.equalShares)) ∧
    -- the ends at every rule are those read on its component
    (∀ k R, effLo k R = Real.exp (logEndLower G (γlo k) (γhi k) (x k) (y k) R) ∧
      effHi k R = Real.exp (logEndUpper G (γlo k) (γhi k) (x k) (y k) R)) ∧
    -- the lower bracket is a subsolution
    (∀ k, Gc.IsSubsolution (γlo k) G.equalShares (x k)) ∧
    -- the upper bracket is a supersolution
    (∀ k, Gc.IsSupersolution (γhi k) G.equalShares (y k)) ∧
    -- the solves tighten
    (∀ R, Tendsto (fun k => y k R - x k R) atTop (𝓝 0)) := by
  -- the ends: a fixed point of the end map at every step
  have hfp : ∀ k, ∃ e : V → ℝ × ℝ, ∀ R, e R = endMap G k e R := fun k =>
    exists_eq_of_strictlyBelow G (endMap G k) (endMap_congr G hG k)
  choose e he using hfp
  refine ⟨fun k R => (e k R).1, fun k R => (e k R).2, fun k => iterateLower G k fun S => (e k S).2,
    fun k => iterateUpper G k fun S => (e k S).1, ?_⟩
  intro Gc γlo γhi
  have hcomp : ∀ k R,
      (e k R).1 = Real.exp (logEndLower G (γlo k) (γhi k) (iterateLower G k fun S => (e k S).2)
        (iterateUpper G k fun S => (e k S).1) R) ∧
      (e k R).2 = Real.exp (logEndUpper G (γlo k) (γhi k) (iterateLower G k fun S => (e k S).2)
        (iterateUpper G k fun S => (e k S).1) R) :=
    fun k R => ⟨congrArg Prod.fst (he k R), congrArg Prod.snd (he k R)⟩
  have hlo0 : ∀ k S, 0 < (e k S).1 := fun k S => (hcomp k S).1 ▸ Real.exp_pos _
  have hhi0 : ∀ k S, 0 < (e k S).2 := fun k S => (hcomp k S).2 ▸ Real.exp_pos _
  have hm : ∀ R (p : G.Production R), 0 < G.equalShares R p := fun _ _ => one_pos
  have hγlo : ∀ k R (p : G.Production R), 0 < γlo k R p := fun k =>
    Condensation.charge_pos G _ (hhi0 k)
  have hγhi : ∀ k R (p : G.Production R), 0 < γhi k R p := fun k =>
    Condensation.charge_pos G _ (hlo0 k)
  -- the brackets
  have hx : ∀ k, Gc.IsSubsolution (γlo k) G.equalShares
      (iterateLower G k fun S => (e k S).2) := by
    intro k
    have h := ChargedSolveBracket.isSubsolution_chargedIter (G := Gc) (hγlo k) hm
      (ChargedSolveBracket.isSubsolution_zero (fun R p => (hγlo k R p).le)
        (fun R p => (hm R p).le)) (fun _ => Finset.univ) k
    have e1 : Gc.chargedIter (γlo k) G.equalShares (fun _ => Finset.univ) 0 k =
        iterateLower G k (fun S => (e k S).2) := Skeleton.chargedIter_univ_eq_iterate _ _ _ _ _
    rw [e1] at h
    exact h
  have hy : ∀ k, Gc.IsSupersolution (γhi k) G.equalShares
      (iterateUpper G k fun S => (e k S).1) := by
    intro k
    have h := ChargedSolveBracket.isSupersolution_chargedIter (G := Gc) (hγhi k) hm
      (ChargedSolveBracket.isSupersolution_structuralBound
        (Condensation.cutGraph_productive G hG) (hγhi k) hm) (fun _ => Finset.univ) k
    have e1 : Gc.chargedIter (γhi k) G.equalShares (fun _ => Finset.univ)
        (Gc.structuralBound (γhi k) G.equalShares) k = iterateUpper G k (fun S => (e k S).1) :=
      Skeleton.chargedIter_univ_eq_iterate _ _ _ _ _
    rw [e1] at h
    exact h
  -- the base's solved charges are the fixed point of the cut operator at the Diversity charge
  have hW :=
      (G.diversityChargedLfp_isNonnegFixedPoint_and_pos hG
          G.diversityExportVector_pos
    (Skeleton.isShareVector_equalShares (G := G)).1).1
  -- at a component whose ends below converge, both iterates converge to the base's solved charges
  have hclass : ∀ R₀, (∀ S, Condensation.StrictlyBelow G S R₀ →
      Tendsto (fun k => (e k S).1) atTop (𝓝 (G.diversityExportVector S)) ∧
        Tendsto (fun k => (e k S).2) atTop (𝓝 (G.diversityExportVector S))) →
      ∀ R ∈ Condensation.component G R₀,
        Tendsto (fun k => iterateLower G k (fun S => (e k S).2) R) atTop
            (𝓝 (G.diversityBase.solvedCharge R)) ∧
          Tendsto (fun k => iterateUpper G k (fun S => (e k S).1) R) atTop
            (𝓝 (G.diversityBase.solvedCharge R)) := by
    intro R₀ IH R hR
    have hlo := tendsto_iterates_on_component G hG R₀ hγlo G.diversityCharge_pos
      (fun R hR p => DiversityEnclosure.tendsto_charge_of_strictlyBelow G hR
        (a := fun k S => (e k S).2) (fun S hS => (IH S hS).2) G.diversityExportVector_pos p) hW R hR
    have hhi := tendsto_iterates_on_component G hG R₀ hγhi G.diversityCharge_pos
      (fun R hR p => DiversityEnclosure.tendsto_charge_of_strictlyBelow G hR
        (a := fun k S => (e k S).1) (fun S hS => (IH S hS).1) G.diversityExportVector_pos p) hW R hR
    exact ⟨hlo.1, hhi.2⟩
  -- bottom-up: the ends converge to the Diversity export vector
  have key := DiversityEnclosure.ends_tendsto_and_eventually_enclose G hG
    (fun k R => (e k R).1) (fun k R => (e k R).2)
    (fun k => iterateLower G k fun S => (e k S).2) (fun k => iterateUpper G k fun S => (e k S).1)
    hcomp hx hy fun R₀ IH R hR => by simpa using (hclass R₀ IH R hR).2.sub (hclass R₀ IH R hR).1
  refine ⟨fun k => rfl, fun k => rfl, hcomp, hx, hy, fun R => ?_⟩
  have h := hclass R (fun S _ => ⟨(key S).1, (key S).2.1⟩) R (Condensation.mem_component_self G R)
  simpa using h.2.sub h.1

end Cut

end DiversityIterationBrackets

end PricedGrammars

end IterationBracketsExist
