/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.StructureChange.AutomatonDrawTables
public import PricedGrammars.StructureChange.LabeledCopy
import PricedGrammars.DerivationLaw.Moments.ChargeCensus
import PricedGrammars.DerivationLaw.Visitation.VisitationNeumann
import PricedGrammars.StructureChange.ConstrainRefusal
import PricedGrammars.StructureChange.LabeledCopyDoor
import PricedGrammars.StructureChange.TreeAutomatonEvaluation

/-!
# Coverage automata, the regular mixture, and the density reading of a draw law

Let `G` be a grammar with start `s` and `P` a proper law on `G`. This module defines three objects
of the drawing layer and the readings that compare a draw law with `P`.

* **The coverage automaton** of a rule `R₀`: a deterministic bottom-up tree automaton on the states
  `Bool` whose state at a node is `true` iff `R₀` is the node's rule or some child is `true`, so
  the state of a derivation says whether `R₀` occurs in it; it accepts `true`. For a finite set
  `S` of rules the coverage automaton of `S` runs all of them at once on the vectors `S → Bool`
  and accepts the all-`true` vector.
* **The regular mixture** of `P` by a tree automaton `𝒜` at a factor `w` on the states: the draw law
  of the rooted labelled copy with the states as values, `𝒜`'s conditional table at `P`
  (`TreeAutomaton.conditionalTable`) on the copies and the start law at the factor `w`
  (`TreeAutomaton.startLaw`) at the root.
* **The density reading** `Q{τ}/P{τ}` of a law `Q` on the derivations from `s` against `P`, the
  **importance weight** `P{τ}/Q{τ}`, and the **importance estimate** of a statistic `f ≥ 0` from
  finitely many draws: the mean of `f(τ_i)·P{τ_i}/Q{τ_i}`.

## Main definitions

* `Skeleton.coverageAutomaton` — the coverage automaton of a rule.
* `Skeleton.coverageAutomatonOf` — the coverage automaton of a finite set of rules.
* `Skeleton.TreeAutomaton.regularMixture` — the regular mixture.
* `Skeleton.drawDensity` — the density reading.
* `Skeleton.importanceWeight` — the importance weight.
* `Skeleton.importanceEstimate` — the importance estimate.

## Main results

* `Skeleton.coverageAutomatonOf_step_apply`,
  `Skeleton.map_evalState_coverageAutomatonOf` — for every `r ∈ S`, the coordinate `r` of
  the coverage automaton of `S` steps, and evaluates on every derivation, as the coverage automaton
  of `r` (no hypothesis on `G`).
* `Skeleton.coverageAutomaton_evalState`, `Skeleton.coverageAutomatonOf_evalState` —
  on a grammar the state of a derivation records which rules occur in it.
* `Skeleton.coverageAutomaton_isAcceptedBy_iff`,
  `Skeleton.coverageAutomatonOf_isAcceptedBy_iff` — on a grammar, acceptance is
  occurrence of `R₀` (of every rule of `S`), for derivations from every rule.
* `Skeleton.coverageAutomaton_isConstrainRefused_iff`,
  `Skeleton.coverageAutomatonOf_isConstrainRefused_iff` — on a grammar, the
  automaton is refused iff no derivation from the start uses `R₀` (every rule of `S`).
* `Skeleton.drawDensity_drawLaw` — for a weight table on a rooted labelled copy whose live
  part is formed and carries a proper subcritical named law, and `P` proper and subcritical: the
  density reading of the draw law at `τ` is the fibre sum of the named law's probabilities over the
  derivations of the live part forgetting to `τ`, divided by `P(τ)`.
* `LabeledCopy.drawDensity_drawLaw_eq_div_treeTotal` — for a weight table on
  the rooted labelled copy with a nonzero tree total and a finite size-weighted total at the root
  (the hypotheses of `LabeledCopy.drawLaw_theory`), and `P` proper and subcritical: the draw law
  exists and its density at `τ` (where `P{τ} ≠ 0`) is `(Σ_{t ↦ τ} Π ω) / Z_ω(root) / P(τ)`.
* `Skeleton.TreeAutomaton.regularMixture_congr_startLaw` — the regular mixture reads its
  factor only through the start law: two factors with one start law give one measure.
* `Skeleton.withDensity_drawDensity`, `Skeleton.rnDeriv_eq_drawDensity` — for a finite `P` that
  gives mass zero only where `Q` does, `Q` is `P` with the density `drawDensity Q P`, which is the
  Radon–Nikodym derivative at every derivation of positive mass;
  `Skeleton.rnDeriv_derivationMeasure_eq_drawDensity` — against the derivation law of a proper,
  strictly positive, subcritical law it is the derivative at every derivation, for any measure `Q`.

## Modeling decisions

* The coverage automaton of a set is defined directly on the vectors `S → Bool` with the
  componentwise step, not as an iterated binary product `TreeAutomaton.prod`: the two automata have
  the same states up to the pairing of coordinates, the same step and the same accepting state;
  `map_evalState_coverageAutomatonOf` is the coordinatewise agreement.
* The regular mixture takes the same two arguments as `LabeledCopy.drawLaw` (the live part formed,
  proper named rows); `TreeAutomaton.drawLaw_startLaw_conditionalTable` supplies them for `P`
  proper, strictly positive and subcritical, `w > 0` and a positive normaliser, and computes its
  masses. Its start law is `TreeAutomaton.startLaw`, in which the factor `w` multiplies the
  evaluation probabilities.
* The density reading, the importance weight and the importance estimate are taken for any two
  measures on the derivations from `s`, in `[0, ∞]` with the conventions of `ℝ≥0∞` (`x/0 = ⊤` for
  `x ≠ 0`, `0/0 = 0`, `x/⊤ = 0`): they are read with `Q` a draw law and `P` the derivation law
  `Skeleton.derivationMeasure` of a proper subcritical law, where both are probability laws on a
  countable set and the change of measure `∫⁻ f ∂P = ∫⁻ f·(P/Q) ∂Q` holds wherever `Q` charges every
  derivation that `f·P` charges (`MeasureTheory.lintegral_eq_lintegral_mul_singleton_div`). The
  draws of the importance estimate are a finite family `Fin N → G.Derivation s`; the estimate is `0`
  at `N = 0`.

## Scope

This module defines objects and proves the coverage identities, the reading of acceptance and
refusal of a coverage automaton as occurrence, and the
fibre-sum forms of the density reading. It does not prove that the regular mixture is a
probability law or has a door share vector, that its masses are those of `P` conditioned on the
evaluated state, nor the change-of-measure identity
behind the importance estimate. `drawDensity_drawLaw` is stated at the named law's probabilities
on the live part; `drawDensity_drawLaw_eq_div_treeTotal` divides by the tree total at the
root and is informative where `P(τ) > 0` (the formula is asserted only where `P{τ} ≠ 0`).

## Tags

coverage automaton, regular mixture, draw law, density ratio, importance sampling
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The coverage automata -/

/-- **The coverage automaton of a rule** `R₀`: the states `false` and `true`; at a production `p`
of `R` whose references carry the states `c`, the state is `true` iff `R = R₀` or some child
carries `true`. The state of a derivation records whether `R₀` occurs in it; `true` is the one
accepting state. -/
def coverageAutomaton (R₀ : V) : G.TreeAutomaton Bool where
  step R _ c := decide (R = R₀ ∨ ∃ x, c x = true)
  accepting := {true}

/-- **The coverage automaton of a set of rules** `S`: the states are the vectors `S → Bool`, the
coordinate at `r ∈ S` stepping as the coverage automaton of `r`; the one accepting state is the
all-`true` vector. -/
def coverageAutomatonOf (S : Finset V) : G.TreeAutomaton (S → Bool) where
  step R _ c r := decide (R = r.1 ∨ ∃ x, c x r = true)
  accepting := {fun _ => true}

variable {G}

/-- The coordinate at `r` of the coverage automaton of a set steps as the coverage automaton of
`r` on the coordinate `r` of the child states. -/
theorem coverageAutomatonOf_step_apply (S : Finset V) {R : V} (p : G.Production R)
    (c : ReplicatingDuplication.ValueTuple G (fun _ => S → Bool) p) (r : S) :
    (G.coverageAutomatonOf S).step R p c r = (G.coverageAutomaton r.1).step R p fun x => c x r :=
  rfl

/-- The coordinate at `r` of the state of a derivation under the coverage automaton of a set is
its state under the coverage automaton of `r`. -/
theorem map_evalState_coverageAutomatonOf (S : Finset V) (r : S) :
    ∀ {R : V} (τ : G.Derivation R),
      ((G.coverageAutomatonOf S).evalState τ).map (fun c => c r) =
        (G.coverageAutomaton r.1).evalState τ
  | R, .node p ch => by
    have ih := fun x : Σ S, Fin (G.mult R p S) =>
      map_evalState_coverageAutomatonOf S r (ch x.1 x.2)
    have hs : ∀ x : Σ S, Fin (G.mult R p S),
        ((G.coverageAutomatonOf S).evalState (ch x.1 x.2)).isSome =
          ((G.coverageAutomaton r.1).evalState (ch x.1 x.2)).isSome := fun x => by
      rw [← ih x, Option.isSome_map]
    rw [TreeAutomaton.evalState, TreeAutomaton.evalState]
    by_cases h : ∀ x : Σ S, Fin (G.mult R p S),
        ((G.coverageAutomatonOf S).evalState (ch x.1 x.2)).isSome
    · have h' : ∀ x : Σ S, Fin (G.mult R p S),
          ((G.coverageAutomaton r.1).evalState (ch x.1 x.2)).isSome := fun x => hs x ▸ h x
      rw [dif_pos h, dif_pos h', Option.map_some, coverageAutomatonOf_step_apply]
      congr 2
      funext x
      have := ih x
      rw [← Option.some_get (h x), Option.map_some] at this
      exact Option.some_injective _ (this.trans (Option.some_get (h' x)).symm)
    · have h' : ¬ ∀ x : Σ S, Fin (G.mult R p S),
          ((G.coverageAutomaton r.1).evalState (ch x.1 x.2)).isSome :=
        fun h' => h fun x => (hs x).symm ▸ h' x
      rw [dif_neg h, dif_neg h', Option.map_none]

/-- **The state of a derivation under the coverage automaton of `R₀` says whether `R₀` occurs in
it**, on a grammar. -/
theorem coverageAutomaton_evalState (R₀ : V) :
    ∀ {R : V} (τ : G.Derivation R),
      (G.coverageAutomaton R₀).evalState τ = some (decide (0 < τ.visitCount R₀))
  | R, .node p ch => by
    have ih : ∀ x : Σ S, Fin (G.mult R p S), (G.coverageAutomaton R₀).evalState (ch x.1 x.2) =
        some (decide (0 < (ch x.1 x.2).visitCount R₀)) :=
      fun x => coverageAutomaton_evalState R₀ (ch x.1 x.2)
    refine ((G.coverageAutomaton R₀).evalState_node_eq_some_iff p (fun x => ch x.1 x.2) _).2
      ⟨fun x => decide (0 < (ch x.1 x.2).visitCount R₀), ?_, ih⟩
    simp only [coverageAutomaton, decide_eq_true_eq]
    exact decide_eq_decide.2 (VisitationNeumann.visitCount_node_pos_iff R₀ p ch).symm

/-- **A derivation is accepted by the coverage automaton of `R₀` iff `R₀` occurs in it**, on a
grammar. -/
theorem coverageAutomaton_isAcceptedBy_iff (R₀ : V) {R : V}
    (τ : G.Derivation R) :
    (G.coverageAutomaton R₀).IsAcceptedBy τ ↔ 0 < τ.visitCount R₀ := by
  rw [TreeAutomaton.IsAcceptedBy, coverageAutomaton_evalState]
  simp [coverageAutomaton]

/-- **The coverage automaton of `R₀` is refused iff no derivation from `s` uses `R₀`**, on a
grammar. -/
theorem coverageAutomaton_isConstrainRefused_iff (s R₀ : V) :
    (G.coverageAutomaton R₀).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, 0 < τ.visitCount R₀ := by
  rw [TreeAutomaton.isConstrainRefused_iff]
  simp only [coverageAutomaton_isAcceptedBy_iff]

/-- **The state of a derivation under the coverage automaton of a set `S` records, for every
`r ∈ S`, whether `r` occurs in it**, on a grammar. -/
theorem coverageAutomatonOf_evalState (S : Finset V) :
    ∀ {R : V} (τ : G.Derivation R),
      (G.coverageAutomatonOf S).evalState τ = some fun r => decide (0 < τ.visitCount r.1)
  | R, .node p ch => by
    have ih : ∀ x : Σ T, Fin (G.mult R p T), (G.coverageAutomatonOf S).evalState (ch x.1 x.2) =
        some fun r => decide (0 < (ch x.1 x.2).visitCount r.1) :=
      fun x => coverageAutomatonOf_evalState S (ch x.1 x.2)
    refine ((G.coverageAutomatonOf S).evalState_node_eq_some_iff p (fun x => ch x.1 x.2) _).2
      ⟨fun x r => decide (0 < (ch x.1 x.2).visitCount r.1), ?_, ih⟩
    funext r
    simp only [coverageAutomatonOf, decide_eq_true_eq]
    exact decide_eq_decide.2 (VisitationNeumann.visitCount_node_pos_iff r.1 p ch).symm

/-- **A derivation is accepted by the coverage automaton of a set `S` iff every rule of `S`
occurs in it**, on a grammar. -/
theorem coverageAutomatonOf_isAcceptedBy_iff (S : Finset V) {R : V}
    (τ : G.Derivation R) :
    (G.coverageAutomatonOf S).IsAcceptedBy τ ↔ ∀ r ∈ S, 0 < τ.visitCount r := by
  rw [TreeAutomaton.IsAcceptedBy, coverageAutomatonOf_evalState]
  constructor
  · rintro ⟨q, hq, he⟩ r hr
    rw [show q = fun _ => true from Finset.mem_singleton.1 hq] at he
    simpa using congrFun (Option.some_injective _ he) ⟨r, hr⟩
  · intro h
    exact ⟨_, Finset.mem_singleton_self _,
      congrArg some (funext fun r => by simpa using h r.1 r.2)⟩

/-- **The coverage automaton of a set `S` is refused iff no derivation from `s` uses every rule of
`S`**, on a grammar. -/
theorem coverageAutomatonOf_isConstrainRefused_iff (s : V) (S : Finset V) :
    (G.coverageAutomatonOf S).IsConstrainRefused s ↔
      ¬ ∃ τ : G.Derivation s, ∀ r ∈ S, 0 < τ.visitCount r := by
  rw [TreeAutomaton.isConstrainRefused_iff]
  simp only [coverageAutomatonOf_isAcceptedBy_iff]

/-! ### The regular mixture -/

namespace TreeAutomaton

open ReplicatingDuplication LabeledCopy

variable {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] (𝒜 : G.TreeAutomaton Q)

/-- **The regular mixture** of a law `P` by the automaton at the factor `w`: the draw law of the
rooted labelled copy with the states as values, the automaton's conditional table at `P` on the
copies and the start law at the factor `w` at the root. The live part is assumed formed and its
named law proper (both arguments, as for every draw law). -/
noncomputable def regularMixture (w : Q → ℝ) (P : G.ProdFun) (s : V)
    (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none)
    (hQ : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr)) :
    Measure (G.Derivation s) :=
  drawLaw G (fun _ => Q) s
    (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr hQ

end TreeAutomaton

/-! ### The density reading and the importance estimate -/

section Density

variable {s : V}

/-- **The density reading** of a law `Q` on the derivations from `s` against a law `P` there: at a
derivation `τ`, the ratio `Q{τ} / P{τ}` in `[0, ∞]`. At `P{τ} = 0` it is `∞` where `Q{τ} > 0` and
`0` where `Q{τ} = 0`. It is read with `Q` a draw law and `P` the derivation law of a proper
subcritical law of `G`. -/
noncomputable def drawDensity (Q P : Measure (G.Derivation s)) (τ : G.Derivation s) : ℝ≥0∞ :=
  Q {τ} / P {τ}

/-- **The importance weight** of a derivation `τ` for estimating under `P` from draws of `Q`: the
ratio `P{τ} / Q{τ}` in `[0, ∞]`, the reciprocal of the density reading wherever both masses are
positive and finite. At `Q{τ} = 0` it is `∞` where `P{τ} > 0` and `0` where `P{τ} = 0`. -/
noncomputable def importanceWeight (Q P : Measure (G.Derivation s)) (τ : G.Derivation s) :
    ℝ≥0∞ :=
  P {τ} / Q {τ}

/-- **The importance estimate** of a statistic `f ≥ 0` under a law `P` from `N` draws
`τ_0, …, τ_{N-1}` of a law `Q`: the mean `(1/N)·Σ_i f(τ_i)·P{τ_i}/Q{τ_i}` in `[0, ∞]` (`0` at
`N = 0`). -/
noncomputable def importanceEstimate (Q P : Measure (G.Derivation s))
    (f : G.Derivation s → ℝ≥0∞) {N : ℕ} (τs : Fin N → G.Derivation s) : ℝ≥0∞ :=
  (∑ i, f (τs i) * importanceWeight Q P (τs i)) / N

open LabeledCopy Classical in
/-- **The density reading of a draw law is a fibre sum over a product of rows**: for a draw law of a
weight table whose live part is formed and whose named law there is proper and subcritical, and `P`
proper and subcritical, the density reading at `τ` is the sum, over the derivations of the live part
from the root forgetting to `τ`, of their probabilities under the named law, divided by `P(τ)`. -/
theorem drawDensity_drawLaw {Φ : V → Type} [∀ R, Fintype (Φ R)] [∀ R, DecidableEq (Φ R)]
    [∀ R, Nonempty (Φ R)] (ω : (rootedCopy G Φ s).ProdFun)
    (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
    (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr))
    (hsub : (livePart G Φ s ω hr).IsSubcriticalLaw (liveRows G Φ s ω hr)) {P : G.ProdFun}
    (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) (τ : G.Derivation s) :
    drawDensity (drawLaw G Φ s ω hr hQ) (G.derivationMeasure P hP s) τ =
      (∑' t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
        if liveForget G Φ s ω hr t = τ then ENNReal.ofReal (t.prob (liveRows G Φ s ω hr))
        else 0) / ENNReal.ofReal (τ.prob P) := by
  rw [drawDensity, drawLaw_singleton G Φ s ω hr hQ hsub,
    RootConditioning.derivationMeasure_singleton G hP hPsub]

omit [DecidableEq V] in
/-- **The density reading is a density**: for a finite measure `P` on the derivations from `s` that
gives mass zero only to derivations of mass zero under `Q`, `Q` is `P` with the density
`drawDensity Q P`. -/
theorem withDensity_drawDensity {Q P : Measure (G.Derivation s)} [IsFiniteMeasure P]
    (h : ∀ τ, P {τ} = 0 → Q {τ} = 0) : P.withDensity (drawDensity Q P) = Q := by
  refine Measure.ext_of_singleton fun τ => ?_
  rw [withDensity_apply _ (measurableSet_singleton τ), lintegral_singleton, drawDensity]
  by_cases hP : P {τ} = 0
  · rw [hP, mul_zero, h τ hP]
  · exact ENNReal.div_mul_cancel hP (measure_ne_top P _)

omit [DecidableEq V] in
/-- **The density reading is the Radon–Nikodym derivative**: for a finite measure `P` on the
derivations from `s` that gives mass zero only to derivations of mass zero under `Q`, the
derivative of `Q` with respect to `P` is `drawDensity Q P` at every derivation of positive mass
under `P`. -/
theorem rnDeriv_eq_drawDensity {Q P : Measure (G.Derivation s)} [IsFiniteMeasure P]
    (h : ∀ τ, P {τ} = 0 → Q {τ} = 0) {τ : G.Derivation s} (hτ : P {τ} ≠ 0) :
    Q.rnDeriv P τ = drawDensity Q P τ := by
  have hae : (P.withDensity (drawDensity Q P)).rnDeriv P =ᵐ[P] drawDensity Q P :=
    Measure.rnDeriv_withDensity P (measurable_of_countable _)
  rw [withDensity_drawDensity h] at hae
  by_contra hne
  exact hτ (measure_mono_null (Set.singleton_subset_iff.2 hne) hae)

/-- **Against a strictly positive law the density reading is the Radon–Nikodym derivative at every
derivation**: for `P` proper, strictly positive and subcritical and any measure `Q` on the
derivations from `s`, the derivative of `Q` with respect to the derivation law of `P` is
`drawDensity`, at every derivation. -/
theorem rnDeriv_derivationMeasure_eq_drawDensity {P : G.ProdFun} (hP : G.IsProperLaw P)
    (hPpos : G.IsPositiveLaw P) (hPsub : G.IsSubcriticalLaw P) (Q : Measure (G.Derivation s))
    (τ : G.Derivation s) :
    Q.rnDeriv (G.derivationMeasure P hP s) τ = drawDensity Q (G.derivationMeasure P hP s) τ := by
  have hmass : ∀ τ : G.Derivation s, G.derivationMeasure P hP s {τ} ≠ 0 := fun τ => by
    rw [RootConditioning.derivationMeasure_singleton G hP hPsub]
    exact (ENNReal.ofReal_pos.2 (RootConditioning.prob_pos hPpos τ)).ne'
  have : IsProbabilityMeasure (G.derivationMeasure P hP s) := by
    rw [G.derivationMeasure_of_isSubcritical P hP s
      (DerivationLaw.isSubcritical_ofAssignment hP.1 (fun R => hP.2 R) hPsub)]
    infer_instance
  exact rnDeriv_eq_drawDensity (fun τ h => absurd h (hmass τ)) (hmass τ)

end Density

end Skeleton

namespace LabeledCopy

open Skeleton

open scoped Classical in
/-- **The density of a draw law is a fibre sum over the root's tree total.** For a weight table `ω`
on the rooted labelled copy with start law `π`, whose tree total at the root is nonzero and whose
size-weighted total there is finite, and `P` proper and subcritical: the live part of `ω` is formed,
its named law is proper, and the density of the draw law against the derivation law of `P` is, at
every derivation `τ` that `P` charges, the sum, over the derivations `t` of the live part forgetting
to `τ`, of the products of `ω` along `t`, divided by the tree total `Z_ω` at the root and by `P(τ)`.

Kept, though the proof does not read it: that `P` charges `τ`. The density is read where `P` charges
the derivation; elsewhere both sides divide by zero, and the equation says nothing about the draw
law. -/
theorem drawDensity_drawLaw_eq_div_treeTotal {V : Type} [Fintype V] [DecidableEq V]
    (G : Skeleton V) (Φ : V → Type) [∀ R, Fintype (Φ R)]
    [∀ R, DecidableEq (Φ R)] [∀ R, Nonempty (Φ R)] (s : V) (π : Φ s → ℝ)
    (ω : (rootedCopy G Φ s).ProdFun) (hω : IsWeightTableOn G Φ s π ω)
    (hZ : NamedLaw.treeTotal ω none ≠ 0) (hsize : NamedLaw.sizeTotal ω none ≠ ⊤)
    {P : G.ProdFun} (hP : G.IsProperLaw P) (hPsub : G.IsSubcriticalLaw P) :
    ∃ (hr : (rootedCopy G Φ s).IsMaskProductive ((rootedCopy G Φ s).supportMask ω) none)
      (hQ : (livePart G Φ s ω hr).IsProperLaw (liveRows G Φ s ω hr)),
      ∀ τ : G.Derivation s, G.derivationMeasure P hP s {τ} ≠ 0 →
        drawDensity (drawLaw G Φ s ω hr hQ) (G.derivationMeasure P hP s) τ =
          (∑' t : (livePart G Φ s ω hr).Derivation (liveStart G Φ s ω hr),
            if liveForget G Φ s ω hr t = τ then
              ENNReal.ofReal (t.prob (liveTable G Φ s ω hr))
            else 0) /
            NamedLaw.treeTotal ω none /
            ENNReal.ofReal (τ.prob P) := by
  obtain ⟨hr, hQ, -, hmass, -⟩ := drawLaw_theory G Φ s π ω hω hZ hsize
  refine ⟨hr, hQ, fun τ _ => ?_⟩
  have hZt : NamedLaw.treeTotal ω none ≠ ⊤ :=
    NamedLaw.treeTotal_ne_top_of_sizeTotal hω.nonneg hsize
  have hZr : 0 < (NamedLaw.treeTotal ω none).toReal :=
    ENNReal.toReal_pos hZ hZt
  rw [drawDensity, hmass τ, RootConditioning.derivationMeasure_singleton G hP hPsub]
  congr 1
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos hZr, ENNReal.ofReal_toReal hZt, ENNReal.div_eq_inv_mul]
  · rw [mul_zero]

end LabeledCopy

namespace Skeleton.TreeAutomaton

open LabeledCopy

variable {V : Type} [Fintype V] [DecidableEq V] {Q : Type} [Fintype Q] [DecidableEq Q]
  [Nonempty Q]

/-- **Regular mixtures with one start law are one measure**: the regular mixture reads its factor
only through the start law, so two factors with the same start law give the same law. Here, at each
of the two factors, the live part is formed and its named law is proper. -/
theorem regularMixture_congr_startLaw {G : Skeleton V} (𝒜 : G.TreeAutomaton Q)
    {w w' : Q → ℝ} {P : G.ProdFun} {s : V} (h : 𝒜.startLaw s P w = 𝒜.startLaw s P w')
    (hr : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P))) none)
    (hQ : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr).IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w) (𝒜.conditionalTable P)) hr))
    (hr' : (rootedCopy G (fun _ => Q) s).IsMaskProductive
      ((rootedCopy G (fun _ => Q) s).supportMask
        (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P))) none)
    (hQ' : (livePart G (fun _ => Q) s
      (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P)) hr').IsProperLaw
        (liveRows G (fun _ => Q) s
          (rootTable G (fun _ => Q) s (𝒜.startLaw s P w') (𝒜.conditionalTable P)) hr')) :
    𝒜.regularMixture w P s hr hQ = 𝒜.regularMixture w' P s hr' hQ' := by
  unfold regularMixture
  revert hr hQ
  rw [h]
  intro hr hQ
  rfl

end Skeleton.TreeAutomaton

end PricedGrammars
