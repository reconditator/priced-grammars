/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ConditioningConstraint
public import PricedGrammars.Countable.DerivationMeasurable
public import PricedGrammars.Sweep.Ramp.RampRepeatStationaryPoint
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.ExactDepthLimitShares

/-!
# The uncapped counters: conditioning as a constraint, the counter skeleton, the ramp

Let `Q` be a proper law on a countable skeleton `G` with start `s`. On the rooted labelled copy by
`ℕ`, a deterministic transition `δ` and a start weight `π` give the constrained grammar
(`CountableSkeleton.LabeledCopy.constrainedGrammar`); its *law* is the named law of the productive
masked table on its live part, and its *charge* is the copy charge (`γ` below the root, `γ₀` at the
fresh start). With the height transition and the start weight `1` (the uncapped height automaton)
forgetting the heights is a bijection onto the derivations of nonzero mass, and where every rule has
finitely many productions the constrained grammar is well-founded and, at a positive charge, exact
at every share profile with the positive rule floor (RF) at the fresh start. With the node count
(the uncapped node counter) it is the counter skeleton with every size its own class: its rows are
the law's rows conditioned on the size, its law forgets to the member `τ ↦ π(|τ|)·Q(τ)/Z_π` of the
size-invariant family, and where every rule has finitely many productions it is of finite expected
charge wherever that member is, so, under a charge floor and a positive fresh-start charge, exactly
one exact profile prices it. The untruncated ramp is the member whose start weight is the class
density of the law in stationarity form over the size classes; its factors are at most `e^{λΛ}`, so
where every rule has finitely many productions, at a law finishing from `s` of finite expected
charge, under a charge floor and a positive fresh-start charge, it is priced on the counter skeleton
by exactly one exact profile. The counter capped at `J` (states `min(|τ|, J)`) carries the members
constant from `J` on: its law and the uncapped counter's forget to the same member.

## Main definitions

* `CountableSkeleton.LabeledCopy.constrainedLaw` — the law on a constrained grammar.
* `CountableSkeleton.LabeledCopy.constrainedCharge` — its copy charge.
* `CountableSkeleton.LabeledCopy.cappedSizeStep` — the node count capped at `J`.
* `CountableSkeleton.LabeledCopy.rampStartWeight` — the start weight of the untruncated ramp.

## Main results

* `CountableSkeleton.LabeledCopy.isClassWF_and_exact_constrainedGrammar_heightStep` — where every
  rule has finitely many productions, any start weight at which the automaton is not refused, a
  positive charge and a share profile with the positive rule floor (RF) at the fresh start: class
  WF, finitely many productions at every rule below the root, the profile exact, its solved charge
  unique, its output finishing.
* `CountableSkeleton.LabeledCopy.bijective_forget_liveEmbed_oneStartWeight` — for any automaton
  accepting every state, forgetting is a bijection onto the derivations of nonzero mass (row
  function of finite tree totals); `bijective_forget_liveEmbed_oneStartWeight_of_isPositiveLaw` —
  onto all derivations at a strictly positive proper law.
* `CountableSkeleton.LabeledCopy.expectedCharge_constrainedLaw_some`,
  `CountableSkeleton.LabeledCopy.expectedCharge_constrainedLaw_root` — the expected charges of
  the law on a constrained grammar; any transition and start weight.
* `CountableSkeleton.LabeledCopy.constrainedLaw_sizeStep_rows_some` — the counter skeleton's rows
  are the size-class conditionals.
* `CountableSkeleton.LabeledCopy.constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge`,
  `CountableSkeleton.LabeledCopy.existsUnique_chart_eq_constrainedLaw_sizeStep` — where every rule
  has finitely many productions, a start weight with `0 < Z_π < ∞` whose member has finite expected
  charge: the law on the counter skeleton is in `Lfc`, and with a charge floor on `G` and `γ₀ > 0`
  exactly one exact profile prices it.
* `CountableSkeleton.LabeledCopy.rampStartWeight_le`, `tsum_rampStartWeight_mul_derivMass`,
  `tsum_constrainedLaw_forget_rampStartWeight` — at a law finishing from `s` and with every stage
  law of the draw family a probability law, the ramp's size densities are at most `e^{λΛ}`, its
  normaliser is one, and the law on the counter skeleton at its start weight forgets to the ramp.
* `CountableSkeleton.LabeledCopy.untruncatedRamp_existsUnique_exact` — where every rule has finitely
  many productions, `Q` finishing from `s` with `Σ_τ Q(τ)·Γ(τ) < ∞`, every stage law of the draw
  family a probability law, a charge floor and `γ₀ > 0`: the ramp's expected values are at most
  `e^{λΛ}` times the base's, its law on the counter skeleton is in `Lfc`, and exactly one exact
  profile prices it.
* `CountableSkeleton.LabeledCopy.tsum_constrainedLaw_forget_cappedSizeStep` — for a start weight
  constant from `J` on, the uncapped and the capped counters forget to the same member.

## Modeling decisions

* **The counter skeleton** is the constrained grammar of the node count on the labelled copy by
  `ℕ`; its rules are the copies reached from the fresh root at the given start weight, so the start
  weight enters only the root row (and which start sizes are kept).
* **The base of the ramp** is the law of the derivation from `s` (`CountableSkeleton.derivPMF`) at a
  law finishing from `s`, read as a measure on the derivations under the discrete σ-algebra
  (`CountableSkeleton.Derivation.instMeasurableSpace`); the ramp is the law in stationarity form
  (`Ramp.stationaryLaw`) with the node count as class map, every size its own class.
* **Laws are read, not formed.** Every law here is the named law of a table on its live part; the
  start weight is the root row of the table. The ramp's start weight is its class densities, a
  theorem's object; nothing renormalises a row.

## Scope

* The exactness of the profiles on the height automaton's grammar uses finitely many productions at
  every rule of `G` and (RF) at the fresh start; no charge floor.
* The uniqueness of the exact profile pricing the counter law uses a charge floor on `G`; at a
  finite skeleton every positive charge has one. The finiteness of the expected charge is assumed
  through `Σ_τ π(|τ|)·Q(τ)·Γ(τ) < ∞` (for the ramp: `Σ_τ Q(τ)·Γ(τ) < ∞`), which a subcritical law
  of a finite skeleton has at the step charge.
* The capped counter's law is compared with the uncapped one through the laws they forget to; the
  rows of the uncapped counter at sizes at or beyond `J` are not a row-by-row lumping of the capped
  counter's rows (their class-count laws differ between sizes), and no such lumping is stated.
* The ramp is the law in stationarity form; that it minimises the Lagrangian is
  `Ramp.isMinimizer_of_isStationaryForm`, not restated here.

## Tags

counter skeleton, node counter, height automaton, constraint, ramp, size-invariant family,
exact profile, labelled copy
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v w

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-! ### The uncapped height automaton and conditioning on finishing -/

/-- **The uncapped height automaton gives a well-founded grammar on which every profile is exact**:
where every rule has finitely many productions, for a proper law, any start weight on the heights at
which the automaton is not refused, a charge positive on every production and a share profile with
the positive rule floor (RF) at the fresh start, the constrained grammar of the height automaton is
in class WF, every copy has finitely many productions, the profile is exact, its solved charge is
the only one, and its pricing output finishes. No charge floor. -/
theorem isClassWF_and_exact_constrainedGrammar_heightStep (hrow : G.HasFiniteProductions)
    (Q : G.ProperLaw) {s : V} {π₁ : ℕ → ℝ≥0∞}
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (heightTable G Q.rows s π₁) none ≠ 0)
    {γL : ∀ x, (constrainedGrammar Q.rows (heightStep G) s π₁ hs).Production x → ℝ≥0}
    (hγ : (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsPositiveCharge γL)
    {m : ∀ x, (constrainedGrammar Q.rows (heightStep G) s π₁ hs).Production x → ℝ≥0∞}
    (hm : (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsShareProfile m)
    (hrf : ∀ hx, ∑' p, m ⟨none, hx⟩ p / (γL ⟨none, hx⟩ p : ℝ≥0∞) ≠ ⊤) :
    (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsClassWF ∧
      (∀ (R : V) (h : ℕ) (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
          ((rootedCopy G (fun _ => ℕ) s).productiveTable (heightTable G Q.rows s π₁)) none
            (some ⟨R, h⟩)),
        Finite ((constrainedGrammar Q.rows (heightStep G) s π₁ hs).Production ⟨_, hx⟩)) ∧
      (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsExactProfile γL m ∧
      (∀ y, (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsSolvedCharge γL m y ↔
        y = (constrainedGrammar Q.rows (heightStep G) s π₁ hs).chargedLfp γL m) ∧
      (constrainedGrammar Q.rows (heightStep G) s π₁ hs).IsFinishing
        ((constrainedGrammar Q.rows (heightStep G) s π₁ hs).pricingOutput γL m
          ((constrainedGrammar Q.rows (heightStep G) s π₁ hs).chargedLfp γL m)) := by
  have hδ : ∀ R (p : G.Production R) (c : ValueTuple G (fun _ => ℕ) p) z,
      c z < heightStep G R p c :=
    fun _ _ c z => Nat.lt_succ_of_le (Finset.le_sup (f := c) (Finset.mem_univ z))
  exact ⟨isClassWF_constrainedGrammar_heightStep Q.rows s π₁ hs,
    fun R h hx => finite_production_constrainedGrammar_of_lt hrow hδ hs R h hx,
    constrainedGrammar_exact_of_lt s hrow Q hδ hs hγ hm hrf⟩

section Forgetting

variable {Φ : V → Type w} [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]
  (P : ∀ R, G.Production R → ℝ≥0∞) (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R)
  (s : V)

/-- A derivation of the constrained grammar at the start weight `1` forgets to a derivation of
nonzero mass. -/
theorem derivMass_forget_liveEmbed_ne_zero
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s (oneStartWeight s)) none ≠ 0)
    (τ' : (constrainedGrammar P δ s (oneStartWeight s) hs).Derivation
      ((rootedCopy G Φ s).liveStart _ none)) :
    G.derivMass P (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ')) ≠ 0 := by
  have hne0 : (rootedCopy G Φ s).derivMass
      ((rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s (oneStartWeight s)))
      (liveEmbed _ none (constrainedGrammar_h0 hs) τ') ≠ 0 := by
    rw [derivMass_liveEmbed]
    exact derivMass_ne_zero (fun R p => liveTable_ne_zero _ _ _ R p) τ'
  rw [derivMass_productiveTable] at hne0
  rwa [← derivMass_maskedTable_oneStartWeight_of_ne_zero P δ s _ hne0]

/-- **Forgetting is a bijection onto the derivations of nonzero mass**: for an automaton
accepting every state (the uncapped height automaton, the uncapped node counter) and a row
function with finite tree totals, forgetting the states maps the derivations of the constrained
grammar from its root bijectively onto the derivations of `G` from `s` of nonzero mass. -/
theorem bijective_forget_liveEmbed_oneStartWeight
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s (oneStartWeight s)) none ≠ 0)
    (hP : ∀ R, G.extinctionVector P R ≠ ⊤) :
    Function.Bijective fun τ' : (constrainedGrammar P δ s (oneStartWeight s) hs).Derivation
        ((rootedCopy G Φ s).liveStart _ none) =>
      (⟨forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ'),
        derivMass_forget_liveEmbed_ne_zero P δ s hs τ'⟩ :
          {τ : G.Derivation s // G.derivMass P τ ≠ 0}) :=
  ⟨fun _ _ h => forget_liveEmbed_injective_of_oneStartWeight P δ s hs hP (congrArg Subtype.val h),
    fun τ => (exists_forget_liveEmbed_eq_of_oneStartWeight P δ s hs τ.1 τ.2).imp fun _ h =>
      Subtype.ext h⟩

/-- **At a strictly positive law forgetting is a bijection onto the finite derivations**: for an
automaton accepting every state and a strictly positive proper law, forgetting the states maps the
derivations of the constrained grammar from its root bijectively onto the derivations of `G` from
`s`. Here the root of the copy has a finite derivation of positive weight. -/
theorem bijective_forget_liveEmbed_oneStartWeight_of_isPositiveLaw (Q : G.ProperLaw)
    (hQ : IsPositiveLaw Q)
    (hs : (rootedCopy G Φ s).extinctionVector
        (maskedTable G Φ Q.rows δ s (oneStartWeight s)) none ≠ 0) :
    Function.Bijective fun τ' : (constrainedGrammar Q.rows δ s (oneStartWeight s) hs).Derivation
        ((rootedCopy G Φ s).liveStart _ none) =>
      (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') : G.Derivation s) :=
  ⟨forget_liveEmbed_injective_of_oneStartWeight Q.rows δ s hs (extinctionVector_ne_top Q),
    fun τ => exists_forget_liveEmbed_eq_of_oneStartWeight Q.rows δ s hs τ
      (derivMass_ne_zero (fun R p => (hQ R p).ne') τ)⟩

end Forgetting

/-! ### The law on a constrained grammar and its expected charges -/

section Constrained

variable {Φ : V → Type w} [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]
  (Q : G.ProperLaw) (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R) (s : V)
  (π : Φ s → ℝ≥0∞)

/-- **The law on the constrained grammar** of a transition `δ` with a start weight `π`, at a proper
law `Q` whose root tree total is finite and nonzero: the named law of the productive masked table
on its live part. -/
abbrev constrainedLaw
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0)
    (hroot : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ ⊤) :
    (constrainedGrammar Q.rows δ s π hs).ProperLaw :=
  (rootedCopy G Φ s).liveLaw _ none (constrainedGrammar_h0 hs)
    fun x _ => extinctionVector_productiveTable_maskedTable_ne_top δ s Q hroot x

/-- **The charge of a constrained grammar**: the copy charge, `γ(p)` at a copy's replicated
production `⟨p, c⟩` and the fresh start's charge `γ₀` at every root production. -/
abbrev constrainedCharge (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0) :
    ∀ x, (constrainedGrammar Q.rows δ s π hs).Production x → ℝ≥0 :=
  fun x e => copyCharge Φ γ s γ₀ x.1 e.1

variable {Q δ s π}

open Classical in
/-- **The expected charge of a copy of a constrained grammar is the expected charge given the
state**: at `⟨R, a⟩` it is `Σ_{state τ = a} Q(τ)·Γ(τ) / Q_δ(R, a)`, over the derivations of `G` from
`R`, with `Q_δ(R, a)` the mass of those in state `a`; it does not read the start weight. Here the
root's tree total is finite and nonzero, and the copy `⟨R, a⟩` is live. -/
theorem expectedCharge_constrainedLaw_some (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0)
    (hroot : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ ⊤)
    (R : V) (a : Φ R)
    (hx : (rootedCopy G Φ s).IsLive
      ((rootedCopy G Φ s).productiveTable (maskedTable G Φ Q.rows δ s π)) none (some ⟨R, a⟩)) :
    (constrainedGrammar Q.rows δ s π hs).expectedCharge (constrainedCharge Q δ s π γ γ₀ hs)
        (constrainedLaw Q δ s π hs hroot).rows ⟨some ⟨R, a⟩, hx⟩ =
      (∑' τ : G.Derivation R,
          if evalState δ τ = a then G.derivMass Q.rows τ * τ.accumulatedCharge γ else 0) /
        evalProb Q.rows δ R a := by
  rw [expectedCharge_liveLaw, extinctionVector_productiveTable,
    extinctionVector_maskedTable_some]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_some]
  congr 1
  refine tsum_congr fun τ => ?_
  rw [fiberMass_maskedTable]
  split_ifs <;> simp

open Classical in
/-- **The expected charge of the root of a constrained grammar**:
`Σ_τ π(state τ)·Q(τ)·(Γ(τ) + γ₀) / Σ_τ π(state τ)·Q(τ)`, the fresh start's charge plus the expected
charge of the start weight's member. Here the root is live and its tree total is finite and nonzero.
-/
theorem expectedCharge_constrainedLaw_root (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0)
    (hroot : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ ⊤)
    (hx : (rootedCopy G Φ s).IsLive
      ((rootedCopy G Φ s).productiveTable (maskedTable G Φ Q.rows δ s π)) none none) :
    (constrainedGrammar Q.rows δ s π hs).expectedCharge (constrainedCharge Q δ s π γ γ₀ hs)
        (constrainedLaw Q δ s π hs hroot).rows ⟨none, hx⟩ =
      (∑' τ : G.Derivation s,
          π (evalState δ τ) * G.derivMass Q.rows τ * (τ.accumulatedCharge γ + γ₀)) /
        ∑' τ : G.Derivation s, π (evalState δ τ) * G.derivMass Q.rows τ := by
  rw [expectedCharge_liveLaw, extinctionVector_productiveTable,
    extinctionVector_maskedTable_none_eq_tsum]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_none]
  congr 1
  refine tsum_congr fun τ => ?_
  rw [tsum_eq_single (evalState δ τ) fun a ha => by
    rw [fiberMass_maskedTable, if_neg (Ne.symm ha), mul_zero], fiberMass_maskedTable, if_pos rfl]
  rfl

end Constrained

/-! ### The law of a start weight on the uncapped node counter -/

section Counter

variable {Q : G.ProperLaw} {s : V} {π : ℕ → ℝ≥0∞}

open Classical in
/-- **The law on the uncapped node counter has finite expected charge** where every rule has
finitely many productions, wherever the start weight's member does: for a start weight `π` on the
sizes with `0 < Z_π < ∞` and `Σ_τ π(|τ|)·Q(τ)·Γ(τ) < ∞`, the law on the counter skeleton has finite
expected charge at the copy charge (any fresh-start charge `γ₀`). -/
theorem hasFiniteExpectedCharge_constrainedLaw_sizeStep (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (hC : ∑' τ : G.Derivation s,
      π τ.nodeCount * G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    (constrainedGrammar Q.rows (sizeStep G) s π hs).HasFiniteExpectedCharge
      (constrainedCharge Q (sizeStep G) s π γ γ₀ hs)
      (constrainedLaw Q (sizeStep G) s π hs hroot).rows := by
  rintro ⟨x, hx⟩
  cases x with
  | none =>
    rw [expectedCharge_constrainedLaw_root]
    refine ENNReal.div_ne_top ?_ ?_
    · simp_rw [evalState_sizeStep, mul_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      refine ENNReal.add_ne_top.mpr ⟨hC, ENNReal.mul_ne_top ?_ ENNReal.coe_ne_top⟩
      simpa only [sizeTable, extinctionVector_maskedTable_none_eq_tsum, evalState_sizeStep]
        using hroot
    · simpa only [sizeTable, extinctionVector_maskedTable_none_eq_tsum] using hs
  | some x =>
    obtain ⟨R, n⟩ := x
    rw [expectedCharge_constrainedLaw_some]
    refine ENNReal.div_ne_top ?_ ?_
    · simp_rw [evalState_sizeStep]
      exact tsum_ite_nodeCount_eq_mul_accumulatedCharge_ne_top hrow γ Q R n
    · have := constrainedGrammar_h0 hs _ hx
      rwa [extinctionVector_productiveTable, extinctionVector_maskedTable_some] at this

/-- **The law on the uncapped node counter is in `Lfc`**: where every rule has finitely many
productions, at a start weight `π` on the sizes with `0 < Z_π < ∞` and `Σ_τ π(|τ|)·Q(τ)·Γ(τ) < ∞`,
it is strictly positive and of finite expected charge. -/
theorem constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge (hrow : G.HasFiniteProductions)
    (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (hC : ∑' τ : G.Derivation s,
      π τ.nodeCount * G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    constrainedLaw Q (sizeStep G) s π hs hroot ∈
      (constrainedGrammar Q.rows (sizeStep G) s π hs).lawsOfFiniteExpectedCharge
        (constrainedCharge Q (sizeStep G) s π γ γ₀ hs) :=
  ⟨isPositiveLaw_liveLaw _ _ _ _,
    hasFiniteExpectedCharge_constrainedLaw_sizeStep hrow γ γ₀ hs hroot hC⟩

/-- **The copy charge keeps a charge floor**: a floor of `γ` and a positive fresh-start charge give
the charge of a constrained grammar a floor. -/
theorem hasChargeFloor_constrainedCharge {Φ : V → Type w} [∀ R, Countable (Φ R)]
    [∀ R, Nonempty (Φ R)] {δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R}
    {π' : Φ s → ℝ≥0∞} {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hfl : G.HasChargeFloor γ)
    (hγ₀ : 0 < γ₀)
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π') none ≠ 0) :
    (constrainedGrammar Q.rows δ s π' hs).HasChargeFloor (constrainedCharge Q δ s π' γ γ₀ hs) := by
  obtain ⟨c, hc, hcle⟩ := hfl
  refine ⟨min c γ₀, lt_min hc hγ₀, fun x e => ?_⟩
  obtain ⟨x, hx⟩ := x
  cases x with
  | none => exact min_le_right _ _
  | some x => exact (min_le_left _ _).trans (hcle x.1 _)

/-- **Exactly one exact profile prices the law on the uncapped node counter**: where every rule has
finitely many productions, a charge floor on `G`, a positive fresh-start charge and a start weight
`π` with `0 < Z_π < ∞` whose member has finite expected charge, exactly one exact share profile of
the counter skeleton has the law on it as its pricing output. -/
theorem existsUnique_chart_eq_constrainedLaw_sizeStep (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hfl : G.HasChargeFloor γ) (hγ₀ : 0 < γ₀)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (hC : ∑' τ : G.Derivation s,
      π τ.nodeCount * G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    ∃! m, ((constrainedGrammar Q.rows (sizeStep G) s π hs).IsShareProfile m ∧
        (constrainedGrammar Q.rows (sizeStep G) s π hs).IsExactProfile
          (constrainedCharge Q (sizeStep G) s π γ γ₀ hs) m) ∧
      (constrainedGrammar Q.rows (sizeStep G) s π hs).chart
          (constrainedCharge Q (sizeStep G) s π γ γ₀ hs) m =
        (constrainedLaw Q (sizeStep G) s π hs hroot).rows := by
  have hbij := bijOn_chart (productive_livePart _ none (constrainedGrammar_h0 hs))
    (hasChargeFloor_constrainedCharge (δ := sizeStep G) hfl hγ₀ hs)
  obtain ⟨m, hm, hmQ⟩ := hbij.surjOn
    ⟨_, constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge hrow γ γ₀ hs hroot hC, rfl⟩
  exact ⟨m, ⟨hm, hmQ⟩, fun m' hm' => hbij.injOn hm'.1 hm (hm'.2.trans hmQ.symm)⟩

open Classical in
/-- **The rows of the uncapped node counter are the size-class conditionals**: at the copy `⟨R, n⟩`
the law on the counter skeleton gives a kept replicated production `⟨p, k⟩` the row
`Q(p|R)·Π_z Q_{S_z}(|τ| = k_z)/Q_R(|τ| = n)`, the product over the references `z = (S_z, i)`: the
conditioned law's row with the event "the derivation has size `n`" in place of "the derivation
finishes". Any start weight at which the root's tree total is finite and nonzero. -/
theorem constrainedLaw_sizeStep_rows_some
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s π) none ≠ ⊤)
    (R : V) (n : ℕ)
    (hx : (rootedCopy G (fun _ => ℕ) s).IsLive
      ((rootedCopy G (fun _ => ℕ) s).productiveTable (sizeTable G Q.rows s π)) none
        (some ⟨R, n⟩))
    (e : (constrainedGrammar Q.rows (sizeStep G) s π hs).Production ⟨some ⟨R, n⟩, hx⟩) :
    (constrainedLaw Q (sizeStep G) s π hs hroot).rows ⟨some ⟨R, n⟩, hx⟩ e =
      Q.rows R e.1.1 * (∏ z, ∑' τ : G.Derivation z.1.1,
          if τ.nodeCount = e.1.2 z then G.derivMass Q.rows τ else 0) /
        ∑' τ : G.Derivation R, if τ.nodeCount = n then G.derivMass Q.rows τ else 0 := by
  rw [liveLaw_rows_apply, extinctionDualRows_productiveTable,
    extinctionDualRows_maskedTable_some, if_pos (step_eq_of_productiveTable_ne_zero e.2)]
  simp_rw [evalProb_sizeStep]

end Counter

/-! ### The capped node counter: the truncated counter skeleton -/

section Capped

variable (G) in
/-- **The capped node-count transition** at a level `J`: the node count capped at `J`,
`min(1 + Σ_z c_z, J)`; the state `J` is the saturated class (size at least `J`). -/
def cappedSizeStep (J : ℕ) : ∀ R (p : G.Production R), ValueTuple G (fun _ => ℕ) p → ℕ :=
  fun _ _ c => min (1 + ∑ z, c z) J

/-- **The state of the capped node counter is the capped node count**: `min(|τ|, J)`. -/
theorem evalState_cappedSizeStep (J : ℕ) {R : V} (τ : G.Derivation R) :
    evalState (cappedSizeStep G J) τ = min τ.nodeCount J := by
  induction τ with
  | @node R p ch ih =>
    have ih' : ∀ z, evalState (cappedSizeStep G J) (G.childrenEquiv p ch z) =
        min (G.childrenEquiv p ch z).nodeCount J := fun z => ih z.1.1 z.2
    rw [evalState_node, Derivation.nodeCount_node_eq_sum_ref]
    simp_rw [ih']
    change min (1 + ∑ z, min (G.childrenEquiv p ch z).nodeCount J) J = _
    by_cases h : ∀ z, (G.childrenEquiv p ch z).nodeCount ≤ J
    · rw [Finset.sum_congr rfl fun z _ => min_eq_left (h z)]
    · push Not at h
      obtain ⟨z, hz⟩ := h
      have h1 : J ≤ ∑ z, min (G.childrenEquiv p ch z).nodeCount J := by
        calc J = min (G.childrenEquiv p ch z).nodeCount J := (min_eq_right hz.le).symm
          _ ≤ _ := Finset.single_le_sum (f := fun z => min (G.childrenEquiv p ch z).nodeCount J)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
      have h2 : J ≤ ∑ z, (G.childrenEquiv p ch z).nodeCount :=
        hz.le.trans (Finset.single_le_sum (f := fun z => (G.childrenEquiv p ch z).nodeCount)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
      rw [min_eq_right (by omega), min_eq_right (by omega)]

variable {Q : G.ProperLaw} {s : V}

open Classical in
/-- **The truncated counter skeleton carries the members constant on the saturated class**: for a
start weight `f` on the sizes constant from `J` on with `0 < Z_f < ∞`, the law on the uncapped node
counter at `f` and the law on the counter capped at `J` at `f` forget to the same law on the
derivations from `s`, the member `τ ↦ f(|τ|)·Q(τ)/Z_f` of the size-invariant family. -/
theorem tsum_constrainedLaw_forget_cappedSizeStep {J : ℕ} {f : ℕ → ℝ≥0∞}
    (hf : ∀ n, J ≤ n → f n = f J)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s f) none ≠ 0)
    (hroot : (rootedCopy G (fun _ => ℕ) s).extinctionVector (sizeTable G Q.rows s f) none ≠ ⊤)
    (hs' : (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (maskedTable G (fun _ => ℕ) Q.rows (cappedSizeStep G J) s f) none ≠ 0)
    (hroot' : (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (maskedTable G (fun _ => ℕ) Q.rows (cappedSizeStep G J) s f) none ≠ ⊤)
    (τ : G.Derivation s) :
    (∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s f hs).Derivation
        ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
      if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
        (constrainedGrammar Q.rows (sizeStep G) s f hs).derivMass
          (constrainedLaw Q (sizeStep G) s f hs hroot).rows τ' else 0) =
      f τ.nodeCount * G.derivMass Q.rows τ /
        ∑' τ' : G.Derivation s, f τ'.nodeCount * G.derivMass Q.rows τ' ∧
    (∑' τ' : (constrainedGrammar Q.rows (cappedSizeStep G J) s f hs').Derivation
        ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
      if forget s (liveEmbed _ none (constrainedGrammar_h0 hs') τ') = τ then
        (constrainedGrammar Q.rows (cappedSizeStep G J) s f hs').derivMass
          (constrainedLaw Q (cappedSizeStep G J) s f hs' hroot').rows τ' else 0) =
      f τ.nodeCount * G.derivMass Q.rows τ /
        ∑' τ' : G.Derivation s, f τ'.nodeCount * G.derivMass Q.rows τ' := by
  have hcap : ∀ n, f (min n J) = f n := fun n => by
    rcases le_total n J with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hf n h]
  refine ⟨?_, ?_⟩
  · rw [tsum_liveLaw_forget_maskedTable _ _ _ _ hroot]
    simp_rw [evalState_sizeStep]
  · rw [tsum_liveLaw_forget_maskedTable _ _ _ _ hroot']
    simp_rw [evalState_cappedSizeStep, hcap]

end Capped

/-! ### The untruncated ramp on the uncapped node counter -/

section Ramp

variable {Q : G.ProperLaw} {s : V} {κ : Type*}

/-- **The start weight of the untruncated ramp**: at a law `Q` finishing from `s`, a repeat measure,
a history of draws `F`, a stage of `m` draws and a strength `λ`, the size `n` gets the class
density `t_n` of the law in stationarity form over the size classes (`Ramp.stationaryLaw` with the
node count as class map, no class saturated). -/
def rampStartWeight (h1 : G.extinctionVector Q.rows s = 1) (R : RepeatMeasure (G.Derivation s))
    (F : Occupancy.DrawFamily (G.Derivation s) κ) (m : ℕ) (lam : ℝ≥0) : ℕ → ℝ≥0∞ :=
  fun n => ENNReal.ofReal (Ramp.stationarityDensity (G.derivPMF Q.rows h1).toMeasure
    Derivation.nodeCount R F m lam n)

variable (h1 : G.extinctionVector Q.rows s = 1) (R : RepeatMeasure (G.Derivation s))
  (F : Occupancy.DrawFamily (G.Derivation s) κ) (m : ℕ)
  (hF : ∀ k ∈ F.stages, MeasureTheory.IsProbabilityMeasure (F.law k)) (lam : ℝ≥0)

include hF

/-- **The start weight of the untruncated ramp gives the ramp**: `t_{|τ|}·Q(τ)` is the mass of `τ`
under the law in stationarity form over the size classes. Here `Q` finishes from `s` and every stage
law of `F` is a probability law. -/
theorem rampStartWeight_mul_derivMass (τ : G.Derivation s) :
    rampStartWeight h1 R F m lam τ.nodeCount * G.derivMass Q.rows τ =
      Ramp.stationaryLaw (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount R F m lam {τ} := by
  rw [Ramp.stationaryLaw_singleton _ _ _ _ _ hF lam τ,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton τ), derivPMF_apply]
  rfl

/-- **The start weight of the untruncated ramp has normaliser one**: `Σ_τ t_{|τ|}·Q(τ) = 1`. Here
`Q` finishes from `s` and every stage law of `F` is a probability law. -/
theorem tsum_rampStartWeight_mul_derivMass :
    ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount * G.derivMass Q.rows τ = 1 := by
  have := Ramp.isProbabilityMeasure_stationaryLaw (G.derivPMF Q.rows h1).toMeasure
    Derivation.nodeCount R F m hF lam
  simp_rw [rampStartWeight_mul_derivMass h1 R F m hF lam]
  have h := MeasureTheory.Measure.tsum_indicator_apply_singleton
    (Ramp.stationaryLaw (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount R F m lam)
    Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  rw [h, MeasureTheory.measure_univ]

/-- **The factor bound of the untruncated ramp**: every size density is at most `e^{λΛ}`, `Λ` the
gradient bound of the stage. Here `Q` finishes from `s` and every stage law of `F` is a probability
law. -/
theorem rampStartWeight_le (n : ℕ) :
    rampStartWeight h1 R F m lam n ≤ ENNReal.ofReal (Real.exp (lam * R.bound F m)) :=
  ENNReal.ofReal_le_ofReal (Ramp.stationarityDensity_mem _ _ R F m hF lam n).2

/-- The root of the size table at the start weight of the untruncated ramp has tree total one. Here
`Q` finishes from `s` and every stage law of `F` is a probability law. -/
theorem extinctionVector_sizeTable_rampStartWeight :
    (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (sizeTable G Q.rows s (rampStartWeight h1 R F m lam)) none = 1 := by
  rw [sizeTable, extinctionVector_maskedTable_none_eq_tsum]
  simp_rw [evalState_sizeStep]
  exact tsum_rampStartWeight_mul_derivMass h1 R F m hF lam

/-- **The untruncated ramp's expected values are within its factor bound**: for every function
`g ≥ 0` of the derivations (the size, the accumulated charge),
`Σ_τ Q_λ(τ)·g(τ) ≤ e^{λΛ}·Σ_τ Q(τ)·g(τ)`, with `Q_λ(τ) = t_{|τ|}·Q(τ)` the ramp and `Λ` the gradient
bound of the stage. Here `Q` finishes from `s` and every stage law of `F` is a probability law. -/
theorem tsum_rampStartWeight_mul_le (g : G.Derivation s → ℝ≥0∞) :
    ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount * G.derivMass Q.rows τ * g τ ≤
      ENNReal.ofReal (Real.exp (lam * R.bound F m)) *
        ∑' τ : G.Derivation s, G.derivMass Q.rows τ * g τ := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [mul_assoc]
  exact mul_le_mul_left (rampStartWeight_le h1 R F m hF lam _) _

open Classical in
/-- **The law of the untruncated ramp on the uncapped node counter forgets to the ramp**: the law on
the counter skeleton at the ramp's start weight, forgotten to `G`, gives `τ` its mass under the law
in stationarity form over the size classes. Here `Q` finishes from `s` and every stage law of `F` is
a probability law. -/
theorem tsum_constrainedLaw_forget_rampStartWeight (τ : G.Derivation s) :
    ∑' τ' : (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).Derivation ((rootedCopy G (fun _ => ℕ) s).liveStart _ none),
      (if forget s (liveEmbed _ none (constrainedGrammar_h0
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)) τ') = τ then
        (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).derivMass
          (constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              ENNReal.one_ne_top)).rows τ'
        else 0) =
      Ramp.stationaryLaw (G.derivPMF Q.rows h1).toMeasure Derivation.nodeCount R F m lam {τ} := by
  rw [tsum_liveLaw_forget_maskedTable _ _ _ _
    ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne ENNReal.one_ne_top)]
  simp_rw [evalState_sizeStep]
  rw [tsum_rampStartWeight_mul_derivMass h1 R F m hF lam, div_one,
    rampStartWeight_mul_derivMass h1 R F m hF lam]

/-- **The untruncated ramp is priced on the uncapped node counter by exactly one exact profile**:
where every rule has finitely many productions, a law `Q` finishing from `s` with finite expected
charge `Σ_τ Q(τ)·Γ(τ) < ∞`, a charge floor on `G` and a positive fresh-start charge, the law of the
untruncated ramp on the counter skeleton has expected values at most `e^{λΛ}` times the base's, is
strictly positive of finite expected charge, and exactly one exact share profile has it as its
pricing output. Here every stage law of `F` is a probability law, and `Λ` is the gradient bound of
the stage. -/
theorem untruncatedRamp_existsUnique_exact (hrow : G.HasFiniteProductions)
    {γ : ∀ R, G.Production R → ℝ≥0} {γ₀ : ℝ≥0} (hfl : G.HasChargeFloor γ) (hγ₀ : 0 < γ₀)
    (hC : ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤) :
    (∀ g : G.Derivation s → ℝ≥0∞,
      ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount * G.derivMass Q.rows τ * g τ ≤
        ENNReal.ofReal (Real.exp (lam * R.bound F m)) *
          ∑' τ : G.Derivation s, G.derivMass Q.rows τ * g τ) ∧
    constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne ENNReal.one_ne_top) ∈
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
        ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
          one_ne_zero)).lawsOfFiniteExpectedCharge
        (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)) ∧
    ∃! sp, ((constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsShareProfile sp ∧
        (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).IsExactProfile
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp) ∧
      (constrainedGrammar Q.rows (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            one_ne_zero)).chart
          (constrainedCharge Q (sizeStep G) s (rampStartWeight h1 R F m lam) γ γ₀
            ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
              one_ne_zero)) sp =
        (constrainedLaw Q (sizeStep G) s (rampStartWeight h1 R F m lam)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne one_ne_zero)
          ((extinctionVector_sizeTable_rampStartWeight h1 R F m hF lam).trans_ne
            ENNReal.one_ne_top)).rows := by
  have hC' : ∑' τ : G.Derivation s, rampStartWeight h1 R F m lam τ.nodeCount *
      G.derivMass Q.rows τ * τ.accumulatedCharge γ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC)
      (tsum_rampStartWeight_mul_le h1 R F m hF lam _)
  exact ⟨tsum_rampStartWeight_mul_le h1 R F m hF lam,
    constrainedLaw_sizeStep_mem_lawsOfFiniteExpectedCharge hrow γ γ₀ _ _ hC',
    existsUnique_chart_eq_constrainedLaw_sizeStep hrow hfl hγ₀ _ _ hC'⟩

end Ramp

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
