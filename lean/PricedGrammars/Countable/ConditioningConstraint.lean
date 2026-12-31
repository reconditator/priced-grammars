/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.DerivationTreeLaw
public import PricedGrammars.Countable.LivePartDerivations
import PricedGrammars.Classical.InformationTheory.ConditionedDivergence
import PricedGrammars.Countable.ComponentFinishing
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.ExactDepthLimit
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.NarrowDrawLaw
import PricedGrammars.Countable.WellFoundedClass

/-!
# Conditioning on finishing as a constraint, and the uncapped node counter

Let `Q` be a proper law on a countable skeleton `G` with start `s`. The *uncapped height automaton*
accepts every finite height (start weight `1` at every height); its constrained grammar
(`CountableSkeleton.LabeledCopy.constrainedGrammar`) has copies `⟨R, h⟩` referencing only copies of
smaller height, so it is in class WF, with finitely many productions at every rule below the fresh
start when `G` has finitely many productions at every rule. Its root carries the whole finishing
mass `q(s)`. Forgetting the heights sends its derivations from the root injectively into the finite
derivations of `G` from `s`, onto all of them where `Q` is strictly positive; the law it carries,
forgotten, is, where `q(s) > 0`, the conditioned law `τ ↦ Q(τ)/q(s)`; and the Kullback–Leibler
divergence of the conditioned tree law from the tree law is `−ln q(s)`. On the constrained grammar,
where every rule of `G` has finitely many productions and the charge is positive, every share
profile with the positive rule floor (RF) at the fresh start is exact, its solved charge unique, and
its pricing output finishes, with no charge floor.

The same holds for the *uncapped node counter* (states the node counts): the copies' rows are the
law's rows conditioned on the size class, and only the root row reads the start weight; for any
start weight `f` on the sizes that gives the root a nonzero finite tree total the forgotten law
gives a derivation of size `n` the mass `f(n)·Q(τ)/Σ_m f(m)·Q_s(size = m)`.

## Main definitions

* `CountableSkeleton.LabeledCopy.oneStartWeight` — the start weight accepting every state.

## Main results

* `CountableSkeleton.LabeledCopy.tsum_liveLaw_forget` — for any table on the rooted labelled copy
  whose tree total at the root is nonzero and finite, the named law on the narrowed part,
  forgotten, gives `τ` the mass `Σ_a ω(root → ⟨s, a⟩)·(fibre mass of τ at a)/Z(root)`.
* `CountableSkeleton.LabeledCopy.extinctionVector_maskedTable_oneStartWeight` — the root of an
  automaton accepting every state carries `q(s)`.
* `CountableSkeleton.LabeledCopy.forget_liveEmbed_injective_of_oneStartWeight`,
  `CountableSkeleton.LabeledCopy.exists_forget_liveEmbed_eq_of_oneStartWeight` — forgetting is
  injective on the derivations of the constrained grammar of any transition at the start weight `1`
  for a row function with finite tree totals, and reaches every derivation of nonzero mass.
* `CountableSkeleton.LabeledCopy.tsum_liveLaw_forget_oneStartWeight` — the forgotten law of the
  constrained grammar of any automaton accepting every state (the uncapped height automaton, the
  uncapped node counter) is `Q(τ)/q(s)` where `q(s) > 0`.
* `CountableSkeleton.klDiv_cond_extinct` — the divergence of the tree law conditioned on finishing
  from the tree law is `−ln q(s)` where `q(s) > 0`.
* `CountableSkeleton.LabeledCopy.constrainedGrammar_exact_of_lt` — where every rule has finitely
  many productions, for a transition on `ℕ` exceeding every child state (height, node count), any
  start weight at which the automaton is not refused and a positive charge, a share profile with
  (RF) at the fresh start is exact, its solved charge is the only one, and its output finishes.
* `CountableSkeleton.LabeledCopy.tsum_liveLaw_forget_maskedTable` — for any transition and start
  weight `π` at which the root's tree total is nonzero and finite, the forgotten law is
  `π(state of τ)·Q(τ)/Σ_τ' π(state of τ')·Q(τ')`; at the node counter this is the member
  `f(|τ|)·Q(τ)/Z_f` of the size-invariant family.
* `CountableSkeleton.LabeledCopy.evalProb_sizeStep` — the node counter's evaluation probability is
  the size law, so the copies' rows
  (`CountableSkeleton.LabeledCopy.extinctionDualRows_maskedTable_some`) are the law's rows
  conditioned on the size class.

## Modeling decisions

* **The forgotten law of a table** is read on its narrowed part
  (`CountableSkeleton.narrowPart`: the copies reached from the root through productions of
  positive weight whose every child can finish), so only the root's tree total is assumed nonzero
  and finite. The constrained grammar is the narrowed part of the masked table.
* **The divergence** is read on the tree law of `Q`
  (`CountableSkeleton.ProperLaw.productionArrayLaw`) conditioned on the event that the tree from
  `s` is finite; it is the Kullback–Leibler divergence
  of measures.
* **(RF) at the fresh start** is the only (RF) hypothesis: where every rule of `G` has finitely many
  productions, every rule below it has finitely many, and there every share profile has (RF) at a
  positive charge.

## Scope

* The bijection's surjectivity is proved at derivations of nonzero mass (all of them where `Q` is
  strictly positive).
* No charge floor is used for exactness; existence of a share profile with (RF) at the fresh start
  is not discussed.

## Tags

conditioned law, constraint, height automaton, node counter, class WF, labelled copy, divergence
-/

@[expose] public section

noncomputable section

open MeasureTheory MarkedGaltonWatson ProbabilityTheory
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The cost of conditioning on finishing -/

open scoped ProductionSpace in
/-- **Conditioning on finishing costs `−ln q(s)`**: for a proper law on a countable skeleton with
countably many rules and `q(s) > 0`, the Kullback–Leibler divergence of the tree law conditioned on
the tree from `s` being finite, from the tree law, is `−ln q(s)`. -/
theorem klDiv_cond_extinct {V : Type*} [Countable V] {G : CountableSkeleton V} (Q : G.ProperLaw)
    (s : V) (hs : G.extinctionVector Q.rows s ≠ 0) :
    InformationTheory.klDiv (Q.productionArrayLaw[|Extinct G.mult s]) Q.productionArrayLaw =
      ENNReal.ofReal (-Real.log (G.extinctionVector Q.rows s).toReal) := by
  rw [InformationTheory.klDiv_cond_of_isProbabilityMeasure _
    (measurableSet_extinct measurableChildren_mult s) (by rwa [productionArrayLaw_extinct]),
    productionArrayLaw_extinct]

namespace LabeledCopy

universe u v w

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-! ### The forgotten law of the narrowed part -/

open Classical in
/-- **The forgotten law of the narrowed part**: for a table `ω` on the rooted labelled copy whose
tree total at the root is nonzero and finite, the named law of `ω` on its narrowed part, forgotten
to `G`, gives the derivation `τ` of `G` from `s` the mass
`Σ_a ω(root → ⟨s, a⟩)·(fibre mass of τ at a)/Z_ω(root)`. -/
theorem tsum_liveLaw_forget (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    (hs : (rootedCopy G Φ s).extinctionVector ω none ≠ 0)
    (hs' : (rootedCopy G Φ s).extinctionVector ω none ≠ ⊤)
    (τ : G.Derivation s) :
    ∑' τ' : (narrowPart (rootedCopy G Φ s) ω none hs).Derivation
        ((rootedCopy G Φ s).liveStart ((rootedCopy G Φ s).productiveTable ω) none),
      (if forget s (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
          (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ') = τ then
        (narrowPart (rootedCopy G Φ s) ω none hs).derivMass
          (narrowLaw (rootedCopy G Φ s) ω none hs hs').rows τ' else 0) =
      (∑' a : Φ s, ω none (ULift.up a) * fiberMass s ω τ a) /
        (rootedCopy G Φ s).extinctionVector ω none :=
  (drawLawN_apply_eq_tsum_namedLaw s ω hs hs' τ).symm.trans
    (drawLawN_apply_eq_fiberMass s ω hs hs' τ)

/-! ### The start weight accepting every state -/

/-- **The start weight accepting every state**: weight one at every start state. -/
def oneStartWeight (s : V) : Φ s → ℝ≥0∞ := fun _ => 1

variable (P : ∀ R, G.Production R → ℝ≥0∞) (δ : ∀ R (p : G.Production R), ValueTuple G Φ p → Φ R)
  (s : V)

/-- **At the start weight `1` a derivation of the copy of nonzero mass has the mass of its
image.** -/
theorem derivMass_maskedTable_oneStartWeight_of_ne_zero {x : Option (Σ R : V, Φ R)}
    (τ' : (rootedCopy G Φ s).Derivation x)
    (h : (rootedCopy G Φ s).derivMass (maskedTable G Φ P δ s (oneStartWeight s)) τ' ≠ 0) :
    (rootedCopy G Φ s).derivMass (maskedTable G Φ P δ s (oneStartWeight s)) τ' =
      G.derivMass P (forget s τ') := by
  classical
  induction τ' with
  | @node x e ch ih =>
    cases x with
    | none =>
      cases e with
      | up a =>
        set y₀ : Σ y : ((rootedCopy G Φ s).mult none (ULift.up a)).support,
            Fin ((rootedCopy G Φ s).mult none (ULift.up a) y) :=
          ⟨⟨some ⟨s, a⟩, by simp⟩, ⟨0, zero_lt_rootedCopy_mult_none s (ULift.up a)⟩⟩
        have hm : (rootedCopy G Φ s).derivMass (maskedTable G Φ P δ s (oneStartWeight s))
            (Derivation.node (G := rootedCopy G Φ s) (R := none) (ULift.up a) ch) =
            (rootedCopy G Φ s).derivMass (maskedTable G Φ P δ s (oneStartWeight s))
              (ch y₀.1.1 y₀.2) := by
          rw [derivMass_node_eq_prod_ref, Fintype.prod_eq_single y₀
            (fun y hy => absurd (eq_rootRef s a y) hy)]
          change 1 * _ = _
          rw [one_mul]
          rfl
        rw [hm] at h ⊢
        exact ih y₀.1.1 y₀.2 h
    | some x =>
      rw [derivMass_node_eq_prod_ref] at h ⊢
      have he : maskedTable G Φ P δ s (oneStartWeight s) (some x) e = P x.1 e.1 := by
        have h1 := left_ne_zero_of_mul h
        change (if δ x.1 e.1 e.2 = x.2 then P x.1 e.1 else 0) ≠ 0 at h1
        change (if δ x.1 e.1 e.2 = x.2 then P x.1 e.1 else 0) = _
        rw [if_pos (by by_contra hc; exact h1 (if_neg hc))]
      have hch := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
      rw [he]
      change _ = G.derivMass P (Derivation.node (e : ReplicatedProduction G Φ x.1).1
        ((G.childrenEquiv _).symm fun z =>
          forget s (ch (refToCopy (e : ReplicatedProduction G Φ x.1) z).1.1
            (refToCopy (e : ReplicatedProduction G Φ x.1) z).2)))
      rw [derivMass_node_eq_prod_ref, Equiv.apply_symm_apply,
        ← Equiv.prod_comp (refEquiv (e : ReplicatedProduction G Φ x.1))]
      refine congrArg (P x.1 e.1 * ·) (Finset.prod_congr rfl fun z _ => ?_)
      exact ih _ _ (hch _ (Finset.mem_univ _))

/-- **Forgetting is injective on the constrained grammar at the start weight `1`**: two derivations
of its live part from the root with the same image are equal; any transition. Here the tree totals
of the row function are finite and the root's tree total is nonzero. -/
theorem forget_liveEmbed_injective_of_oneStartWeight
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s (oneStartWeight s)) none ≠ 0)
    (hP : ∀ R, G.extinctionVector P R ≠ ⊤) :
    Function.Injective fun τ' : (constrainedGrammar P δ s (oneStartWeight s) hs).Derivation
        ((rootedCopy G Φ s).liveStart _ none) =>
      (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') : G.Derivation s) := by
  classical
  intro τ₁ τ₂ h
  simp only at h
  by_contra hne
  set ω := (rootedCopy G Φ s).productiveTable (maskedTable G Φ P δ s (oneStartWeight s))
  have hmass : ∀ τ' : (constrainedGrammar P δ s (oneStartWeight s) hs).Derivation
      ((rootedCopy G Φ s).liveStart _ none),
      (rootedCopy G Φ s).derivMass ω (liveEmbed _ none (constrainedGrammar_h0 hs) τ') =
        G.derivMass P (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ')) ∧
      (rootedCopy G Φ s).derivMass ω (liveEmbed _ none (constrainedGrammar_h0 hs) τ') ≠ 0 := by
    intro τ'
    have hne0 : (rootedCopy G Φ s).derivMass ω (liveEmbed _ none (constrainedGrammar_h0 hs) τ') ≠
        0 := by
      rw [derivMass_liveEmbed]
      exact derivMass_ne_zero (fun R p => liveTable_ne_zero _ _ _ R p) τ'
    refine ⟨?_, hne0⟩
    rw [derivMass_productiveTable] at hne0 ⊢
    exact derivMass_maskedTable_oneStartWeight_of_ne_zero P δ s _ hne0
  obtain ⟨τ, hτdef⟩ : ∃ τ : G.Derivation s,
      τ = forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ₁) := ⟨_, rfl⟩
  have hne' : liveEmbed _ none (constrainedGrammar_h0 hs) τ₁ ≠
      liveEmbed _ none (constrainedGrammar_h0 hs) τ₂ := fun h' => hne (liveEmbed_injective h')
  have hfib := tsum_fiber_none_eq s (maskedTable G Φ P δ s (oneStartWeight s)) τ
  have hle : ∑ τ'' ∈ {liveEmbed _ none (constrainedGrammar_h0 hs) τ₁,
      liveEmbed _ none (constrainedGrammar_h0 hs) τ₂},
      (if forget s τ'' = τ then (rootedCopy G Φ s).derivMass
        (maskedTable G Φ P δ s (oneStartWeight s)) τ'' else 0) ≤
      ∑' a : Φ s, maskedTable G Φ P δ s (oneStartWeight s) none (ULift.up a) * fiberMass s _ τ a :=
    hfib ▸ ENNReal.sum_le_tsum _
  rw [Finset.sum_pair hne'] at hle
  split_ifs at hle with h1 h2 h2
  rotate_left
  · exact absurd (h.symm.trans hτdef.symm) h2
  · exact absurd hτdef.symm h1
  · exact absurd hτdef.symm h1
  simp_rw [← derivMass_productiveTable (maskedTable G Φ P δ s (oneStartWeight s))] at hle
  rw [(hmass τ₁).1, (hmass τ₂).1, ← h, ← hτdef] at hle
  have hsum : ∑' a : Φ s, maskedTable G Φ P δ s (oneStartWeight s) none (ULift.up a) *
      fiberMass s (maskedTable G Φ P δ s (oneStartWeight s)) τ a = G.derivMass P τ := by
    rw [tsum_eq_single (evalState δ τ) fun a ha => by
      rw [fiberMass_maskedTable, if_neg (Ne.symm ha), mul_zero]]
    rw [fiberMass_maskedTable, if_pos rfl]
    exact one_mul _
  rw [hsum] at hle
  have h0 : G.derivMass P τ ≠ 0 := by
    have := (hmass τ₁).2
    rwa [(hmass τ₁).1, ← hτdef] at this
  have htop : G.derivMass P τ ≠ ⊤ :=
    ne_top_of_le_ne_top (hP s) ((ENNReal.le_tsum τ).trans (tsum_derivMass P s).le)
  have : G.derivMass P τ + G.derivMass P τ ≤ G.derivMass P τ + 0 := by rwa [add_zero]
  exact h0 (le_antisymm ((ENNReal.add_le_add_iff_left htop).mp this) zero_le)

/-- **Forgetting reaches every derivation of nonzero mass**: at the start weight `1`, every
derivation `τ` of `G` from `s` with `P(τ) ≠ 0` is the image of a derivation of the constrained
grammar from its root. -/
theorem exists_forget_liveEmbed_eq_of_oneStartWeight
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s (oneStartWeight s)) none ≠ 0)
    (τ : G.Derivation s) (hτ : G.derivMass P τ ≠ 0) :
    ∃ τ' : (constrainedGrammar P δ s (oneStartWeight s) hs).Derivation
        ((rootedCopy G Φ s).liveStart _ none),
      (forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') : G.Derivation s) = τ := by
  classical
  have hfib := tsum_fiber_none_eq s (maskedTable G Φ P δ s (oneStartWeight s)) τ
  have hpos : ∑' a : Φ s, maskedTable G Φ P δ s (oneStartWeight s) none (ULift.up a) *
      fiberMass s (maskedTable G Φ P δ s (oneStartWeight s)) τ a ≠ 0 := by
    refine fun h => hτ ?_
    have := ENNReal.tsum_eq_zero.mp h (evalState δ τ)
    rw [fiberMass_maskedTable, if_pos rfl] at this
    exact (one_mul _).symm.trans this
  rw [← hfib] at hpos
  obtain ⟨τ'', hτ''⟩ := not_forall.mp fun h => hpos (ENNReal.tsum_eq_zero.mpr h)
  have hf : forget s τ'' = τ := by
    by_contra hc
    exact hτ'' (if_neg hc)
  rw [if_pos hf, ← derivMass_productiveTable] at hτ''
  obtain ⟨τ', rfl⟩ := exists_liveEmbed_eq (h0 := constrainedGrammar_h0 hs) τ''
    (isLive_self _ none) hτ''
  exact ⟨τ', hf⟩

/-! ### The forgotten law of a constrained grammar -/

/-- **The tree totals of the productive table of a proper law's masked table are finite** at the
root and at every copy, where the root's total under the masked table is finite. -/
theorem extinctionVector_productiveTable_maskedTable_ne_top (Q : G.ProperLaw) {π : Φ s → ℝ≥0∞}
    (hroot : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ ⊤)
    (x : Option (Σ R : V, Φ R)) :
    (rootedCopy G Φ s).extinctionVector
      ((rootedCopy G Φ s).productiveTable (maskedTable G Φ Q.rows δ s π)) x ≠ ⊤ := by
  rw [extinctionVector_productiveTable]
  cases x with
  | none => exact hroot
  | some x =>
    rw [extinctionVector_maskedTable_some]
    exact ne_top_of_le_ne_top (extinctionVector_ne_top Q x.1)
      (evalProb_le_extinctionVector _ _ _ _)

open Classical in
/-- **The forgotten law of a constrained grammar**: for a transition `δ` and a start weight `π`, the
law of a proper law `Q` on the constrained grammar, forgotten to `G`, gives the derivation `τ` from
`s` the mass `π(state of τ)·Q(τ)/Σ_τ' π(state of τ')·Q(τ')`. Here the root's tree total under the
masked table is nonzero and finite. -/
theorem tsum_liveLaw_forget_maskedTable (Q : G.ProperLaw) {π : Φ s → ℝ≥0∞}
    (hs : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ 0)
    (hroot : (rootedCopy G Φ s).extinctionVector (maskedTable G Φ Q.rows δ s π) none ≠ ⊤)
    (τ : G.Derivation s) :
    ∑' τ' : (constrainedGrammar Q.rows δ s π hs).Derivation
        ((rootedCopy G Φ s).liveStart _ none),
      (if forget s (liveEmbed _ none (constrainedGrammar_h0 hs) τ') = τ then
        (constrainedGrammar Q.rows δ s π hs).derivMass
          ((rootedCopy G Φ s).liveLaw _ none (constrainedGrammar_h0 hs)
            fun x _ => extinctionVector_productiveTable_maskedTable_ne_top δ s Q hroot x).rows τ'
        else 0) =
      π (evalState δ τ) * G.derivMass Q.rows τ /
        ∑' τ' : G.Derivation s, π (evalState δ τ') * G.derivMass Q.rows τ' := by
  refine (tsum_liveLaw_forget s (maskedTable G Φ Q.rows δ s π) hs hroot τ).trans ?_
  rw [extinctionVector_maskedTable_none_eq_tsum, tsum_eq_single (evalState δ τ) fun a ha => by
    rw [fiberMass_maskedTable, if_neg (Ne.symm ha), mul_zero], fiberMass_maskedTable, if_pos rfl]
  rfl

/-- **The root of the constrained grammar of an automaton accepting every state carries the
finishing mass**: `Z(root) = q_P(s)`; any row function and transition. -/
theorem extinctionVector_maskedTable_oneStartWeight :
    (rootedCopy G Φ s).extinctionVector (maskedTable G Φ P δ s (oneStartWeight s)) none =
      G.extinctionVector P s := by
  rw [extinctionVector_maskedTable_none_eq_tsum, ← tsum_derivMass]
  exact tsum_congr fun τ => one_mul _

open Classical in
/-- **Conditioning on finishing is the constraint by an automaton accepting every state**: for a
proper law with `q(s) > 0` and any transition, the law on the constrained grammar at the start
weight `1`, forgotten to `G`, is the conditioned law `τ ↦ Q(τ)/q(s)`. With the height transition
this is the uncapped height automaton, with the node count the uncapped node counter. -/
theorem tsum_liveLaw_forget_oneStartWeight (Q : G.ProperLaw) (hs : G.extinctionVector Q.rows s ≠ 0)
    (τ : G.Derivation s) :
    ∑' τ' : (constrainedGrammar Q.rows δ s (oneStartWeight s)
          ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)).Derivation
        ((rootedCopy G Φ s).liveStart _ none),
      (if forget s (liveEmbed _ none (constrainedGrammar_h0
          ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)) τ') = τ then
        (constrainedGrammar Q.rows δ s (oneStartWeight s)
          ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs)).derivMass
          ((rootedCopy G Φ s).liveLaw _ none (constrainedGrammar_h0
            ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne hs))
            fun x _ => extinctionVector_productiveTable_maskedTable_ne_top δ s Q
              ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne
                (extinctionVector_ne_top Q s)) x).rows τ'
        else 0) =
      G.derivMass Q.rows τ / G.extinctionVector Q.rows s := by
  rw [tsum_liveLaw_forget_maskedTable δ s Q _
      ((extinctionVector_maskedTable_oneStartWeight Q.rows δ s).trans_ne
        (extinctionVector_ne_top Q s)),
    ← extinctionVector_maskedTable_none_eq_tsum,
    extinctionVector_maskedTable_oneStartWeight]
  exact congrArg (· / _) (one_mul _)

/-- **Exactness on the constrained grammar of a counting automaton**, formed from a proper law:
where every rule of `G` has finitely many productions, for a transition on the states `ℕ` whose
value exceeds every child state (the height, the node count), at any start weight at which the
automaton is not refused, a charge positive on every production and a share profile with the
positive rule floor (RF) at the fresh start: the profile is exact, its solved charge is the only
solved charge, and its pricing output finishes. No charge floor. -/
theorem constrainedGrammar_exact_of_lt (hrow : G.HasFiniteProductions) (Q : G.ProperLaw)
    {δ : ∀ R (p : G.Production R), ValueTuple G (fun _ => ℕ) p → ℕ} {π₁ : ℕ → ℝ≥0∞}
    (hδ : ∀ R (p : G.Production R) (c : ValueTuple G (fun _ => ℕ) p) z, c z < δ R p c)
    (hs : (rootedCopy G (fun _ => ℕ) s).extinctionVector
      (maskedTable G (fun _ => ℕ) Q.rows δ s π₁) none ≠ 0)
    {γL : ∀ x, (constrainedGrammar Q.rows δ s π₁ hs).Production x → ℝ≥0}
    (hγ : (constrainedGrammar Q.rows δ s π₁ hs).IsPositiveCharge γL)
    {m : ∀ x, (constrainedGrammar Q.rows δ s π₁ hs).Production x → ℝ≥0∞}
    (hm : (constrainedGrammar Q.rows δ s π₁ hs).IsShareProfile m)
    (hrf : ∀ hx, ∑' p, m ⟨none, hx⟩ p / (γL ⟨none, hx⟩ p : ℝ≥0∞) ≠ ⊤) :
    (constrainedGrammar Q.rows δ s π₁ hs).IsExactProfile γL m ∧
      (∀ y, (constrainedGrammar Q.rows δ s π₁ hs).IsSolvedCharge γL m y ↔
        y = (constrainedGrammar Q.rows δ s π₁ hs).chargedLfp γL m) ∧
      (constrainedGrammar Q.rows δ s π₁ hs).IsFinishing
        ((constrainedGrammar Q.rows δ s π₁ hs).pricingOutput γL m
          ((constrainedGrammar Q.rows δ s π₁ hs).chargedLfp γL m)) := by
  have hWF := isClassWF_constrainedGrammar (Φ := fun _ => ℕ) Q.rows δ s π₁
    (α := ℕ) (fun _ h => h) hδ hs
  have hG := productive_livePart (G := rootedCopy G (fun _ => ℕ) s) _ none
    (constrainedGrammar_h0 hs)
  have hrf' : (constrainedGrammar Q.rows δ s π₁ hs).HasPositiveRuleFloor γL m := by
    rintro ⟨x, hx⟩
    cases x with
    | none => exact hrf hx
    | some x =>
      have := finite_production_constrainedGrammar_of_lt hrow hδ hs x.1 x.2 hx
      have := Fintype.ofFinite ((constrainedGrammar Q.rows δ s π₁ hs).Production
        ⟨some x, hx⟩)
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun p _ => ENNReal.div_ne_top (hm.1 _ p).2
        (ENNReal.coe_ne_zero.mpr (hγ _ p).ne')
  refine ⟨isExactProfile_of_isClassWF hWF hG hγ hm hrf',
    fun y => isSolvedCharge_iff_eq_chargedLfp_of_isClassWF hWF hG hγ hm hrf', ?_⟩
  exact (isSolvedCharge_chargedLfp hG hm.1 hrf').isFinishing_pricingOutput_of_isClassWF
    hWF hG hm.1 fun R => (hm.2 R).le

open Classical in
/-- **The evaluation probability of the node counter** is the size law:
`P_size(R, n) = Σ_{|τ| = n} P(τ)`. -/
theorem evalProb_sizeStep (R : V) (n : ℕ) :
    evalProb P (sizeStep G) R n =
      ∑' τ : G.Derivation R, if τ.nodeCount = n then G.derivMass P τ else 0 := by
  unfold evalProb
  simp_rw [evalState_sizeStep]

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
