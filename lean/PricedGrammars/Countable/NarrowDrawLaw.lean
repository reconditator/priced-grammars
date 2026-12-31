/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PricedGrammars.Countable.LivePartDerivations
public import PricedGrammars.Countable.NarrowPart
public import PricedGrammars.Countable.PointingTable
import PricedGrammars.Countable.DrawLaw
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.NarrowPartDerivations
import PricedGrammars.Countable.PricedLawUnderFloor

/-!
# The draw law through the narrowed live part

Let `ω` be a table on a countable skeleton whose tree total `Z_ω(s)` at a start `s` is nonzero and
finite. The *narrowed derivation law* from `s` is the law of the derivation from the start under
the named law of the narrowed live part (`CountableSkeleton.narrowPart`), embedded in the
skeleton: it gives a derivation `τ` the mass `Π_{u∈τ} ω(p_u)/Z_ω(s)`, with no hypothesis on any
rule other than the start. On the rooted labelled copy, forgetting the narrowed derivation law
from the root gives the *narrowed draw law* `drawLawN`, the draw law of a table on the copy: its
theory has the tree total of the root, nonzero and finite, as its only hypothesis on the tree
totals.

## Main definitions

* `CountableSkeleton.narrowDerivPMF` — the narrowed derivation law, a `PMF` on the derivations of
  the skeleton from the start.
* `CountableSkeleton.LabeledCopy.drawLawN` — the narrowed draw law, a `PMF` on the derivations of
  `G` from `s`.

## Main results

* `CountableSkeleton.narrowDerivPMF_apply` — the narrowed derivation law gives `τ` the mass
  `ω(τ)/Z_ω(s)`.
* `CountableSkeleton.LabeledCopy.drawLawN_apply_eq_tsum_namedLaw`,
  `CountableSkeleton.LabeledCopy.drawLawN_apply`,
  `CountableSkeleton.LabeledCopy.drawLawN_apply_eq_fiberMass` — the fibre-sum formulas: over the
  named law of the narrowed part, over the table divided by `Z_ω(root)`, and through the fibre
  masses.
* `CountableSkeleton.LabeledCopy.tsum_drawLawN_mul_nodeCount_add_one`,
  `CountableSkeleton.LabeledCopy.tsum_drawLawN_mul_nodeCount_ne_top` — the expected node count plus
  one is the expected size of the named law of the narrowed part from the root, finite when the
  size-weighted total of `ω` from the root is.
* `CountableSkeleton.LabeledCopy.drawLawN_theory` — the bundle for a weight table with a start
  weight.
* `CountableSkeleton.LabeledCopy.drawLawN_pointingTable_apply`,
  `CountableSkeleton.LabeledCopy.drawLawN_pointingTable` — at the pointing table of a law `P` the
  narrowed draw law is `P(τ)·Σ_{u∈τ} γ(p_u)/y(s)`, `y` the expected charge: for a finishing `P`
  whose pointing table has a nonzero and finite tree total at the root, and for the output `P` of a
  share profile on a productive skeleton with a charge floor; in the second case that tree total is
  proved nonzero and finite, these masses sum to one and the narrowed part drops no live copy.

## Modeling decisions

* **Where the narrowed draw law exists.** It is defined from the named law of the narrowed live
  part, which exists as soon as the start's tree total is nonzero and finite
  (`CountableSkeleton.door_narrowLaw`); copies from which no derivation finishes are not visited
  and need no hypothesis.
* **A probability vector.** The narrowed draw law is a `PMF` on the countable type of derivations;
  masses and expected sizes are sums in `[0, ∞]`.
* **The expected size** is the expected size of the named law on the narrowed part from its
  start, the root; the size identity is stated as "expected node count plus one", with no
  truncated subtraction.
* **Nothing is installed**: the narrowed draw law is a law the drawing layer draws from; it is not
  the output of a pricing built here.

## Scope

A table whose root has tree total `0` or `⊤` has no narrowed draw law here. The per-marked-node
form of the pointing identity is not stated: countable derivations have no type of marked nodes.

## Tags

draw law, narrowed live part, rooted labelled copy, forgetting, named law, fibre sum, pointing
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u v w

namespace PricedGrammars

namespace CountableSkeleton

section NarrowDerivPMF

variable {V : Type*} {G : CountableSkeleton V}

variable (G) in
/-- **The narrowed derivation law** from a start `s` of nonzero, finite tree total: the law of the
derivation from the start under the named law of the narrowed live part, embedded in the
skeleton. -/
def narrowDerivPMF (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V) (hs : G.extinctionVector ω s ≠ 0)
    (hs' : G.extinctionVector ω s ≠ ⊤) : PMF (G.Derivation s) :=
  PMF.map (liveEmbed (G.productiveTable ω) s
      (extinctionVector_ne_zero_of_isLive_productiveTable hs)
      (R := G.liveStart (G.productiveTable ω) s))
    ((narrowPart G ω s hs).derivPMF (narrowLaw G ω s hs hs').rows
      (congrFun (door_narrowLaw ω s hs hs').2.2.2.1 _))

open Classical in
/-- **The narrowed derivation law gives `τ` the mass `ω(τ)/Z_ω(s)`**, with no hypothesis beyond
the start's tree total nonzero and finite. -/
theorem narrowDerivPMF_apply (ω : ∀ R, G.Production R → ℝ≥0∞) (s : V)
    (hs : G.extinctionVector ω s ≠ 0) (hs' : G.extinctionVector ω s ≠ ⊤) (τ : G.Derivation s) :
    narrowDerivPMF G ω s hs hs' τ = G.derivMass ω τ / G.extinctionVector ω s := by
  have hpt : ∀ τ' : (narrowPart G ω s hs).Derivation (G.liveStart (G.productiveTable ω) s),
      (narrowPart G ω s hs).derivMass (narrowLaw G ω s hs hs').rows τ' =
        (narrowPart G ω s hs).derivMass (narrowTable G ω s hs) τ' / G.extinctionVector ω s := by
    intro τ'
    have := derivMass_extinctionDualRows (G := narrowPart G ω s hs) (narrowTable G ω s hs)
      (extinctionVector_liveTable_ne_zero (G.productiveTable ω) s
        (extinctionVector_ne_zero_of_isLive_productiveTable hs))
      (extinctionVector_liveTable_ne_top (G.productiveTable ω) s
        (extinctionVector_ne_zero_of_isLive_productiveTable hs) (productiveTable_htop hs')) τ'
    rw [show (narrowPart G ω s hs).extinctionVector (narrowTable G ω s hs)
        (G.liveStart (G.productiveTable ω) s) = G.extinctionVector ω s from
        extinctionVector_narrowTable ω s hs _] at this
    exact this
  have hsum := tsum_narrowEmbed ω s hs (G.liveStart (G.productiveTable ω) s)
    (fun σ => if σ = τ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hsum
  change _ = ∑' σ : G.Derivation s, (if σ = τ then G.derivMass ω σ else 0) at hsum
  rw [tsum_eq_single τ (fun b hb => if_neg hb), if_pos rfl] at hsum
  rw [narrowDerivPMF]
  erw [PMF.map_apply]
  rw [← hsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ' => ?_
  split_ifs with h1 h2 h2
  · exact (hpt τ').trans (div_eq_mul_inv _ _)
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [zero_mul]

end NarrowDerivPMF

open Classical in
/-- A weighted sum against the image of a probability vector is the weighted sum of the composite
against the probability vector. -/
private theorem tsum_pmf_map_mul {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' b, p.map g b * f b = ∑' a, p a * f (g a) := by
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (g a) fun b hb => by rw [if_neg hb, zero_mul], if_pos rfl]

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} {Φ : V → Type w}
  [∀ R, Countable (Φ R)] [∀ R, Nonempty (Φ R)]

/-! ### The narrowed draw law -/

variable (Φ) in
/-- **The narrowed draw law** of a table `ω` on the rooted labelled copy whose tree total at the
root is nonzero and finite: the narrowed derivation law from the root, forgotten; a probability
vector on the derivations of `G` from `s`. -/
def drawLawN (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
    (hs : (rootedCopy G Φ s).extinctionVector ω none ≠ 0)
    (hs' : (rootedCopy G Φ s).extinctionVector ω none ≠ ⊤) : PMF (G.Derivation s) :=
  PMF.map (forget s) (narrowDerivPMF (rootedCopy G Φ s) ω none hs hs')

variable (s : V) (ω : ∀ x, (rootedCopy G Φ s).Production x → ℝ≥0∞)
  (hs : (rootedCopy G Φ s).extinctionVector ω none ≠ 0)
  (hs' : (rootedCopy G Φ s).extinctionVector ω none ≠ ⊤)

open Classical in
/-- **The narrowed draw law as a fibre sum over the named law of the narrowed part**: it gives `τ`
the sum of the masses, under the named law of the narrowed live part, of the derivations from the
root whose embedding in the copy forgets to `τ`. Here the tree total of the table `ω` at the root is
nonzero and finite. -/
theorem drawLawN_apply_eq_tsum_namedLaw (τ : G.Derivation s) :
    drawLawN Φ s ω hs hs' τ =
      ∑' τ' : (narrowPart (rootedCopy G Φ s) ω none hs).Derivation
          ((rootedCopy G Φ s).liveStart ((rootedCopy G Φ s).productiveTable ω) none),
        (if forget s (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
            (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ') = τ then
          (narrowPart (rootedCopy G Φ s) ω none hs).derivMass
            (narrowLaw (rootedCopy G Φ s) ω none hs hs').rows τ' else 0) := by
  rw [drawLawN, narrowDerivPMF]
  erw [PMF.map_comp, PMF.map_apply]
  refine tsum_congr fun τ' => ?_
  exact if_congr eq_comm rfl rfl

open Classical in
/-- **The fibre-sum formula of the narrowed draw law**: it gives `τ` the total weight
`Σ Π_{u∈τ'} ω(p_u)` of the derivations `τ'` of the copy from the root forgetting to `τ`, divided by
the tree total `Z_ω(root)`. Here the tree total of the table `ω` at the root is nonzero and finite.
-/
theorem drawLawN_apply (τ : G.Derivation s) :
    drawLawN Φ s ω hs hs' τ = ∑' τ' : (rootedCopy G Φ s).Derivation none,
      (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' /
        (rootedCopy G Φ s).extinctionVector ω none else 0) := by
  rw [drawLawN, PMF.map_apply]
  refine tsum_congr fun τ' => ?_
  rw [narrowDerivPMF_apply]
  exact if_congr eq_comm rfl rfl

/-- **The narrowed draw law through the fibre masses**: `τ` has mass
`Σ_a ω(root → ⟨s, a⟩)·(fibre mass of τ at a) / Z_ω(root)`. Here the tree total of the table `ω` at
the root is nonzero and finite. -/
theorem drawLawN_apply_eq_fiberMass (τ : G.Derivation s) :
    drawLawN Φ s ω hs hs' τ =
      (∑' a : Φ s, ω none (ULift.up a) * fiberMass s ω τ a) /
        (rootedCopy G Φ s).extinctionVector ω none := by
  classical
  rw [drawLawN_apply, ← tsum_fiber_none_eq, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun τ' => ?_
  split_ifs
  · rw [div_eq_mul_inv]
  · rw [zero_mul]

/-- **The expected size of the narrowed draw law**: its expected node count plus one is the expected
size of the named law of the narrowed part from the root. Here the tree total of the table `ω` at
the root is nonzero and finite. -/
theorem tsum_drawLawN_mul_nodeCount_add_one :
    ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) + 1 =
      (narrowPart (rootedCopy G Φ s) ω none hs).expectedSize
        (narrowLaw (rootedCopy G Φ s) ω none hs hs').rows
        ((rootedCopy G Φ s).liveStart ((rootedCopy G Φ s).productiveTable ω) none) := by
  have hq : (narrowPart (rootedCopy G Φ s) ω none hs).extinctionVector
      (narrowLaw (rootedCopy G Φ s) ω none hs hs').rows
      ((rootedCopy G Φ s).liveStart ((rootedCopy G Φ s).productiveTable ω) none) = 1 :=
    congrFun (door_narrowLaw ω none hs hs').2.2.2.1 _
  have h1 : ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) =
      ∑' τ', (narrowPart (rootedCopy G Φ s) ω none hs).derivPMF _ hq τ' *
        ((forget s (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
          (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ')).nodeCount : ℝ≥0∞) :=
    (tsum_pmf_map_mul _ _ _).trans (tsum_pmf_map_mul _ _ _)
  rw [← tsum_derivMass_mul_nodeCount_eq _ hq, h1,
    ← PMF.tsum_coe ((narrowPart (rootedCopy G Φ s) ω none hs).derivPMF _ hq),
    ← ENNReal.tsum_add]
  refine tsum_congr fun τ' => ?_
  have hn : ((liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
      (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ').nodeCount : ℝ≥0∞) =
      ((forget s (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
        (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ')).nodeCount : ℝ≥0∞) + 1 := by
    have h : (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
        (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ').nodeCount =
        (forget s (liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
          (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ')).nodeCount + 1 :=
      nodeCount_forget s _
    exact_mod_cast h
  have hm : ((liveEmbed ((rootedCopy G Φ s).productiveTable ω) none
      (extinctionVector_ne_zero_of_isLive_productiveTable hs) τ').nodeCount : ℝ≥0∞) =
      (τ'.nodeCount : ℝ≥0∞) := by
    have h := accumulatedCharge_liveEmbed (ω := (rootedCopy G Φ s).productiveTable ω) (s := none)
      (h0 := extinctionVector_ne_zero_of_isLive_productiveTable hs) (rootedCopy G Φ s).unitCharge τ'
    rw [Derivation.accumulatedCharge_unitCharge] at h
    exact h.trans (Derivation.accumulatedCharge_unitCharge τ')
  change (narrowPart (rootedCopy G Φ s) ω none hs).derivMass _ τ' * _ +
      (narrowPart (rootedCopy G Φ s) ω none hs).derivMass _ τ' =
    (narrowPart (rootedCopy G Φ s) ω none hs).derivMass _ τ' * _
  rw [← hm, hn]
  ring

/-- **The narrowed draw law has finite expected size** when the size-weighted total of `ω` from the
root, `Σ_{τ'} Π_{u∈τ'} ω(p_u)·|τ'|`, is finite. Here the tree total of the table `ω` at the root is
nonzero and finite. -/
theorem tsum_drawLawN_mul_nodeCount_ne_top
    (hsize : ∑' τ' : (rootedCopy G Φ s).Derivation none,
      (rootedCopy G Φ s).derivMass ω τ' * (τ'.nodeCount : ℝ≥0∞) ≠ ⊤) :
    ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) ≠ ⊤ := by
  classical
  have hsum : ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) =
      ∑' τ' : (rootedCopy G Φ s).Derivation none,
        (rootedCopy G Φ s).derivMass ω τ' / (rootedCopy G Φ s).extinctionVector ω none *
          ((forget s τ').nodeCount : ℝ≥0∞) := by
    simp_rw [drawLawN_apply, ← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ' => ?_
    rw [tsum_eq_single (forget s τ') fun τ hτ => by rw [if_neg (Ne.symm hτ), zero_mul]]
    rw [if_pos rfl]
  rw [hsum]
  refine ne_top_of_le_ne_top (b := ∑' τ' : (rootedCopy G Φ s).Derivation none,
      (rootedCopy G Φ s).derivMass ω τ' * (τ'.nodeCount : ℝ≥0∞) *
        ((rootedCopy G Φ s).extinctionVector ω none)⁻¹) ?_ ?_
  · rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hsize (ENNReal.inv_ne_top.mpr hs)
  · refine ENNReal.tsum_le_tsum fun τ' => ?_
    rw [div_eq_mul_inv, mul_right_comm]
    gcongr
    rw [nodeCount_forget s τ']
    exact_mod_cast Nat.le_add_right _ _

open Classical in
/-- **The narrowed draw law of a weight table**: for a weight table with start weight `π` whose tree
total at the root is nonzero and finite, the narrowed draw law is a probability vector on the
derivations of `G` from `s`; it gives `τ` the weight of the derivations of the copy from the root
forgetting to `τ` divided by `Z_ω(root)`; `Z_ω(root) = Σ_a π(a)·Z_ω(⟨s, a⟩)`; its expected node
count plus one is the expected size of the named law of the narrowed part from the root; and that
count is finite when the size-weighted total of `ω` from the root is. -/
theorem drawLawN_theory {π : Φ s → ℝ≥0∞} (hω : IsWeightTableOn Φ s π ω) :
    ∑' τ, drawLawN Φ s ω hs hs' τ = 1 ∧
      (∀ τ : G.Derivation s, drawLawN Φ s ω hs hs' τ =
        ∑' τ' : (rootedCopy G Φ s).Derivation none,
          (if forget s τ' = τ then (rootedCopy G Φ s).derivMass ω τ' /
            (rootedCopy G Φ s).extinctionVector ω none else 0)) ∧
      (rootedCopy G Φ s).extinctionVector ω none =
        ∑' a : Φ s, π a * (rootedCopy G Φ s).extinctionVector ω (some ⟨s, a⟩) ∧
      ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) + 1 =
        (narrowPart (rootedCopy G Φ s) ω none hs).expectedSize
          (narrowLaw (rootedCopy G Φ s) ω none hs hs').rows
          ((rootedCopy G Φ s).liveStart ((rootedCopy G Φ s).productiveTable ω) none) ∧
      (∑' τ' : (rootedCopy G Φ s).Derivation none,
          (rootedCopy G Φ s).derivMass ω τ' * (τ'.nodeCount : ℝ≥0∞) ≠ ⊤ →
        ∑' τ : G.Derivation s, drawLawN Φ s ω hs hs' τ * (τ.nodeCount : ℝ≥0∞) ≠ ⊤) :=
  ⟨PMF.tsum_coe _, drawLawN_apply s ω hs hs', hω.extinctionVector_none,
    tsum_drawLawN_mul_nodeCount_add_one s ω hs hs',
    tsum_drawLawN_mul_nodeCount_ne_top s ω hs hs'⟩

end LabeledCopy

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V}

/-! ### The narrowed draw law of the pointing table -/

/-- **The narrowed draw law of the pointing table is the charge-biased derivation law**: at a
finishing law `Q` whose pointing table has tree total at the root nonzero and finite, the narrowed
draw law gives a derivation `τ` of `G` from `s` the mass `Q(τ)·Σ_{u∈τ} γ(p_u) / y(s)`,
`y = Γ̄^γ_Q`: the charge-pointed law of `Q` with the mark forgotten. -/
theorem drawLawN_pointingTable_apply (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw) (s : V)
    (hfin : G.IsFinishing Q.rows)
    (hs : (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) none ≠ 0)
    (hs' : (rootedCopy G (fun _ => Bool) s).extinctionVector (pointingTable G Q.rows γ s) none ≠
      ⊤)
    (τ : G.Derivation s) :
    drawLawN (fun _ => Bool) s (pointingTable G Q.rows γ s) hs hs' τ =
      G.derivMass Q.rows τ * τ.accumulatedCharge γ / G.expectedCharge γ Q.rows s := by
  rw [drawLawN_apply_eq_fiberMass, tsum_bool, fiberMass_pointingTable, fiberMass_pointingTable,
    extinctionVector_pointingTable_none, extinctionVector_pointingTable_true_eq γ Q s
      (congrFun hfin s)]
  change ((0 : ℝ≥0∞) * _ + 1 * _) / _ = _
  rw [zero_mul, zero_add, one_mul, if_pos rfl]

/-- **Pointing through the door draws the charge-biased derivation law, on the narrowed part**: on
a productive skeleton with a charge floor, at a share profile `sp` with output `P = P_sp` and
`y = Γ̄^γ_P`, the tree total of the pointing table of `P` at the root is nonzero and finite, the
narrowed live part of the table from the root drops no live copy, and the narrowed draw law gives
every derivation `τ` of `G` from `s` the mass `P(τ)·Σ_{u∈τ} γ(p_u)/y(s)`; these masses sum to
one. -/
theorem drawLawN_pointingTable (hG : G.Productive) {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsShareProfile m)
    (s : V) :
    ∃ (hs : (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) none ≠ 0)
      (hs' : (rootedCopy G (fun _ => Bool) s).extinctionVector
          (pointingTable G (G.chart γ m) γ s) none ≠ ⊤),
      (∀ x, (rootedCopy G (fun _ => Bool) s).IsLive (pointingTable G (G.chart γ m) γ s) none x →
        CountableSkeleton.IsKept (pointingTable G (G.chart γ m) γ s) none x) ∧
      (∀ τ : G.Derivation s, drawLawN (fun _ => Bool) s (pointingTable G (G.chart γ m) γ s) hs
          hs' τ =
        G.derivMass (G.chart γ m) τ * τ.accumulatedCharge γ /
          G.expectedCharge γ (G.chart γ m) s) ∧
      ∑' τ : G.Derivation s, G.derivMass (G.chart γ m) τ * τ.accumulatedCharge γ /
        G.expectedCharge γ (G.chart γ m) s = 1 := by
  have hx := isSolvedCharge_chargedLfp_of_hasChargeFloor hG hm hfl
  have hms : ∀ R, G.shareScale m R ≤ 1 := fun R => (hm.2 R).le
  have hfin : G.IsFinishing hx.pricedLaw.rows :=
    isFinishing_of_hasFiniteExpectedSize hx.pricedLaw
      (hx.hasFiniteExpectedSize_pricingOutput hms hfl)
  have h0 := extinctionVector_pointingTable_ne_zero hfl.hasPerRuleChargeFloor.isPositiveCharge
    hx.pricedLaw s hfin
  have htop := extinctionVector_pointingTable_ne_top hx.pricedLaw s hfin
    (hx.hasFiniteExpectedCharge_pricingOutput hms)
  have happ := drawLawN_pointingTable_apply γ hx.pricedLaw s hfin (h0 none) (htop none)
  refine ⟨h0 none, htop none, ((h0_iff _ none).mp fun x _ => h0 x).2, happ, ?_⟩
  rw [← (drawLawN (fun _ => Bool) s (pointingTable G (G.chart γ m) γ s) (h0 none)
    (htop none)).tsum_coe]
  exact (tsum_congr happ).symm

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
