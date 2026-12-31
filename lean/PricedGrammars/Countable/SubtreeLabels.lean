/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.AutomatonCopy
public import PricedGrammars.Countable.LivePartDerivations
public import PricedGrammars.Countable.NarrowDrawLaw
import PricedGrammars.Countable.PricedLawUnderFloor
import PricedGrammars.Countable.ValueRefinement

/-!
# Labelling every node by its whole subtree

On a countable skeleton `G` whose rules all have derivations, label every node by its whole
subtree: the values at `R` are the derivations from `R`, a countable set, and the *subtree
transition* gives a production with children `c` the derivation `node p c`. The masked table of this
transition at the all-ones rows with a start weight `μ` on the derivations from `s` (the *subtree
table*) gives a derivation `τ` fibre mass `1` at its own label and `0` elsewhere. So:

* every law `μ` on the derivations from `s` is the narrowed draw law of the subtree table — the
  image under forgetting the labels of the named law of the narrowed part of the table: every law
  on derivations is a forgotten image;
* on the narrowed part of the subtree table, at a charge with a floor and a positive charge at the
  fresh start, the named law is priced by a share profile iff `μ` has finite expected charge
  `Σ_τ μ(τ)·Γ(τ) < ∞`, and then by exactly one exact profile.

## Main definitions

* `CountableSkeleton.LabeledCopy.subtreeStep` — the subtree transition.
* `CountableSkeleton.LabeledCopy.subtreeTable` — its masked table at the all-ones rows and a start
  weight.

## Main results

* `CountableSkeleton.LabeledCopy.evalState_subtreeStep` — the state of a derivation is itself.
* `CountableSkeleton.LabeledCopy.drawLaw_subtreeTable` — every law on the derivations from `s` is
  the narrowed draw law of its subtree table.
* `CountableSkeleton.LabeledCopy.expectedCharge_subtreeLaw_root` — the expected charge of the
  named law of the narrowed part at the root is `Σ_τ μ(τ)·(Γ(τ) + γ₀)`.
* `CountableSkeleton.LabeledCopy.exists_chart_eq_subtreeLaw_iff` — under a charge floor and
  `γ₀ > 0`, some share profile of the narrowed part prices the named law iff
  `Σ_τ μ(τ)·Γ(τ) < ∞`.
* `CountableSkeleton.LabeledCopy.subtreeLabels_forgottenImage_and_pricing_narrowPart` — the two
  together.

## Modeling decisions

* **Every rule has a derivation** (`[∀ R, Nonempty (G.Derivation R)]`, i.e. `G` productive): the
  rooted labelled copy needs a value at every rule.
* **Nothing is installed.** The subtree table's root row is the given law `μ`; the named law is read
  off the table; the share profile that prices it is a theorem (the door), not a construction.
* **The charge** on the narrowed part is the copy charge (`γ` at a copy, `γ₀ > 0` at the fresh
  start).

## Scope

* Only productive skeletons are treated (the values at a rule are its derivations).
* The pricing statement is on the narrowed part of the subtree table; the whole copy carries
  productions of zero row and is not priced.

## Tags

labelled copy, subtree, forgetting, draw law, door, expected charge, charge floor
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

universe u v

theorem derivMass_one {V : Type*} {G : CountableSkeleton V} {R : V} (τ : G.Derivation R) :
    G.derivMass (fun _ _ => 1) τ = 1 := by
  induction τ with
  | @node R p ch ih =>
    rw [derivMass_node, one_mul]
    exact Finset.prod_eq_one fun S _ => Finset.prod_eq_one fun i _ => ih S i

namespace LabeledCopy

variable {V : Type u} {G : CountableSkeleton.{u, v} V} [∀ R, Nonempty (G.Derivation R)]

variable (G) in
/-- **The subtree transition**: a production `p` with children `c` gives the derivation
`node p c`. -/
def subtreeStep : ∀ R (p : G.Production R), ValueTuple G (fun R => G.Derivation R) p →
    G.Derivation R :=
  fun _ p c => .node p ((G.childrenEquiv p).symm c)

omit [∀ R, Nonempty (G.Derivation R)] in
/-- **The state of a derivation under the subtree transition is the derivation itself.** -/
theorem evalState_subtreeStep {R : V} (τ : G.Derivation R) : evalState (subtreeStep G) τ = τ := by
  induction τ with
  | @node R p ch ih =>
    rw [evalState_node]
    have h : (fun z => evalState (subtreeStep G) (G.childrenEquiv p ch z)) = G.childrenEquiv p ch :=
      funext fun z => ih z.1.1 z.2
    change Derivation.node p ((G.childrenEquiv p).symm
      (fun z => evalState (subtreeStep G) (G.childrenEquiv p ch z))) = _
    rw [h, Equiv.symm_apply_apply]

variable (G) in
/-- **The subtree table** of a start weight `μ` on the derivations from `s`: the masked table of the
subtree transition at the all-ones rows. -/
abbrev subtreeTable (s : V) (μ : G.Derivation s → ℝ≥0∞) :
    ∀ x, (rootedCopy G (fun R => G.Derivation R) s).Production x → ℝ≥0∞ :=
  maskedTable G (fun R => G.Derivation R) (fun _ _ => 1) (subtreeStep G) s μ

variable (s : V)

open Classical in
theorem fiberMass_subtreeTable (μ : G.Derivation s → ℝ≥0∞) {R : V} (τ a : G.Derivation R) :
    fiberMass s (subtreeTable G s μ) τ a = if τ = a then 1 else 0 := by
  rw [fiberMass_maskedTable, evalState_subtreeStep, derivMass_one]

theorem extinctionVector_subtreeTable_some (μ : G.Derivation s → ℝ≥0∞) (R : V)
    (a : G.Derivation R) :
    (rootedCopy G (fun R => G.Derivation R) s).extinctionVector (subtreeTable G s μ)
      (some ⟨R, a⟩) = 1 := by
  classical
  rw [extinctionVector_rootedCopy_some]
  simp_rw [fiberMass_subtreeTable]
  rw [tsum_eq_single a fun τ hτ => if_neg hτ, if_pos rfl]

theorem extinctionVector_subtreeTable_none (μ : PMF (G.Derivation s)) :
    (rootedCopy G (fun R => G.Derivation R) s).extinctionVector (subtreeTable G s μ) none = 1 := by
  rw [(isWeightTableOn_maskedTable _ _ s _).extinctionVector_none]
  simp_rw [extinctionVector_subtreeTable_some, mul_one]
  exact μ.tsum_coe

theorem subtreeTable_h0 (μ : PMF (G.Derivation s)) (x : Option (Σ R : V, G.Derivation R)) :
    (rootedCopy G (fun R => G.Derivation R) s).extinctionVector (subtreeTable G s μ) x ≠ 0 := by
  rcases x with _ | ⟨R, a⟩
  · rw [extinctionVector_subtreeTable_none]; exact one_ne_zero
  · rw [extinctionVector_subtreeTable_some]; exact one_ne_zero

theorem subtreeTable_htop (μ : PMF (G.Derivation s)) (x : Option (Σ R : V, G.Derivation R)) :
    (rootedCopy G (fun R => G.Derivation R) s).extinctionVector (subtreeTable G s μ) x ≠ ⊤ := by
  rcases x with _ | ⟨R, a⟩
  · rw [extinctionVector_subtreeTable_none]; exact ENNReal.one_ne_top
  · rw [extinctionVector_subtreeTable_some]; exact ENNReal.one_ne_top

/-- **Every law on derivations is a forgotten image**: the narrowed draw law of the subtree table of
a law `μ` on the derivations from `s` — the named law of the narrowed part of the table read
through forgetting the labels — is `μ`. -/
theorem drawLaw_subtreeTable (μ : PMF (G.Derivation s)) :
    drawLawN (fun R => G.Derivation R) s (subtreeTable G s μ) (subtreeTable_h0 s μ none)
      (subtreeTable_htop s μ none) = μ := by
  classical
  ext τ
  rw [drawLawN_apply_eq_fiberMass, extinctionVector_subtreeTable_none, div_one]
  simp_rw [fiberMass_subtreeTable]
  rw [tsum_eq_single τ fun a ha => by rw [if_neg (Ne.symm ha), mul_zero], if_pos rfl, mul_one]
  rfl

/-! ### The pricing of the subtree law -/

variable (μ : PMF (G.Derivation s))

/-- **The expected charge of the subtree law at the root** (the named law of the narrowed part of
the subtree table) is `Σ_τ μ(τ)·(Γ(τ) + γ₀)`, `μ` a law on the derivations from `s` and `γ₀` the
charge at the fresh start. -/
theorem expectedCharge_subtreeLaw_root (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0) :
    ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
        (subtreeTable_h0 s μ none)).expectedCharge
      (fun x e => copyCharge (fun R => G.Derivation R) γ s γ₀ x.1 e.1)
      ((rootedCopy G (fun R => G.Derivation R) s).narrowLaw (subtreeTable G s μ) none
        (subtreeTable_h0 s μ none) (subtreeTable_htop s μ none)).rows
      ((rootedCopy G (fun R => G.Derivation R) s).liveStart
        ((rootedCopy G (fun R => G.Derivation R) s).productiveTable (subtreeTable G s μ)) none) =
      ∑' τ, μ τ * (τ.accumulatedCharge γ + γ₀) := by
  classical
  refine (expectedCharge_liveLaw (G := rootedCopy G (fun R => G.Derivation R) s)
    (h0 := extinctionVector_ne_zero_of_isLive_productiveTable (subtreeTable_h0 s μ none))
    (copyCharge (fun R => G.Derivation R) γ s γ₀)
    (productiveTable_htop (subtreeTable_htop s μ none)) _).trans ?_
  rw [liveStart, extinctionVector_productiveTable, extinctionVector_subtreeTable_none, div_one]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_none]
  refine tsum_congr fun τ => ?_
  simp_rw [fiberMass_subtreeTable]
  rw [tsum_eq_single τ fun a ha => by rw [if_neg (Ne.symm ha), mul_zero], if_pos rfl, mul_one]
  rfl

/-- **The expected charge of the subtree law at a kept copy** `⟨R, a⟩` (under the named law of the
narrowed part of the subtree table) is `Γ(a)`, which is finite
(`CountableSkeleton.Derivation.accumulatedCharge_ne_top`). -/
theorem expectedCharge_subtreeLaw_some (γ : ∀ R, G.Production R → ℝ≥0) (γ₀ : ℝ≥0) {R : V}
    (a : G.Derivation R)
    (h : IsKept (G := rootedCopy G (fun R => G.Derivation R) s) (subtreeTable G s μ) none
      (some ⟨R, a⟩)) :
    ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
        (subtreeTable_h0 s μ none)).expectedCharge
      (fun x e => copyCharge (fun R => G.Derivation R) γ s γ₀ x.1 e.1)
      ((rootedCopy G (fun R => G.Derivation R) s).narrowLaw (subtreeTable G s μ) none
        (subtreeTable_h0 s μ none) (subtreeTable_htop s μ none)).rows ⟨some ⟨R, a⟩, h⟩ =
      a.accumulatedCharge γ := by
  classical
  refine (expectedCharge_liveLaw (G := rootedCopy G (fun R => G.Derivation R) s)
    (h0 := extinctionVector_ne_zero_of_isLive_productiveTable (subtreeTable_h0 s μ none))
    (copyCharge (fun R => G.Derivation R) γ s γ₀)
    (productiveTable_htop (subtreeTable_htop s μ none)) ⟨some ⟨R, a⟩, h⟩).trans ?_
  rw [extinctionVector_productiveTable, extinctionVector_subtreeTable_some, div_one]
  simp_rw [derivMass_productiveTable]
  rw [tsum_derivMass_mul_accumulatedCharge_some]
  simp_rw [fiberMass_subtreeTable]
  rw [tsum_eq_single a fun τ hτ => by rw [if_neg hτ, zero_mul], if_pos rfl, one_mul]

/-- **The subtree law is a pricing iff its law has finite expected charge**: at a charge `γ` with a
floor and a positive charge `γ₀` at the fresh start, some share profile of the narrowed part of the
subtree table prices its named law iff `Σ_τ μ(τ)·Γ(τ) < ∞`; in that case exactly one exact share
profile prices it, the named law's read-off (`CountableSkeleton.door_narrowLaw`). -/
theorem exists_chart_eq_subtreeLaw_iff {γ : ∀ R, G.Production R → ℝ≥0} (hfl : G.HasChargeFloor γ)
    {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀) :
    (∃ m, ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none)).IsShareProfile m ∧
        ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none)).chart
          (fun x e => copyCharge (fun R => G.Derivation R) γ s γ₀ x.1 e.1) m =
        ((rootedCopy G (fun R => G.Derivation R) s).narrowLaw (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none) (subtreeTable_htop s μ none)).rows) ↔
      ∑' τ, μ τ * τ.accumulatedCharge γ ≠ ⊤ := by
  obtain ⟨hprod, -, -, -, hdoor⟩ := door_narrowLaw (G := rootedCopy G (fun R => G.Derivation R) s)
    (subtreeTable G s μ) none (subtreeTable_h0 s μ none) (subtreeTable_htop s μ none)
  set L := (rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
    (subtreeTable_h0 s μ none)
  set γL : ∀ x, L.Production x → ℝ≥0 :=
    fun x e => copyCharge (fun R => G.Derivation R) γ s γ₀ x.1 e.1
  have hflL : L.HasChargeFloor γL := by
    obtain ⟨c, hc, hle⟩ := hasChargeFloor_copyCharge (Φ := fun R => G.Derivation R) hfl hγ₀ s
    exact ⟨c, hc, fun x e => hle x.1 e.1⟩
  have hsplit : ∑' τ, μ τ * (τ.accumulatedCharge γ + γ₀) =
      ∑' τ, μ τ * τ.accumulatedCharge γ + γ₀ := by
    simp_rw [mul_add]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  constructor
  · rintro ⟨m, hm, hc⟩
    have hfin := (safe_pricing_finishing_of_hasChargeFloor hprod hm hflL).2.1
      ((rootedCopy G (fun R => G.Derivation R) s).liveStart
        ((rootedCopy G (fun R => G.Derivation R) s).productiveTable (subtreeTable G s μ)) none)
    rw [show L.pricingOutput γL m (L.chargedLfp γL m) = _ from hc,
      expectedCharge_subtreeLaw_root, hsplit] at hfin
    exact fun h => hfin (by rw [h, top_add])
  · intro hμ
    have hQ : L.HasFiniteExpectedCharge γL ((rootedCopy G (fun R => G.Derivation R) s).narrowLaw
        (subtreeTable G s μ) none (subtreeTable_h0 s μ none)
          (subtreeTable_htop s μ none)).rows := by
      rintro ⟨x, hx⟩
      rcases x with _ | ⟨R, a⟩
      · change L.expectedCharge γL _ ((rootedCopy G (fun R => G.Derivation R) s).liveStart
          ((rootedCopy G (fun R => G.Derivation R) s).productiveTable (subtreeTable G s μ))
            none) ≠ ⊤
        rw [expectedCharge_subtreeLaw_root, hsplit]
        exact ENNReal.add_ne_top.mpr ⟨hμ, ENNReal.coe_ne_top⟩
      · rw [expectedCharge_subtreeLaw_some]
        exact Derivation.accumulatedCharge_ne_top γ a
    obtain ⟨hm, -, hc⟩ := (hdoor γL hflL hQ _).mpr rfl
    exact ⟨_, hm, hc⟩

/-- **Subtree labels, whole, on the narrowed part**: every law `μ` on the derivations from `s` is
the forgotten image (narrowed draw law) of its subtree table; and at a charge with a floor and a
charge `γ₀ > 0` at the fresh start, some share profile of the narrowed part prices the table's named
law iff `Σ_τ μ(τ)·Γ(τ) < ∞`. -/
theorem subtreeLabels_forgottenImage_and_pricing_narrowPart {γ : ∀ R, G.Production R → ℝ≥0}
    (hfl : G.HasChargeFloor γ) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀) :
    drawLawN (fun R => G.Derivation R) s (subtreeTable G s μ) (subtreeTable_h0 s μ none)
        (subtreeTable_htop s μ none) = μ ∧
      ((∃ m, ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none)).IsShareProfile m ∧
        ((rootedCopy G (fun R => G.Derivation R) s).narrowPart (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none)).chart
          (fun x e => copyCharge (fun R => G.Derivation R) γ s γ₀ x.1 e.1) m =
        ((rootedCopy G (fun R => G.Derivation R) s).narrowLaw (subtreeTable G s μ) none
          (subtreeTable_h0 s μ none) (subtreeTable_htop s μ none)).rows) ↔
      ∑' τ, μ τ * τ.accumulatedCharge γ ≠ ⊤) :=
  ⟨drawLaw_subtreeTable s μ, exists_chart_eq_subtreeLaw_iff s μ hfl hγ₀⟩

end LabeledCopy

end CountableSkeleton

end PricedGrammars

end
