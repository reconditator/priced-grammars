/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.ChargedSolve
public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Skeleton.ComponentStructure
public import PricedGrammars.Solver.SolverCalculus

/-!
# Re-solving after a change of skeleton, charge or shares

`PricedGrammars.ChargedOperator.ChargedSolve` names the solve objects of the charged
operator at shares
`Φ_{γ,m}` at a general charge `γ` and general unnormalised shares `m`;
`PricedGrammars.Skeleton.ComponentStructure` names the down-closure of a rule in the
reference
digraph; `PricedGrammars.Solver.SolverCalculus` names the partial derivatives of the
operator. This file names the objects that a warm-started re-solve talks about when a grammar at
`(γ, m)` is changed into a grammar at `(γ', m')`: the layer left to solve once a reference-closed
set of rules is priced in, the correspondence between the old and the new rules, which new rules
are changed and which are untouched, the carried state, the checked start with its fallback, and
the first-order predictor across a step of the unnormalised shares at a fixed charge.

## Main definitions

* `Skeleton.IsRefClosed` — a set of rules closed under references.
* `Skeleton.layerSkeleton`, `Skeleton.layerCharge`, `Skeleton.layerShares` —
  the layer over a set `Vsol` at values `u`: the rules off `Vsol`, references into `Vsol`
  deleted, charge `γ^u_p = γ_p + Σ_{S ∈ Vsol} c_p(S)·u(S)`, the same unnormalised shares.
* `Skeleton.layerExtend`, `Skeleton.layerRestrict` — a layer state extended by `u`
  on `Vsol`, and an ambient state restricted off `Vsol`.
* `Skeleton.layerPhiAtShares`, `Skeleton.layerChargedLfp` — the layer's
  operator and its from-zero solve.
* `Skeleton.HasNoInLayerRef` — no production of the layer references a layer rule.
* `GrammarChange` — the old rule carried by each new rule (`none` for a new rule).
* `GrammarChange.IsCarriedRule`, `GrammarChange.IsChangedRule`, `GrammarChange.changedRules` —
  a new rule is carried when it has an old origin whose productions, with their references read
  through the origin map, charges and unnormalised shares, match its own under some bijection;
  changed otherwise.
* `Skeleton.unaffectedRulesIn`, `GrammarChange.unaffectedRules`,
  `GrammarChange.cutUnaffectedRules` — the rules whose down-closure avoids a set, read in the
  new skeleton or in its cut skeleton.
* `GrammarChange.carriedState` — the old state carried to the new rules, with chosen
  values on new rules.
* `GrammarChange.refl`, `Skeleton.differingRules` — the identity correspondence on one
  skeleton (a re-charge or a change of unnormalised shares) and the rules where charge or
  unnormalised shares differ.
* `Skeleton.checkedStart`, `Skeleton.boundStart` — a proposed start kept when it
  passes the one-evaluation supersolution check, a fallback otherwise (the structural bound for
  `boundStart`).
* `Skeleton.BracketAbstains` — the tangent bracket at a state abstains when the tangent
  map has real spectral radius at least one.
* `Skeleton.shareStepDifferential`, `Skeleton.shareStepPredictor`,
  `Skeleton.shareStepWarmStart` — along a share step `m → m'` at a fixed charge: the
  first-order change `(1 − J)⁻¹·(∂_mΦ·(m' − m))` built on the share differential
  `Skeleton.shareDifferential`, the predictor `Γ̄ + dΓ̄`, and the checked start built on it.

## Main results

Besides the definitional lemmas — unfolding equations; the out-degrees and references of the
layer; the production charge and the operator of the layer read as the ambient ones at the extended
state; the values
of the extension, of the carried state and of the checked start; that under the identity
correspondence a rule whose charges and unnormalised shares are unchanged is carried, so the changed
rules lie among the differing rules:

* `Skeleton.layerSkeleton_productive` — deleting the references into a set keeps a
  productive skeleton productive.
* `Skeleton.layerExtend_layerRestrict` — extending the restriction of a state by the state
  itself returns the state.
* `ChargedLayer.layer_standing` (with `ChargedLayer.layerCharge_isPositiveCharge`,
  `ChargedLayer.layerShares_isShareVector`, `ChargedLayer.leastCharge_le_layerCharge_leastCharge`) —
  at nonnegative priced-in values, the layer of a productive skeleton at a positive charge and a
  share vector is productive, positively charged, carries a share vector, and, as soon as it has a
  production, its least charge is positive and at least the ambient one.
* `ChargedLayer.layerPhiAtShares_eq_of_hasNoInLayerRef` — with no reference inside the layer, the
  layer operator priced in at a nonnegative fixed point `Γ̄` returns the restriction of `Γ̄` from
  every state.
* `Skeleton.layerCharge_congr` — the layer charge reads the priced-in values only on the
  priced-in set.
* `GrammarChange.carriedState_nonneg` — nonnegative old and new values give a nonnegative carried
  state.
* `Skeleton.isSupersolution_checkedStart` — a checked start with a supersolution fallback is
  a supersolution.

## Modeling decisions

* **The charge is a separate argument.** The layer's charge `layerCharge` is a function on the
  layer's productions; the cost field of `layerSkeleton` is set to `0` and never read. The
  priced-in values `u` are arbitrary reals: no sign is imposed by the encoding, and the layer is
  defined for every `Vsol`, reference-closed or not (`IsRefClosed` is a separate predicate).
* **Deleted references by retyping.** The layer's rules are the subtype `{R // R ∉ Vsol}` and a
  production's references range over that subtype, so references into `Vsol` are absent from
  `layerSkeleton` by construction and are paid through `layerCharge`. Productions and
  out-degrees off `Vsol` are the ambient ones (`layerSkeleton_n` is `rfl`).
* **Changes by an origin map, matching up to a bijection.** A change from `G` on `V` to `G'` on
  `V'` records, for each new rule, the old rule it carries or `none`. No injectivity and no
  surjectivity is asked: old rules may be deleted, and several new rules may carry one old rule.
  A new rule is carried when some bijection of productions to those of its origin preserves
  charges and unnormalised shares, sends references only to carried-or-copied rules (every
  referenced new rule has an origin), and reproduces every old number of references as the sum of
  the new counts over the rules carrying that old rule. The existential over bijections makes the
  changed set the least one compatible with the data: relabelling productions, or permuting equal
  productions' unnormalised shares, changes nothing.
* **Unaffected rules are reflexive.** `unaffectedRulesIn H X` asks the whole down-closure of a
  rule in `H`, the rule included, to avoid `X`. The cut reading takes `H = cutGraph G'`, where
  only in-component references are kept.
* **The carried state** `carriedState x v` is `x` at the origin of a carried or copied rule and
  `v` at a new rule; `v` is a free argument (the chosen values on new rules).
* **Checked starts are `if`-then-else.** `checkedStart γ m x fallback` is `x` when
  `IsSupersolution γ m x` holds (nonnegativity and `Φ_{γ,m}(x) ≤ x`) and `fallback` otherwise,
  by classical decidability. The fallback is an argument: `boundStart` instantiates the
  structural bound.
* **The predictor uses the matrix inverse and the from-zero solve.**
  `shareStepDifferential γ m m'` is `(1 − J_{γ,m})⁻¹ *ᵥ shareDifferential γ m Γ̄ (m' − m)` with
  `Γ̄ = chargedLfp γ m` and
  `J_{γ,m} = solverJacobian γ m`; the share differential `shareDifferential` is the one of
  `PricedGrammars.Solver.SolverCalculus`, read at the from-zero solve. JUNK VALUES:
  Lean's
  `Matrix` inverse is `0` where `1 − J` is singular, so the differential is then `0` and the
  predictor is `Γ̄`; `chargedLfp`'s junk value `0` at unbounded coordinates is inherited;
  `shareDifferential` uses `a / 0 = 0` at a production with vanishing production charge.

## Scope

Beyond the statements listed above, nothing here proves that the unaffected rules are
reference-closed, that the new solution equals the old one on them, that the layer's fixed point
is the ambient one off a reference-closed set (only a layer with no in-layer reference is
settled), that any iteration from the carried state converges, that the checked start is a
supersolution without a supersolution fallback, that the structural bound or a bracket start
passes the check, that the predictor is a first-order approximation of the new solution, or any
bound on the share step under which the predictor passes the check. No probability row is
formed.
-/

@[expose] public section

open scoped BigOperators

namespace PricedGrammars

namespace Skeleton

section OneSkeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Changes on one skeleton -/

open Classical in
/-- **The differing rules** of two charges and families of unnormalised shares on one skeleton: the
rules at some production of which the charge or the unnormalised share differs. -/
noncomputable def differingRules (γ m γ' m' : ∀ R, G.Production R → ℝ) : Finset V :=
  Finset.univ.filter fun R => ∃ p : G.Production R, γ' R p ≠ γ R p ∨ m' R p ≠ m R p

/-- Membership in the differing rules, unfolded. -/
lemma mem_differingRules (γ m γ' m' : ∀ R, G.Production R → ℝ) (R : V) :
    R ∈ G.differingRules γ m γ' m' ↔ ∃ p : G.Production R, γ' R p ≠ γ R p ∨ m' R p ≠ m R p := by
  classical
  simp [differingRules]

/-! ### Reference-closed sets -/

/-- A set of rules is **closed under references** when every production of every rule of the set
references only rules of the set. -/
def IsRefClosed (Vsol : Finset V) : Prop :=
  ∀ R ∈ Vsol, ∀ (p : G.Production R) (S : V), G.mult R p S ≠ 0 → S ∈ Vsol

/-- **No in-layer reference**: no production of a rule off the set `Vsol` references a rule off
`Vsol`, so every reference of the layer's rules is priced in. -/
def HasNoInLayerRef (Vsol : Finset V) : Prop :=
  ∀ R, R ∉ Vsol → ∀ (p : G.Production R) (S : V), S ∉ Vsol → G.mult R p S = 0

end OneSkeleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)

/-! ### The layer -/

/-- **The layer skeleton** over a set `Vsol`: the rules off `Vsol`, each with its ambient
productions, whose references to rules off `Vsol` are the ambient ones and whose references into
`Vsol` are deleted (they cannot be expressed on the subtype). The cost field is `0` and is never
read. -/
def layerSkeleton (Vsol : Finset V) : Skeleton {R : V // R ∉ Vsol} where
  Production R := G.Production R.1
  eFin R := G.eFin R.1
  nonempty _ := inferInstance
  mult R p S := G.mult R.1 p S.1
  cost _ _ := 0
  cost_nonneg _ _ := le_rfl

/-- The out-degree of a layer rule is its ambient out-degree. -/
@[simp]
lemma layerSkeleton_n (Vsol : Finset V) (R : {R : V // R ∉ Vsol}) :
    (G.layerSkeleton Vsol).n R = G.n R.1 := rfl

/-- The references of a layer production are the ambient ones to rules off the priced-in set `Vsol`.
-/
@[simp]
lemma layerSkeleton_mult (Vsol : Finset V) (R : {R : V // R ∉ Vsol})
    (p : (G.layerSkeleton Vsol).Production R) (S : {S : V // S ∉ Vsol}) :
    (G.layerSkeleton Vsol).mult R p S = G.mult R.1 p S.1 := rfl

/-- **The layer charge** at priced-in values `u` on a set `Vsol`:
`γ^u_p = γ_p + Σ_{S ∈ Vsol} c_p(S)·u(S)` on every production of a layer rule. -/
noncomputable def layerCharge (Vsol : Finset V) (γ : ∀ R, G.Production R → ℝ) (u : V → ℝ) :
    ∀ R, (G.layerSkeleton Vsol).Production R → ℝ :=
  fun R p => γ R.1 p + ∑ S ∈ Vsol, (G.mult R.1 p S : ℝ) * u S

/-- Unfolding the layer charge. -/
@[simp]
lemma layerCharge_apply (Vsol : Finset V) (γ : ∀ R, G.Production R → ℝ) (u : V → ℝ)
    (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production R) :
    G.layerCharge Vsol γ u R p = γ R.1 p + ∑ S ∈ Vsol, (G.mult R.1 p S : ℝ) * u S := rfl

/-- **The layer's unnormalised shares**: the ambient unnormalised shares on the layer's
productions. -/
def layerShares (Vsol : Finset V) (m : ∀ R, G.Production R → ℝ) :
    ∀ R, (G.layerSkeleton Vsol).Production R → ℝ :=
  fun R p => m R.1 p

/-- Unfolding the layer's unnormalised shares. -/
@[simp]
lemma layerShares_apply (Vsol : Finset V) (m : ∀ R, G.Production R → ℝ) (R : {R : V // R ∉ Vsol})
    (p : (G.layerSkeleton Vsol).Production R) : G.layerShares Vsol m R p = m R.1 p := rfl

omit [Fintype V] in
/-- **The extended state**: a layer state `x` extended by the priced-in values `u` on `Vsol`. -/
def layerExtend (Vsol : Finset V) (u : V → ℝ) (x : {R : V // R ∉ Vsol} → ℝ) : V → ℝ :=
  fun R => if h : R ∈ Vsol then u R else x ⟨R, h⟩

omit [Fintype V] in
/-- The extended state is the priced-in value on the priced-in set `Vsol`. -/
@[simp]
lemma layerExtend_of_mem {Vsol : Finset V} (u : V → ℝ) (x : {R : V // R ∉ Vsol} → ℝ) {R : V}
    (h : R ∈ Vsol) : layerExtend Vsol u x R = u R := dif_pos h

omit [Fintype V] in
/-- The extended state is the layer state off the priced-in set `Vsol`. -/
@[simp]
lemma layerExtend_of_not_mem {Vsol : Finset V} (u : V → ℝ) (x : {R : V // R ∉ Vsol} → ℝ)
    {R : V} (h : R ∉ Vsol) : layerExtend Vsol u x R = x ⟨R, h⟩ := dif_neg h

omit [Fintype V] [DecidableEq V] in
/-- **The restricted state**: an ambient state read on the rules off the priced-in set `Vsol`. -/
def layerRestrict (Vsol : Finset V) (x : V → ℝ) : {R : V // R ∉ Vsol} → ℝ :=
  fun R => x R.1

omit [Fintype V] [DecidableEq V] in
/-- Unfolding the restricted state. -/
@[simp]
lemma layerRestrict_apply (Vsol : Finset V) (x : V → ℝ) (R : {R : V // R ∉ Vsol}) :
    layerRestrict Vsol x R = x R.1 := rfl

/-- The production charge of a layer production at a layer state is the ambient production charge at
the extended state. -/
lemma layer_prodCharge (Vsol : Finset V) (γ : ∀ R, G.Production R → ℝ) (u : V → ℝ)
    (x : {R : V // R ∉ Vsol} → ℝ) (R : {R : V // R ∉ Vsol}) (p : (G.layerSkeleton Vsol).Production
        R) :
    (G.layerSkeleton Vsol).prodCharge (G.layerCharge Vsol γ u) x p
      = G.prodCharge γ (layerExtend Vsol u x) (R := R.1) p := by
  simp only [prodCharge, layerCharge_apply, layerSkeleton_mult]
  rw [add_assoc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Vsol)]
  congr 1
  congr 1
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [layerExtend_of_mem u x hS]
  · rw [Finset.sum_subtype (Finset.univ.filter (· ∉ Vsol)) (p := (· ∉ Vsol))
      (fun S => by simp)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [layerExtend_of_not_mem u x S.2]

/-- **The layer operator**: `Φ` of the layer skeleton at the layer charge and unnormalised
shares. -/
noncomputable def layerPhiAtShares (Vsol : Finset V) (γ m : ∀ R, G.Production R → ℝ) (u : V → ℝ) :
    ({R : V // R ∉ Vsol} → ℝ) → {R : V // R ∉ Vsol} → ℝ :=
  (G.layerSkeleton Vsol).chargedPhiAtShares (G.layerCharge Vsol γ u) (G.layerShares Vsol m)

/-- The layer operator at a layer rule is the ambient operator at the extended state. -/
lemma layerPhiAtShares_apply (Vsol : Finset V) (γ m : ∀ R, G.Production R → ℝ) (u : V → ℝ)
    (x : {R : V // R ∉ Vsol} → ℝ) (R : {R : V // R ∉ Vsol}) :
    G.layerPhiAtShares Vsol γ m u x R = G.chargedPhiAtShares γ m (layerExtend Vsol u x) R.1 := by
  simp only [layerPhiAtShares, chargedPhiAtShares, layerSkeleton_n,
      layerShares_apply, layer_prodCharge]
  rfl

/-- **The layer solution**: the from-zero solve of the layer at the layer charge and
unnormalised shares. It inherits the junk value `0` of `chargedLfp` at unbounded
coordinates. -/
noncomputable def layerChargedLfp (Vsol : Finset V) (γ m : ∀ R, G.Production R → ℝ) (u : V
    → ℝ) :
    {R : V // R ∉ Vsol} → ℝ :=
  (G.layerSkeleton Vsol).chargedLfp (G.layerCharge Vsol γ u) (G.layerShares Vsol m)

/-- Unfolding the layer solution. -/
lemma layerChargedLfp_eq (Vsol : Finset V) (γ m : ∀ R, G.Production R → ℝ) (u : V → ℝ) :
    G.layerChargedLfp Vsol γ m u
      = (G.layerSkeleton Vsol).chargedLfp (G.layerCharge Vsol γ u)
          (G.layerShares Vsol m) :=
  rfl

/-! ### The layer skeleton: productivity and the round trip of a state -/

/-- **Deleting the references into a set keeps a productive skeleton productive.** -/
theorem layerSkeleton_productive (hG : G.Productive) (Vsol : Finset V) :
    (G.layerSkeleton Vsol).Productive := by
  have key : ∀ {S : V}, G.IsProductive S → ∀ hS : S ∉ Vsol,
      (G.layerSkeleton Vsol).IsProductive ⟨S, hS⟩ := by
    intro S h
    induction h with
    | step p _ ih => exact fun _ => .step p fun T hT => ih T.1 hT T.2
  exact fun R => key (hG R.1) R.2

omit [Fintype V] in
/-- **Extending the restriction of a state by the state itself returns the state.** -/
theorem layerExtend_layerRestrict (Vsol : Finset V) (x : V → ℝ) :
    layerExtend Vsol x (layerRestrict Vsol x) = x := by
  funext R
  by_cases h : R ∈ Vsol
  · exact layerExtend_of_mem x _ h
  · exact layerExtend_of_not_mem x _ h

/-! ### Unaffected rules -/

/-- **The rules unaffected by a set** `X` in a skeleton `H`: those whose down-closure in `H`, the
rule itself included, contains no rule of `X`. -/
noncomputable def unaffectedRulesIn (H : Skeleton V) (X : Finset V) : Finset V :=
  Finset.univ.filter fun R => ∀ S ∈ Condensation.downClosure H R, S ∉ X

/-- Membership in the unaffected rules, unfolded. -/
lemma mem_unaffectedRulesIn (H : Skeleton V) (X : Finset V) (R : V) :
    R ∈ unaffectedRulesIn H X ↔ ∀ S ∈ Condensation.downClosure H R, S ∉ X := by
  simp [unaffectedRulesIn]

end Skeleton

/-! ### Grammar changes -/

/-- **A change** from a skeleton `G` on `V` to a skeleton `G'` on `V'`: for every new rule, the
old rule it carries, or `none` for a rule that is new. No injectivity or surjectivity is
required. -/
structure GrammarChange {V V' : Type*} [Fintype V] [Fintype V'] (G : Skeleton V)
    (G' : Skeleton V') where
  /-- The old rule carried by a new rule, `none` when the rule is new. -/
  origin : V' → Option V

namespace GrammarChange

variable {V V' : Type*} [Fintype V] [Fintype V']
variable {G : Skeleton V} {G' : Skeleton V'} (chg : GrammarChange G G')

/-- **The identity change** on one skeleton: every rule carries itself. It is the change of a
re-charge or of a change of unnormalised shares. -/
def refl (G : Skeleton V) : GrammarChange G G := ⟨some⟩

/-- A new rule is **new** when it carries no old rule. -/
def IsNewRule (R' : V') : Prop := chg.origin R' = none

open Classical in
/-- A new rule is **carried** from the old grammar at `(γ, m)` to the new one at `(γ', m')` when it
has an origin `R` and a bijection `e` of its productions onto those of `R` such that every
production `p'` has the charge and the unnormalised share of `e p'`, references only rules with an
origin, and, for every old rule `S`, the references of `p'` to the new rules carrying `S` add up
to the references of `e p'` to `S`. -/
def IsCarriedRule (γ m : ∀ R, G.Production R → ℝ) (γ' m' : ∀ R, G'.Production R → ℝ) (R' : V') :
    Prop :=
  ∃ R : V, chg.origin R' = some R ∧ ∃ e : G'.Production R' ≃ G.Production R, ∀ p' : G'.Production
      R',
    γ' R' p' = γ R (e p') ∧ m' R' p' = m R (e p') ∧
      (∀ S' : V', G'.mult R' p' S' ≠ 0 → chg.origin S' ≠ none) ∧
      ∀ S : V, ∑ S' ∈ Finset.univ.filter (fun S' => chg.origin S' = some S), G'.mult R' p' S'
        = G.mult R (e p') S

/-- A new rule is **changed** when it is not carried (in particular, every rule that carries no old
rule is changed). -/
def IsChangedRule (γ m : ∀ R, G.Production R → ℝ) (γ' m' : ∀ R, G'.Production R → ℝ) (R' : V') :
    Prop :=
  ¬ chg.IsCarriedRule γ m γ' m' R'

open Classical in
/-- **The changed rules** of a change from `(γ, m)` to `(γ', m')`. -/
noncomputable def changedRules (γ m : ∀ R, G.Production R → ℝ) (γ' m' : ∀ R, G'.Production R → ℝ) :
    Finset V' :=
  Finset.univ.filter fun R' => chg.IsChangedRule γ m γ' m' R'

/-- Membership in the changed rules, unfolded. -/
lemma mem_changedRules (γ m : ∀ R, G.Production R → ℝ) (γ' m' : ∀ R, G'.Production R → ℝ) (R' : V')
    :
    R' ∈ chg.changedRules γ m γ' m' ↔ chg.IsChangedRule γ m γ' m' R' := by
  classical
  simp [changedRules]

/-- **The unaffected rules** of a change: the new rules whose down-closure in the new skeleton
contains no changed rule. -/
noncomputable def unaffectedRules [DecidableEq V'] (γ m : ∀ R, G.Production R → ℝ)
    (γ' m' : ∀ R, G'.Production R → ℝ) : Finset V' :=
  Skeleton.unaffectedRulesIn G' (chg.changedRules γ m γ' m')

/-- **The cut-unaffected rules** of a change: the new rules whose down-closure in the cut skeleton
of the new skeleton (in-component references only) contains no changed rule. -/
noncomputable def cutUnaffectedRules [DecidableEq V'] (γ m : ∀ R, G.Production R → ℝ)
    (γ' m' : ∀ R, G'.Production R → ℝ) : Finset V' :=
  Skeleton.unaffectedRulesIn (Condensation.cutGraph G') (chg.changedRules γ m γ' m')

/-- **The carried state**: the old state `x` read at the origin of each new rule, and the
chosen values `v` at the new rules. -/
def carriedState (x : V → ℝ) (v : V' → ℝ) : V' → ℝ :=
  fun R' => (chg.origin R').elim (v R') x

/-- The carried state at a rule with an origin is the old state's value there. -/
@[simp]
lemma carriedState_of_origin_eq_some (x : V → ℝ) (v : V' → ℝ) {R' : V'} {R : V}
    (h : chg.origin R' = some R) : chg.carriedState x v R' = x R := by
  simp [carriedState, h]

/-- The carried state at a new rule is the chosen value there. -/
@[simp]
lemma carriedState_of_isNewRule (x : V → ℝ) (v : V' → ℝ) {R' : V'} (h : chg.IsNewRule R') :
    chg.carriedState x v R' = v R' := by
  rw [IsNewRule] at h
  simp [carriedState, h]

/-- Under the identity change, a rule at which neither the charge nor the unnormalised share moves
is carried. -/
lemma isCarriedRule_refl {γ m γ' m' : ∀ R, G.Production R → ℝ} {R : V}
    (hγ : ∀ p : G.Production R, γ' R p = γ R p) (hm : ∀ p : G.Production R, m' R p = m R p) :
    (refl G).IsCarriedRule γ m γ' m' R := by
  refine ⟨R, rfl, Equiv.refl _, fun p => ⟨hγ p, hm p, fun _ _ => Option.some_ne_none _,
    fun S => ?_⟩⟩
  classical
  simp [refl, Finset.sum_filter]

/-- Under the identity change, the changed rules lie among the differing rules. -/
lemma changedRules_refl_subset (γ m γ' m' : ∀ R, G.Production R → ℝ) :
    (refl G).changedRules γ m γ' m' ⊆ G.differingRules γ m γ' m' := by
  intro R hR
  rw [mem_changedRules] at hR
  rw [Skeleton.mem_differingRules]
  by_contra h
  push Not at h
  exact hR (isCarriedRule_refl (fun p => (h p).1) (fun p => (h p).2))

end GrammarChange

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### Checked starts and fallbacks -/

open Classical in
/-- **The checked start**: the proposal `x` when it passes the one-evaluation supersolution check
at `(γ, m)` (`IsSupersolution γ m x`: `x ≥ 0` and `Φ_{γ,m}(x) ≤ x`), and `fallback` otherwise. -/
noncomputable def checkedStart (γ m : ∀ R, G.Production R → ℝ) (x fallback : V → ℝ) : V → ℝ :=
  if G.IsSupersolution γ m x then x else fallback

/-- A proposal that passes the supersolution check is the checked start. -/
lemma checkedStart_of_isSupersolution {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ} (fallback : V → ℝ)
    (h : G.IsSupersolution γ m x) : G.checkedStart γ m x fallback = x := by
  classical
  rw [checkedStart, if_pos h]

/-- A proposal that fails the supersolution check is replaced by the fallback in the checked start.
-/
lemma checkedStart_of_not_isSupersolution {γ m : ∀ R, G.Production R → ℝ} {x : V → ℝ}
    (fallback : V → ℝ) (h : ¬ G.IsSupersolution γ m x) :
    G.checkedStart γ m x fallback = fallback := by
  classical
  rw [checkedStart, if_neg h]

/-- **The bound start**: the checked start at `(γ, m)` with the structural bound
`structuralBound γ m` as fallback. -/
noncomputable def boundStart (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) : V → ℝ :=
  G.checkedStart γ m x (G.structuralBound γ m)

/-- Unfolding the bound start. -/
lemma boundStart_eq (γ m : ∀ R, G.Production R → ℝ) (x : V → ℝ) :
    G.boundStart γ m x = G.checkedStart γ m x (G.structuralBound γ m) := rfl

/-- **The tangent bracket abstains** at a state `y` when the tangent map `D_y` at `(γ, m)` has
real spectral radius at least one (so the tangent step at `y` is not certified). -/
def BracketAbstains [DecidableEq V] (γ m : ∀ R, G.Production R → ℝ) (y : V → ℝ) : Prop :=
  1 ≤ Matrix.realRadius (G.tangentMap γ m y)

/-! ### The predictor across a step of the unnormalised shares -/

/-- **The first-order change** of the solution along a share step `m → m'` at the fixed
charge `γ`: `(1 − J_{γ,m})⁻¹ *ᵥ shareDifferential γ m Γ̄ (m' − m)` with
`Γ̄ = chargedLfp γ m`. JUNK VALUES: `0` where `1 − J_{γ,m}` is singular (Lean's `Matrix`
inverse); the junk values of
`chargedLfp` and `shareDifferential` are inherited. -/
noncomputable def shareStepDifferential [DecidableEq V] (γ m m' : ∀ R, G.Production R → ℝ) : V → ℝ
    :=
  Matrix.mulVec (1 - G.solverJacobian γ m)⁻¹
    (G.shareDifferential γ m (G.chargedLfp γ m) (fun R p => m' R p - m R p))

/-- Unfolding the first-order change. -/
lemma shareStepDifferential_eq [DecidableEq V] (γ m m' : ∀ R, G.Production R → ℝ) :
    G.shareStepDifferential γ m m' = Matrix.mulVec (1 - G.solverJacobian γ m)⁻¹
      (G.shareDifferential γ m (G.chargedLfp γ m) (fun R p => m' R p - m R p)) := rfl

/-- **The first-order predictor** across a share step `m → m'` at the fixed charge `γ`:
`Γ̄ + dΓ̄` with `Γ̄ = chargedLfp γ m` and `dΓ̄ = shareStepDifferential γ m m'`. No
certificate is attached
to it. -/
noncomputable def shareStepPredictor [DecidableEq V] (γ m m' : ∀ R, G.Production R → ℝ) : V → ℝ :=
  G.chargedLfp γ m + G.shareStepDifferential γ m m'

/-- The entries of the first-order predictor. -/
@[simp]
lemma shareStepPredictor_apply [DecidableEq V] (γ m m' : ∀ R, G.Production R → ℝ) (R : V) :
    G.shareStepPredictor γ m m' R = G.chargedLfp γ m R
        + G.shareStepDifferential γ m m' R := rfl

/-- **The warm start across a share step** `m → m'` at the fixed charge `γ`: the predictor
`shareStepPredictor γ m m'` when it passes the supersolution check at `(γ, m')`, and `fallback`
otherwise (for instance `structuralBound γ m'`). -/
noncomputable def shareStepWarmStart [DecidableEq V] (γ m m' : ∀ R, G.Production R → ℝ)
    (fallback : V → ℝ) : V → ℝ :=
  G.checkedStart γ m' (G.shareStepPredictor γ m m') fallback

end Skeleton

open Skeleton in
/-- The layer charge at nonnegative priced-in values is positive when the charge is. -/
theorem ChargedLayer.layerCharge_isPositiveCharge {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (Vsol : Finset V) {u : V → ℝ} (hu : ∀ S ∈ Vsol, (0 : ℝ) ≤ u S) : (G.layerSkeleton
    Vsol).IsPositiveCharge (G.layerCharge Vsol γ u) := by
  intro R p
  rw [layerCharge_apply]
  exact add_pos_of_pos_of_nonneg (hγ R.1 p)
    (Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg _) (hu S hS))

open Skeleton in
/-- The layer's unnormalised shares, taken from a share vector, form a share vector: the layer keeps
the productions and the out-degrees of its rules. -/
theorem ChargedLayer.layerShares_isShareVector {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {m : G.ProdFun} (hm : G.IsShareVector m)
    (Vsol : Finset V) : (G.layerSkeleton Vsol).IsShareVector (G.layerShares Vsol m) :=
  ⟨fun R p => hm.1 R.1 p, fun R => hm.2 R.1⟩

open Skeleton in
/-- **Pricing in nonnegative values cannot lower the least charge**: the layer's least charge is
at least the ambient one. -/
theorem ChargedLayer.leastCharge_le_layerCharge_leastCharge {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)] (γ :
        G.ProdFun)
    {Vsol : Finset V} {u : V → ℝ} (hu : ∀ S ∈ Vsol, (0 : ℝ) ≤ u S)
    [Nonempty ((R : { R // R ∉ Vsol }) × (G.layerSkeleton Vsol).Production R)] : G.leastCharge γ ≤
    (G.layerSkeleton Vsol).leastCharge (G.layerCharge Vsol γ u) := by
  rw [le_leastCharge_iff]
  intro R p
  rw [layerCharge_apply]
  exact le_add_of_le_of_nonneg (leastCharge_le γ R.1 p)
    (Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg _) (hu S hS))

open Skeleton in
/-- **The layer is a skeleton of the same kind.** At nonnegative priced-in values, the layer over
any set of rules of a productive skeleton, at a positive charge and a share vector, is productive,
carries a positive charge and a share vector, and, as soon as it has a production, its least charge
is at least the ambient least charge and positive. -/
theorem ChargedLayer.layer_standing {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} [Nonempty ((R : V) × G.Production R)]
    (hG : G.Productive) (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m)
    (Vsol : Finset V) (u : V → ℝ) (hu : ∀ (S : V), (0 : ℝ) ≤ u S) :
    (G.layerSkeleton Vsol).Productive ∧
    (G.layerSkeleton Vsol).IsPositiveCharge (G.layerCharge Vsol
    γ u) ∧ (G.layerSkeleton Vsol).IsShareVector (G.layerShares Vsol m) ∧ ∀ [Nonempty ((R : {
    R // R ∉ Vsol }) × (G.layerSkeleton Vsol).Production R)], G.leastCharge γ ≤ (G.layerSkeleton
    Vsol).leastCharge (G.layerCharge Vsol γ u) ∧ (0 : ℝ) < (G.layerSkeleton Vsol).leastCharge
    (G.layerCharge Vsol γ u) := by
  refine ⟨G.layerSkeleton_productive hG Vsol,
    layerCharge_isPositiveCharge hγ Vsol fun S _ => hu S,
    layerShares_isShareVector hm Vsol, ?_⟩
  intro _
  exact ⟨leastCharge_le_layerCharge_leastCharge γ fun S _ => hu S,
    (leastCharge_pos_iff _).2 (layerCharge_isPositiveCharge hγ Vsol fun S _ => hu S)⟩

open Skeleton in
/-- **A layer with no in-layer reference is solved by one evaluation.** If no production of a rule
off `Vsol` references a rule off `Vsol`, then the layer operator priced in at a nonnegative fixed
point `Γ` returns the restriction of `Γ` from every state at all: every production charge is already
determined by the priced-in values. -/
theorem ChargedLayer.layerPhiAtShares_eq_of_hasNoInLayerRef {V : Type*} [Fintype V] [DecidableEq V]
    {G : PricedGrammars.Skeleton V} {γ m : G.ProdFun} {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {Vsol : Finset V} (href : G.HasNoInLayerRef Vsol)
    (x : { R // R ∉ Vsol } → ℝ) : G.layerPhiAtShares Vsol γ m Γ x =
    PricedGrammars.Skeleton.layerRestrict Vsol Γ := by
  funext R
  rw [G.layerPhiAtShares_apply Vsol γ m Γ x R]
  refine Eq.trans (chargedPhiAtShares_congr_of_prodCharge fun p => ?_) (hΓ.2 R.1)
  simp only [prodCharge]
  refine congrArg (fun s : ℝ => γ R.1 p + s) (Finset.sum_congr rfl fun S _ => ?_)
  by_cases hS : S ∈ Vsol
  · rw [layerExtend_of_mem _ _ hS]
  · rw [href R.1 R.2 p S hS, Nat.cast_zero, zero_mul, zero_mul]

open Filter Topology in
/-- The layer charge reads the priced-in values only on the priced-in set. -/
theorem Skeleton.layerCharge_congr {V : Type*} [Fintype V] [DecidableEq V]
    (H : PricedGrammars.Skeleton V) (Vsol : Finset V) (γ : (R : V) → H.Production R
        → ℝ)
    {u u' : V → ℝ} (h : ∀ S ∈ Vsol, u S = u' S) : H.layerCharge Vsol γ u = H.layerCharge Vsol γ u'
      :=
    by
  funext R p
  simp only [layerCharge_apply]
  exact congrArg (fun s : ℝ => γ R.1 p + s)
    (Finset.sum_congr rfl fun S hS => by rw [h S hS])

open Filter Topology PricedGrammars.Skeleton in
/-- The carried state of nonnegative old values with nonnegative values on new rules is
nonnegative. -/
theorem GrammarChange.carriedState_nonneg {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (chg : PricedGrammars.GrammarChange G G') {x : V → ℝ} (hx : ∀ (R : V), (0 : ℝ) ≤ x R)
    {v : V' → ℝ} (hv : ∀ (R : V'), (0 : ℝ) ≤ v R) (R' : V') : (0 : ℝ) ≤ chg.carriedState x v R' :=
    by
  cases h : chg.origin R' with
  | none => rw [chg.carriedState_of_isNewRule x v h]; exact hv R'
  | some R => rw [chg.carriedState_of_origin_eq_some x v h]; exact hx R

open Filter Topology in
/-- A checked start whose fallback is a supersolution is a supersolution. -/
theorem Skeleton.isSupersolution_checkedStart {V : Type*} [Fintype V]
    (G : PricedGrammars.Skeleton V) {γ m : (R : V) → G.Production R → ℝ} (x : V → ℝ)
    {fallback : V → ℝ} (h : G.IsSupersolution γ m fallback) : G.IsSupersolution γ m (G.checkedStart
    γ m x fallback) := by
  by_cases hx : G.IsSupersolution γ m x
  · rw [G.checkedStart_of_isSupersolution fallback hx]
    exact hx
  · rw [G.checkedStart_of_not_isSupersolution fallback hx]
    exact h

end PricedGrammars
