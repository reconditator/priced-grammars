/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ChargeReadoutRecharge
public import PricedGrammars.Skeleton.GrammarCoarsening
public import PricedGrammars.Skeleton.Masks

/-!
# Production correspondences and the emphasis of a change

A change of skeleton, from `G` on `V` to `G'` on `V'`, is read production by production through a
*production correspondence*: a relation pairing a production of `G'` with the productions of `G`
it comes from. A production of `G'` paired with nothing is *new*. The correspondence of a
composite change is the relational composite of its steps' correspondences.

Given a correspondence and two charges `γ` on `G` and `γ'` on `G'`, the *emphasis* at a
corresponding pair `(p', p)` is `ln(γ'(p') / γ(p))`. At a production of `G'` paired with several
productions of `G` the emphasis is one value when those productions share a charge; otherwise it is
read per member. On a new production no emphasis is defined, and the charge `γ'(p')` is reported in
its place. On one skeleton, with the identity correspondence and at positive charges, the emphasis
of `γ'` over `γ` is the unique production function `h` with `γ' = γ·e^h` (the modulated charge).

## Main definitions

* `ProdCorrespondence G G'` — a relation `Pairs : Prods G' → Prods G → Prop`.
* `ProdCorrespondence.refl`, `ProdCorrespondence.comp`, `ProdCorrespondence.IsNew` — the identity
  correspondence, composition in diagrammatic order, and new productions.
* `ProdCorrespondence.ofMap`, `ProdCorrespondence.ofPartialMap`, `ProdCorrespondence.ofImage` —
  the correspondence read off a map from new productions to old ones (every new production has one
  origin), a partial such map (`none` marks a new production), and a map from old productions to
  new ones (a new production comes from every old production sent to it).
* `ProdCorrespondence.ofCoarsening`, `ProdCorrespondence.ofCoarseningImage` — the correspondence
  of a coarsening read from the fine side (a copy with its original) and from the coarse side (an
  image with every production it identifies).
* `ProdCorrespondence.mask`, `ProdCorrespondence.precondition` — a kept production with itself
  (at a kept set, `Skeleton.KeptSet`), and a production surviving the pruning to the rules
  reachable from a start with itself.
* `ProdCorrespondence.emphasis` — `ln(γ'(p') / γ(p))` at a pair of productions.
* `ProdCorrespondence.IsOneValued`, `ProdCorrespondence.EmphasisReading`,
  `ProdCorrespondence.reading` — members sharing a charge, and the report at a production of the
  new skeleton: one value, per-member values, or the new production's charge.
* `ProdCorrespondence.rechargeEmphasis` — the emphasis of `γ'` over `γ` on one skeleton, as a
  production function.

## Main results

* `ProdCorrespondence.comp_ofMap`, `ProdCorrespondence.refl_comp`,
  `ProdCorrespondence.comp_refl` — composition laws: composing skeleton maps, and the identity on
  either side.
* `ProdCorrespondence.rechargeEmphasis_rechargedCharge`,
  `ProdCorrespondence.rechargedCharge_rechargeEmphasis`, `ProdCorrespondence.rechargedCharge_eq_iff`
  — the re-charge instance: the emphasis of `γ·e^h` over a charge `γ` vanishing nowhere is `h`, and
  at positive charges the emphasis of `γ'` over `γ` is the only `h` with `γ·e^h = γ'`.
* `ProdCorrespondence.reading_refl_rechargedCharge` — at the identity correspondence the report of
  `γ·e^h` over a charge `γ` vanishing nowhere is, at every production, the one value `h` there.
* `ProdCorrespondence.emphasis_eq_zero_of_eq`, `ProdCorrespondence.keepsCharge_of_eq`,
  `ProdCorrespondence.KeepsCharge.comp` — the emphasis at equal values is zero (no positivity),
  agreeing charges are kept, and kept charges compose.
* `ProdCorrespondence.KeepsData.keepsCharge` — a correspondence keeping the surcharge and the
  number of references keeps any charge read off those two data, so the emphasis vanishes at
  every pair; `ProdCorrespondence.KeepsData.comp` — kept data compose.
* `ProdCorrespondence.keepsData_ofPartialMap`, `ProdCorrespondence.keepsData_ofCoarsening`,
  `ProdCorrespondence.keepsData_ofCoarseningImage`, `ProdCorrespondence.sum_mult_emap` — a partial
  map keeps the data when every image does, and a coarsening keeps the number of references, so
  its correspondences keep the data when it keeps the surcharge.

## Modeling decisions

* **A relation on the gathered productions.** A correspondence relates elements of
  `Prods G' = Σ R', G'.Production R'` and `Prods G`; the rule of a production travels with it, so no
  dependent cast is needed between different rule types.
* **Direction.** A correspondence from `G` to `G'` is read from the new skeleton `G'`: `Pairs p' p`
  says that `p'` comes from `p`. `comp c₁ c₂` is `c₁` followed by `c₂`.
* **A correspondence belongs to the construction it is read off.** Two constructions with the same
  endpoints may pair productions differently; nothing here identifies them.
* **A mask is a kept set.** `ProdCorrespondence.mask` is read off the masked subgraph
  `Skeleton.maskSub`, which is formed on a kept set (a production kept at every rule).
* **Charges only.** The emphasis reads two charges; no probability, row or share enters. Nothing is
  installed: the emphasis is a measurement.
* **Junk values.** `Real.log` has `log 0 = 0` and reads `log |x|` at negative arguments, so the
  emphasis is meaningful at positive charges only; every result that needs it assumes positivity, or
  a charge vanishing nowhere. `reading` at a production with members picks, when they share a
  charge, the value at a member chosen by `Classical.choose`; `reading_of_pairs_of_isOneValued`
  shows the choice is immaterial.

## Scope

Objects, definitional lemmas and the results listed above. Nothing here proves which productions a
given change pairs (that is read off each change's own construction), that an emphasis vanishes
beyond the kept-charge and kept-data results above, that a data charge gives a one-valued reading,
or any statement about pricing, laws or divergences. The re-charge lemmas are the algebra of `ln`
and `exp` at positive charges, or at a charge vanishing nowhere.

## Tags

structure change, production correspondence, emphasis, re-charge, modulated charge
-/

@[expose] public section

namespace PricedGrammars

open GrammarCoarsening

universe u v w x

/-- **A production correspondence** from a skeleton `G` to a skeleton `G'`: a relation pairing a
production `p'` of `G'` with the productions `p` of `G` it comes from (`Pairs p' p`). -/
structure ProdCorrespondence {V : Type u} {V' : Type v} [Fintype V] [Fintype V']
    (G : Skeleton V) (G' : Skeleton V') where
  /-- `Pairs p' p`: the production `p'` of the new skeleton comes from the production `p` of the
  old one. -/
  Pairs : Prods G' → Prods G → Prop

namespace ProdCorrespondence

section Basic

variable {V : Type u} {V' : Type v} {V'' : Type w} {V''' : Type x}
  [Fintype V] [Fintype V'] [Fintype V''] [Fintype V''']
  {G : Skeleton V} {G' : Skeleton V'} {G'' : Skeleton V''}
  {G''' : Skeleton V'''}

/-- Two correspondences with the same pairs are equal. -/
@[ext]
theorem ext {c d : ProdCorrespondence G G'} (h : ∀ e' e, c.Pairs e' e ↔ d.Pairs e' e) : c = d := by
  cases c; cases d
  congr
  funext e' e
  exact propext (h e' e)

variable (G) in
/-- **The identity correspondence** on one skeleton: every production with itself. -/
def refl : ProdCorrespondence G G := ⟨fun e' e => e' = e⟩

/-- Unfolding the identity correspondence. -/
@[simp]
theorem refl_pairs (e' e : Prods G) : (refl G).Pairs e' e ↔ e' = e := Iff.rfl

/-- **The composite** of a correspondence from `G` to `G'` and one from `G'` to `G''`: a
production of `G''` comes from a production of `G` when it comes from a production of `G'` that
comes from it. -/
def comp (c₁ : ProdCorrespondence G G') (c₂ : ProdCorrespondence G' G'') :
    ProdCorrespondence G G'' :=
  ⟨fun e'' e => ∃ e', c₂.Pairs e'' e' ∧ c₁.Pairs e' e⟩

/-- Unfolding the composite. -/
@[simp]
theorem comp_pairs (c₁ : ProdCorrespondence G G') (c₂ : ProdCorrespondence G' G'')
    (e'' : Prods G'') (e : Prods G) :
    (c₁.comp c₂).Pairs e'' e ↔ ∃ e', c₂.Pairs e'' e' ∧ c₁.Pairs e' e := Iff.rfl

/-- The identity is a left unit of composition. -/
@[simp]
theorem refl_comp (c : ProdCorrespondence G G') : (refl G).comp c = c := by
  ext e' e
  simp

/-- The identity is a right unit of composition. -/
@[simp]
theorem comp_refl (c : ProdCorrespondence G G') : c.comp (refl G') = c := by
  ext e' e
  simp

/-- A production of the new skeleton is **new** when the correspondence pairs it with no
production of the old skeleton. -/
def IsNew (c : ProdCorrespondence G G') (e' : Prods G') : Prop := ∀ e, ¬ c.Pairs e' e

/-- A production that is not new has a member. -/
theorem exists_pairs_of_not_isNew {c : ProdCorrespondence G G'} {e' : Prods G'}
    (h : ¬ c.IsNew e') : ∃ e, c.Pairs e' e := by
  by_contra hne
  exact h fun e he => hne ⟨e, he⟩

/-! ### Correspondences read off maps -/

/-- **The correspondence of a map from new productions to old ones**: every production `p'` of
`G'` comes from exactly `f p'`. It is the correspondence of a copy with its original, of a kept
production with itself and of a surviving production with itself. -/
def ofMap (f : Prods G' → Prods G) : ProdCorrespondence G G' := ⟨fun e' e => f e' = e⟩

/-- Unfolding the correspondence of a map. -/
@[simp]
theorem ofMap_pairs (f : Prods G' → Prods G) (e' : Prods G') (e : Prods G) :
    (ofMap f).Pairs e' e ↔ f e' = e := Iff.rfl

/-- The composite of the correspondences of two maps is the correspondence of their
composite. -/
@[simp]
theorem comp_ofMap (f : Prods G' → Prods G) (g : Prods G'' → Prods G') :
    (ofMap f).comp (ofMap g) = ofMap (f ∘ g) := by
  ext e'' e
  simp

/-- **The correspondence of a partial map from new productions to old ones**: `p'` comes from
`p` when `f p' = some p`, and `p'` is new when `f p' = none`. -/
def ofPartialMap (f : Prods G' → Option (Prods G)) : ProdCorrespondence G G' :=
  ⟨fun e' e => f e' = some e⟩

/-- Unfolding the correspondence of a partial map. -/
@[simp]
theorem ofPartialMap_pairs (f : Prods G' → Option (Prods G)) (e' : Prods G') (e : Prods G) :
    (ofPartialMap f).Pairs e' e ↔ f e' = some e := Iff.rfl

/-- Under a partial map a production is new exactly when the map has no value there. -/
theorem isNew_ofPartialMap_iff (f : Prods G' → Option (Prods G)) (e' : Prods G') :
    (ofPartialMap f).IsNew e' ↔ f e' = none := by
  simp only [IsNew, ofPartialMap_pairs]
  cases f e' with
  | none => simp
  | some e => simp

/-- **The correspondence of a map from old productions to new ones**: `p'` comes from every `p`
with `f p = p'`; a production of `G'` outside the image of `f` is new. It is the correspondence of
an image with every production it identifies, and of an old production with itself under an
addition or a graft. -/
def ofImage (f : Prods G → Prods G') : ProdCorrespondence G G' := ⟨fun e' e => f e = e'⟩

/-- Unfolding the correspondence of an image map. -/
@[simp]
theorem ofImage_pairs (f : Prods G → Prods G') (e' : Prods G') (e : Prods G) :
    (ofImage f).Pairs e' e ↔ f e = e' := Iff.rfl

/-- The composite of the correspondences of two image maps is the correspondence of their
composite. -/
@[simp]
theorem comp_ofImage (f : Prods G → Prods G') (g : Prods G' → Prods G'') :
    (ofImage f).comp (ofImage g) = ofImage (g ∘ f) := by
  ext e'' e
  simp only [comp_pairs, ofImage_pairs, Function.comp_apply]
  exact ⟨fun ⟨_, h₂, h₁⟩ => h₁ ▸ h₂, fun h => ⟨f e, h, rfl⟩⟩

/-! ### Coarsenings -/

/-- **The correspondence of a refinement**, read off a coarsening `c` from the new (fine)
skeleton `G'` onto the old (coarse) one `G`: a fine production comes from its image. This is the
correspondence of a copy with its original. -/
def ofCoarsening (c : Coarsening G' G) : ProdCorrespondence G G' := ofMap c.imgProd

/-- Unfolding the correspondence of a refinement. -/
@[simp]
theorem ofCoarsening_pairs (c : Coarsening G' G) (e' : Prods G') (e : Prods G) :
    (ofCoarsening c).Pairs e' e ↔ c.imgProd e' = e := Iff.rfl

/-- **The correspondence of a merge**, read off a coarsening `c` from the old (fine) skeleton `G`
onto the new (coarse) one `G'`: a coarse production comes from every fine production it
identifies. -/
def ofCoarseningImage (c : Coarsening G G') : ProdCorrespondence G G' := ofImage c.imgProd

/-- Unfolding the correspondence of a merge. -/
@[simp]
theorem ofCoarseningImage_pairs (c : Coarsening G G') (e' : Prods G') (e : Prods G) :
    (ofCoarseningImage c).Pairs e' e ↔ c.imgProd e = e' := Iff.rfl

end Basic

/-! ### The mask and the pruning to the reach of a start -/

section Mask

variable {V : Type u} [Fintype V] (G : Skeleton V)

/-- **The correspondence of a mask** at a kept set `A`: a kept production with itself. -/
def mask (A : G.KeptSet) : ProdCorrespondence G (G.maskSub A) :=
  ofMap fun e => ⟨e.1, e.2.1⟩

/-- Unfolding the correspondence of a mask. -/
@[simp]
theorem mask_pairs (A : G.KeptSet) (e' : Prods (G.maskSub A)) (e : Prods G) :
    (mask G A).Pairs e' e ↔ (⟨e'.1, e'.2.1⟩ : Prods G) = e := Iff.rfl

/-- **The correspondence of the pruning to the rules reachable from a start** `s`
(preconditioning): a surviving production with itself. A change of start alone changes no
skeleton; its correspondence is `refl`, and the pruning it entails is this one. -/
noncomputable def precondition (s : V) : ProdCorrespondence G (G.precondition s) :=
  ofMap fun e => ⟨e.1.1, e.2⟩

/-- Unfolding the correspondence of the pruning. -/
@[simp]
theorem precondition_pairs (s : V) (e' : Prods (G.precondition s)) (e : Prods G) :
    (precondition G s).Pairs e' e ↔ (⟨e'.1.1, e'.2⟩ : Prods G) = e := Iff.rfl

end Mask

/-! ### The emphasis -/

section Emphasis

variable {V : Type u} {V' : Type v} [Fintype V] [Fintype V']
  {G : Skeleton V} {G' : Skeleton V'}

/-- **The emphasis** of a charge `γ'` of the new skeleton over a charge `γ` of the old one, at a
production `p'` of the new skeleton and a production `p` of the old one: `ln(γ'(p') / γ(p))`. It is
read at the pairs a correspondence relates. JUNK VALUES: `0` where either charge is `0`, and
`ln|γ'(p') / γ(p)|` where the ratio is negative. -/
noncomputable def emphasis (γ : G.ProdFun) (γ' : G'.ProdFun) (e' : Prods G') (e : Prods G) : ℝ :=
  Real.log (γ' e'.1 e'.2 / γ e.1 e.2)

/-- Unfolding the emphasis. -/
theorem emphasis_eq (γ : G.ProdFun) (γ' : G'.ProdFun) (e' : Prods G') (e : Prods G) :
    emphasis γ γ' e' e = Real.log (γ' e'.1 e'.2 / γ e.1 e.2) := rfl

/-- The members of a production of the new skeleton **share a charge**: every two productions of
the old skeleton it is paired with carry the same value of `γ`. -/
def IsOneValued (c : ProdCorrespondence G G') (γ : G.ProdFun) (e' : Prods G') : Prop :=
  ∀ e₁ e₂, c.Pairs e' e₁ → c.Pairs e' e₂ → γ e₁.1 e₁.2 = γ e₂.1 e₂.2

/-- If the members share a charge, the emphasis has one value over them. -/
theorem emphasis_eq_of_isOneValued {c : ProdCorrespondence G G'} {γ : G.ProdFun}
    (γ' : G'.ProdFun) {e' : Prods G'} (h : c.IsOneValued γ e') {e₁ e₂ : Prods G}
    (h₁ : c.Pairs e' e₁) (h₂ : c.Pairs e' e₂) : emphasis γ γ' e' e₁ = emphasis γ γ' e' e₂ := by
  simp only [emphasis_eq, h e₁ e₂ h₁ h₂]

/-- **The report of the emphasis at a production of the new skeleton**: one value over all its
members, one value per member (`some` at a member, `none` elsewhere), or, at a new production,
the production's own charge in place of an emphasis. -/
inductive EmphasisReading (G : Skeleton V) where
  /-- One value, shared by every member. -/
  | value (h : ℝ)
  /-- One value per member: `some` at a member, `none` at a production that is not one. -/
  | perMember (h : Prods G → Option ℝ)
  /-- A new production: its charge, reported in place of an emphasis. -/
  | newCharge (γ' : ℝ)

open Classical in
/-- **The reading of the emphasis** at a production `p'` of the new skeleton: at a new production
the charge `γ'(p')`; when the members share a charge the one value (read at a member); otherwise
the per-member values. -/
noncomputable def reading (c : ProdCorrespondence G G') (γ : G.ProdFun) (γ' : G'.ProdFun)
    (e' : Prods G') : EmphasisReading G :=
  if hnew : c.IsNew e' then .newCharge (γ' e'.1 e'.2)
  else if c.IsOneValued γ e' then
    .value (emphasis γ γ' e' (Classical.choose (exists_pairs_of_not_isNew hnew)))
  else .perMember fun e => if c.Pairs e' e then some (emphasis γ γ' e' e) else none

/-- At a new production the reading is its charge. -/
theorem reading_of_isNew {c : ProdCorrespondence G G'} (γ : G.ProdFun) (γ' : G'.ProdFun)
    {e' : Prods G'} (h : c.IsNew e') : c.reading γ γ' e' = .newCharge (γ' e'.1 e'.2) := by
  simp [reading, h]

/-- When the members share a charge, the reading is the emphasis at any member. -/
theorem reading_of_pairs_of_isOneValued {c : ProdCorrespondence G G'} {γ : G.ProdFun}
    (γ' : G'.ProdFun) {e' : Prods G'} {e : Prods G} (he : c.Pairs e' e)
    (h : c.IsOneValued γ e') : c.reading γ γ' e' = .value (emphasis γ γ' e' e) := by
  have hnew : ¬ c.IsNew e' := fun hn => hn e he
  rw [reading, dif_neg hnew, if_pos h]
  congr 1
  exact emphasis_eq_of_isOneValued γ' h (Classical.choose_spec (exists_pairs_of_not_isNew hnew)) he

end Emphasis

/-! ### The re-charge instance -/

section Recharge

variable {V : Type u} [Fintype V] {G : Skeleton V}

/-- **The emphasis of a re-charge**: on one skeleton, the emphasis of `γ'` over `γ` at every
production, `h(p) = ln(γ'(p) / γ(p))`, as a production function. JUNK VALUES: `0` where either
charge is `0`, and `ln|γ'(p) / γ(p)|` where the ratio is negative. -/
noncomputable def rechargeEmphasis (γ γ' : G.ProdFun) : G.ProdFun :=
  fun R p => Real.log (γ' R p / γ R p)

/-- Unfolding the emphasis of a re-charge. -/
@[simp]
theorem rechargeEmphasis_apply (γ γ' : G.ProdFun) (R : V) (p : G.Production R) :
    rechargeEmphasis γ γ' R p = Real.log (γ' R p / γ R p) := rfl

/-- At the identity correspondence the emphasis at a production and itself is the emphasis of
the re-charge there. -/
theorem emphasis_self (γ γ' : G.ProdFun) (e : Prods G) :
    emphasis γ γ' e e = rechargeEmphasis γ γ' e.1 e.2 := rfl

/-- **The emphasis of `γ·e^h` over `γ` is `h`**, at a charge vanishing nowhere. -/
theorem rechargeEmphasis_rechargedCharge {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), γ R p ≠ 0)
    (h : G.ProdFun) : rechargeEmphasis γ (Recharge.rechargedCharge γ h) = h := by
  funext R p
  rw [rechargeEmphasis_apply, Recharge.rechargedCharge_apply, mul_div_cancel_left₀ _ (hγ R p),
    Real.log_exp]

/-- **Every positive charge is a modulation of a positive charge by its emphasis**:
`γ·e^{h} = γ'` at `h = ln(γ'/γ)`. -/
theorem rechargedCharge_rechargeEmphasis {γ γ' : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') : Recharge.rechargedCharge γ (rechargeEmphasis γ γ') = γ' := by
  funext R p
  rw [Recharge.rechargedCharge_apply, rechargeEmphasis_apply,
    Real.exp_log (div_pos (hγ' R p) (hγ R p)), mul_div_cancel₀ _ (hγ R p).ne']

/-- **The re-charge instance**: at positive charges, the emphasis of `γ'` over `γ` is the unique
production function `h` with `γ' = γ·e^h`. -/
theorem rechargedCharge_eq_iff {γ γ' : G.ProdFun} (hγ : G.IsPositiveCharge γ)
    (hγ' : G.IsPositiveCharge γ') (h : G.ProdFun) :
    Recharge.rechargedCharge γ h = γ' ↔ h = rechargeEmphasis γ γ' := by
  constructor
  · rintro rfl
    exact (rechargeEmphasis_rechargedCharge (fun R p => (hγ R p).ne') h).symm
  · rintro rfl
    exact rechargedCharge_rechargeEmphasis hγ hγ'

/-- At the identity correspondence the emphasis of `γ·e^h` over `γ` at every pair is `h`, for a
charge `γ` vanishing nowhere. -/
theorem emphasis_refl_rechargedCharge {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), γ R p ≠ 0)
    (h : G.ProdFun) {e' e : Prods G} (he : (refl G).Pairs e' e) :
    emphasis γ (Recharge.rechargedCharge γ h) e' e = h e'.1 e'.2 := by
  rw [(refl_pairs e' e).1 he, emphasis_self, rechargeEmphasis_rechargedCharge hγ]

/-- **The report of a re-charge**: at the identity correspondence, the reading of `γ·e^h` over `γ`
at every production is the one value `h` there, for a charge `γ` vanishing nowhere. -/
theorem reading_refl_rechargedCharge {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), γ R p ≠ 0)
    (h : G.ProdFun) (e : Prods G) :
    (refl G).reading γ (Recharge.rechargedCharge γ h) e = .value (h e.1 e.2) := by
  have hone : (refl G).IsOneValued γ e := by
    intro e₁ e₂ h₁ h₂
    rw [← (refl_pairs e e₁).1 h₁, ← (refl_pairs e e₂).1 h₂]
  rw [reading_of_pairs_of_isOneValued _ rfl hone, emphasis_self,
    rechargeEmphasis_rechargedCharge hγ]

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **A correspondence keeps the charge**: at every pair it relates, the charge `γ'` of the new
skeleton at the new production equals the charge `γ` of the old skeleton at the old production,
and the emphasis there is zero. -/
def KeepsCharge {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.ProdCorrespondence G G') (γ : G.ProdFun) (γ' : G'.ProdFun) :
    Prop :=
  ∀ e' e, c.Pairs e' e → γ' e'.1 e'.2 = γ e.1 e.2 ∧ emphasis γ γ' e' e = 0

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **The emphasis at equal values is zero**, with no positivity: `ln(x/x) = 0` at every real
`x`. -/
theorem emphasis_eq_zero_of_eq {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {γ : G.ProdFun} {γ' : G'.ProdFun} {e' : PricedGrammars.GrammarCoarsening.Prods G'}
    {e : PricedGrammars.GrammarCoarsening.Prods G} (h : γ' e'.fst e'.snd = γ e.fst e.snd) :
    PricedGrammars.ProdCorrespondence.emphasis γ γ' e' e = (0 : ℝ) := by
  rw [emphasis_eq, h]
  rcases eq_or_ne (γ e.1 e.2) 0 with h0 | h0
  · rw [h0, div_zero, Real.log_zero]
  · rw [div_self h0, Real.log_one]

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- A correspondence keeps the charge as soon as the two charges agree at every pair. -/
theorem keepsCharge_of_eq {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {c : PricedGrammars.ProdCorrespondence G G'} {γ : G.ProdFun} {γ' : G'.ProdFun}
    (h : ∀ (e' : PricedGrammars.GrammarCoarsening.Prods G')
      (e : PricedGrammars.GrammarCoarsening.Prods G),
      c.Pairs e' e → γ' e'.fst e'.snd = γ e.fst e.snd) :
    c.KeepsCharge γ γ' :=
  fun e' e he => ⟨h e' e he, emphasis_eq_zero_of_eq (h e' e he)⟩

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **Kept charges compose**: if the first step keeps `γ` as `γ'` and the second keeps `γ'` as
`γ''`, the composite keeps `γ` as `γ''`. -/
theorem KeepsCharge.comp {V : Type*} {V' : Type*} {V'' : Type*} [Fintype V] [Fintype V']
    [Fintype V''] {G : PricedGrammars.Skeleton V}
    {G' : PricedGrammars.Skeleton V'}
    {G'' : PricedGrammars.Skeleton V''}
    {c₁ : PricedGrammars.ProdCorrespondence G G'}
    {c₂ : PricedGrammars.ProdCorrespondence G' G''} {γ : G.ProdFun} {γ' : G'.ProdFun}
    {γ'' : G''.ProdFun} (h₁ : c₁.KeepsCharge γ γ') (h₂ : c₂.KeepsCharge γ' γ'') : (c₁.comp
    c₂).KeepsCharge γ γ'' :=
  keepsCharge_of_eq fun e'' e ⟨e', h2, h1⟩ => (h₂ e'' e' h2).1.trans (h₁ e' e h1).1

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **A correspondence keeps the production data**: at every pair it relates, the new production
has the surcharge and the number of references of the old one. -/
def KeepsData {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.ProdCorrespondence G G') : Prop :=
  ∀ e' e, c.Pairs e' e → G'.cost e'.1 e'.2 = G.cost e.1 e.2 ∧
    ∑ S, G'.mult e'.1 e'.2 S = ∑ S, G.mult e.1 e.2 S

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **A charge read off the production data is kept** by a correspondence keeping the production
data: if both charges are `φ` of the surcharge and of the number of references, they agree at every
pair and the emphasis vanishes there. -/
theorem KeepsData.keepsCharge {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {c : PricedGrammars.ProdCorrespondence G G'} (hc : c.KeepsData) {φ : ℝ → ℕ → ℝ}
    {γ : G.ProdFun} {γ' : G'.ProdFun}
    (hγ : ∀ (R : V) (p : G.Production R), γ R p = φ (G.cost R p) (∑ S, G.mult R p S))
    (hγ' : ∀ (R : V') (p : G'.Production R), γ' R p = φ (G'.cost R p) (∑ S, G'.mult R p S)) :
    c.KeepsCharge γ γ' :=
  keepsCharge_of_eq fun e' e he => by
    rw [hγ, hγ', (hc e' e he).1, (hc e' e he).2]

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **Kept data compose.** -/
theorem KeepsData.comp {V : Type*} {V' : Type*} {V'' : Type*} [Fintype V] [Fintype V'] [Fintype V'']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {G'' : PricedGrammars.Skeleton V''}
    {c₁ : PricedGrammars.ProdCorrespondence G G'}
    {c₂ : PricedGrammars.ProdCorrespondence G' G''} (h₁ : c₁.KeepsData)
    (h₂ : c₂.KeepsData) :
    (c₁.comp c₂).KeepsData :=
  fun e'' e ⟨e', h2, h1⟩ =>
    ⟨(h₂ e'' e' h2).1.trans (h₁ e' e h1).1, (h₂ e'' e' h2).2.trans (h₁ e' e h1).2⟩

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- A correspondence given by a partial map keeps the data as soon as every image does. -/
theorem keepsData_ofPartialMap {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    {f : PricedGrammars.GrammarCoarsening.Prods G' →
      Option (PricedGrammars.GrammarCoarsening.Prods G)}
    (h : ∀ (e' : PricedGrammars.GrammarCoarsening.Prods G')
      (e : PricedGrammars.GrammarCoarsening.Prods G), f e' = Option.some e →
      G'.cost e'.fst e'.snd = G.cost e.fst e.snd ∧
        ∑ S, G'.mult e'.fst e'.snd S = ∑ S, G.mult e.fst e.snd S) :
    (PricedGrammars.ProdCorrespondence.ofPartialMap f).KeepsData :=
  fun e' e he => h e' e ((ofPartialMap_pairs f e' e).1 he)

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- **A coarsening keeps the number of references** of a production: the reference bijection
matches the coarse references with the fine ones. -/
theorem sum_mult_emap {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G) (R' : V') (p' : G'.Production
        R') :
    ∑ S, G.mult (c.vmap R') (c.emap R' p') S = ∑ S', G'.mult R' p' S' := by
  have h := Fintype.card_congr (c.ref R' p')
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- The correspondence of a coarsening keeps the data when it keeps the surcharge. -/
theorem keepsData_ofCoarsening {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G' G)
    (hcost : ∀ (R' : V') (p' : G'.Production R'), G.cost (c.vmap R') (c.emap R' p') = G'.cost R' p')
        :
    (PricedGrammars.ProdCorrespondence.ofCoarsening c).KeepsData := by
  rintro e' e rfl
  exact ⟨(hcost e'.1 e'.2).symm, (sum_mult_emap c e'.1 e'.2).symm⟩

open PricedGrammars.Skeleton in
open scoped BigOperators in
/-- The correspondence of a coarsening read from the coarse side keeps the data when the
coarsening keeps the surcharge. -/
theorem keepsData_ofCoarseningImage {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : PricedGrammars.Skeleton V} {G' : PricedGrammars.Skeleton V'}
    (c : PricedGrammars.GrammarCoarsening.Coarsening G G')
    (hcost : ∀ (R : V) (p : G.Production R), G'.cost (c.vmap R) (c.emap R p) = G.cost R p) :
    (PricedGrammars.ProdCorrespondence.ofCoarseningImage c).KeepsData := by
  rintro e' e rfl
  exact ⟨hcost e.1 e.2, sum_mult_emap c e.1 e.2⟩

end Recharge

end ProdCorrespondence

end PricedGrammars
