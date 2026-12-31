/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Data.Finite.Sum
public import PricedGrammars.Classical.Computability.PrimrecElementary
public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.BinaryForm
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.OneCounterPattern
import PricedGrammars.Classical.Data.FinsuppList
import PricedGrammars.Countable.BinarizeInlining
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.OneCounterPricing

/-!
# One-counter patterns: the computable presentation and the least fixed point

A one-counter pattern with finitely many indices of a coded type has a computable presentation: the
list of reference lists of a rule `(n, φ)` is read from finitely many data, the lists of the
boundary rules and, at an interior level, the list of the rule of the same index at the lowest
interior level with every reference moved up by the level. A level-homogeneous charge or shares with
values named by fraction codes are computable rows of this presentation. At a positive charge and
unnormalised shares of share scale at most one at every rule, the least fixed point of the charged
operator of the one-counter grammar is then a computable family of points of `[0, ∞]`, uniformly in
the rule.

## Main definitions

* `OneCounterPattern.presentedRefLists`, `OneCounterPattern.presentedEquiv` — the list of reference
  lists of a rule of a one-counter pattern, and its productions as the positions of the list.
* `OneCounterPattern.computablePresentation` — the computable presentation of the one-counter
  skeleton, as the constant family over `Unit`.

## Main results

* `OneCounterPattern.mapDomain_interiorMultAt`: the reference multiset of an interior production at
  a level `n ≥ n_∂` is its reference multiset at the level `n_∂` with every reference moved up by `n
  - n_∂`.
* `OneCounterPattern.primrec_presentedRefLists`: the list of reference lists is primitive recursive
  in the rule, for finitely many indices of a coded type; the general fact used is
  `Primrec.comp_min_fst`.
* `OneCounterPattern.isComputableRow_of_isLevelHomogeneous`: a level-homogeneous row whose values
  are named by fraction codes is a computable row of the presentation.
* `OneCounterPattern.isComputable_chargedLfp_oneCounter`: for a positive charge and unnormalised
  shares of share scale at most one at every rule, share-homogeneous and with values named by
  fraction codes, the least fixed point is `ENNReal.IsComputable` as a family in the rule. The
  pattern has finitely many indices of a coded type; it need not be productive.
* `OneCounterPattern.isLowerSemicomputable_chargedLfp_oneCounter`: for a positive charge and shares
  that are finite at every production, share-homogeneous and with values named by fraction codes,
  the least fixed point is `ENNReal.IsLowerSemicomputable` as a family in the rule; nothing is asked
  of the share scale.

## Modeling decisions

* **The charge and the shares are read.** The charge and the shares are given on the productions
  of the one-counter skeleton; the presentation reads their values position by position, and
  nothing here forms a row.
* **Values named by fraction codes.** The hypothesis `∃ c : FracCode, f R p = ENNReal.ofFracCode c`
  says that the value is a nonnegative rational or `∞`; every nonnegative rational has a code
  (`ENNReal.exists_ofFracCode_some_eq_coe_nnratCast`). It is a hypothesis on the data, beside
  level-homogeneity: a level-homogeneous row on finitely many indices takes finitely many
  values, and each of them is asked to have a code.
* **The orders are chosen.** A pattern lists its productions by abstract finite types, so the
  order of the productions of a rule and of the references of a production is chosen once
  (`Finite.listOfFn`, `CountableSkeleton.refList`); the presentation is data that depends on these
  choices, and the interior rules share the order chosen at the lowest interior level.
* **The floor comes from the pattern.** A positive level-homogeneous charge on finitely many
  indices has a charge floor (`OneCounterPattern.hasChargeFloor_oneCounter`), which is what the
  two-sided statement on a presented family asks
  (`CountableSkeleton.ComputablePresentation.isComputable_chargedLfp`); a share profile
  is unnormalised shares of share scale one.
* **No parameter.** The presentation is the constant family over `Unit`; it is read over another
  coded parameter by `CountableSkeleton.ComputablePresentation.comp`.

## Scope

* Finitely many indices: the primitive recursive list of reference lists is built from the finitely
  many boundary rules and interior lists. A pattern with infinitely many indices is not treated.
* Rational data only: a charge or shares whose values are not named by fraction codes are not
  treated.
* Level-homogeneous rows only: the two statements on the least fixed point take a share-homogeneous
  pair. A charge or shares that are computable rows of the presentation without being
  level-homogeneous are covered by the statements on presented families, applied to
  `OneCounterPattern.computablePresentation`.
* The charge and the shares do not depend on a parameter.
* Nothing is stated about the rate at which the approximations approach the least fixed point, nor
  about deciding any property of a pattern.

## Tags

one-counter pattern, computable presentation, solved charge, computable real
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

universe u v

namespace PricedGrammars

namespace OneCounterPattern

open CountableSkeleton

variable {Φ : Type v} (O : OneCounterPattern.{u} Φ)

/-! ### The rows of a one-counter pattern as lists -/

/-- **The interior reference multiset at a level is the shifted reference multiset at the lowest
interior level**: the reference multiset of an interior production at a level `n ≥ n_∂` is the
reference multiset of the same production at the level `n_∂`, every reference moved up by `n - n_∂`
levels. -/
theorem mapDomain_interiorMultAt {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ} (q : O.InteriorProduction φ) :
    (O.interiorMultAt O.nBd q).mapDomain (Prod.map (· + (n - O.nBd)) id) =
      O.interiorMultAt n q := by
  have hinj : Function.Injective (Prod.map (· + (n - O.nBd)) (id : Φ → Φ)) :=
    Function.Injective.prodMap (add_left_injective _) Function.injective_id
  ext ⟨m, ψ⟩
  by_cases hm : n - O.nBd ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    change (O.interiorMultAt O.nBd q).mapDomain _ (Prod.map (· + (n - O.nBd)) id (k, ψ)) = _
    rw [Finsupp.mapDomain_apply hinj, interiorMultAt_apply, interiorMultAt_apply]
    congr 2
    push_cast
    omega
  · have hr : (m, ψ) ∉ Set.range (Prod.map (· + (n - O.nBd)) (id : Φ → Φ)) := by
      rintro ⟨T, hT⟩
      have h : T.1 + (n - O.nBd) = m := congrArg Prod.fst hT
      exact hm (h ▸ Nat.le_add_left _ _)
    rw [Finsupp.mapDomain_of_notMem_range _ _ hr, interiorMultAt_apply]
    by_contra h
    have := O.neg_nBd_le_shift φ q _ (Ne.symm h)
    simp only at this
    omega

/-- **The list of reference lists of a rule** of a one-counter pattern: at a boundary level the
references of the rule's productions, each as its list of references, in an order chosen once; at an
interior level the list of the rule of the same index at the lowest interior level, every reference
moved up by the difference of the levels. -/
def presentedRefLists (R : ℕ × Φ) : List (List (ℕ × Φ)) :=
  if R.1 < O.nBd then Finite.listOfFn fun p : (oneCounter O).Production R ↦ refList p
  else (Finite.listOfFn fun p : (oneCounter O).Production (O.nBd, R.2) ↦ refList p).map
    (List.map (Prod.map (· + (R.1 - O.nBd)) id))

/-- **The productions of a rule of a one-counter pattern are the positions of its list of
reference lists**; at an interior level a production has the position of the same interior
production at the lowest interior level. -/
def presentedEquiv (R : ℕ × Φ) : (oneCounter O).Production R ≃ Fin (O.presentedRefLists R).length :=
  if h : R.1 < O.nBd then
    (Finite.listOfFnEquiv fun p : (oneCounter O).Production R ↦ refList p).trans
      (finCongr (by rw [presentedRefLists, if_pos h]))
  else
    ((O.interiorEquiv (not_lt.1 h) R.2).symm.trans (O.interiorEquiv le_rfl R.2)).trans
      ((Finite.listOfFnEquiv fun p : (oneCounter O).Production (O.nBd, R.2) ↦ refList p).trans
        (finCongr (by rw [presentedRefLists, if_neg h, List.length_map])))

/-- At a boundary level a production has its position in the chosen list of the rule's
productions. -/
theorem presentedEquiv_val_of_lt {R : ℕ × Φ} (h : R.1 < O.nBd)
    (p : (oneCounter O).Production R) :
    (O.presentedEquiv R p : ℕ) =
      (Finite.listOfFnEquiv (fun p : (oneCounter O).Production R ↦ refList p) p : ℕ) := by
  rw [presentedEquiv, dif_pos h]
  rfl

/-- The position of an interior production does not depend on the level. -/
theorem presentedEquiv_val_interiorProd {n : ℕ} (hn : O.nBd ≤ n) {φ : Φ}
    (q : O.InteriorProduction φ) :
    (O.presentedEquiv (n, φ) (O.interiorProd hn q) : ℕ) =
      (Finite.listOfFnEquiv (fun p : (oneCounter O).Production (O.nBd, φ) ↦ refList p)
        (O.interiorProd le_rfl q) : ℕ) := by
  rw [presentedEquiv, dif_neg (not_lt.2 hn)]
  rfl

/-- The entry of a rule's list of reference lists at a production's position lists the references of
the production. -/
theorem exists_getElem?_presentedRefLists (R : ℕ × Φ) (p : (oneCounter O).Production R) :
    ∃ L : List (ℕ × Φ), (O.presentedRefLists R)[(O.presentedEquiv R p : ℕ)]? = some L ∧
      (L.map fun S ↦ Finsupp.single S 1).sum = (oneCounter O).mult R p := by
  by_cases h : R.1 < O.nBd
  · refine ⟨refList p, ?_, sum_map_single_refList R p⟩
    rw [O.presentedEquiv_val_of_lt h, presentedRefLists, if_pos h]
    exact Finite.getElem?_listOfFn _ p
  · obtain ⟨n, φ⟩ := R
    have hn : O.nBd ≤ n := not_lt.1 h
    obtain ⟨q, rfl⟩ := (O.interiorEquiv hn φ).surjective p
    refine ⟨(refList (O.interiorProd le_rfl q)).map (Prod.map (· + (n - O.nBd)) id), ?_, ?_⟩
    · rw [interiorEquiv_apply, O.presentedEquiv_val_interiorProd hn, presentedRefLists, if_neg h,
        List.getElem?_map, Finite.getElem?_listOfFn]
      rfl
    · rw [List.map_map]
      refine (Finsupp.mapDomain_sum_map_single _ _).symm.trans ?_
      rw [sum_map_single_refList]
      exact O.mapDomain_interiorMultAt hn q

variable [Finite Φ] [Primcodable Φ]

/-- **The list of reference lists of a one-counter pattern is primitive recursive** in the rule, for
finitely many indices of a coded type. -/
theorem primrec_presentedRefLists : Primrec O.presentedRefLists := by
  have h : Primrec fun R : ℕ × Φ ↦
      (Finite.listOfFn fun p : (oneCounter O).Production (min R.1 O.nBd, R.2) ↦ refList p).map
        (List.map (Prod.map (· + (R.1 - O.nBd)) id)) :=
    Primrec.list_map (Primrec.comp_min_fst O.nBd fun R' ↦
        Finite.listOfFn fun p : (oneCounter O).Production R' ↦ refList p)
      (Primrec.list_map Primrec.snd
        (Primrec.pair (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const O.nBd))) (Primrec.snd.comp Primrec.snd)).to₂).to₂
  refine h.of_eq fun ⟨n, φ⟩ ↦ ?_
  by_cases hn : n < O.nBd
  · rw [presentedRefLists, if_pos hn, min_eq_left hn.le, Nat.sub_eq_zero_of_le hn.le]
    exact (List.map_congr_left fun l _ ↦ List.map_id l).trans (List.map_id _)
  · rw [presentedRefLists, if_neg hn, min_eq_right (not_lt.1 hn)]

/-- **The computable presentation of a one-counter pattern** with finitely many indices of a
coded type: the list of reference lists of a rule is read from the finitely many boundary rules and,
at an interior level, from the rule of the same index at the lowest interior level, shifted by the
level. The family is the constant family over `Unit`. -/
def computablePresentation : ComputablePresentation fun _ : Unit ↦ oneCounter O where
  refLists _ R := O.presentedRefLists R
  computable_rows := O.primrec_presentedRefLists.to_comp.comp Computable.snd
  prodEquiv _ R := O.presentedEquiv R
  mult_eq _ R p := by
    obtain ⟨L, hL, hsum⟩ := O.exists_getElem?_presentedRefLists R p
    rw [List.get_eq_getElem, (List.getElem_eq_iff _).2 hL, hsum]

/-! ### Level-homogeneous rows named by fraction codes -/

/-- **A level-homogeneous row with values named by fraction codes is a computable row** of the
computable presentation of a one-counter pattern: its values at the finitely many boundary rules
and at the lowest interior level determine it. -/
theorem isComputableRow_of_isLevelHomogeneous {f : ∀ R, (oneCounter O).Production R → ℝ≥0∞}
    (hf : O.IsLevelHomogeneous f) (hc : ∀ R p, ∃ c : FracCode, f R p = ENNReal.ofFracCode c) :
    O.computablePresentation.IsComputableRow fun _ ↦ f := by
  choose c hc using hc
  let L : ℕ × Φ → List FracCode := fun R ↦
    List.ofFn fun i : Fin (O.presentedRefLists R).length ↦ c R ((O.presentedEquiv R).symm i)
  have key : ∀ R p, f R p = ENNReal.ofFracCode ((L R).getD (O.presentedEquiv R p) none) := by
    intro R p
    have h : (L R)[(O.presentedEquiv R p : ℕ)]? = some (c R p) := by
      rw [List.getElem?_ofFn, dif_pos (O.presentedEquiv R p).isLt, Fin.eta,
        Equiv.symm_apply_apply]
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact hc R p
  refine ⟨fun _ x ↦ (L (min x.1.1 O.nBd, x.1.2)).getD x.2 none,
    ((Primrec.list_getD none).comp ((Primrec.comp_min_fst O.nBd L).comp
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to_comp,
    fun _ ⟨n, φ⟩ p ↦ ?_⟩
  change f (n, φ) p =
    ENNReal.ofFracCode ((L (min n O.nBd, φ)).getD (O.presentedEquiv (n, φ) p) none)
  by_cases hn : n < O.nBd
  · rw [min_eq_left hn.le]
    exact key (n, φ) p
  · have hn' : O.nBd ≤ n := not_lt.1 hn
    obtain ⟨q, rfl⟩ := (O.interiorEquiv hn' φ).surjective p
    rw [min_eq_right hn', interiorEquiv_apply, hf n hn' φ q,
      O.presentedEquiv_val_interiorProd hn']
    have h := key (O.nBd, φ) (O.interiorProd le_rfl q)
    rwa [O.presentedEquiv_val_interiorProd le_rfl] at h

/-! ### The least fixed point -/

variable {γ : ∀ R, (oneCounter O).Production R → ℝ≥0}
  {sp : ∀ R, (oneCounter O).Production R → ℝ≥0∞}

/-- **The least fixed point of a one-counter pattern is computable, uniformly in the rule.** For a
pattern with finitely many indices of a coded type, at a positive charge and unnormalised shares of
share scale at most one at every rule, share-homogeneous and with values named by fraction codes,
the least fixed point of the charged operator of the one-counter grammar is a computable family of
points of `[0, ∞]` in the rule `(n, φ)`. The pattern need not be productive. -/
theorem isComputable_chargedLfp_oneCounter (hh : O.IsShareHomogeneous γ sp)
    (hpos : (oneCounter O).IsPositiveCharge γ)
    (hcγ : ∀ R p, ∃ c : FracCode, (γ R p : ℝ≥0∞) = ENNReal.ofFracCode c)
    (hcsp : ∀ R p, ∃ c : FracCode, sp R p = ENNReal.ofFracCode c)
    (hsp : (oneCounter O).IsUnnormalizedShares sp)
    (hms : ∀ R, (oneCounter O).shareScale sp R ≤ 1) :
    ENNReal.IsComputable fun R : ℕ × Φ ↦ (oneCounter O).chargedLfp γ sp R :=
  (O.computablePresentation.isComputable_chargedLfp (γ := fun _ ↦ γ) (m := fun _ ↦ sp)
    (O.isComputableRow_of_isLevelHomogeneous (f := fun R p ↦ (γ R p : ℝ≥0∞))
      (fun n hn φ p ↦ congrArg _ (hh.1 n hn φ p)) hcγ)
    (O.isComputableRow_of_isLevelHomogeneous hh.2 hcsp) (fun _ ↦ hsp)
    (fun _ ↦ hasChargeFloor_oneCounter hpos hh.1) fun _ ↦ hms).comp
    (Computable.pair (Computable.const ()) Computable.id)

/-- **The least fixed point of a one-counter pattern is lower semicomputable, uniformly in the
rule.** For a pattern with finitely many indices of a coded type, at a positive charge and shares
finite at every production, share-homogeneous and with values named by fraction codes, the least
fixed point of the charged operator of the one-counter grammar is a lower semicomputable family in
the rule `(n, φ)`; the shares need be neither positive nor of share scale at most one. -/
theorem isLowerSemicomputable_chargedLfp_oneCounter (hh : O.IsShareHomogeneous γ sp)
    (hpos : (oneCounter O).IsPositiveCharge γ)
    (hcγ : ∀ R p, ∃ c : FracCode, (γ R p : ℝ≥0∞) = ENNReal.ofFracCode c)
    (hcsp : ∀ R p, ∃ c : FracCode, sp R p = ENNReal.ofFracCode c)
    (hfin : ∀ R p, sp R p ≠ ⊤) :
    ENNReal.IsLowerSemicomputable fun R : ℕ × Φ ↦ (oneCounter O).chargedLfp γ sp R :=
  (O.computablePresentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge
    (γ := fun _ ↦ γ) (m := fun _ ↦ sp)
    (O.isComputableRow_of_isLevelHomogeneous (f := fun R p ↦ (γ R p : ℝ≥0∞))
      (fun n hn φ p ↦ congrArg _ (hh.1 n hn φ p)) hcγ)
    (O.isComputableRow_of_isLevelHomogeneous hh.2 hcsp) (fun _ ↦ hpos) fun _ ↦ hfin).comp
    (Computable.pair (Computable.const ()) Computable.id)

end OneCounterPattern

end PricedGrammars
