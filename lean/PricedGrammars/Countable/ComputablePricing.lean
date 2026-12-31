/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.GreatestFixedPointAgreement
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# The charged operator on a computable presentation

On a computable presentation of a family of countable skeletons, at a charge and shares that are
computable rows, the iterates of the charged operator from zero and from infinity are families of
fractions computable jointly in the parameter, the number of iterations and the rule. The least
fixed point of the charged operator, as a family in the parameter and the rule, is therefore lower
semicomputable under a positive rule floor, the greatest fixed point is upper semicomputable with no
hypothesis, and where the two agree — under a charge floor, or under path divergence on productive
skeletons, both at unnormalised shares of share scale at most one — the solved charge is a
computable family of points of `[0, ∞]`.

## Main results

* `CountableSkeleton.ComputablePresentation.exists_computable_iterate`: the iterates from any start
  vector named by computable fraction codes are named by computable fraction codes, at any
  nonnegative function in place of the charge and any shares (positivity is not used).
  `CountableSkeleton.ComputablePresentation.exists_computable_iterate_zero` and
  `CountableSkeleton.ComputablePresentation.exists_computable_iterate_top` are the starts `0` and
  `∞`.
* `CountableSkeleton.ComputablePresentation.isLowerSemicomputable_chargedLfp`: the least
  fixed point is lower semicomputable when every skeleton of the family has a positive rule floor;
  `ComputablePresentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge`: in
  particular at a positive charge and shares that are finite. Neither asks for productive
  skeletons or a charge floor.
* `CountableSkeleton.ComputablePresentation.isUpperSemicomputable_gfp`: the greatest fixed point
  is upper semicomputable.
* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp`: under a charge
  floor in every skeleton of the family, at unnormalised shares of share scale at most one at
  every rule, the least fixed point is computable. The skeletons need not be productive; by
  `CountableSkeleton.chargedLfp_eq_top_iff_not_isProductive` the value is `∞` exactly at
  the rules that are not productive.
* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp_of_isPathDivergent`:
  the same on productive skeletons under path divergence.
* `CountableSkeleton.ComputablePresentation.isComputable_chargedLfp_of_gfp_eq`: the
  common form, from a positive rule floor and the agreement of the two fixed points.

## Modeling decisions

* **Uniform statements.** Every statement is about the family indexed by the pairs of a parameter
  and a rule; "computable" for a family means lower and upper semicomputable, with values in
  `[0, ∞]`, so that `∞` is an admissible value. The floors and the share scales are assumed in
  each skeleton of the family separately, with no uniformity in the parameter.
* **The code computation uses no positivity.** One application of the charged operator is a sum, a
  division and an inverse of fractions, and the arithmetic of fraction codes follows the
  conventions of `[0, ∞]` at every edge (`0 / 0 = ∞ / ∞ = 0`, `0⁻¹ = ∞`), as the charged operator
  does; the iterates are computed by a recursion on the number of iterations that reads, at a
  rule, the previous values at the rules its reference lists name.
* **The upper approximants are the iterates from infinity.** They tend to the greatest fixed
  point; no bound read off a chosen production is used.

## Scope

* The two-sided statements are made where the two fixed points agree: under a charge floor, or under
  path divergence. Without either, and where the agreement of the two is not assumed, only the lower
  half is stated, and whether the least fixed point is then a computable point is not decided here.
* Under path divergence the skeletons are assumed productive; whether that assumption can be
  dropped there is not decided here.
* Rational data only, through `ComputablePresentation.IsComputableRow`; the positive rule floor
  in the lower half is a hypothesis and is not derived from the codes.
* No rate of convergence and no modulus is given for the iterates.

## Tags

countable skeleton, computable presentation, charged operator, solved charge, semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

/-! ### The iterates of the charged operator are computable families of fractions -/

open Computable in
/-- **The iterates of the charged operator are computable**: on a computable presentation, at a
charge and shares that are computable rows, the iterates of the charged operator from a start vector
named by computable fraction codes are named by fraction codes computable jointly in the parameter,
the number of iterations and the rule. -/
theorem exists_computable_iterate (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    {x₀ : α → V → ℝ≥0∞} {c₀ : α → V → FracCode} (hc₀ : Computable₂ c₀)
    (hx₀ : ∀ a R, x₀ a R = ENNReal.ofFracCode (c₀ a R)) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R,
      ENNReal.ofFracCode (c a (n, R)) =
        ((G a).chargedPhiAtShares (γ a) (m a))^[n] (x₀ a) R := by
  obtain ⟨cγ, hcγ, hγ⟩ := hγ
  obtain ⟨cm, hcm, hm⟩ := hm
  have : DecidableEq V := Encodable.decidableEqOfEncodable V
  let step (a : α) (R : V) (cx : V → FracCode) : FracCode :=
    FracCode.inv (FracCode.sum ((List.range (P.refLists a R).length).map fun i ↦
      FracCode.div (cm a (R, i)) (FracCode.add (cγ a (R, i))
        (FracCode.sum (((P.refLists a R).getD i []).map cx)))))
  have hstep : ∀ a R cx, ENNReal.ofFracCode (step a R cx) =
      (G a).chargedPhiAtShares (γ a) (m a) (fun S ↦ ENNReal.ofFracCode (cx S)) R := by
    intro a R cx
    rw [P.chargedPhiAtShares_eq_sum_range hγ hm]
    simp [step, List.map_map, Function.comp_def]
  let f : α → ℕ → V → FracCode := fun a n ↦
    Nat.rec (motive := fun _ ↦ V → FracCode) (c₀ a) (fun _ ih R ↦ step a R ih) n
  have hfs : ∀ a n R, f a (n + 1) R = step a R (f a n) := fun _ _ _ ↦ rfl
  have hval : ∀ a n R, ENNReal.ofFracCode (f a n R) =
      ((G a).chargedPhiAtShares (γ a) (m a))^[n] (x₀ a) R := by
    intro a n
    induction n with
    | zero => exact fun R ↦ (hx₀ a R).symm
    | succ n ih =>
      intro R
      rw [hfs, hstep, Function.iterate_succ_apply',
        (funext ih : (fun S ↦ ENNReal.ofFracCode (f a n S)) = _)]
  refine ⟨fun a q ↦ f a q.1 q.2, ?_, fun a n R ↦ hval a n R⟩
  have hrows : Computable fun x : α × ℕ × V × List (V × FracCode) ↦ P.refLists x.1 x.2.2.1 :=
    P.computable_rows.comp fst (fst.comp (snd.comp snd))
  have hbody : Computable fun y : (α × ℕ × V × List (V × FracCode)) × ℕ ↦
      (P.refLists y.1.1 y.1.2.2.1).getD y.2 [] :=
    (Primrec.list_getD []).to_comp.comp (hrows.comp fst) snd
  have hlook : Computable₂ fun (y : (α × ℕ × V × List (V × FracCode)) × ℕ) (S : V) ↦
      (y.1.2.2.2.lookup S).getD (none : FracCode) :=
    (option_getD (listLookup.comp snd (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
      (const none)).to₂
  have hterm : Computable₂ fun (x : α × ℕ × V × List (V × FracCode)) (i : ℕ) ↦
      FracCode.div (cm x.1 (x.2.2.1, i)) (FracCode.add (cγ x.1 (x.2.2.1, i))
        (FracCode.sum (((P.refLists x.1 x.2.2.1).getD i []).map
          fun S ↦ (x.2.2.2.lookup S).getD (none : FracCode)))) :=
    (FracCode.primrec₂_div.to_comp.comp
      (hcm.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
      (FracCode.primrec₂_add.to_comp.comp
        (hcγ.comp (fst.comp fst) ((fst.comp (snd.comp (snd.comp fst))).pair snd))
        (FracCode.primrec_sum.to_comp.comp (list_map hbody hlook)))).to₂
  have hg : Computable₂ fun (a : α) (q : ℕ × V × List (V × FracCode)) ↦
      step a q.2.1 fun S ↦ (q.2.2.lookup S).getD (none : FracCode) :=
    (FracCode.primrec_inv.to_comp.comp (FracCode.primrec_sum.to_comp.comp
      (list_map (Primrec.list_range.to_comp.comp (list_length.comp hrows)) hterm))).to₂
  refine nat_local_rec_graph f (l := fun a R ↦ (P.refLists a R).flatten) (z := c₀)
    (Primrec.list_flatten.to_comp.comp P.computable_rows) hc₀ hg (fun _ _ ↦ rfl) fun a n R ↦ ?_
  rw [hfs]
  refine congrArg (fun L ↦ FracCode.inv (FracCode.sum L)) (List.map_congr_left fun i hi ↦ ?_)
  refine congrArg (fun L ↦ FracCode.div _ (FracCode.add _ (FracCode.sum L)))
    (List.map_congr_left fun S hS ↦ ?_)
  have hmem : (P.refLists a R).getD i [] ∈ P.refLists a R := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (List.mem_range.1 hi),
      Option.getD_some]
    exact List.getElem_mem _
  rw [List.lookup_graph _ (List.mem_flatten.2 ⟨_, hmem, hS⟩)]
  rfl

/-- **The iterates from zero are computable** families of fractions, jointly in the parameter, the
number of iterations and the rule, at a charge and shares that are computable rows of a computable
presentation. -/
theorem exists_computable_iterate_zero (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R,
      ENNReal.ofFracCode (c a (n, R)) = ((G a).chargedPhiAtShares (γ a) (m a))^[n] 0 R :=
  P.exists_computable_iterate hγ hm (x₀ := fun _ _ ↦ 0) (c₀ := fun _ _ ↦ FracCode.ofNat 0)
    (Computable.const _).to₂ fun _ _ ↦ by simp

/-- **The iterates from infinity are computable** families of fractions, jointly in the parameter,
the number of iterations and the rule, at a charge and shares that are computable rows of a
computable presentation. -/
theorem exists_computable_iterate_top (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) :
    ∃ c : α → ℕ × V → FracCode, Computable₂ c ∧ ∀ a n R,
      ENNReal.ofFracCode (c a (n, R)) = ((G a).chargedPhiAtShares (γ a) (m a))^[n] ⊤ R :=
  P.exists_computable_iterate hγ hm (x₀ := fun _ _ ↦ ⊤) (c₀ := fun _ _ ↦ none)
    (Computable.const _).to₂ fun _ _ ↦ rfl

/-! ### The solved charge as a family in the parameter and the rule -/

/-- **The least fixed point of the charged operator is lower semicomputable**, uniformly in the
parameter and the rule, at a charge and shares that are computable rows of a computable
presentation, wherever the rule floor is positive at every rule of every skeleton of the family: it
is the supremum of the iterates from zero. -/
theorem isLowerSemicomputable_chargedLfp (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a)) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_iterate_zero hγ hm
  refine ⟨fun q n ↦ c q.1 (n, q.2), hc.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.pair (Computable.snd.comp Computable.fst)), fun q ↦ ?_⟩
  change (G q.1).chargedLfp (γ q.1) (m q.1) q.2 = ⨆ n, ENNReal.ofFracCode (c q.1 (n, q.2))
  rw [chargedLfp_eq_iSup_iterate (hRF q.1), iSup_apply]
  exact iSup_congr fun n ↦ (hval q.1 n q.2).symm

/-- **The least fixed point of the charged operator is lower semicomputable at a positive charge and
finite shares**, uniformly in the parameter and the rule, for a charge and shares that are
computable rows of a computable presentation; no productivity of the skeletons and no charge floor
is assumed. -/
theorem isLowerSemicomputable_chargedLfp_of_isPositiveCharge
    (P : ComputablePresentation G) (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞))
    (hm : P.IsComputableRow m) (hpos : ∀ a, (G a).IsPositiveCharge (γ a))
    (hfin : ∀ a R p, m a R p ≠ ⊤) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦
      (G q.1).chargedLfp (γ q.1) (m q.1) q.2 :=
  P.isLowerSemicomputable_chargedLfp hγ hm fun a ↦
    hasPositiveRuleFloor_of_hasFiniteProductions (P.hasFiniteProductions a) (hpos a) (hfin a)

/-- **The greatest fixed point of the charged operator is upper semicomputable**, uniformly in the
parameter and the rule, at a charge and shares that are computable rows of a computable
presentation: it is the infimum of the iterates from infinity. -/
theorem isUpperSemicomputable_gfp (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      OrderHom.gfp ((G q.1).chargedPhiAtShares (γ q.1) (m q.1)) q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_iterate_top hγ hm
  refine ⟨fun q n ↦ c q.1 (n, q.2), hc.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.pair (Computable.snd.comp Computable.fst)), fun q ↦ ?_⟩
  change OrderHom.gfp ((G q.1).chargedPhiAtShares (γ q.1) (m q.1)) q.2 =
    ⨅ n, ENNReal.ofFracCode (c q.1 (n, q.2))
  rw [gfp_eq_iInf_iterate_top, iInf_apply]
  exact iInf_congr fun n ↦ (hval q.1 n q.2).symm

/-- **Where the greatest fixed point is the least, the least fixed point is computable**, uniformly
in the parameter and the rule, as a family of points of `[0, ∞]`, at a charge and shares that are
computable rows of a computable presentation with a positive rule floor in every skeleton of the
family: the iterates from zero approach it from below and the iterates from infinity from above. -/
theorem isComputable_chargedLfp_of_gfp_eq (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a))
    (h : ∀ a, OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) =
      (G a).chargedLfp (γ a) (m a)) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  refine ⟨P.isLowerSemicomputable_chargedLfp hγ hm hRF, ?_⟩
  have heq : (fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2) =
      fun q : α × V ↦ OrderHom.gfp ((G q.1).chargedPhiAtShares (γ q.1) (m q.1)) q.2 :=
    funext fun q ↦ (congrFun (h q.1) q.2).symm
  rw [heq]
  exact P.isUpperSemicomputable_gfp hγ hm

/-- **Under a charge floor the solved charge is computable**, uniformly in the parameter and the
rule, as a family of points of `[0, ∞]`: on a computable presentation, at a charge and shares
that are computable rows, with a charge floor and unnormalised shares of share scale at most one
at every rule in every skeleton of the family. The skeletons need not be productive: the value is
`∞` at the rules that are not productive. -/
theorem isComputable_chargedLfp (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 :=
  P.isComputable_chargedLfp_of_gfp_eq hγ hm
    (fun a ↦ (hfl a).hasPerRuleChargeFloor.hasPositiveRuleFloor fun R ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (hms a R))
    fun a ↦ gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one (hm' a) (hfl a)
      (hms a)

/-- **Under path divergence the solved charge is computable**, uniformly in the parameter and the
rule: on a computable presentation of productive skeletons, at a charge and shares that are
computable rows, with path divergence and unnormalised shares of share scale at most one at
every rule in every skeleton of the family. -/
theorem isComputable_chargedLfp_of_isPathDivergent (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hG : ∀ a, (G a).Productive) (hm' : ∀ a, (G a).IsUnnormalizedShares (m a))
    (hpd : ∀ a, (G a).IsPathDivergent (γ a) (m a)) (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsComputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 :=
  P.isComputable_chargedLfp_of_gfp_eq hγ hm (fun a ↦ (hpd a).1)
    fun a ↦ gfp_eq_chargedLfp_of_isPathDivergent (hG a) (hm' a) (hpd a) (hms a)

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
