/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.ComputablePricingOutput
public import PricedGrammars.Countable.FiniteGrammarCodeShareScale
public import PricedGrammars.Countable.LeastFixedPoint
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.List.GetD
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.EnumeratedReadOff
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.UnpaidSharePotential

/-!
# Finite grammars with rational data: the least fixed point is computable at every code

On every code of a finite grammar with positive rational charges and positive rational share
numerators, read as shares at whatever share scale they sum to, productive or not, the least fixed
point of the pricing at a rule is a computable point of `[0, ∞]`, value `∞` included, uniformly
in the code and the rule. The lower side is the supremum of the iterates from `0`; the upper side
is the infimum of the values of the supersolutions named by fraction codes, which a machine finds
by search because checking that a vector of codes is a supersolution is exact rational
arithmetic. The search is complete: a fixed point scaled by `t > 1` is a strict supersolution at
every rule where it is finite and positive, and a rational slips between the two sides there.

The rows of the pricing output at the least fixed point are lower semicomputable at every code,
and approached from above by one upper semicomputable family at every rule where the least fixed
point is finite. At a rule where the least fixed point is `∞` the row is `0` at every production;
at a rule where it is finite, under a positive rule floor, the row sums to one.

## Main results

* `CountableSkeleton.chargedPhiAtShares_smul_lt_of_refs` — at unnormalised shares, `t > 1` and a
  production `q` of positive charge whose references are finite under `x`, the pricing of `t·x`
  at the rule of `q` is below `t` times the pricing of `x` there, where the latter is positive.
* `CountableSkeleton.exists_refs_ne_top_of_fixed` — where `x` is fixed by the pricing and finite
  at a rule, some production of the rule has every reference finite under `x`.
* `CountableSkeleton.chargedPhiAtShares_smul_lt_self_of_fixed` — at unnormalised shares and a
  positive charge, a vector fixed by the pricing at a rule, finite and positive there, scaled by
  `t > 1`, is a strict supersolution at that rule.
* `CountableSkeleton.tsum_pricingOutput_chargedLfp` — at unnormalised shares under a positive rule
  floor, the pricing output at the least fixed point sums over a rule's productions to `0` where
  the least fixed point is `∞` and to `1` where it is finite.
* `ComputablePresentation.exists_computable_brackets_pricingOutput_of_isUpperSemicomputable`
  — on a computable presentation, at computable rows under a positive rule floor, wherever the
  least fixed point is upper semicomputable in the parameter and the rule, codes bracket the
  pricing output at the least fixed point: from below at every rule, from above at every rule
  where it is finite, at a production with finite shares and positive charge. No share scale
  and no productivity are assumed.
* `CountableSkeleton.FiniteGrammarCode.exists_fracCode_supersolution_lt` — below any bound above
  the least fixed point of a code at a rule there is a supersolution named by fraction codes,
  equal to one past the code's list, whose value at the rule is below the bound.
* `CountableSkeleton.FiniteGrammarCode.isUpperSemicomputable_chargedLfp_listedShares` and
  `CountableSkeleton.FiniteGrammarCode.isComputable_chargedLfp_listedShares` — the least fixed
  point at a code's charge and share numerators is upper semicomputable, and computable, jointly in
  the code and the rule, with no hypothesis.
* `CountableSkeleton.FiniteGrammarCode.pricingOutputRow_listedShares_eq_zero_of_eq_top` — at a
  rule of a code where the least fixed point is `∞`, the row is `0` at every position.
* `CountableSkeleton.FiniteGrammarCode.isLowerSemicomputable_pricingOutputRow_listedShares` — the
  row at the least fixed point is lower semicomputable in the code, the rule and the position.
* `FiniteGrammarCode.exists_isUpperSemicomputable_eq_pricingOutputRow_listedShares`
  — one upper semicomputable family equals the row at every position of every rule of every code
  where the least fixed point is finite.

## Modeling decisions

* **The objects.** The codes, their skeletons, charges and share numerators are those of
  `PricedGrammars.Countable.FiniteGrammarCodes` and
  `PricedGrammars.Countable.FiniteGrammarCodeShareScale`; the rules past a code's list keep their
  one production with no references, charge one and share one, so the pricing is one there at
  every vector (`CountableSkeleton.FiniteGrammarCode.chargedPhiAtShares_eq_one_of_length_le`).
* **What is infinite.** A rule that is not productive may have a finite least fixed point at a
  share scale above one; where the least fixed point is `∞` it is `∞` as a point of `[0, ∞]`, and
  computability in `[0, ∞]` covers that value: every code of the upper side is `∞` there.
* **The upper side.** The values of the supersolutions named by fraction codes, `∞` entries
  allowed, are read off a list decoded from a number; a list that fails the check gives `∞`. The
  check runs over the rules below the code's length plus the list's length; past them the
  supersolution is one, where the pricing is one.
* **The rows.** The row is `CountableSkeleton.ComputablePresentation.pricingOutputRow` of the code
  presentation: the pricing output at the least fixed point, `0` past a rule's list. At a rule
  where the least fixed point is `∞`, the library's conventions (`∞/∞ = 0`) make every entry `0`.

## Scope

* This module contains the productive-only computability of
  `CountableSkeleton.FiniteGrammarCode.exists_isComputable_eq_chargedLfp_listedShares`: there the
  family is the least fixed point times the indicator of a productive code; here the least fixed
  point itself is computable at every code. The witness
  `CountableSkeleton.FiniteGrammarCodeShareScaleWitness.gfp_ne_chargedLfp` still shows that the
  greatest fixed point is not the upper side at a rule that is not productive: the upper side here
  is the infimum of the rational supersolutions, not the iterates from `∞`.
* The rows are not claimed computable at every code, and whether the row is upper semicomputable
  at every code is not decided here.
* Nothing is stated about decidability of finiteness of the least fixed point, the rationality or
  algebraicity of the values, or a rate or bit size of the approximations.

## Tags

finite grammar, code, share scale, least fixed point, supersolution, computable, upper
semicomputable, pricing output
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

section Scaling

variable {V : Type*} {G : CountableSkeleton V}

/-- **Scaling is strict at a rule through one production with finite references**: at
unnormalised shares, `t > 1` and a production `q` of positive charge whose references are finite
under `x`, the pricing of `t·x` at the rule of `q` is below `t` times the pricing of `x` there,
where the latter is positive. -/
theorem chargedPhiAtShares_smul_lt_of_refs {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) {x : V → ℝ≥0∞}
    {C : ℝ≥0} (hC : 1 < C) {T : V} {q : G.Production T}
    (hx : ∀ S ∈ (G.mult T q).support, x S ≠ ⊤) (hγq : 0 < γ T q)
    (hpos : 0 < G.chargedPhiAtShares γ m x T) :
    G.chargedPhiAtShares γ m ((C : ℝ≥0∞) • x) T < C * G.chargedPhiAtShares γ m x T := by
  have e := congrFun (chargedPhiAtShares_smul γ m (zero_lt_one.trans hC) x) T
  rw [Pi.smul_apply, smul_eq_mul] at e
  have hfin : ∑' r, m T r / G.prodCharge (C • γ) ((C : ℝ≥0∞) • x) r ≠ ⊤ := by
    intro htop
    rw [chargedPhiAtShares_apply, htop, ENNReal.inv_top] at e
    exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr (zero_lt_one.trans hC).ne') hpos.ne') e.symm
  rw [← e, chargedPhiAtShares_apply, chargedPhiAtShares_apply, ENNReal.inv_lt_inv]
  have hB : ∑ S ∈ (G.mult T q).support,
      (G.mult T q S : ℝ≥0∞) * ((C : ℝ≥0∞) • x) S ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun S hS ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (by simpa [Pi.smul_apply] using ENNReal.mul_ne_top ENNReal.coe_ne_top (hx S hS))
  refine ENNReal.tsum_lt_tsum (i := q) hfin (fun r ↦ ?_) ?_
  · refine ENNReal.div_le_div_left (add_le_add (ENNReal.coe_le_coe.mpr ?_) le_rfl) _
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le hC.le
  · simp only [div_eq_mul_inv]
    refine ENNReal.mul_lt_mul_right (hm T q).1.ne' (hm T q).2 (ENNReal.inv_lt_inv.mpr ?_)
    refine ENNReal.add_lt_add_right hB (ENNReal.coe_lt_coe.mpr ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact lt_mul_of_one_lt_left hγq hC

/-- **A finite fixed value has a production with finite references**: where `x` is fixed by the
pricing and finite at a rule, some production of the rule has every reference finite under `x`. -/
theorem exists_refs_ne_top_of_fixed {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} {x : V → ℝ≥0∞} {T : V}
    (hfix : G.chargedPhiAtShares γ m x T = x T) (hxt : x T ≠ ⊤) :
    ∃ q : G.Production T, ∀ S ∈ (G.mult T q).support, x S ≠ ⊤ := by
  by_contra h
  push Not at h
  have hz : ∀ q : G.Production T, m T q / G.prodCharge γ x q = 0 := by
    intro q
    obtain ⟨S, hS, hSt⟩ := h q
    have : G.prodCharge γ x q = ⊤ := by
      unfold prodCharge
      refine ENNReal.add_eq_top.mpr (Or.inr ?_)
      refine ENNReal.sum_eq_top.mpr ⟨S, hS, ?_⟩
      rw [hSt]
      exact ENNReal.mul_top (by exact_mod_cast (Finsupp.mem_support_iff.mp hS))
    rw [this, ENNReal.div_top]
  apply hxt
  rw [← hfix, chargedPhiAtShares_apply]
  simp [hz]

/-- **A scaled fixed point is a strict supersolution where it is finite**: at unnormalised shares
and a positive charge, a vector fixed by the pricing at a rule `T`, finite and positive there,
scaled by `t > 1`, has pricing at `T` below `t·x(T)`. -/
theorem chargedPhiAtShares_smul_lt_self_of_fixed {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hγ : G.IsPositiveCharge γ)
    {x : V → ℝ≥0∞} {T : V} (hfix : G.chargedPhiAtShares γ m x T = x T) (hx0 : 0 < x T)
    (hxt : x T ≠ ⊤) {C : ℝ≥0} (hC : 1 < C) :
    G.chargedPhiAtShares γ m ((C : ℝ≥0∞) • x) T < C * x T := by
  obtain ⟨q, hq⟩ := exists_refs_ne_top_of_fixed hfix hxt
  have := chargedPhiAtShares_smul_lt_of_refs hm hC hq (hγ T q) (hfix ▸ hx0)
  rwa [hfix] at this

/-- **The row at the least fixed point sums to one or to zero**: at unnormalised shares under a
positive rule floor, the pricing output at the least fixed point sums over the productions of a
rule to `0` where the least fixed point is `∞` and to `1` where it is finite. -/
theorem tsum_pricingOutput_chargedLfp {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m)
    (hRF : G.HasPositiveRuleFloor γ m) (R : V) :
    ∑' p, G.pricingOutput γ m (G.chargedLfp γ m) R p =
      if G.chargedLfp γ m R = ⊤ then 0 else 1 := by
  have hfix : G.chargedPhiAtShares γ m (G.chargedLfp γ m) R = G.chargedLfp γ m R :=
    congrFun (OrderHom.map_lfp _) R
  split_ifs with h
  · simp [pricingOutput_eq_zero_of_fixedPt hm hfix (Or.inr h)]
  · exact tsum_pricingOutput (chargedLfp_pos hRF R) h hfix

end Scaling

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  {γ : ∀ a R, (G a).Production R → ℝ≥0} {m : ∀ a R, (G a).Production R → ℝ≥0∞}

open Computable in
/-- **Brackets of the pricing output wherever the least fixed point is upper semicomputable**: on a
computable presentation, at a charge and shares that are computable rows, under a positive rule
floor in every skeleton of the family, if the least fixed point is upper semicomputable jointly in
the parameter and the rule, there are codes computable in the parameter, the rule, the position and
the stage such that the supremum of the first is the pricing output at the least fixed point at
every rule, and the infimum of the second is that output at every rule where the least fixed point
is finite, at a production with finite shares and a positive charge. No share scale and no
productivity are assumed.
-/
theorem exists_computable_brackets_pricingOutput_of_isUpperSemicomputable
    (P : ComputablePresentation G)
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hRF : ∀ a, (G a).HasPositiveRuleFloor (γ a) (m a))
    (hU : ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2) :
    ∃ lo hi : α × V × ℕ → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧
      ∀ a R (p : (G a).Production R),
        (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
          ⨆ j, ENNReal.ofFracCode (lo (a, R, P.prodEquiv a R p) j) ∧
        ((G a).chargedLfp (γ a) (m a) R ≠ ⊤ → m a R p ≠ ⊤ → 0 < γ a R p →
          (G a).pricingOutput (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R p =
            ⨅ j, ENNReal.ofFracCode (hi (a, R, P.prodEquiv a R p) j)) := by
  obtain ⟨clo, hclo, hlo⟩ := P.exists_computable_iterate_zero hγ hm
  obtain ⟨d, hd, hdanti, hdeq⟩ := hU.exists_antitone
  let chi : α → ℕ × V → FracCode := fun a jR ↦ d (a, jR.2) jR.1
  have hchi : Computable₂ chi :=
    hd.comp (pair fst (snd.comp snd)) (fst.comp snd)
  obtain ⟨cγ, hcγ, hγ'⟩ := hγ
  obtain ⟨cm, hcm, hm''⟩ := hm
  let code : (α → ℕ × V → FracCode) → (α → ℕ × V → FracCode) → α × V × ℕ → ℕ → FracCode :=
    fun u v q j ↦ FracCode.div (FracCode.mul (cm q.1 q.2) (u q.1 (j, q.2.1)))
      (FracCode.add (cγ q.1 q.2)
        (FracCode.sum (((P.refLists q.1 q.2.1).getD q.2.2 []).map fun S ↦ v q.1 (j, S))))
  have hcode : ∀ {u v : α → ℕ × V → FracCode}, Computable₂ u → Computable₂ v →
      Computable₂ (code u v) := by
    intro u v hu hv
    have hlist : Computable fun y : (α × V × ℕ) × ℕ ↦
        (P.refLists y.1.1 y.1.2.1).getD y.1.2.2 [] :=
      (Primrec.list_getD []).to_comp.comp
        (P.computable_rows.comp (fst.comp fst) (fst.comp (snd.comp fst)))
        (snd.comp (snd.comp fst))
    have hv' : Computable₂ fun (y : (α × V × ℕ) × ℕ) (S : V) ↦ v y.1.1 (y.2, S) :=
      hv.comp (fst.comp (fst.comp fst)) ((snd.comp fst).pair snd)
    exact FracCode.primrec₂_div.to_comp.comp
      (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) (snd.comp fst))
        (hu.comp (fst.comp fst) (snd.pair (fst.comp (snd.comp fst)))))
      (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) (snd.comp fst))
        (FracCode.primrec_sum.to_comp.comp (list_map hlist hv')))
  have hval : ∀ (u v : α → ℕ × V → FracCode) (lo' hi' : α → ℕ → V → ℝ≥0∞),
      (∀ a j R, ENNReal.ofFracCode (u a (j, R)) = lo' a j R) →
      (∀ a j R, ENNReal.ofFracCode (v a (j, R)) = hi' a j R) →
      ∀ a R (p : (G a).Production R) j,
        ENNReal.ofFracCode (code u v (a, R, P.prodEquiv a R p) j) =
          m a R p * lo' a j R / (G a).prodCharge (γ a) (hi' a j) p := by
    intro u v lo' hi' hu hv a R p j
    simp only [code, ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
      ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, hu, hv, P.prodCharge_eq,
      P.prodRefList_eq_getD, hm'' a R p, hγ' a R p]
  let H : α → ℕ → V → ℝ≥0∞ := fun a j R ↦ ENNReal.ofFracCode (chi a (j, R))
  have hHanti : ∀ a, Antitone (H a) := fun a i j hij R ↦ hdanti (a, R) hij
  refine ⟨code clo chi, code chi clo, hcode hclo hchi, hcode hchi hclo, fun a R p ↦ ?_⟩
  set Φ := (G a).chargedPhiAtShares (γ a) (m a)
  have hxlo : (G a).chargedLfp (γ a) (m a) = ⨆ j, Φ^[j] 0 := chargedLfp_eq_iSup_iterate (hRF a)
  have hxhi : (G a).chargedLfp (γ a) (m a) = ⨅ j, H a j :=
    funext fun R ↦ by rw [iInf_apply]; exact hdeq (a, R)
  have hmeet : ⨆ j, Φ^[j] 0 = ⨅ j, H a j := hxlo.symm.trans hxhi
  refine ⟨?_, fun hfin hmR hγR ↦ ?_⟩
  · simp only [hval clo chi (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R)
      H hlo (fun _ _ _ ↦ rfl) a R p]
    rw [hxlo]
    exact pricingOutput_eq_iSup_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (hHanti a) hmeet R p
  · simp only [hval chi clo H (fun a j R ↦ ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0 R)
      (fun _ _ _ ↦ rfl) hlo a R p]
    rw [hxhi] at hfin ⊢
    exact pricingOutput_eq_iInf_of_monotone_of_antitone _ _ (monotone_iterate_zero _ _)
      (hHanti a) hmeet hmR hfin hγR

end ComputablePresentation

namespace FiniteGrammarCode

/-- **The pricing is one past the code's list**, at every vector: such a rule has one production
with no references, charge one and share one. -/
theorem chargedPhiAtShares_eq_one_of_length_le (c : FiniteGrammarCode) {S : ℕ}
    (hS : c.length ≤ S) (z : ℕ → ℝ≥0∞) :
    (skeleton c).chargedPhiAtShares (charge c) (listedShares c) z S = 1 := by
  rw [chargedPhiAtShares_of_length_le c hS z 0, chargedPhiAtShares_apply]
  have hr := rows_of_length_le hS
  have key : ∀ t ∈ rows c S, t = terminalEntry := by rw [hr]; simp
  have hmult : ∀ p : (skeleton c).Production S, (skeleton c).mult S p = 0 := fun p ↦ by
    change (((rows c S).get p).1.map fun S ↦ Finsupp.single S 1).sum = 0
    rw [key _ (List.get_mem _ p)]; rfl
  have hterm : ∀ p : (skeleton c).Production S,
      listedShares c S p / (skeleton c).prodCharge (charge c) 0 p = 1 := by
    intro p
    have ht := key _ (List.get_mem _ p)
    simp [prodCharge, hmult, listedShares, shareNumerator, charge, ht, terminalEntry]
  rw [tsum_fintype]
  simp only [hterm, Finset.sum_const, Finset.card_univ]
  change ((Fintype.card (Fin (rows c S).length)) • (1 : ℝ≥0∞))⁻¹ = 1
  rw [Fintype.card_fin, hr]
  simp

/-- **Rational supersolutions come arbitrarily close to the least fixed point**: below any bound
`q` above the least fixed point of a code at a rule, at the code's charge and share numerators,
there is a supersolution named by fraction codes (`∞` entries allowed), equal to one past the
code's list, whose value at the rule is below `q`. By scaling the least fixed point by `t > 1` and
slipping a rational between the two sides at every finite rule. -/
theorem exists_fracCode_supersolution_lt (c : FiniteGrammarCode) {R : ℕ} {q : ℝ≥0∞}
    (hR : (skeleton c).chargedLfp (charge c) (listedShares c) R < q) :
    ∃ y : ℕ → FracCode, (∀ S, c.length ≤ S → y S = some (1, 0)) ∧
      (skeleton c).IsSupersolution (charge c) (listedShares c)
        (fun S ↦ ENNReal.ofFracCode (y S)) ∧ ENNReal.ofFracCode (y R) < q := by
  classical
  set Φ := (skeleton c).chargedPhiAtShares (charge c) (listedShares c) with hΦ
  set x := (skeleton c).chargedLfp (charge c) (listedShares c) with hx
  have hfix : Φ x = x := OrderHom.map_lfp _
  have hpos : ∀ S, 0 < x S := chargedLfp_pos (hasPositiveRuleFloor_listedShares c)
  have hxR : x R ≠ ⊤ := (hR.trans_le le_top).ne
  have hlt : (1 : ℝ≥0∞) < q / x R := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (hpos R).ne') (Or.inl hxR), one_mul]; exact hR
  obtain ⟨t, ht1, htq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have ht1' : 1 < t := by exact_mod_cast ht1
  have htR : (t : ℝ≥0∞) * x R < q := ENNReal.mul_lt_of_lt_div htq
  have hstrict : ∀ S, x S ≠ ⊤ → Φ ((t : ℝ≥0∞) • x) S < t * x S := fun S hS ↦
    chargedPhiAtShares_smul_lt_self_of_fixed (isUnnormalizedShares_listedShares c)
      (isPositiveCharge_charge c) (congrFun hfix S) (hpos S) hS ht1'
  let y : ℕ → FracCode := fun S ↦
    if c.length ≤ S then some (1, 0) else
    if h : x S = ⊤ then none else
    some (ENNReal.exists_ofFracCode_some_btwn (hstrict S h)).choose
  have hone : ENNReal.ofFracCode (some (1, 0)) = 1 := by simp [ENNReal.ofFracCode_some]
  have hxtail : ∀ S, c.length ≤ S → x S = 1 := fun S hS ↦ by
    rw [← hfix]; exact chargedPhiAtShares_eq_one_of_length_le c hS x
  have hyle : (fun S ↦ ENNReal.ofFracCode (y S)) ≤ (t : ℝ≥0∞) • x := fun S ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, y]
    split_ifs with h1 h2
    · rw [hone, hxtail S h1, mul_one]; exact_mod_cast ht1'.le
    · rw [h2, ENNReal.mul_top (by exact_mod_cast (zero_lt_one.trans ht1').ne')]; exact le_top
    · exact (ENNReal.exists_ofFracCode_some_btwn (hstrict S h2)).choose_spec.2.le
  refine ⟨y, fun S hS ↦ by simp [y, hS], fun S ↦ ?_, (hyle R).trans_lt htR⟩
  by_cases h1 : c.length ≤ S
  · rw [chargedPhiAtShares_eq_one_of_length_le c h1]; simp [y, h1, hone]
  by_cases h2 : x S = ⊤
  · simp [y, h1, h2]
  calc Φ (fun S ↦ ENNReal.ofFracCode (y S)) S ≤ Φ ((t : ℝ≥0∞) • x) S := Φ.monotone hyle S
    _ ≤ ENNReal.ofFracCode (y S) := by
      simp only [y, h1, h2, if_false]
      exact (ENNReal.exists_ofFracCode_some_btwn (hstrict S h2)).choose_spec.1.le

open Computable in
/-- **The least fixed point of a code is upper semicomputable, with no hypothesis**: at a code's
charge and share numerators, at any share scale and whether the code is productive or not, the least
fixed point of the pricing is upper semicomputable jointly in the code and the rule; it is the
infimum of the values of the supersolutions named by fraction codes, found by search. -/
theorem isUpperSemicomputable_chargedLfp_listedShares :
    ENNReal.IsUpperSemicomputable fun q : FiniteGrammarCode × ℕ ↦
      (skeleton q.1).chargedLfp (charge q.1) (listedShares q.1) q.2 := by
  classical
  let P' := presentation.comp (f := fun a : FiniteGrammarCode × List FracCode ↦ a.1)
    Computable.fst
  obtain ⟨cγ, hcγ, hγv⟩ := isComputableRow_charge
  obtain ⟨cm, hcm, hmv⟩ := isComputableRow_listedShares
  have hγ' : P'.IsComputableRow fun a R p ↦ ((charge a.1 R p : ℝ≥0) : ℝ≥0∞) :=
    ⟨fun a ↦ cγ a.1, hcγ.comp (fst.comp fst) snd, fun a R p ↦ hγv a.1 R p⟩
  have hm' : P'.IsComputableRow fun a R p ↦ listedShares a.1 R p :=
    ⟨fun a ↦ cm a.1, hcm.comp (fst.comp fst) snd, fun a R p ↦ hmv a.1 R p⟩
  let one : FracCode := some (1, 0)
  let y0 : FiniteGrammarCode × List FracCode → ℕ → FracCode := fun a S ↦ a.2.getD S one
  have hy0 : Computable₂ y0 :=
    ((Primrec.list_getD one).to_comp.comp (snd.comp fst) snd).to₂
  obtain ⟨φ, hφ, hφv⟩ := P'.exists_computable_iterate (γ := fun a ↦ charge a.1)
    (m := fun a ↦ listedShares a.1) hγ' hm' hy0 (fun _ _ ↦ rfl)
  let chk : FiniteGrammarCode × List FracCode → Bool := fun a ↦
    (List.range (a.1.length + a.2.length)).all fun S ↦ FracCode.ble (φ a (1, S)) (y0 a S)
  have hchk : Computable chk :=
    Computable.list_all (Primrec.list_range.to_comp.comp
      (Primrec.nat_add.to_comp.comp (list_length.comp fst) (list_length.comp snd)))
      (FracCode.primrec₂_ble.to_comp.comp
        (hφ.comp fst (pair (const 1) snd)) (hy0.comp fst snd)).to₂
  have hone : ENNReal.ofFracCode one = 1 := by simp [one, ENNReal.ofFracCode_some]
  have hsound : ∀ a, chk a = true → (skeleton a.1).IsSupersolution (charge a.1)
      (listedShares a.1) (fun S ↦ ENNReal.ofFracCode (y0 a S)) := by
    intro a ha S
    by_cases hS : S < a.1.length + a.2.length
    · have h := List.all_eq_true.1 ha S (List.mem_range.2 hS)
      rw [FracCode.ble_iff, hφv a 1 S] at h
      simpa using h
    · push Not at hS
      rw [chargedPhiAtShares_eq_one_of_length_le a.1 (by omega)]
      simp only [y0]
      rw [List.getD_eq_default _ _ (by omega), hone]
  let u : FiniteGrammarCode × ℕ → ℕ → FracCode := fun q n ↦
    match (Encodable.decode n : Option (List FracCode)) with
    | none => none
    | some l => if chk (q.1, l) then l.getD q.2 one else none
  refine ⟨u, ?_, fun q ↦ ?_⟩
  · have h := option_casesOn ((Computable.decode (α := List FracCode)).comp
        (snd (α := FiniteGrammarCode × ℕ) (β := ℕ))) (const none)
        (cond (hchk.comp (pair (fst.comp (fst.comp fst)) snd))
          ((Primrec.list_getD one).to_comp.comp snd (snd.comp (fst.comp fst)))
          (const none)).to₂
    refine h.to₂.of_eq fun qn ↦ ?_
    simp only [u]
    cases (Encodable.decode qn.2 : Option (List FracCode)) <;> simp [cond_eq_ite]
  apply le_antisymm
  · refine le_iInf fun n ↦ ?_
    simp only [u]
    split
    · simp
    · rename_i l _
      split_ifs with hc
      · have := chargedLfp_le_of_isSupersolution (hsound (q.1, l) hc) q.2
        simpa [y0] using this
      · simp
  · refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨y, hyt, hys, hyR⟩ := exists_fracCode_supersolution_lt q.1 hr
    let l : List FracCode := (List.range q.1.length).map y
    have hl : ∀ S, y0 (q.1, l) S = y S := by
      intro S
      simp only [y0, l]
      by_cases hS : S < q.1.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hS)]; simp
      · push Not at hS
        rw [List.getD_eq_default _ _ (by simpa using hS), hyt S hS]
    have hc : chk (q.1, l) = true := by
      refine List.all_eq_true.2 fun S _ ↦ ?_
      rw [FracCode.ble_iff, hφv (q.1, l) 1 S]
      have hfun : (fun S ↦ ENNReal.ofFracCode (y0 (q.1, l) S)) =
          fun S ↦ ENNReal.ofFracCode (y S) := funext fun S ↦ by rw [hl]
      simp only [Function.iterate_one]
      rw [hfun, hl]
      exact hys S
    refine (iInf_le _ (Encodable.encode l)).trans_lt ?_
    simp only [u, Encodable.encodek, hc, if_true]
    rw [← hl] at hyR
    simpa [y0] using hyR

/-- **The least fixed point of a code is computable, with no hypothesis**: at any share scale, on
every code, productive or not, the least fixed point of the pricing at the code's charge and share
numerators is a computable family of points of `[0, ∞]`, value `∞` included, jointly in the code and
the rule. -/
theorem isComputable_chargedLfp_listedShares :
    ENNReal.IsComputable fun q : FiniteGrammarCode × ℕ ↦
      (skeleton q.1).chargedLfp (charge q.1) (listedShares q.1) q.2 :=
  ⟨presentation.isLowerSemicomputable_chargedLfp_of_isPositiveCharge
    isComputableRow_charge isComputableRow_listedShares isPositiveCharge_charge
    fun _ _ _ ↦ shareNumerator_ne_top _, isUpperSemicomputable_chargedLfp_listedShares⟩

/-- **The row is zero where the least fixed point is infinite**: at a rule of a code where the
least fixed point at the code's charge and share numerators is `∞`, the row of the pricing output is
`0` at every position. -/
theorem pricingOutputRow_listedShares_eq_zero_of_eq_top {c : FiniteGrammarCode} {R : ℕ}
    (hR : (skeleton c).chargedLfp (charge c) (listedShares c) R = ⊤) (k : ℕ) :
    presentation.pricingOutputRow charge listedShares (c, R, k) = 0 := by
  unfold ComputablePresentation.pricingOutputRow
  split_ifs
  · exact pricingOutput_eq_zero_of_fixedPt (isUnnormalizedShares_listedShares c)
      (congrFun (OrderHom.map_lfp _) R) (Or.inr hR) _
  · rfl

/-- **Brackets of the row at every code**: codes computable in the code, the rule, the position and
the stage, the first with the pricing output at the least fixed point as its supremum at every rule
of every code, the second with it as its infimum at every rule where the least fixed point is
finite. -/
theorem exists_computable_brackets_pricingOutput_listedShares :
    ∃ lo hi : FiniteGrammarCode × ℕ × ℕ → ℕ → FracCode, Computable₂ lo ∧ Computable₂ hi ∧
      ∀ c R (p : (skeleton c).Production R),
        (skeleton c).pricingOutput (charge c) (listedShares c)
            ((skeleton c).chargedLfp (charge c) (listedShares c)) R p =
          ⨆ j, ENNReal.ofFracCode (lo (c, R, presentation.prodEquiv c R p) j) ∧
        ((skeleton c).chargedLfp (charge c) (listedShares c) R ≠ ⊤ →
          (skeleton c).pricingOutput (charge c) (listedShares c)
              ((skeleton c).chargedLfp (charge c) (listedShares c)) R p =
            ⨅ j, ENNReal.ofFracCode (hi (c, R, presentation.prodEquiv c R p) j)) := by
  obtain ⟨lo, hi, hlo, hhi, h⟩ :=
    presentation.exists_computable_brackets_pricingOutput_of_isUpperSemicomputable
      isComputableRow_charge isComputableRow_listedShares hasPositiveRuleFloor_listedShares
      isUpperSemicomputable_chargedLfp_listedShares
  exact ⟨lo, hi, hlo, hhi, fun c R p ↦ ⟨(h c R p).1, fun hfin ↦
    (h c R p).2 hfin (shareNumerator_ne_top _) (isPositiveCharge_charge c R p)⟩⟩

/-- **The row is lower semicomputable at every code**: the pricing output at the least fixed point
at a code's charge and share numerators is lower semicomputable jointly in the code, the rule and
the position, at any share scale, productive or not. -/
theorem isLowerSemicomputable_pricingOutputRow_listedShares :
    ENNReal.IsLowerSemicomputable (presentation.pricingOutputRow charge listedShares) := by
  obtain ⟨lo, _hi, hlo, _hhi, h⟩ := exists_computable_brackets_pricingOutput_listedShares
  have hL : ENNReal.IsLowerSemicomputable fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j) :=
    ⟨lo, hlo, fun _ ↦ rfl⟩
  have heq := funext (presentation.pricingOutputRow_eq_indicator_mul (γ := charge)
    (m := listedShares) (g := fun q ↦ ⨆ j, ENNReal.ofFracCode (lo q j))
    fun c R p ↦ (presentation.pricingOutputRow_prodEquiv c R p).trans (h c R p).1)
  rw [heq]
  exact hL.ofFracCode_mul presentation.computable_indicatorCode

/-- **The row is approached from above wherever the least fixed point is finite**: one upper
semicomputable family over the code, the rule and the position equals the row of the pricing output
at the least fixed point at every position of every rule of every code where the least fixed point
is finite. -/
theorem exists_isUpperSemicomputable_eq_pricingOutputRow_listedShares :
    ∃ U : FiniteGrammarCode × ℕ × ℕ → ℝ≥0∞, ENNReal.IsUpperSemicomputable U ∧
      ∀ c R k, (skeleton c).chargedLfp (charge c) (listedShares c) R ≠ ⊤ →
        U (c, R, k) = presentation.pricingOutputRow charge listedShares (c, R, k) := by
  obtain ⟨_lo, hi, _hlo, hhi, h⟩ := exists_computable_brackets_pricingOutput_listedShares
  have hU : ENNReal.IsUpperSemicomputable fun q ↦ ⨅ j, ENNReal.ofFracCode (hi q j) :=
    ⟨hi, hhi, fun _ ↦ rfl⟩
  refine ⟨fun q ↦ ENNReal.ofFracCode
      (bif decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) then FracCode.ofNat 1
        else FracCode.ofNat 0) * ⨅ j, ENNReal.ofFracCode (hi q j),
    hU.ofFracCode_mul presentation.computable_indicatorCode fun q ↦ by
      cases decide (q.2.2 < (presentation.refLists q.1 q.2.1).length) <;> simp [FracCode.ofNat],
    fun c R k hfin ↦ ?_⟩
  by_cases hk : k < (presentation.refLists c R).length
  · have hp := (h c R ((presentation.prodEquiv c R).symm ⟨k, hk⟩)).2 hfin
    simp only [Equiv.apply_symm_apply] at hp
    simp [hk, ComputablePresentation.pricingOutputRow, hp, FracCode.ofNat]
  · simp [hk, presentation.pricingOutputRow_of_le (γ := charge) (m := listedShares)
      (q := (c, R, k)) (not_lt.1 hk), FracCode.ofNat]

end FiniteGrammarCode

end CountableSkeleton

end PricedGrammars
