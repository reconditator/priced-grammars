/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Countable.EnumeratedPresentation
public import PricedGrammars.Countable.HarmonicPart
import PricedGrammars.Classical.Computability.CutLevels
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Classical.Computability.SemicomputableLevels
import PricedGrammars.Classical.Order.CountableProductFixedPoint
import PricedGrammars.Countable.ComputableExpectedCharge
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.EnumeratedCodedHypothesisRefutation
import PricedGrammars.Countable.EnumeratedOfComputablePresentation
import PricedGrammars.Countable.EnumeratedPricingOutput
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.HypothesisLevels
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.LeastGreatestSecant
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.QuestionLevels

/-!
# The levels of exactness and uniqueness without a charge floor

Under a charge floor the least solution of the pricing is computable, and exactness is `Π⁰₂`.
Without one it is a limit of computations, and each limit costs a level. With finitely many
productions at every rule the iterates from zero are computable, the least solution is read from
below, exactness is `Π⁰₃` and uniqueness of the solved charge `Π⁰₂`. With infinitely many
productions one iterate is itself a limit, from above, exactness is `Π⁰₄` and uniqueness `Π⁰₃`.

In the statements on a presentation the charge and the shares are computable rows of it. One
argument gives them all. The expected charge at the pricing output is a supremum over finitely many
bounds at a time: finitely many fractions below the solution and finitely many above it, at finitely
many rules, price finitely many productions from below. So the fractions below that expected charge
have the level of the cuts of the solution, and the profile is exact where the expected charge
reaches the solution.

## Main results

* `EnumeratedPresentation.isSigma_cut_expectedCharge_pricingOutput` — at any vector whose fractions
  below and above are at the level `Σ⁰ₙ₊₁`, so are the fractions below the expected charge at the
  pricing output.
* `EnumeratedPresentation.isPi_le_expectedCharge_pricingOutput_of_cuts` — "the vector is at most the
  expected charge at its pricing output" is `Π⁰ₙ₊₂` where the cuts of the vector are `Σ⁰ₙ₊₁`.
* `ComputablePresentation.isPi_three_harmonicPart_eq_zero`,
  `ComputablePresentation.isPi_three_isExactProfile` — exactness is `Π⁰₃` where every rule has
  finitely many productions.
* `ComputablePresentation.isPi_two_productive_and_existsUnique_isSolvedCharge`,
  `ComputablePresentation.isPi_two_chargedLfp_eq_top_of_ne_top` — uniqueness of the solved charge,
  and "the least solution is infinite at this rule", are `Π⁰₂` there.
* `EnumeratedPresentation.isPi_four_harmonicPart_eq_zero`,
  `EnumeratedPresentation.isPi_four_isExactProfile` — exactness is `Π⁰₄` in general.
* `EnumeratedPresentation.isPi_three_existsUnique_isSolvedCharge`,
  `EnumeratedPresentation.isPi_three_chargedLfp_eq_top` — uniqueness of the solved charge, and "the
  least solution is infinite at this rule", are `Π⁰₃` in general.

## Modeling decisions

* **Finitely many bounds are a list** of a rule and a fraction each, once for the bounds from below
  and once for those from above; a rule with no bound is read at zero and at infinity.
* **What the solved charge needs is part of the question.** That every rule is productive is `Π⁰₂`,
  and that the solved charge has a floor at each rule, `HasPositiveRuleFloor`, is `Π⁰₃`. Asked
  together with exactness, uniqueness or the infinite least solution they do not raise the level, so
  they are not assumed of the family. With finitely many productions at every rule the second holds
  at every positive charge, and "the charge is positive", which is `Π⁰₁`, is asked instead.

## Scope

* Upper bounds. That the levels are attained is shown in
  `PricedGrammars.Witness.CountableHiddenChargeLevelWitness` for exactness and uniqueness and in
  `PricedGrammars.Witness.CountableGatedLineLevelWitness` for the infinite least solution, with the
  start reaching every rule.
* On a skeleton with a rule that is not productive exactness and uniqueness are not placed.

## Tags

countable skeleton, exactness, uniqueness, arithmetical hierarchy, enumerated presentation
-/

@[expose] public section

open ArithmeticalHierarchy Encodable
open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-- The expected charge increases with the rows. -/
theorem expectedCharge_le_expectedCharge_of_le {V : Type*} {G : CountableSkeleton V}
    (γ : ∀ R, G.Production R → ℝ≥0) {Q Q' : ∀ R, G.Production R → ℝ≥0∞}
    (h : ∀ R p, Q R p ≤ Q' R p) : G.expectedCharge γ Q ≤ G.expectedCharge γ Q' := by
  have hmono : Monotone fun j : ℕ ↦ if j = 0 then Q else Q' := by
    refine monotone_nat_of_le_succ fun j R p ↦ ?_
    rcases j with _ | j
    · simpa using h R p
    · simp
  have h1 := expectedCharge_iSup_of_monotone γ hmono
  have h2 : (fun R p ↦ ⨆ j : ℕ, (if j = 0 then Q else Q') R p) = Q' := by
    funext R p
    refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le 1 (by simp))
    split_ifs
    · exact h R p
    · exact le_rfl
  rw [h2] at h1
  rw [h1]
  exact le_iSup_of_le 0 (by simp)

/-- **With finitely many productions at every rule the least solution is the supremum of the
iterates from zero**, at finite shares and any charge, zero included. -/
theorem chargedLfp_eq_iSup_iterate_of_hasFiniteProductions {V : Type*} {G : CountableSkeleton V}
    (hG : G.HasFiniteProductions) (γ : ∀ R, G.Production R → ℝ≥0)
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : ∀ R p, m R p ≠ ⊤) :
    G.chargedLfp γ m = ⨆ n, (G.chargedPhiAtShares γ m)^[n] 0 := by
  refine OrderHom.lfp_eq_iSup_iterate _ fun x hx ↦ funext fun R ↦ ?_
  rw [iSup_apply]
  by_cases h : ∑' p, m R p / G.prodCharge γ (⨆ n, x n) p = ⊤
  · exact chargedPhiAtShares_iSup_apply_of_tsum_eq_top γ m h
  · refine chargedPhiAtShares_iSup_apply_of_exists γ m hx ?_
    have := hG R
    have := Fintype.ofFinite (G.Production R)
    have hN : ∀ p : G.Production R, ∃ N, ∀ n, N ≤ n → m R p / G.prodCharge γ (x n) p ≠ ⊤ := by
      intro p
      by_cases h0 : m R p = 0
      · exact ⟨0, fun n _ ↦ by simp [h0]⟩
      · have hs : G.prodCharge γ (⨆ n, x n) p ≠ 0 := fun hz ↦
          ENNReal.ne_top_of_tsum_ne_top h p (by rw [hz, ENNReal.div_zero h0])
        rw [prodCharge_iSup γ hx p] at hs
        obtain ⟨N, hN⟩ := not_forall.1 (mt ENNReal.iSup_eq_zero.2 hs)
        refine ⟨N, fun n hn ↦ ENNReal.div_ne_top (hm R p) fun hz ↦ hN ?_⟩
        exact le_antisymm ((prodCharge_mono γ (hx hn) p).trans_eq hz) bot_le
    choose N hN using hN
    refine ⟨Finset.univ.sup N, ?_⟩
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun p _ ↦ hN p _ (Finset.le_sup (Finset.mem_univ p))

namespace EnumeratedPresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}

/-- The largest fraction a list of bounds names at a rule, zero where it names none. -/
def boundBelow (L : List (V × (ℕ × ℕ))) (R : V) : FracCode :=
  L.foldr (fun e c ↦ FracCode.max (bif decide (encode e.1 = encode R) then some e.2 else
    FracCode.ofNat 0) c) (FracCode.ofNat 0)

/-- The smallest fraction a list of bounds names at a rule, infinity where it names none. -/
def boundAbove (L : List (V × (ℕ × ℕ))) (R : V) : FracCode :=
  L.foldr (fun e c ↦ FracCode.min (bif decide (encode e.1 = encode R) then some e.2 else none) c)
    none

theorem ofFracCode_boundBelow (L : List (V × (ℕ × ℕ))) (R : V) :
    ENNReal.ofFracCode (boundBelow L R) =
      ⨆ q : ℕ × ℕ, ⨆ _ : (R, q) ∈ L, ENNReal.ofFracCode (some q) := by
  induction L with
  | nil => simp [boundBelow]
  | cons e L ih =>
    rw [boundBelow, List.foldr_cons, ← boundBelow, ENNReal.ofFracCode_max, ih]
    simp only [List.mem_cons, iSup_or, iSup_sup_eq]
    congr 1
    obtain ⟨S, q⟩ := e
    by_cases h : S = R
    · subst h; simp
    · have h' : ¬ encode S = encode R := fun e ↦ h (encode_injective e)
      have h'' : ∀ x, ¬ (R, x) = (S, q) := fun x e ↦ h (Prod.ext_iff.1 e).1.symm
      simp [h', h'']

theorem ofFracCode_boundAbove (L : List (V × (ℕ × ℕ))) (R : V) :
    ENNReal.ofFracCode (boundAbove L R) =
      ⨅ q : ℕ × ℕ, ⨅ _ : (R, q) ∈ L, ENNReal.ofFracCode (some q) := by
  induction L with
  | nil => simp [boundAbove]
  | cons e L ih =>
    rw [boundAbove, List.foldr_cons, ← boundAbove, ENNReal.ofFracCode_min, ih]
    simp only [List.mem_cons, iInf_or, iInf_inf_eq]
    congr 1
    obtain ⟨S, q⟩ := e
    by_cases h : S = R
    · subst h; simp
    · have h' : ¬ encode S = encode R := fun e ↦ h (encode_injective e)
      have h'' : ∀ x, ¬ (R, x) = (S, q) := fun x e ↦ h (Prod.ext_iff.1 e).1.symm
      simp [h', h'']

theorem computable₂_boundBelow : Computable₂ (boundBelow (V := V)) :=
  (Computable.list_foldr Computable.fst (Computable.const _)
    (FracCode.primrec₂_max.to_comp.comp (Computable.cond (Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      (Computable.encode.comp (Computable.snd.comp Computable.fst)))
        (Computable.option_some.comp (Computable.snd.comp (Computable.fst.comp Computable.snd)))
        (Computable.const _)) (Computable.snd.comp Computable.snd)).to₂).to₂

theorem computable₂_boundAbove : Computable₂ (boundAbove (V := V)) :=
  (Computable.list_foldr Computable.fst (Computable.const _)
    (FracCode.primrec₂_min.to_comp.comp (Computable.cond (Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      (Computable.encode.comp (Computable.snd.comp Computable.fst)))
        (Computable.option_some.comp (Computable.snd.comp (Computable.fst.comp Computable.snd)))
        (Computable.const _)) (Computable.snd.comp Computable.snd)).to₂).to₂

variable (E : EnumeratedPresentation G) {γ : ∀ a R, (G a).Production R → ℝ≥0}
  {m : ∀ a R, (G a).Production R → ℝ≥0∞} {n : ℕ}

include E

open Computable in
/-- **The expected charge at the pricing output has the level of the cuts**: at any vector `x a`
whose fractions below and whose fractions above are `Σ⁰ₙ₊₁`, the fractions below the expected charge
at the pricing output of `x a` are `Σ⁰ₙ₊₁`. The vector need not solve the pricing. Here the charge
and the shares are computable rows of an enumerated presentation, and the fractions below and above
`x a` are `Σ⁰ₙ₊₁` in the sense of `IsSigma (n + 1)`. -/
theorem isSigma_cut_expectedCharge_pricingOutput
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    {x : α → V → ℝ≥0∞}
    (hlo : IsSigma (n + 1) fun p : (α × V) × (ℕ × ℕ) ↦
      ENNReal.ofFracCode (some p.2) < x p.1.1 p.1.2)
    (hhi : IsSigma (n + 1) fun p : (α × V) × (ℕ × ℕ) ↦
      x p.1.1 p.1.2 < ENNReal.ofFracCode (some p.2)) :
    IsSigma (n + 1) fun p : (α × V) × (ℕ × ℕ) ↦ ENNReal.ofFracCode (some p.2) <
      (G p.1.1).expectedCharge (γ p.1.1) ((G p.1.1).pricingOutput (γ p.1.1) (m p.1.1) (x p.1.1))
        p.1.2 := by
  let B : Type _ := List (V × (ℕ × ℕ)) × List (V × (ℕ × ℕ))
  let lo : B → V → ℝ≥0∞ := fun b R ↦ ENNReal.ofFracCode (boundBelow b.1 R)
  let hi : B → V → ℝ≥0∞ := fun b R ↦ ENNReal.ofFracCode (boundAbove b.2 R)
  let Qb : ∀ (z : α × B) R, (G z.1).Production R → ℝ≥0∞ := fun z R p ↦
    m z.1 R p * lo z.2 R / (G z.1).prodCharge (γ z.1) (hi z.2) p
  let ok : α → B → Prop := fun a b ↦
    (∀ e ∈ b.1, ENNReal.ofFracCode (some e.2) < x a e.1) ∧
      ∀ e ∈ b.2, x a e.1 < ENNReal.ofFracCode (some e.2)
  let E' := E.comp (β := α × B) (f := Prod.fst) fst
  have hγ₁ : E'.IsComputableRow fun z R p ↦ (γ z.1 R p : ℝ≥0∞) := by
    obtain ⟨c, hc, h⟩ := hγ
    exact ⟨fun z q ↦ c z.1 q, hc.comp (fst.comp fst) snd, fun z R p ↦ h z.1 R p⟩
  have hQb : E'.IsComputableRow Qb := by
    obtain ⟨cγ, hcγ, hγ'⟩ := hγ
    obtain ⟨cm, hcm, hm'⟩ := hm
    refine ⟨fun z q ↦ FracCode.div (FracCode.mul (cm z.1 q) (boundBelow z.2.1 q.1))
      (FracCode.add (cγ z.1 q) (FracCode.sum (((E.enum z.1 q).getD []).map
        fun S ↦ boundAbove z.2.2 S))), ?_, fun z R p ↦ ?_⟩
    · have hlist : Computable fun y : (α × B) × (V × ℕ) ↦ (E.enum y.1.1 y.2).getD [] :=
        Primrec.option_getD.to_comp.comp (E.computable_enum.comp (fst.comp fst) snd) (const [])
      have hv : Computable₂ fun (y : (α × B) × (V × ℕ)) (S : V) ↦ boundAbove y.1.2.2 S :=
        (computable₂_boundAbove.comp (snd.comp (snd.comp (fst.comp fst))) snd).to₂
      exact (FracCode.primrec₂_div.to_comp.comp
        (FracCode.primrec₂_mul.to_comp.comp (hcm.comp (fst.comp fst) snd)
          (computable₂_boundBelow.comp (fst.comp (snd.comp fst)) (fst.comp snd)))
        (FracCode.primrec₂_add.to_comp.comp (hcγ.comp (fst.comp fst) snd)
          (FracCode.primrec_sum.to_comp.comp (list_map hlist hv)))).to₂
    · change m z.1 R p * lo z.2 R / (G z.1).prodCharge (γ z.1) (hi z.2) p =
        ENNReal.ofFracCode (FracCode.div (FracCode.mul (cm z.1 (R, E.prodEquiv z.1 R p)) _) _)
      simp only [ENNReal.ofFracCode_div, ENNReal.ofFracCode_mul, ENNReal.ofFracCode_add,
        ENNReal.ofFracCode_sum, List.map_map, Function.comp_def, E.prodCharge_eq, hm' z.1 R p,
        hγ' z.1 R p, lo, hi]
      rfl
  have h1 : IsSigma (n + 1) fun w : ((α × V) × (ℕ × ℕ)) × B ↦ ENNReal.ofFracCode (some w.1.2) <
      (G w.1.1.1).expectedCharge (γ w.1.1.1) (Qb (w.1.1.1, w.2)) w.1.1.2 :=
    ((isSigma_one_iff.2 (ENNReal.isLowerSemicomputable_iff_rePred.1
      (E'.isLowerSemicomputable_expectedCharge hγ₁ hQb))).comp
        (f := fun w : ((α × V) × (ℕ × ℕ)) × B ↦ (((w.1.1.1, w.2), w.1.1.2), w.1.2))
        ((((fst.comp (fst.comp fst)).pair snd).pair (snd.comp (fst.comp fst))).pair
          (snd.comp fst))).of_le (Nat.succ_le_succ n.zero_le)
  have h2 : IsSigma (n + 1) fun w : ((α × V) × (ℕ × ℕ)) × B ↦ ok w.1.1.1 w.2 :=
    ((IsSigma.forall_mem_list (p := fun (a : α) (e : V × (ℕ × ℕ)) ↦
      ENNReal.ofFracCode (some e.2) < x a e.1) (hlo.comp (f := fun y : α × (V × (ℕ × ℕ)) ↦
        ((y.1, y.2.1), y.2.2)) ((fst.pair (fst.comp snd)).pair (snd.comp snd)))).comp
          (f := fun w : ((α × V) × (ℕ × ℕ)) × B ↦ (w.1.1.1, w.2.1))
          ((fst.comp (fst.comp fst)).pair (fst.comp snd))).and
    ((IsSigma.forall_mem_list (p := fun (a : α) (e : V × (ℕ × ℕ)) ↦
      x a e.1 < ENNReal.ofFracCode (some e.2)) (hhi.comp (f := fun y : α × (V × (ℕ × ℕ)) ↦
        ((y.1, y.2.1), y.2.2)) ((fst.pair (fst.comp snd)).pair (snd.comp snd)))).comp
          (f := fun w : ((α × V) × (ℕ × ℕ)) × B ↦ (w.1.1.1, w.2.2))
          ((fst.comp (fst.comp fst)).pair (snd.comp snd)))
  refine (IsSigma.exists (p := fun (p : (α × V) × (ℕ × ℕ)) (b : B) ↦ ok p.1.1 b ∧
    ENNReal.ofFracCode (some p.2) < (G p.1.1).expectedCharge (γ p.1.1) (Qb (p.1.1, b)) p.1.2)
      (h2.and h1)).of_eq fun p ↦ ?_
  obtain ⟨⟨a, R⟩, q⟩ := p
  have hloR : ∀ b, ok a b → lo b ≤ x a := fun b hb S ↦ by
    simp only [lo, ofFracCode_boundBelow]
    exact iSup₂_le fun q hq ↦ (hb.1 _ hq).le
  have hhiR : ∀ b, ok a b → x a ≤ hi b := fun b hb S ↦ by
    simp only [hi, ofFracCode_boundAbove]
    exact le_iInf₂ fun q hq ↦ (hb.2 _ hq).le
  constructor
  · rintro ⟨b, hb, hq⟩
    refine hq.trans_le (expectedCharge_le_expectedCharge_of_le _ (fun S p ↦ ?_) R)
    exact ENNReal.div_le_div (mul_le_mul' le_rfl (hloR b hb S)) (prodCharge_mono _ (hhiR b hb) p)
  · intro hq
    classical
    -- all valid bounds among the first `j` codes
    let L : ℕ → List (V × (ℕ × ℕ)) := fun j ↦ ((List.range j).filterMap
      (decode (α := V × (ℕ × ℕ)))).filter fun e ↦ decide (ENNReal.ofFracCode (some e.2) < x a e.1)
    let U : ℕ → List (V × (ℕ × ℕ)) := fun j ↦ ((List.range j).filterMap
      (decode (α := V × (ℕ × ℕ)))).filter fun e ↦ decide (x a e.1 < ENNReal.ofFracCode (some e.2))
    have hL : ∀ j e, e ∈ L j ↔ (∃ i < j, decode (α := V × (ℕ × ℕ)) i = some e) ∧
        ENNReal.ofFracCode (some e.2) < x a e.1 := fun j e ↦ by
      simp only [L, List.mem_filter, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
    have hU : ∀ j e, e ∈ U j ↔ (∃ i < j, decode (α := V × (ℕ × ℕ)) i = some e) ∧
        x a e.1 < ENNReal.ofFracCode (some e.2) := fun j e ↦ by
      simp only [U, List.mem_filter, List.mem_filterMap, List.mem_range, decide_eq_true_eq]
    have hok : ∀ j, ok a (L j, U j) := fun j ↦
      ⟨fun e he ↦ ((hL j e).1 he).2, fun e he ↦ ((hU j e).1 he).2⟩
    have hlom : Monotone fun j ↦ lo (L j, U j) := fun i j hij S ↦ by
      simp only [lo, ofFracCode_boundBelow]
      refine iSup₂_le fun q hq ↦ le_iSup₂_of_le q ?_ le_rfl
      obtain ⟨⟨k, hk, hk'⟩, h⟩ := (hL i _).1 hq
      exact (hL j _).2 ⟨⟨k, hk.trans_le hij, hk'⟩, h⟩
    have hhim : Antitone fun j ↦ hi (L j, U j) := fun i j hij S ↦ by
      simp only [hi, ofFracCode_boundAbove]
      refine le_iInf₂ fun q hq ↦ iInf₂_le_of_le q ?_ le_rfl
      obtain ⟨⟨k, hk, hk'⟩, h⟩ := (hU i _).1 hq
      exact (hU j _).2 ⟨⟨k, hk.trans_le hij, hk'⟩, h⟩
    have hsup : ⨆ j, lo (L j, U j) = x a := by
      refine le_antisymm (iSup_le fun j ↦ hloR _ (hok j)) fun S ↦ ?_
      by_contra hlt
      obtain ⟨q, h1, h2⟩ := ENNReal.exists_ofFracCode_some_btwn (not_le.1 hlt)
      refine absurd h1 (not_lt.2 ?_)
      rw [iSup_apply]
      refine le_iSup_of_le (encode (S, q) + 1) ?_
      simp only [lo, ofFracCode_boundBelow]
      exact le_iSup₂_of_le q ((hL _ _).2 ⟨⟨_, Nat.lt_succ_self _, encodek _⟩, h2⟩) le_rfl
    have hinf : ⨅ j, hi (L j, U j) = x a := by
      refine le_antisymm (fun S ↦ ?_) (le_iInf fun j ↦ hhiR _ (hok j))
      by_contra hlt
      obtain ⟨q, h1, h2⟩ := ENNReal.exists_ofFracCode_some_btwn (not_le.1 hlt)
      refine absurd h2 (not_lt.2 ?_)
      rw [iInf_apply]
      refine iInf_le_of_le (encode (S, q) + 1) ?_
      simp only [hi, ofFracCode_boundAbove]
      exact iInf₂_le_of_le q ((hU _ _).2 ⟨⟨_, Nat.lt_succ_self _, encodek _⟩, h1⟩) le_rfl
    let Qj : ℕ → ∀ S, (G a).Production S → ℝ≥0∞ := fun j S p ↦
      m a S p * lo (L j, U j) S / (G a).prodCharge (γ a) (hi (L j, U j)) p
    have hQm : Monotone Qj := fun i j hij S p ↦
      ENNReal.div_le_div (mul_le_mul' le_rfl (hlom hij S)) (prodCharge_mono _ (hhim hij) p)
    have hE := expectedCharge_iSup_of_monotone (γ a) hQm
    have hP : (fun S p ↦ ⨆ j, Qj j S p) =
        (G a).pricingOutput (γ a) (m a) (x a) := by
      funext S p
      have := pricingOutput_eq_iSup_of_monotone_of_antitone (γ a) (m a) hlom hhim
        (hsup.trans hinf.symm) S p
      rw [hsup] at this
      exact this.symm
    rw [hP] at hE
    simp only [hE, iSup_apply, lt_iSup_iff] at hq
    obtain ⟨j, hj⟩ := hq
    exact ⟨(L j, U j), hok j, hj⟩

/-- **"The expected charge reaches `x` at this rule" has a level one above the cuts of `x`**: where
the fractions below and above `x a` are `Σ⁰ₙ₊₁`, that the expected charge at the pricing output of
`x a` is at least `x a` at this rule is `Π⁰ₙ₊₂`. Here the charge and the shares are computable rows
of an enumerated presentation, and the fractions below and above `x a` are `Σ⁰ₙ₊₁` in the sense of
`IsSigma (n + 1)`. -/
theorem isPi_le_expectedCharge_pricingOutput_of_cuts
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    {x : α → V → ℝ≥0∞} (hlo : IsSigma (n + 1) fun p : (α × V) × (ℕ × ℕ) ↦
      ENNReal.ofFracCode (some p.2) < x p.1.1 p.1.2)
    (hhi : IsSigma (n + 1) fun p : (α × V) × (ℕ × ℕ) ↦
      x p.1.1 p.1.2 < ENNReal.ofFracCode (some p.2)) :
    IsPi (n + 2) fun q : α × V ↦ x q.1 q.2 ≤
      (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1) (x q.1)) q.2 := by
  have hc : Computable fun p : ((α × V) × Unit) × (ℕ × ℕ) ↦ (p.1.1, p.2) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  let e : α × V → ℝ≥0∞ := fun q ↦
    (G q.1).expectedCharge (γ q.1) ((G q.1).pricingOutput (γ q.1) (m q.1) (x q.1)) q.2
  have hy : IsSigma (n + 1) fun p : ((α × V) × Unit) × (ℕ × ℕ) ↦
      ENNReal.ofFracCode (some p.2) < x p.1.1.1 p.1.1.2 := hlo.comp hc
  have he : IsSigma (n + 1) fun p : ((α × V) × Unit) × (ℕ × ℕ) ↦
      ENNReal.ofFracCode (some p.2) < e p.1.1 :=
    (E.isSigma_cut_expectedCharge_pricingOutput hγ hm hlo hhi).comp hc
  exact (ENNReal.isPi_forall_le_of_cuts (β := Unit) (y := fun q _ ↦ x q.1 q.2)
    (x := fun q _ ↦ e q) hy he).of_eq fun q ↦ forall_const Unit

/-- With infinitely many productions at a rule the fractions below the supremum of the iterates from
zero are `Σ⁰₂`: one iterate is a limit from above, over the productions looked at. Here the charge
and the shares are computable rows of an enumerated presentation. -/
theorem isSigma_two_cut_below_iSup_iterate
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m) :
    IsSigma 2 fun p : (α × V) × (ℕ × ℕ) ↦ ENNReal.ofFracCode (some p.2) <
      (⨆ j, ((G p.1.1).chargedPhiAtShares (γ p.1.1) (m p.1.1))^[j] 0) p.1.2 := by
  obtain ⟨c, hc, hval⟩ := E.cutPresentation.exists_computable_iterate_zero
    (E.isComputableRow_cutCharge hγ) (E.isComputableRow_cutShares hm)
  have hU : ENNReal.IsUpperSemicomputable fun q : (α × V) × ℕ ↦
      ((G q.1.1).chargedPhiAtShares (γ q.1.1) (m q.1.1))^[q.2] 0 q.1.2 := by
    refine ⟨fun q N ↦ c (q.1.1, N) (q.2, q.1.2), hc.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
      ((Computable.snd.comp Computable.fst).pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst))), fun q ↦ ?_⟩
    change ((G q.1.1).chargedPhiAtShares (γ q.1.1) (m q.1.1))^[q.2] 0 q.1.2 =
      ⨅ N, ENNReal.ofFracCode (c (q.1.1, N) (q.2, q.1.2))
    rw [← iInf_iterate_keptShares (γ q.1.1) (m q.1.1) (A := E.keptSet q.1.1)
      (fun _ _ h R ↦ E.keptSet_mono q.1.1 h R) (E.exists_mem_keptSet q.1.1) 0 q.2, iInf_apply]
    refine iInf_congr fun N ↦ ?_
    rw [hval (q.1.1, N) q.2 q.1.2]
    have hop : (E.cutSkeleton (q.1.1, N)).chargedPhiAtShares (E.cutCharge γ (q.1.1, N))
        (E.cutShares m (q.1.1, N)) = (G q.1.1).chargedPhiAtShares (γ q.1.1)
          ((G q.1.1).keptShares (m q.1.1) (E.keptSet q.1.1 N)) :=
      OrderHom.ext _ _ (funext fun x ↦ E.cutSkeleton_chargedPhiAtShares γ m (q.1.1, N) x)
    rw [hop]
  refine (ENNReal.isSigma_cut_below_iSup (α := α × V) (β := ℕ) (n := 1)
    (y := fun q j ↦ ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] 0 q.2)
    (ENNReal.isSigma_cut_below_of_above
      (isSigma_one_iff.2 (ENNReal.isUpperSemicomputable_iff_rePred.1 hU)))).of_eq fun p ↦ ?_
  rw [iSup_apply]

/-- **"The solved charge has a floor at each rule, every rule is productive, and the harmonic part
is zero at this rule" is `Π⁰₄`** on every enumerated presentation, with the charge and the shares
computable rows, at a share profile. -/
theorem isPi_four_harmonicPart_eq_zero
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) :
    IsPi 4 fun x : α × V ↦ ((G x.1).HasPositiveRuleFloor (γ x.1) (m x.1) ∧ (G x.1).Productive) ∧
      (G x.1).harmonicPart (γ x.1) (m x.1) ((G x.1).chargedLfp (γ x.1) (m x.1)) x.2 = 0 := by
  have h2 := E.isSigma_two_cut_below_iSup_iterate hγ hm
  refine ((((E.isPi_three_hasPositiveRuleFloor hγ hm).and
    E.isPi_two_productive.succ).comp Computable.fst).succ.and
      (E.isPi_le_expectedCharge_pricingOutput_of_cuts hγ hm
        (x := fun a ↦ ⨆ j, ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0) h2.succ
        (ENNReal.isSigma_cut_above_of_below (x := fun p : α × V ↦
          (⨆ j, ((G p.1).chargedPhiAtShares (γ p.1) (m p.1))^[j] 0) p.2) h2))).of_eq fun x ↦ ?_
  refine and_congr_right fun h ↦ ?_
  rw [← chargedLfp_eq_iSup_iterate h.1]
  exact (harmonicPart_eq_zero_iff_le_expectedCharge h.2 (hs x.1) h.1 x.2).symm

/-- **"The solved charge has a floor at each rule, every rule is productive, and the share profile
is exact" is `Π⁰₄`** on every enumerated presentation, with the charge and the shares computable
rows, at a share profile. -/
theorem isPi_four_isExactProfile
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) :
    IsPi 4 fun a ↦ ((G a).HasPositiveRuleFloor (γ a) (m a) ∧ (G a).Productive) ∧
      (G a).IsExactProfile (γ a) (m a) := by
  refine (((E.isPi_three_hasPositiveRuleFloor hγ hm).and E.isPi_two_productive.succ).succ.and
    (IsPi.forall (p := fun a R ↦ ((G a).HasPositiveRuleFloor (γ a) (m a) ∧ (G a).Productive) ∧
      (G a).harmonicPart (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R = 0)
        (E.isPi_four_harmonicPart_eq_zero hγ hm hs))).of_eq fun a ↦ ?_
  refine and_congr_right fun h ↦ ?_
  rw [IsExactProfile, IsExactAt, funext_iff]
  exact forall_congr' fun R ↦ and_iff_right h

/-- **The greatest solution of the pricing in `[0, ∞]` is upper semicomputable** on every enumerated
presentation, uniformly in the parameter and the rule, with the charge and the shares computable
rows and no other hypothesis on them. -/
theorem isUpperSemicomputable_gfp
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦
      OrderHom.gfp ((G q.1).chargedPhiAtShares (γ q.1) (m q.1)) q.2 := by
  obtain ⟨c, hc, hval⟩ := E.cutPresentation.exists_computable_iterate_top
    (E.isComputableRow_cutCharge hγ) (E.isComputableRow_cutShares hm)
  have hU : ENNReal.IsUpperSemicomputable fun q : (α × V) × ℕ ↦
      ((G q.1.1).chargedPhiAtShares (γ q.1.1) (m q.1.1))^[q.2] ⊤ q.1.2 := by
    refine ⟨fun q N ↦ c (q.1.1, N) (q.2, q.1.2), hc.comp
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
      ((Computable.snd.comp Computable.fst).pair
        (Computable.snd.comp (Computable.fst.comp Computable.fst))), fun q ↦ ?_⟩
    change ((G q.1.1).chargedPhiAtShares (γ q.1.1) (m q.1.1))^[q.2] ⊤ q.1.2 =
      ⨅ N, ENNReal.ofFracCode (c (q.1.1, N) (q.2, q.1.2))
    rw [← iInf_iterate_top_keptShares (γ q.1.1) (m q.1.1) (A := E.keptSet q.1.1)
      (fun _ _ h R ↦ E.keptSet_mono q.1.1 h R) (E.exists_mem_keptSet q.1.1) q.2, iInf_apply]
    refine iInf_congr fun N ↦ ?_
    rw [hval (q.1.1, N) q.2 q.1.2]
    have hop : (E.cutSkeleton (q.1.1, N)).chargedPhiAtShares (E.cutCharge γ (q.1.1, N))
        (E.cutShares m (q.1.1, N)) = (G q.1.1).chargedPhiAtShares (γ q.1.1)
          ((G q.1.1).keptShares (m q.1.1) (E.keptSet q.1.1 N)) :=
      OrderHom.ext _ _ (funext fun x ↦ E.cutSkeleton_chargedPhiAtShares γ m (q.1.1, N) x)
    rw [hop]
  have h := hU.iInf (ι := α × V)
    (y := fun q j ↦ ((G q.1).chargedPhiAtShares (γ q.1) (m q.1))^[j] ⊤ q.2)
  convert h using 2 with q
  rw [gfp_eq_iInf_iterate_top, iInf_apply]

/-- **"The solved charge has a floor at each rule, every rule is productive, and there is exactly
one solved charge" is `Π⁰₃`** on every enumerated presentation, with the charge and the shares
computable rows and the shares positive and finite at every production. -/
theorem isPi_three_existsUnique_isSolvedCharge
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hs : ∀ a, (G a).IsUnnormalizedShares (m a)) :
    IsPi 3 fun a ↦ ((G a).HasPositiveRuleFloor (γ a) (m a) ∧ (G a).Productive) ∧
      ∃! x, (G a).IsSolvedCharge (γ a) (m a) x := by
  have h1 := ENNReal.isPi_forall_le_of_cuts (n := 1) (α := α) (β := V)
    (y := fun a R ↦ OrderHom.gfp ((G a).chargedPhiAtShares (γ a) (m a)) R)
    (x := fun a R ↦ (⨆ j, ((G a).chargedPhiAtShares (γ a) (m a))^[j] 0) R)
    (ENNReal.isSigma_cut_below_of_above
      (x := fun q : α × V ↦ OrderHom.gfp ((G q.1).chargedPhiAtShares (γ q.1) (m q.1)) q.2)
      (isSigma_one_iff.2 (ENNReal.isUpperSemicomputable_iff_rePred.1
        (E.isUpperSemicomputable_gfp hγ hm))))
    (E.isSigma_two_cut_below_iSup_iterate hγ hm)
  refine (((E.isPi_three_hasPositiveRuleFloor hγ hm).and E.isPi_two_productive.succ).and
    h1).of_eq fun a ↦ and_congr_right fun h ↦ ?_
  rw [← chargedLfp_eq_iSup_iterate h.1,
    existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp h.2 (hs a) h.1]
  exact ⟨fun h ↦ le_antisymm h (OrderHom.lfp_le_gfp _), fun h R ↦ (congrFun h R).le⟩

/-- **"The solved charge has a floor at each rule, and the least solution is infinite at this rule"
is `Π⁰₃`** on every enumerated presentation, with the charge and the shares computable rows. -/
theorem isPi_three_chargedLfp_eq_top
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m) :
    IsPi 3 fun x : α × V ↦ (G x.1).HasPositiveRuleFloor (γ x.1) (m x.1) ∧
      (G x.1).chargedLfp (γ x.1) (m x.1) x.2 = ⊤ := by
  refine (((E.isPi_three_hasPositiveRuleFloor hγ hm).comp Computable.fst).and
    (IsPi.forall (p := fun (x : α × V) (q : ℕ × ℕ) ↦ ENNReal.ofFracCode (some q) <
      (⨆ j, ((G x.1).chargedPhiAtShares (γ x.1) (m x.1))^[j] 0) x.2)
        (E.isSigma_two_cut_below_iSup_iterate hγ hm).isPi_succ)).of_eq fun x ↦
          and_congr_right fun hf ↦ ?_
  rw [← chargedLfp_eq_iSup_iterate hf]
  constructor
  · intro h
    by_contra hne
    obtain ⟨q, h1, -⟩ := ENNReal.exists_ofFracCode_some_btwn (lt_top_iff_ne_top.2 hne)
    exact lt_asymm (h q) h1
  · intro h q
    rw [h]
    exact lt_top_iff_ne_top.2 (ENNReal.ofFracCode_some_ne_top q)

end EnumeratedPresentation

namespace ComputablePresentation

variable {α V : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (P : ComputablePresentation G) {γ : ∀ a R, (G a).Production R → ℝ≥0}
  {m : ∀ a R, (G a).Production R → ℝ≥0∞}

include P

/-- **The least solution of the pricing is lower semicomputable at finite shares** on every
computable presentation, with the charge and the shares computable rows, at any charge, zero
included. -/
theorem isLowerSemicomputable_chargedLfp_of_ne_top
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hfin : ∀ a R p, m a R p ≠ ⊤) :
    ENNReal.IsLowerSemicomputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := P.exists_computable_iterate_zero hγ hm
  refine ⟨fun q n ↦ c q.1 (n, q.2), hc.comp (Computable.fst.comp Computable.fst)
    (Computable.snd.pair (Computable.snd.comp Computable.fst)), fun q ↦ ?_⟩
  change (G q.1).chargedLfp (γ q.1) (m q.1) q.2 = ⨆ n, ENNReal.ofFracCode (c q.1 (n, q.2))
  rw [chargedLfp_eq_iSup_iterate_of_hasFiniteProductions (P.hasFiniteProductions q.1) (γ q.1)
    (hfin q.1), iSup_apply]
  exact iSup_congr fun n ↦ (hval q.1 n q.2).symm

/-- **"The least solution of the pricing is infinite at this rule" is `Π⁰₂`** on every computable
presentation, with the charge and the shares computable rows, at finite shares and any charge. -/
theorem isPi_two_chargedLfp_eq_top_of_ne_top
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hfin : ∀ a R p, m a R p ≠ ⊤) :
    IsPi 2 fun x : α × V ↦ (G x.1).chargedLfp (γ x.1) (m x.1) x.2 = ⊤ :=
  (P.isLowerSemicomputable_chargedLfp_of_ne_top hγ hm hfin).isSigma_two_ne_top

/-- **"The charge is positive, every rule is productive, and there is exactly one solved charge" is
`Π⁰₂`** on every computable presentation, with the charge and the shares computable rows and the
shares positive and finite at every production. -/
theorem isPi_two_productive_and_existsUnique_isSolvedCharge
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hs : ∀ a, (G a).IsUnnormalizedShares (m a)) :
    IsPi 2 fun a ↦ ((G a).IsPositiveCharge (γ a) ∧ (G a).Productive) ∧
      ∃! x, (G a).IsSolvedCharge (γ a) (m a) x := by
  refine (((P.isPi_one_isPositiveCharge hγ).succ.and
    P.toEnumeratedPresentation.isPi_two_productive).and
      (ENNReal.IsUpperSemicomputable.isPi_two_forall_le (P.isUpperSemicomputable_gfp hγ hm)
        (P.isLowerSemicomputable_chargedLfp_of_ne_top hγ hm fun a R p ↦ (hs a R p).2))).of_eq
          fun a ↦ and_congr_right fun ⟨hpos, hG⟩ ↦ ?_
  rw [existsUnique_isSolvedCharge_iff_gfp_eq_chargedLfp hG (hs a)
    (hasPositiveRuleFloor_of_hasFiniteProductions (P.hasFiniteProductions a) hpos
      fun R p ↦ (hs a R p).2)]
  exact ⟨fun h ↦ le_antisymm h (OrderHom.lfp_le_gfp _), fun h R ↦ (congrFun h R).le⟩

/-- **"The charge is positive, every rule is productive, and the harmonic part is zero at this rule"
is `Π⁰₃`** on every computable presentation, with the charge and the shares computable rows, at a
share profile, with no charge floor. -/
theorem isPi_three_harmonicPart_eq_zero
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) :
    IsPi 3 fun x : α × V ↦ ((G x.1).IsPositiveCharge (γ x.1) ∧ (G x.1).Productive) ∧
      (G x.1).harmonicPart (γ x.1) (m x.1) ((G x.1).chargedLfp (γ x.1) (m x.1)) x.2 = 0 := by
  have h1 : IsSigma 1 fun p : (α × V) × (ℕ × ℕ) ↦
      ENNReal.ofFracCode (some p.2) < (G p.1.1).chargedLfp (γ p.1.1) (m p.1.1) p.1.2 :=
    isSigma_one_iff.2 (ENNReal.isLowerSemicomputable_iff_rePred.1
      (P.isLowerSemicomputable_chargedLfp_of_ne_top hγ hm
        fun a R p ↦ ((hs a).isUnnormalizedShares R p).2))
  refine ((((P.isPi_one_isPositiveCharge hγ).succ.and
    P.toEnumeratedPresentation.isPi_two_productive).comp Computable.fst).succ.and
      (P.toEnumeratedPresentation.isPi_le_expectedCharge_pricingOutput_of_cuts
        hγ.toEnumeratedPresentation hm.toEnumeratedPresentation
          (x := fun a ↦ (G a).chargedLfp (γ a) (m a)) h1.succ
          (ENNReal.isSigma_cut_above_of_below (x := fun p : α × V ↦
            (G p.1).chargedLfp (γ p.1) (m p.1) p.2) h1))).of_eq fun x ↦
              and_congr_right fun ⟨hpos, hG⟩ ↦ ?_
  exact (harmonicPart_eq_zero_iff_le_expectedCharge hG (hs x.1)
    (hasPositiveRuleFloor_of_hasFiniteProductions (P.hasFiniteProductions x.1) hpos
      fun R p ↦ ((hs x.1).isUnnormalizedShares R p).2) x.2).symm

/-- **"The charge is positive, every rule is productive, and the share profile is exact" is `Π⁰₃`**
on every computable presentation, with the charge and the shares computable rows, at a share
profile, with no charge floor. -/
theorem isPi_three_isExactProfile
    (hγ : P.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : P.IsComputableRow m)
    (hs : ∀ a, (G a).IsShareProfile (m a)) :
    IsPi 3 fun a ↦ ((G a).IsPositiveCharge (γ a) ∧ (G a).Productive) ∧
      (G a).IsExactProfile (γ a) (m a) := by
  refine (((P.isPi_one_isPositiveCharge hγ).succ.and
    P.toEnumeratedPresentation.isPi_two_productive).succ.and
      (IsPi.forall (p := fun a R ↦ ((G a).IsPositiveCharge (γ a) ∧ (G a).Productive) ∧
        (G a).harmonicPart (γ a) (m a) ((G a).chargedLfp (γ a) (m a)) R = 0)
          (P.isPi_three_harmonicPart_eq_zero hγ hm hs))).of_eq fun a ↦
            and_congr_right fun h ↦ ?_
  rw [IsExactProfile, IsExactAt, funext_iff]
  exact forall_congr' fun R ↦ and_iff_right h

end ComputablePresentation

end CountableSkeleton

end PricedGrammars
