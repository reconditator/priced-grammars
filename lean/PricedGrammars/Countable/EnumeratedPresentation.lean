/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
public import PricedGrammars.Countable.RuleCut
import PricedGrammars.Classical.Analysis.ENNRealSeries
import PricedGrammars.Classical.Computability.LocalRecursion
import PricedGrammars.Countable.ComputablePricing
import PricedGrammars.Countable.GreatestFixedPoint
import PricedGrammars.Countable.PricingMap
import PricedGrammars.Countable.ProductiveRestriction

/-!
# Enumerated presentations: rules with infinitely many productions

An enumerated presentation of a family of countable skeletons on a coded rule type lists, for every
rule `R` and every number `k`, the reference list of the `k`-th production of `R` or `none`, by a
function computable jointly in the parameter, the rule and `k`. Unlike a computable presentation
(`CountableSkeleton.ComputablePresentation`) it allows a rule with infinitely many productions. At
stage `N` the productions numbered at most `N` form a finite cut skeleton, presented computably; its
charged operator is the charged operator at the kept shares. The iterates from infinity at the kept
shares decrease to the iterates from infinity at the shares, and under a charge floor, at
unnormalised shares of share scale at most one, the solved charge is their diagonal infimum, so with
the charge and the shares computable rows it is upper semicomputable.

## Main definitions

* `CountableSkeleton.EnumeratedPresentation` — the enumeration `enum a (R, k)`, computable jointly
  in its arguments, the equivalence `prodEquiv a R` of the productions of `R` in `G a` with the
  numbers at which the enumeration names a list, and `mult_eq`, the references of a production as
  the sum of the references on its list.
* `CountableSkeleton.EnumeratedPresentation.IsComputableRow` — a function on productions whose
  value at the production numbered `k` is named by a fraction code computable in the parameter,
  the rule and `k`.
* `CountableSkeleton.EnumeratedPresentation.keptSet` — the productions numbered at most `N`.
* `CountableSkeleton.EnumeratedPresentation.cutSkeleton`, `cutCharge`, `cutShares`,
  `cutPresentation` — the cut skeleton at stage `N` (positions `0, …, N`, a position with no
  production carrying no reference, charge `1` and share `0`) and its computable presentation
  over the pairs of a parameter and a stage.

## Main results

* `CountableSkeleton.iInf_iterate_top_keptShares` — on every countable skeleton, along an
  increasing family of kept sets exhausting every rule's productions, at every number of
  iterations `j`: `⨅ N, Φ_{m^{A_N}}^j(⊤) = Φ_m^j(⊤)`. No hypothesis on the charge or the shares.
* `CountableSkeleton.iInf_iterate_keptShares` — the same from any start in place of `⊤`; the
  statement above is its case `⊤`.
* `CountableSkeleton.chargedLfp_eq_iInf_iterate_top_keptShares` — under a charge floor, at
  unnormalised shares of share scale at most one at every rule: `Γ̄_m = ⨅ N, Φ_{m^{A_N}}^N(⊤)`.
  No productivity.
* `CountableSkeleton.EnumeratedPresentation.cutSkeleton_chargedPhiAtShares` — the cut skeleton's
  charged operator is the charged operator at the kept shares, at every vector.
* `CountableSkeleton.EnumeratedPresentation.isUpperSemicomputable_chargedLfp` — on an enumerated
  presentation, with the charge and the shares computable rows, under a charge floor in every
  skeleton, at unnormalised shares of share scale at most one at every rule: the solved charge is
  upper semicomputable, uniformly in the parameter and the rule. No productivity.

## Modeling decisions

* **A family, not one skeleton**, as for computable presentations: uniformity in the parameter is
  a property of the family. The enumeration is data; the equivalence `prodEquiv` ties the
  productions to the numbers, so a skeleton with finitely many productions at a rule is
  presented by an enumeration that names finitely many lists there.
* **Rows read through codes.** `IsComputableRow` reads a charge, shares or a law's rows at the
  number of each production; it forms none of them. A charge with values in `ℝ≥0` is read
  through its coercion to `[0, ∞]`.
* **The cut skeleton.** At stage `N` every rule has the positions `0, …, N`; a position with no
  production carries charge `1` and share `0`, so it adds nothing to the charged operator, and
  every rule keeps a production. The cut skeletons over the pairs of a parameter and a stage form
  a computable presentation, so the iterates from infinity of their charged operators are named
  by computable fraction codes (`ComputablePresentation.exists_computable_iterate_top`).
* **The upper approximants.** `Φ_{m^{A_N}}^N(⊤)` decreases in `N` and lies above the greatest fixed
  point; under a charge floor at share scale at most one the greatest fixed point is the solved
  charge (`gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one`).

## Scope

* Only the upper half is stated here. The lower half and computability, under a floor given as a
  computable code and with the share scale upper semicomputable, are
  `CountableSkeleton.EnumeratedPresentation.isLowerSemicomputable_chargedLfp` and
  `CountableSkeleton.EnumeratedPresentation.isComputable_chargedLfp` in
  `PricedGrammars/Countable/EnumeratedComputablePricing.lean`. Neither hypothesis can be dropped
  there: with the share scale only lower semicomputable the solved charge need not be lower
  semicomputable, and with a floor but no floor code it need not be either. The two witnesses:
  `CountableSkeleton.EnumeratedShareScaleWitness.manyTerminals_chargedLfp_not_isLowerSemicomputable`
  and
  `CountableSkeleton.EnumeratedFloorCodeWitness.floorCode_chargedLfp_not_isLowerSemicomputable`.
* The charge floor is used as a hypothesis on each skeleton; its value is not read and need not be
  presented. The share scale is not read either.
* Rational data only, through fraction codes; no rate of convergence and no modulus is given.

## Tags

countable skeleton, enumerated presentation, infinitely many productions, rule cut, charged
operator, solved charge, upper semicomputable
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The iterates from infinity at the kept shares -/

/-- **The iterates at the kept shares decrease to the iterates at the shares**, from any start:
along an increasing family of kept sets that exhausts the productions of every rule. -/
theorem iInf_iterate_keptShares
    (γ : ∀ R, G.Production R → ℝ≥0) (m : ∀ R, G.Production R → ℝ≥0∞)
    {A : ℕ → ∀ R, Set (G.Production R)} (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R)
    (hex : ∀ R p, ∃ N, p ∈ A N R) (x : V → ℝ≥0∞) (j : ℕ) :
    ⨅ N, (G.chargedPhiAtShares γ (G.keptShares m (A N)))^[j] x =
      (G.chargedPhiAtShares γ m)^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    set Y := fun N ↦ (G.chargedPhiAtShares γ (G.keptShares m (A N)))^[j] x with hYdef
    have hanti : Antitone Y := fun N N' h ↦
      Monotone.iterate_le_of_le (G.chargedPhiAtShares γ (G.keptShares m (A N'))).monotone
        (fun x ↦ chargedPhiAtShares_anti_shares γ (keptShares_mono m (hA _ _ h)) x) j x
    simp only [Function.iterate_succ_apply']
    rw [← ih]
    refine le_antisymm (fun R ↦ ?_) (le_iInf fun N ↦
      ((G.chargedPhiAtShares γ m).monotone (iInf_le _ N)).trans
        (chargedPhiAtShares_anti_shares γ (keptShares_le m _) _))
    have hterm : ∀ p : G.Production R, m R p / G.prodCharge γ (⨅ N, Y N) p ≤
        ⨆ N, G.keptShares m (A N) R p / G.prodCharge γ (Y N) p := by
      intro p
      obtain ⟨K, hK⟩ := hex R p
      rw [prodCharge_iInf γ hanti p, div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.mul_iSup]
      refine iSup_le fun N ↦ le_iSup_of_le (max N K) ?_
      rw [keptShares_apply, Set.indicator_of_mem (hA K _ (le_max_right N K) R hK), div_eq_mul_inv]
      gcongr
      exact prodCharge_mono γ (hanti (le_max_left N K)) p
    have hmono : ∀ p : G.Production R,
        Monotone fun N ↦ G.keptShares m (A N) R p / G.prodCharge γ (Y N) p := fun p _ _ h ↦
      ENNReal.div_le_div (keptShares_mono m (hA _ _ h) R p) (prodCharge_mono γ (hanti h) p)
    rw [chargedPhiAtShares_apply]
    refine ENNReal.le_inv_iff_le_inv.mp ((ENNReal.tsum_le_tsum hterm).trans ?_)
    rw [ENNReal.tsum_iSup_of_monotone hmono, iInf_apply, ENNReal.inv_iInf]
    exact iSup_mono fun N ↦ by rw [chargedPhiAtShares_apply, inv_inv]

/-- **The iterates from `⊤` at the kept shares decrease to the iterates at the shares**: along an
increasing family of kept sets exhausting every rule's productions, at every number of
iterations `j`, `⨅ N, Φ_{m^{A_N}}^j(⊤) = Φ_m^j(⊤)`; no other hypothesis. -/
theorem iInf_iterate_top_keptShares (γ : ∀ R, G.Production R → ℝ≥0)
    (m : ∀ R, G.Production R → ℝ≥0∞) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) (j : ℕ) :
    ⨅ N, (G.chargedPhiAtShares γ (G.keptShares m (A N)))^[j] ⊤ =
      (G.chargedPhiAtShares γ m)^[j] ⊤ :=
  iInf_iterate_keptShares γ m hA hex ⊤ j

/-- **The solved charge is the diagonal infimum of the cut iterates from `⊤`**: under a charge
floor, at unnormalised shares of share scale at most one at every rule, along an increasing
family of kept sets exhausting every rule's productions, `Γ̄_m = ⨅ N, Φ_{m^{A_N}}^N(⊤)`. No
productivity. -/
theorem chargedLfp_eq_iInf_iterate_top_keptShares {γ : ∀ R, G.Production R → ℝ≥0}
    {m : ∀ R, G.Production R → ℝ≥0∞} (hm : G.IsUnnormalizedShares m) (hfl : G.HasChargeFloor γ)
    (hms : ∀ R, G.shareScale m R ≤ 1) {A : ℕ → ∀ R, Set (G.Production R)}
    (hA : ∀ N N', N ≤ N' → ∀ R, A N R ⊆ A N' R) (hex : ∀ R p, ∃ N, p ∈ A N R) :
    G.chargedLfp γ m = ⨅ N, (G.chargedPhiAtShares γ (G.keptShares m (A N)))^[N] ⊤ := by
  rw [← gfp_eq_chargedLfp_of_hasChargeFloor_of_shareScale_le_one hm hfl hms,
    gfp_eq_iInf_iterate_top]
  simp_rw [← iInf_iterate_top_keptShares γ m hA hex]
  refine le_antisymm (le_iInf fun n => (iInf_le _ n).trans (iInf_le _ n))
    (le_iInf fun j => le_iInf fun N => (iInf_le _ (max N j)).trans ?_)
  set Ψ := fun N => G.chargedPhiAtShares γ (G.keptShares m (A N))
  calc (Ψ (max N j))^[max N j] ⊤ ≤ (Ψ N)^[max N j] ⊤ :=
        Monotone.iterate_le_of_le (Ψ (max N j)).monotone
          (fun x => chargedPhiAtShares_anti_shares γ
            (keptShares_mono m (hA _ _ (le_max_left N j))) x) _ ⊤
    _ ≤ (Ψ N)^[j] ⊤ :=
        (Ψ N).monotone.antitone_iterate_of_map_le le_top (le_max_right N j)

/-! ### Enumerated presentations -/

/-- An **enumerated presentation** of a family `G a` of countable skeletons on a coded rule type,
indexed by a coded parameter: for every rule `R` and every `k`, the reference list of the `k`-th
production of `R` or `none`, computable jointly in the parameter, the rule and `k`; the
productions of `R` in `G a` are the `k` at which the entry is a list, and the references of a
production count the entries of its list. A rule may have infinitely many productions. -/
structure EnumeratedPresentation {α : Type*} [Primcodable α] [Primcodable V]
    (G : α → CountableSkeleton V) where
  /-- The reference list of the `k`-th production of a rule, or `none` where there is none. -/
  enum : α → V × ℕ → Option (List V)
  /-- The enumeration is computable jointly in the parameter, the rule and `k`. -/
  computable_enum : Computable₂ enum
  /-- The productions of a rule are the numbers at which the enumeration names a list. -/
  prodEquiv : ∀ a R, (G a).Production R ≃ {k : ℕ // (enum a (R, k)).isSome}
  /-- The references of a production are the sum of the references its list names. -/
  mult_eq : ∀ a R p, (G a).mult R p =
    (((enum a (R, prodEquiv a R p)).getD []).map fun S ↦ Finsupp.single S 1).sum

namespace EnumeratedPresentation

variable {α : Type*} [Primcodable α] [Primcodable V] {G : α → CountableSkeleton V}
  (E : EnumeratedPresentation G)

/-- A **computable row** on an enumerated presentation: a function on the productions whose value
at the production numbered `k` of a rule is named by a fraction code computable jointly in the
parameter, the rule and `k`. -/
def IsComputableRow (f : ∀ a R, (G a).Production R → ℝ≥0∞) : Prop :=
  ∃ c : α → V × ℕ → FracCode, Computable₂ c ∧
    ∀ a R p, f a R p = ENNReal.ofFracCode (c a (R, E.prodEquiv a R p))

/-- **The kept sets**: at stage `N`, the productions numbered at most `N`. -/
def keptSet (a : α) (N : ℕ) (R : V) : Set ((G a).Production R) :=
  {p | ((E.prodEquiv a R p : ℕ)) ≤ N}

theorem keptSet_mono (a : α) {N N' : ℕ} (h : N ≤ N') (R : V) :
    E.keptSet a N R ⊆ E.keptSet a N' R := fun _ hp ↦ le_trans hp h

theorem exists_mem_keptSet (a : α) (R : V) (p : (G a).Production R) :
    ∃ N, p ∈ E.keptSet a N R := ⟨E.prodEquiv a R p, by simp [keptSet]⟩

/-- **The cut skeleton** at a parameter and a stage `N`: at every rule the productions are the
numbers `k ≤ N`; the number `k` carries the references of the `k`-th production where there is
one, and none otherwise. -/
abbrev cutSkeleton (q : α × ℕ) : CountableSkeleton V where
  Production _ := Fin (q.2 + 1)
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R k := if h : (E.enum q.1 (R, k)).isSome then
    (G q.1).mult R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else 0

/-- The charge on the cut skeleton: the charge of the `k`-th production, and `1` at a number with
no production. -/
def cutCharge (γ : ∀ a R, (G a).Production R → ℝ≥0) (q : α × ℕ) (R : V)
    (k : Fin (q.2 + 1)) : ℝ≥0 :=
  if h : (E.enum q.1 (R, k)).isSome then γ q.1 R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else 1

/-- The shares on the cut skeleton: the share of the `k`-th production, and `0` at a number with
no production. -/
def cutShares (m : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) (R : V)
    (k : Fin (q.2 + 1)) : ℝ≥0∞ :=
  if h : (E.enum q.1 (R, k)).isSome then m q.1 R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else 0

/-- **The computable presentation of the cut skeletons**, over the pairs of a parameter and a
stage. -/
def cutPresentation : ComputablePresentation E.cutSkeleton where
  refLists q R := (List.range (q.2 + 1)).map fun k ↦ (E.enum q.1 (R, k)).getD []
  computable_rows := by
    refine Computable.list_map (Primrec.list_range.to_comp.comp
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) ?_
    exact (Computable.option_getD (E.computable_enum.comp
      (Computable.fst.comp (Computable.fst.comp Computable.fst))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))
      (Computable.const [])).to₂
  prodEquiv q R := finCongr (by simp)
  mult_eq q R (k : Fin (q.2 + 1)) := by
    change (if h : (E.enum q.1 (R, k)).isSome then
      (G q.1).mult R ((E.prodEquiv q.1 R).symm ⟨k, h⟩) else 0) = _
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    change _ = (List.map (fun S ↦ Finsupp.single S 1) ((E.enum q.1 (R, (k : ℕ))).getD [])).sum
    split_ifs with h
    · rw [E.mult_eq, Equiv.apply_symm_apply]
    · have hn : E.enum q.1 (R, (k : ℕ)) = none := Option.not_isSome_iff_eq_none.1 (by simpa using h)
      rw [hn]
      simp

/-- **The charged operator of the cut skeleton is the charged operator at the kept shares**: at
stage `N`, for every charge, shares and vector, the cut skeleton's charged operator agrees with
the charged operator of `G a` at the shares of the productions numbered at most `N`. -/
theorem cutSkeleton_chargedPhiAtShares (γ : ∀ a R, (G a).Production R → ℝ≥0)
    (m : ∀ a R, (G a).Production R → ℝ≥0∞) (q : α × ℕ) (x : V → ℝ≥0∞) :
    (E.cutSkeleton q).chargedPhiAtShares (E.cutCharge γ q) (E.cutShares m q) x =
      (G q.1).chargedPhiAtShares (γ q.1) ((G q.1).keptShares (m q.1) (E.keptSet q.1 q.2)) x := by
  funext R
  rw [chargedPhiAtShares_apply, chargedPhiAtShares_apply]
  congr 1
  set e := E.prodEquiv q.1 R
  set f : (G q.1).Production R → ℝ≥0∞ := fun p ↦
    (G q.1).keptShares (m q.1) (E.keptSet q.1 q.2) R p / (G q.1).prodCharge (γ q.1) x p
  set g : ℕ → ℝ≥0∞ := fun k ↦ if h : (E.enum q.1 (R, k)).isSome then f (e.symm ⟨k, h⟩) else 0
  have hg : ∀ k, q.2 < k → g k = 0 := fun k hk ↦ by
    simp only [g]
    split_ifs with h
    · simp only [f, keptShares_apply]
      rw [Set.indicator_of_notMem (by simp [keptSet, e]; omega), ENNReal.zero_div]
    · rfl
  have hR : ∑' p, f p = ∑ k ∈ Finset.range (q.2 + 1), g k := by
    rw [← e.symm.tsum_eq f]
    have hsupp : Function.support g ⊆ Set.range (Subtype.val :
        {k : ℕ // (E.enum q.1 (R, k)).isSome} → ℕ) := fun k hk ↦ by
      by_contra hn
      refine hk ?_
      simp only [g]
      rw [dif_neg fun h ↦ hn ⟨⟨k, h⟩, rfl⟩]
    calc ∑' s, f (e.symm s) = ∑' s : {k : ℕ // (E.enum q.1 (R, k)).isSome}, g s.1 :=
          tsum_congr fun s ↦ by simp only [g, dif_pos s.2]
      _ = ∑' k, g k := Function.Injective.tsum_eq Subtype.val_injective hsupp
      _ = ∑ k ∈ Finset.range (q.2 + 1), g k :=
          tsum_eq_sum fun k hk ↦ hg k (by simpa using hk)
  rw [hR, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, cutShares]
  split_ifs with h
  · simp only [f, keptShares_apply]
    rw [Set.indicator_of_mem (by simp [keptSet, e]; omega)]
    congr 1
    simp only [prodCharge, cutCharge, dif_pos h]
    rfl
  · exact ENNReal.zero_div

/-- The charge read on the cut skeletons is a computable row of their presentation when the charge
is a computable row of the enumerated presentation. -/
theorem isComputableRow_cutCharge {γ : ∀ a R, (G a).Production R → ℝ≥0}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) :
    E.cutPresentation.IsComputableRow fun q R k ↦ (E.cutCharge γ q R k : ℝ≥0∞) := by
  obtain ⟨c, hc, hval⟩ := hγ
  refine ⟨fun q Rk ↦ bif (E.enum q.1 Rk).isSome then c q.1 Rk else FracCode.ofNat 1, ?_,
    fun q R k ↦ ?_⟩
  · exact (Computable.cond (Primrec.option_isSome.to_comp.comp
      (E.computable_enum.comp (Computable.fst.comp Computable.fst) Computable.snd))
      (hc.comp (Computable.fst.comp Computable.fst) Computable.snd) (Computable.const _)).to₂
  · change _ = ENNReal.ofFracCode
      (bif (E.enum q.1 (R, (k : ℕ))).isSome then c q.1 (R, k) else FracCode.ofNat 1)
    by_cases h : (E.enum q.1 (R, (k : ℕ))).isSome
    · rw [h, cond_true]
      simp only [cutCharge, dif_pos h]
      exact (hval q.1 R _).trans (by rw [Equiv.apply_symm_apply])
    · simp [cutCharge, h]

/-- The shares read on the cut skeletons are a computable row of their presentation when the shares
are a computable row of the enumerated presentation. -/
theorem isComputableRow_cutShares {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hm : E.IsComputableRow m) : E.cutPresentation.IsComputableRow (E.cutShares m) := by
  obtain ⟨c, hc, hval⟩ := hm
  refine ⟨fun q Rk ↦ bif (E.enum q.1 Rk).isSome then c q.1 Rk else FracCode.ofNat 0, ?_,
    fun q R k ↦ ?_⟩
  · exact (Computable.cond (Primrec.option_isSome.to_comp.comp
      (E.computable_enum.comp (Computable.fst.comp Computable.fst) Computable.snd))
      (hc.comp (Computable.fst.comp Computable.fst) Computable.snd) (Computable.const _)).to₂
  · change _ = ENNReal.ofFracCode
      (bif (E.enum q.1 (R, (k : ℕ))).isSome then c q.1 (R, k) else FracCode.ofNat 0)
    by_cases h : (E.enum q.1 (R, (k : ℕ))).isSome
    · rw [h, cond_true, cutShares, dif_pos h]
      exact (hval q.1 R _).trans (by rw [Equiv.apply_symm_apply])
    · simp [cutShares, h]

/-- **The solved charge is upper semicomputable on an enumerated presentation**: under a charge
floor in every skeleton of the family, at unnormalised shares of share scale at most one at every
rule, with the charge and the shares computable rows, the solved charge is upper semicomputable,
uniformly in the parameter and the rule. No productivity; a rule may have infinitely many
productions. -/
theorem isUpperSemicomputable_chargedLfp {γ : ∀ a R, (G a).Production R → ℝ≥0}
    {m : ∀ a R, (G a).Production R → ℝ≥0∞}
    (hγ : E.IsComputableRow fun a R p ↦ (γ a R p : ℝ≥0∞)) (hm : E.IsComputableRow m)
    (hm' : ∀ a, (G a).IsUnnormalizedShares (m a)) (hfl : ∀ a, (G a).HasChargeFloor (γ a))
    (hms : ∀ a R, (G a).shareScale (m a) R ≤ 1) :
    ENNReal.IsUpperSemicomputable fun q : α × V ↦ (G q.1).chargedLfp (γ q.1) (m q.1) q.2 := by
  obtain ⟨c, hc, hval⟩ := E.cutPresentation.exists_computable_iterate_top
    (E.isComputableRow_cutCharge hγ) (E.isComputableRow_cutShares hm)
  refine ⟨fun q n ↦ c (q.1, n) (n, q.2), ?_, fun q ↦ ?_⟩
  · exact hc.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  · change (G q.1).chargedLfp (γ q.1) (m q.1) q.2 = ⨅ n, ENNReal.ofFracCode (c (q.1, n) (n, q.2))
    rw [chargedLfp_eq_iInf_iterate_top_keptShares (hm' q.1) (hfl q.1) (hms q.1)
      (fun _ _ h R ↦ E.keptSet_mono q.1 h R) (E.exists_mem_keptSet q.1), iInf_apply]
    refine iInf_congr fun n ↦ ?_
    rw [hval (q.1, n) n q.2]
    have hop : (E.cutSkeleton (q.1, n)).chargedPhiAtShares (E.cutCharge γ (q.1, n))
        (E.cutShares m (q.1, n)) = (G q.1).chargedPhiAtShares (γ q.1)
          ((G q.1).keptShares (m q.1) (E.keptSet q.1 n)) :=
      OrderHom.ext _ _ (funext fun x ↦ E.cutSkeleton_chargedPhiAtShares γ m (q.1, n) x)
    rw [hop]

end EnumeratedPresentation

end CountableSkeleton

end PricedGrammars
