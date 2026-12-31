/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.Semicomputable
public import PricedGrammars.Countable.ComputablePresentation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.List.GetD
import PricedGrammars.Countable.ComputablePricing

/-!
# Codes of finite grammars as one computable presentation

Every finite grammar with positive rational charges and positive rational shares of share scale at
most one, on the rules `0, …, n − 1`, is named by a code: a list of natural numbers, pairs and lists
of them. The codes form ONE computable presentation of a family of countable skeletons on the
rules `ℕ`: a rule the code lists has the productions the code gives it, and every other rule has
one production with no references (charge one, share one). On this family the two questions of
the finite column have their answers uniformly in the code: whether a rule is productive is
decidable, since the stages of the productive rules stop within the number of listed rules; and the
solved charge (the least fixed point of the pricing) is a computable point of `[0, ∞]`.

## Main definitions

* `CountableSkeleton.FiniteGrammarCode` — the codes: per rule a list of productions, each a list
  of references, a charge code and a share-numerator code, a pair `(a, b)` naming `(a + 1)/(b + 1)`.
* `CountableSkeleton.FiniteGrammarCode.rows` — the productions a code gives a rule, the one
  production `terminalEntry` where the code lists none.
* `CountableSkeleton.FiniteGrammarCode.skeleton`, `CountableSkeleton.FiniteGrammarCode.charge`,
  `CountableSkeleton.FiniteGrammarCode.shares` — the skeleton on `ℕ`, the charge and the shares a
  code names.
* `CountableSkeleton.FiniteGrammarCode.presentation` — the computable presentation of the family
  of all codes.

## Main results

* `CountableSkeleton.isProductive_iff_mem_prodStage_of_finset` — on every countable skeleton, if
  every rule outside a finite set `F` is in the first stage, a rule is productive exactly when it
  is in the stage `F.card + 1`. `CountableSkeleton.prodStage_stationary`: a round of the stages that
  admits nothing more is the last one that admits anything.
* `CountableSkeleton.FiniteGrammarCode.isProductive_iff_mem_prodStage` — on a code a rule is
  productive exactly when it lies in the stage one past the code's length.
* `CountableSkeleton.FiniteGrammarCode.computablePred_isProductive` — productivity is a computable
  predicate of the code and the rule.
* `CountableSkeleton.FiniteGrammarCode.isComputable_chargedLfp` — the solved charge at the charge
  and the shares a code names is computable jointly in the code and the rule.
* `CountableSkeleton.FiniteGrammarCode.isComputableRow_charge`,
  `CountableSkeleton.FiniteGrammarCode.isComputableRow_shares`,
  `CountableSkeleton.FiniteGrammarCode.hasChargeFloor_charge`,
  `CountableSkeleton.FiniteGrammarCode.shareScale_shares_le_one` — the hypotheses of the
  computability of the solved charge on a presentation, met by every code.

## Modeling decisions

* **One family on `ℕ`.** A code with `n` listed rules names a skeleton on `ℕ` whose rules from `n`
  on each have one production `a`; a reference past the list names such a rule. From any rule
  only finitely many rules are reachable. Uniformity in the code is what the family on one coded
  parameter type states.
* **Positive rational data by construction.** A charge or share-numerator code `(a, b)` names
  `(a + 1)/(b + 1)`, so every code names a positive charge and positive shares, and every positive
  rational is named. A listed rule with an empty list gets the production `terminalEntry`.
* **Shares from share numerators.** At a rule the shares are the share numerators divided by the
  larger of one and their sum: where the share numerators sum to at most one they are the shares
  (`shares_eq_shareNumerator`), so every positive rational share vector of share scale at most one
  at every rule is named; otherwise they are the share numerators in proportion, of share scale
  one. The code is read; no share is chosen.

## Scope

* Share scale at most one only. Above one, computability of the least fixed point is not stated
  here.
* No statement that the solved charge or the rows of the pricing output are rational, algebraic,
  or that their equality with a given rational is decidable: they are not rational in general
  (`IrrationalPricingWitness.irrational_solvedCharge_output`), and the other two are not claimed.
* The computability of the rows of the pricing output is not stated here.
* That every finite grammar with such data is named by some code is the reading of the code
  format, not a theorem of this module.

## Tags

finite grammar, code, computable presentation, decidable, productive rule, computable real
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

/-! ### The stages stop once one round admits nothing more -/

section Stages

variable {V : Type*} (G : CountableSkeleton V)

/-- Equal stages have equal successors: a round of the stages reads only the previous stage. -/
theorem prodStage_succ_congr {j k : ℕ} (h : G.prodStage j = G.prodStage k) :
    G.prodStage (j + 1) = G.prodStage (k + 1) := by
  simp only [prodStage, h]

/-- If one round of the stages admits no further rule, no later round does. -/
theorem prodStage_stationary {k : ℕ} (h : G.prodStage (k + 1) = G.prodStage k) (i : ℕ) :
    G.prodStage (k + i) = G.prodStage k := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, G.prodStage_succ_congr ih, h]

/-- **The stages stop within the size of a finite set off which every rule is in the first
stage**: when every rule outside a finite set `F` has a production with no references, a rule is
productive exactly when it lies in the stage `F.card + 1`. -/
theorem isProductive_iff_mem_prodStage_of_finset (F : Finset V)
    (hF : ∀ R ∉ F, R ∈ G.prodStage 1) {R : V} :
    G.IsProductive R ↔ R ∈ G.prodStage (F.card + 1) := by
  classical
  refine ⟨fun h ↦ ?_, G.isProductive_of_mem_prodStage⟩
  let f : ℕ → ℕ := fun k ↦ (F.filter (· ∈ G.prodStage (k + 1))).card
  have key : ∀ j, (∃ k < j, G.prodStage (k + 1 + 1) = G.prodStage (k + 1)) ∨ j ≤ f j := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      rcases ih with ⟨k, hk, hks⟩ | hj
      · exact Or.inl ⟨k, by omega, hks⟩
      by_cases hs : G.prodStage (j + 1 + 1) = G.prodStage (j + 1)
      · exact Or.inl ⟨j, by omega, hs⟩
      refine Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt hj ?_))
      have hsub := G.prodStage_subset_succ (j + 1)
      obtain ⟨S, hS1, hS0⟩ : ∃ S, S ∈ G.prodStage (j + 1 + 1) ∧ S ∉ G.prodStage (j + 1) := by
        by_contra hne
        push Not at hne
        exact hs (Set.Subset.antisymm hne hsub)
      have hSF : S ∈ F := by
        by_contra hSF
        exact hS0 (G.prodStage_mono (by omega) (hF S hSF))
      refine Finset.card_lt_card ⟨Finset.monotone_filter_right _ fun _ _ hT ↦ hsub hT, ?_⟩
      intro hcon
      exact hS0 (Finset.mem_filter.1 (hcon (Finset.mem_filter.2 ⟨hSF, hS1⟩))).2
  have hfle : f (F.card + 1) ≤ F.card := Finset.card_filter_le _ _
  obtain ⟨k, hk, hks⟩ := (key (F.card + 1)).resolve_right (by omega)
  obtain ⟨m, hm⟩ := G.exists_mem_prodStage h
  have hkR : R ∈ G.prodStage (k + 1) := by
    rcases le_or_gt m (k + 1) with hle | hlt
    · exact G.prodStage_mono hle hm
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      rwa [G.prodStage_stationary hks i] at hm
  exact G.prodStage_mono (by omega) hkR

end Stages

/-! ### The codes and the grammar a code names -/

/-- A **code of a finite grammar with rational data**: a list of rules, each a list of
productions, each production a triple of its list of references (rules named by natural
numbers), the code `(a, b)` of its charge `(a + 1)/(b + 1)` and the code `(a, b)` of its share
numerator `(a + 1)/(b + 1)`. -/
abbrev FiniteGrammarCode : Type := List (List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ)))

namespace FiniteGrammarCode

/-- The production `a` with no references, charge one and share numerator one: the one production of
every rule that the code does not list. -/
def terminalEntry : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) := ([], (0, 0), (0, 0))

/-- The **productions of a rule** named by a code: the code's list at the rule when that list is
nonempty, and otherwise the one production `terminalEntry`. -/
def rows (c : FiniteGrammarCode) (R : ℕ) : List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
  match c.getD R [] with
  | [] => [terminalEntry]
  | t :: l => t :: l

/-- Every rule named by a code has a production. -/
theorem rows_ne_nil (c : FiniteGrammarCode) (R : ℕ) : rows c R ≠ [] := by
  unfold rows
  split <;> simp

/-- Every rule named by a code has a positive number of productions. -/
theorem length_rows_pos (c : FiniteGrammarCode) (R : ℕ) : 0 < (rows c R).length :=
  List.length_pos_iff.2 (rows_ne_nil c R)

/-- A rule past the code's list has the one production `terminalEntry`. -/
theorem rows_of_length_le {c : FiniteGrammarCode} {R : ℕ} (h : c.length ≤ R) :
    rows c R = [terminalEntry] := by
  unfold rows
  rw [List.getD_eq_default _ _ h]

/-- An entry of the productions of a rule is `terminalEntry` or an entry of a rule of the code. -/
theorem mem_rows {c : FiniteGrammarCode} {R : ℕ} {t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ rows c R) : t = terminalEntry ∨ ∃ r ∈ c, t ∈ r := by
  unfold rows at ht
  split at ht
  · exact Or.inl (List.mem_singleton.1 ht)
  · rename_i t' l hl
    rw [← hl] at ht
    rcases lt_or_ge R c.length with hR | hR
    · rw [List.getD_eq_getElem _ _ hR] at ht
      exact Or.inr ⟨_, List.getElem_mem hR, ht⟩
    · rw [List.getD_eq_default _ _ hR] at ht
      simp at ht

/-- The productions of a rule are primitive recursive in the code and the rule. -/
theorem primrec₂_rows : Primrec₂ rows := by
  have hg : Primrec₂ fun (q : FiniteGrammarCode × ℕ)
      (b : (List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) × List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ))) ↦ b.1 :: b.2 :=
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have h := Primrec.list_casesOn (Primrec.list_getD [] |>.comp Primrec.fst Primrec.snd)
    (Primrec.const [terminalEntry]) hg
  refine (show Primrec fun q : FiniteGrammarCode × ℕ ↦ rows q.1 q.2 from h.of_eq fun q ↦ ?_)
  cases hq : q.1.getD q.2 [] <;> simp only [rows, hq]

/-- **The skeleton a code names**, on the rules `ℕ`: the productions of a rule are the positions
of `rows`, and a production references the rules on its list of references. -/
def skeleton (c : FiniteGrammarCode) : CountableSkeleton ℕ where
  Production R := Fin (rows c R).length
  countable _ := inferInstance
  nonempty R := ⟨⟨0, length_rows_pos c R⟩⟩
  mult R p := (((rows c R).get p).1.map fun S ↦ Finsupp.single S 1).sum

/-- **The computable presentation of all codes**: the family of the skeletons the codes name,
presented by the lists of references of `rows`, jointly in the code and the rule. -/
def presentation : ComputablePresentation skeleton where
  refLists c R := (rows c R).map Prod.fst
  computable_rows := (Primrec.list_map primrec₂_rows (Primrec.fst.comp Primrec.snd).to₂).to_comp
  prodEquiv c R := finCongr (List.length_map _).symm
  mult_eq c R p := by
    simp [skeleton]
    rfl

/-- **The charge a code names**: at a production with charge code `(a, b)`, the positive
rational `(a + 1)/(b + 1)`. -/
def charge (c : FiniteGrammarCode) (R : ℕ) (p : (skeleton c).Production R) : ℝ≥0 :=
  (((((rows c R).get p).2.1.1 + 1 : ℕ) : ℝ≥0) / (((rows c R).get p).2.1.2 + 1))

/-- The share numerator of an entry: the positive rational `(a + 1)/(b + 1)` of its
share-numerator code. -/
def shareNumerator (t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : ℝ≥0∞ :=
  ENNReal.ofFracCode (some (t.2.2.1 + 1, t.2.2.2))

/-- **The shares a code names**: at a production, its share numerator divided by the larger of one
and the sum of the share numerators of the rule. Where the share numerators of a rule sum to at
most one they are the shares (`shares_eq_shareNumerator`); otherwise the shares are the share
numerators in proportion, summing to one. -/
def shares (c : FiniteGrammarCode) (R : ℕ) (p : (skeleton c).Production R) : ℝ≥0∞ :=
  shareNumerator ((rows c R).get p) / max 1 (((rows c R).map shareNumerator).sum)

/-- The productions of a rule named by a code form a finite type. -/
instance (c : FiniteGrammarCode) (R : ℕ) : Fintype ((skeleton c).Production R) :=
  inferInstanceAs (Fintype (Fin (rows c R).length))

/-- A share numerator is positive. -/
theorem shareNumerator_pos (t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : 0 < shareNumerator t := by
  rw [shareNumerator, ENNReal.ofFracCode_some]
  exact ENNReal.div_pos (by simp) (by simp)

/-- A share numerator is finite. -/
theorem shareNumerator_ne_top (t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) : shareNumerator t ≠ ⊤ :=
  ENNReal.ofFracCode_some_ne_top _

/-- The sum of the share numerators of a list of entries is finite. -/
theorem sum_map_shareNumerator_ne_top (l : List (List ℕ × (ℕ × ℕ) × (ℕ × ℕ))) :
    (l.map shareNumerator).sum ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons]
    exact ENNReal.add_ne_top.2 ⟨shareNumerator_ne_top t, ih⟩

/-- Where the share numerators of a rule sum to at most one, the shares are the share numerators. -/
theorem shares_eq_shareNumerator {c : FiniteGrammarCode} {R : ℕ}
    (h : ((rows c R).map shareNumerator).sum ≤ 1) (p : (skeleton c).Production R) :
    shares c R p = shareNumerator ((rows c R).get p) := by
  rw [shares, max_eq_left h, div_one]

/-- The sum of the share numerators of a rule over its productions is the list sum. -/
theorem tsum_shareNumerator (c : FiniteGrammarCode) (R : ℕ) :
    ∑' p : (skeleton c).Production R, shareNumerator ((rows c R).get p) =
      ((rows c R).map shareNumerator).sum := by
  rw [tsum_fintype]
  change ∑ p : Fin (rows c R).length, shareNumerator ((rows c R).get p) = _
  rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get]

/-- The shares a code names are unnormalised shares. -/
theorem isUnnormalizedShares_shares (c : FiniteGrammarCode) :
    (skeleton c).IsUnnormalizedShares (shares c) := by
  intro R p
  have hsum : ((rows c R).map shareNumerator).sum ≠ ⊤ := sum_map_shareNumerator_ne_top _
  refine ⟨ENNReal.div_pos (shareNumerator_pos _).ne' (max_ne_top ENNReal.one_ne_top hsum), ?_⟩
  exact ENNReal.div_ne_top (shareNumerator_ne_top _)
    (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))

/-- The shares a code names have share scale at most one at every rule. -/
theorem shareScale_shares_le_one (c : FiniteGrammarCode) (R : ℕ) :
    (skeleton c).shareScale (shares c) R ≤ 1 := by
  rw [shareScale]
  simp only [shares, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_shareNumerator, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_max_right _ _)

/-- The sum of the charge denominator codes `b` of a code: a bound for the code `b` in the
denominator `b + 1` of every charge it names. -/
def denominatorBound (c : FiniteGrammarCode) : ℕ :=
  (c.map fun r ↦ (r.map fun t ↦ t.2.1.2).sum).sum

/-- The charge denominator code of every production named by a code is at most
`denominatorBound`. -/
theorem le_denominatorBound {c : FiniteGrammarCode} {R : ℕ} {t : List ℕ × (ℕ × ℕ) × (ℕ × ℕ)}
    (ht : t ∈ rows c R) : t.2.1.2 ≤ denominatorBound c := by
  rcases mem_rows ht with rfl | ⟨r, hr, htr⟩
  · exact Nat.zero_le _
  · exact (List.le_sum_of_mem (List.mem_map_of_mem htr)).trans
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun r ↦ (r.map fun t ↦ t.2.1.2).sum) hr))

/-- **The charge a code names has a floor**: one over one plus `denominatorBound`. -/
theorem hasChargeFloor_charge (c : FiniteGrammarCode) : (skeleton c).HasChargeFloor (charge c) := by
  refine ⟨1 / ((denominatorBound c : ℝ≥0) + 1), by positivity, fun R p ↦ ?_⟩
  have hb := le_denominatorBound (List.get_mem (rows c R) p)
  rw [charge]
  gcongr
  · simp

/-- The charge a code names is a computable row of the presentation. -/
theorem isComputableRow_charge :
    presentation.IsComputableRow fun c R p ↦ (charge c R p : ℝ≥0∞) := by
  refine ⟨fun c Ri ↦ some (((rows c Ri.1).getD Ri.2 terminalEntry).2.1.1 + 1,
    ((rows c Ri.1).getD Ri.2 terminalEntry).2.1.2), ?_, fun c R p ↦ ?_⟩
  · have ht : Primrec₂ fun (c : FiniteGrammarCode) (Ri : ℕ × ℕ) ↦
        (rows c Ri.1).getD Ri.2 terminalEntry :=
      ((Primrec.list_getD terminalEntry).comp (primrec₂_rows.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
    exact (Primrec.option_some.comp (Primrec.pair
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp ht))))
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp ht))))).to_comp.to₂
  · rw [ENNReal.ofFracCode_some_eq_coe]
    simp only [charge, presentation]
    rw [List.getD_eq_getElem _ _ (by exact p.isLt)]
    rfl

/-- The shares a code names are a computable row of the presentation. -/
theorem isComputableRow_shares : presentation.IsComputableRow shares := by
  let wc : List ℕ × (ℕ × ℕ) × (ℕ × ℕ) → FracCode := fun t ↦ some (t.2.2.1 + 1, t.2.2.2)
  have hwc : Primrec wc := Primrec.option_some.comp (Primrec.pair
    (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine ⟨fun c Ri ↦ FracCode.div (wc ((rows c Ri.1).getD Ri.2 terminalEntry))
    (FracCode.max (FracCode.ofNat 1) (FracCode.sum ((rows c Ri.1).map wc))), ?_, fun c R p ↦ ?_⟩
  · have hr : Primrec₂ fun (c : FiniteGrammarCode) (Ri : ℕ × ℕ) ↦ rows c Ri.1 :=
      (primrec₂_rows.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to₂
    have ht : Primrec₂ fun (c : FiniteGrammarCode) (Ri : ℕ × ℕ) ↦
        (rows c Ri.1).getD Ri.2 terminalEntry :=
      ((Primrec.list_getD terminalEntry).comp hr (Primrec.snd.comp Primrec.snd)).to₂
    exact (FracCode.primrec₂_div.comp (hwc.comp ht)
      (FracCode.primrec₂_max.comp (Primrec.const _) (FracCode.primrec_sum.comp
        (Primrec.list_map hr (hwc.comp Primrec.snd).to₂)))).to_comp.to₂
  · simp only [shares, presentation, ENNReal.ofFracCode_div, ENNReal.ofFracCode_max,
      ENNReal.ofFracCode_ofNat, ENNReal.ofFracCode_sum, List.map_map, Nat.cast_one]
    rw [List.getD_eq_getElem _ _ (by exact p.isLt)]
    rfl

/-! ### Productivity is decidable, and the solved charge is computable -/

/-- **On a code the stages stop within the number of listed rules**: a rule is productive exactly
when it lies in the stage one past the length of the code. -/
theorem isProductive_iff_mem_prodStage (c : FiniteGrammarCode) {R : ℕ} :
    (skeleton c).IsProductive R ↔ R ∈ (skeleton c).prodStage (c.length + 1) := by
  have h := (skeleton c).isProductive_iff_mem_prodStage_of_finset (Finset.range c.length)
    (R := R) fun S hS ↦ ?_
  · rwa [Finset.card_range] at h
  · have hlen : c.length ≤ S := by simpa using hS
    rw [mem_prodStage_succ]
    refine ⟨⟨0, length_rows_pos c S⟩, fun T hT ↦ absurd ?_ hT⟩
    simp [skeleton, rows_of_length_le hlen, terminalEntry]

/-- **Productivity is decidable on finite grammars, uniformly in the code**: the pairs of a code
and a rule productive in the skeleton it names form a computable predicate. -/
theorem computablePred_isProductive :
    ComputablePred fun q : FiniteGrammarCode × ℕ ↦ (skeleton q.1).IsProductive q.2 := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.1 presentation.computablePred_mem_prodStage
  refine ComputablePred.computable_iff.2 ⟨fun q ↦ f (q.1, q.1.length + 1, q.2),
    hf.comp (Computable.fst.pair ((Computable.succ.comp (Computable.list_length.comp
      Computable.fst)).pair Computable.snd)), ?_⟩
  funext q
  rw [isProductive_iff_mem_prodStage]
  exact congrFun hfeq (q.1, q.1.length + 1, q.2)

/-- **The solved charge of a finite grammar with rational data is computable, uniformly in the
code**: the least fixed point of the pricing at the charge and the shares a code names is a
computable family of points of `[0, ∞]`, jointly in the code and the rule. -/
theorem isComputable_chargedLfp :
    ENNReal.IsComputable fun q : FiniteGrammarCode × ℕ ↦
      (skeleton q.1).chargedLfp (charge q.1) (shares q.1) q.2 :=
  presentation.isComputable_chargedLfp isComputableRow_charge isComputableRow_shares
    isUnnormalizedShares_shares hasChargeFloor_charge shareScale_shares_le_one

end FiniteGrammarCode

end CountableSkeleton

end PricedGrammars
