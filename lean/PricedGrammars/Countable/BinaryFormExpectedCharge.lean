/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.BinarizeInlining
public import PricedGrammars.Countable.ChoiceTrieInlining
public import PricedGrammars.Countable.Visitation
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.InformationTheory.PrefixCodeOfLaw
import PricedGrammars.Countable.BinaryFormInlining
import PricedGrammars.Countable.ChargeTiltClasses
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FragmentSkeleton
import PricedGrammars.Countable.InliningDerivations

/-!
# The expected charge of a binary form

The choice trie of a prefix code (`CountableSkeleton.choiceTrie`) and its binary form (the trie
followed by FACTOR, `CountableSkeleton.binarize`) carry rows read from a law `Q`; inlining them
onto their roots gives the skeleton back, block law for row and accumulated charge for path charge
(`CountableSkeleton.PrefixCode.trieInline_readings`,
`CountableSkeleton.PrefixCode.trieBinaryInline_readings`). Reading finished sums through these
isomorphisms: at a law that finishes from the start `s`, the law carried onto the trie form has
expected charge `Σ_R Gr_Q(s, R)·Σ_p Q(p|R)·(γ(p) + helper charges on the path to p)`, summed over
finished derivations, with `Gr_Q(s, ·)` the tree-law visitation of `Q` from `s`; the binary form
adds the mean comb charge. With the row part (Kraft–McMillan and Shannon,
`CountableSkeleton.choiceTrie_entropy_bound`) this gives the skeleton-level statement: at finite
expected size and finite expected charge, some binary form with helper charges in `[γ_min, γ_max]`,
`0 < γ_min ≤ γ_max`, has finite expected charge iff `Σ_R Gr_Q(s, R)·H(Q(·|R)) < ∞`; on finitely many
rules, iff every rule visited from `s` has a row of finite entropy.

## Main definitions

* `CountableSkeleton.PrefixCode.trieFormExpectedCharge`,
  `CountableSkeleton.PrefixCode.binaryFormExpectedCharge` — the expected charge of the carried law
  on the trie form and on the binary form, over finished derivations from the root of `s`.
* `CountableSkeleton.PrefixCode.combCharge` — the factor helper charges of the comb of `p`.

## Main results

* `CountableSkeleton.SkeletonRuleIso.tsum_derivMass_mul_accumulatedCharge_inlineOnto` — finished
  sums cross an isomorphism of `G` with an inlined skeleton; any rows, any charges matched block by
  block.
* `CountableSkeleton.PrefixCode.trieFormExpectedCharge_eq`,
  `CountableSkeleton.PrefixCode.binaryFormExpectedCharge_eq` — at a law with `q(s) = 1`, every
  prefix code, every charge and helper charges: the visit-weighted mean path charge (plus the
  mean comb charge).
* `CountableSkeleton.PrefixCode.meanPathCharge_add_tsum_mul_combCharge_le` — helper charges at most
  `a`: per visit at most the charge per node plus `a` times twice the mean helper count plus the
  mean number of references; `CountableSkeleton.tsum_treeLawVisitation_mul_tsum_mul_refCount_le` —
  the visit-weighted mean number of references is at most the expected size (any rows).
* `CountableSkeleton.exists_prefixCode_meanCodeLength_le` — every law (zero entries allowed) has a
  prefix code with `ln 2·E|c| ≤ H + 2 ln 2` on the productions of every rule.
* `CountableSkeleton.exists_binaryFormExpectedCharge_ne_top_iff` — every countable skeleton, a law
  of finite expected size and finite expected charge from `s`, `0 < γ_min ≤ γ_max`: a binary form
  with helper charges in `[γ_min, γ_max]` of finite expected charge exists iff
  `Σ_R Gr_Q(s, R)·H(Q(·|R)) < ∞`;
  `CountableSkeleton.exists_binaryFormExpectedCharge_ne_top_iff_of_finite` — on finitely many
  rules, iff every rule of positive expected visits has finite row entropy.
* `CountableSkeleton.binaryForm_entropy_readings` — the row part and the statements above in one.

## Modeling decisions

* **The reading.** The expected charge of the carried law is summed over FINISHED derivations of
  the trie form or the binary form from the root of `s`; the identities hold at a law finishing
  from `s` (`q(s) = 1`), which finite expected size gives
  (`CountableSkeleton.extinctionVector_eq_one_of_expectedSize_ne_top`). The visit weights are the
  tree-law visitation `Gr_Q(s, R)`, the expected number of `R`-nodes; "visited with positive
  probability" is read as `Gr_Q(s, R) ≠ 0`, which is equivalent.
* **The carried rows** (`binarizeRows (C.trieRows Q)`) are the row data of the binary form computed
  from the given law; the statements read the law back through the inlining. Nothing forms or
  edits a law.
* **Helper charges.** The trie's helper rules carry `c R w`, the comb's factor rules carry `c'`;
  "helper charges in `[γ_min, γ_max]`" bounds both. Production charges `γ` are kept.
* **Choices and helper rules.** A codeword of length `ℓ` makes `ℓ` binary choices and passes `ℓ − 1`
  helper rules: the mean code length (choices) is at least the binary entropy; the mean helper count
  is at least the binary entropy less one, and a helper floor `γ_min` bounds the mean path charge
  below by `γ_min` times the mean helper count.
* **Laws with zero entries** need no positivity: the code of
  `InformationTheory.exists_isPrefixFree_tsum_mul_length_le` codes the positive entries by Shannon's
  code with one more choice and the zero entries along an injection into the natural numbers.

## Scope

* The expected charge of the binary form is not identified with the potential-based expected
  charge `expectedCharge` of the binary form's own mean matrix; only the finished-derivation
  reading is stated.
* The iff assumes finite expected size and finite expected charge from `s`; finite expected charge
  is needed (the row of `BinaryFormEntropyWitness.binaryForm_infinite_charge` has expected size one,
  finite entropy and infinite mean path charge in every choice trie). The direction from finite
  binary-form charge to finite weighted entropy uses only finite expected size and `0 < γ_min`.
* The upper bound on the comb charge is crude (`a` per reference and per helper rule); no strict
  bound is stated for codes of laws with zero entries.

## Tags

countable skeleton, binary form, choice trie, prefix code, expected charge, tree-law visitation,
entropy
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### Finished sums through an inlining isomorphism -/

namespace SkeletonRuleIso

variable {W : Type*} {K : CountableSkeleton W} {V₀ : Set W}
  {hne : ∀ R : V₀, Nonempty (K.Block V₀ R)} (e : SkeletonRuleIso G (K.inlineOnto V₀ hne))

/-- **Finished sums cross an inlining isomorphism.** If `G` is isomorphic to `K` inlined onto `V₀`,
with rows `Q_K` of `K` whose block law matches rows `Q` of `G` and a charge `γ_K` of `K` whose
summed block charge matches a charge `β` of `G`, then the expected charge of `Q_K` from the start,
summed over finished derivations of `K`, is that of `Q` under `β` over finished derivations of `G`.
Here there is a block at every rule of `V₀`.
-/
theorem tsum_derivMass_mul_accumulatedCharge_inlineOnto {Q : ∀ R, G.Production R → ℝ≥0∞}
    {QK : ∀ a, K.Production a → ℝ≥0∞}
    (hQ : ∀ R p, K.blockLaw QK V₀ (e.ruleEquiv R) (e.productionEquiv R p) = Q R p)
    {β : ∀ R, G.Production R → ℝ≥0} {γK : ∀ a, K.Production a → ℝ≥0}
    (hβ : ∀ R p, K.inlineOntoCharge γK V₀ (e.ruleEquiv R) (e.productionEquiv R p) = β R p)
    (s : V) :
    ∑' σ : K.Derivation (e.ruleEquiv s : W), K.derivMass QK σ * σ.accumulatedCharge γK =
      ∑' τ : G.Derivation s, G.derivMass Q τ * τ.accumulatedCharge β := by
  let E : G.Derivation s ≃ K.Derivation (e.ruleEquiv s : W) :=
    (e.derivationEquiv s).trans (K.inlineOntoDerivationEquiv V₀ hne (e.ruleEquiv s)).symm
  rw [← E.tsum_eq]
  refine tsum_congr fun τ => ?_
  have hE : K.inlineOntoDerivationEquiv V₀ hne (e.ruleEquiv s) (E τ) = e.mapDerivation τ :=
    Equiv.apply_symm_apply _ _
  congr 1
  · rw [← K.derivMass_inlineOntoDerivationEquiv V₀ hne QK (E τ), hE]
    exact e.derivMass_mapDerivation (Q' := fun R blk => K.blockLaw QK V₀ R blk) hQ τ
  · rw [← K.accumulatedCharge_inlineOntoDerivationEquiv V₀ hne γK (E τ), hE]
    exact e.accumulatedCharge_mapDerivation hβ τ

end SkeletonRuleIso

/-! ### The mean number of references -/

/-- **The expected number of references is at most the expected size**: from a start `s`,
`Σ_R Gr_Q(s, R)·Σ_p Q(p|R)|p| ≤` the expected size; any rows. -/
theorem tsum_treeLawVisitation_mul_tsum_mul_refCount_le (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    ∑' R, G.treeLawVisitation Q s R * ∑' p, Q R p * (G.refCount p : ℝ≥0∞) ≤ G.expectedSize Q s := by
  classical
  have hrow : ∀ R, ∑' p, Q R p * (G.refCount p : ℝ≥0∞) = ∑' S, G.meanMatrix Q R S := by
    intro R
    simp_rw [meanMatrix_apply]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun p => ?_
    rw [ENNReal.tsum_mul_left, refCount, Finsupp.degree_apply, Nat.cast_sum,
      tsum_eq_sum (s := (G.mult R p).support) fun S hS => by
        simp [Finsupp.notMem_support_iff.1 hS]]
  have hsize : G.expectedSize Q s = ∑' R, G.treeLawVisitation Q s R := by
    rw [expectedSize, potential_eq_tsum_treeLawVisitation_mul]
    simp
  simp_rw [hrow, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, hsize]
  refine ENNReal.tsum_le_tsum fun S => ?_
  have h := congrFun (G.treeLawVisitation_eq_single_add Q s) S
  calc ∑' R, G.treeLawVisitation Q s R * G.meanMatrix Q R S
      = ((G.meanMatrix Q).transpose • G.treeLawVisitation Q s) S := by
        rw [NonnegKernel.smul_apply]
        exact tsum_congr fun R => by rw [NonnegKernel.transpose_apply, mul_comm]
    _ ≤ G.treeLawVisitation Q s S := by
        conv_rhs => rw [h]
        exact le_add_self

/-! ### The trie form and the binary form of a prefix code -/

namespace PrefixCode

variable (C : G.PrefixCode)

/-- **The expected charge of the trie form**: the choice trie of `C` with its charge (production
charges `γ`, helper charges `c`) under the rows it carries from `Q`, summed over the finished
derivations from the root of `s`. -/
def trieFormExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) : ℝ≥0∞ :=
  ∑' σ : (choiceTrie C).Derivation (C.root s),
    (choiceTrie C).derivMass (C.trieRows Q) σ * σ.accumulatedCharge (C.trieCharge γ c)

/-- **The expected charge of the binary form**: the binarised choice trie of `C` with its charge
(production charges `γ`, trie helper charges `c`, factor helper charges `c'`) under the rows it
carries from `Q`, summed over the finished derivations from the root of `s`. -/
def binaryFormExpectedCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (c' : (choiceTrie C).FactorRule → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) : ℝ≥0∞ :=
  ∑' σ : (binarize (choiceTrie C)).Derivation (Sum.inl (C.root s)),
    (binarize (choiceTrie C)).derivMass (binarizeRows (C.trieRows Q)) σ *
      σ.accumulatedCharge (binarizeCharge (choiceTrie C) (C.trieCharge γ c) c')

/-- **The helper charges of the comb of `p`** in the binary form along `C`: the factor helper
charges `c'` summed over the path of choices to `p` (only the last choice, which carries `p`'s
references, has a comb). -/
def combCharge (c' : (choiceTrie C).FactorRule → ℝ≥0) (R : V) (p : G.Production R) : ℝ≥0 :=
  (choiceTrie C).inlineOntoCharge (factorHelperCharge c') C.trieCore
    (C.trieInlineIso.ruleEquiv R) (C.trieInlineIso.productionEquiv R p)

/-- The trie form's finished sum is `G`'s under the path charge. -/
theorem trieFormExpectedCharge_eq_tsum (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (s : V) :
    C.trieFormExpectedCharge γ c Q.rows s =
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ * τ.accumulatedCharge (C.pathCharge γ c) :=
  C.trieInlineIso.tsum_derivMass_mul_accumulatedCharge_inlineOnto
    (fun R p => (C.trieInline_readings Q γ c R p).1)
    (fun R p => ENNReal.coe_injective (C.trieInline_readings Q γ c R p).2) s

/-- The accumulated charge of a trie block under the trie charge plus the factor helper charges is
the path charge plus the comb charge. -/
theorem coe_inlineOntoCharge_trieCharge_add (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0) (R : V)
    (p : G.Production R) :
    ((choiceTrie C).inlineOntoCharge (fun a q => C.trieCharge γ c a q + factorHelperCharge c' a q)
        C.trieCore (C.trieInlineIso.ruleEquiv R) (C.trieInlineIso.productionEquiv R p) : ℝ≥0∞) =
      C.pathCharge γ c R p + C.combCharge c' R p := by
  rw [coe_inlineOntoCharge, combCharge, coe_inlineOntoCharge,
    ← C.accumulatedCharge_trieBlockEquiv γ c R p]
  exact Derivation.accumulatedCharge_add (G' := C.trieKilled) (C.trieCharge γ c)
    (factorHelperCharge (H := choiceTrie C) c') (C.trieBlockEquiv R p)

/-- The binary form's finished sum is `G`'s under the path charge plus the comb charge. -/
theorem binaryFormExpectedCharge_eq_tsum (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0) (s : V) :
    C.binaryFormExpectedCharge γ c c' Q.rows s =
      ∑' τ : G.Derivation s, G.derivMass Q.rows τ *
        τ.accumulatedCharge (fun R p => C.pathCharge γ c R p + C.combCharge c' R p) :=
  C.trieBinaryInlineIso.tsum_derivMass_mul_accumulatedCharge_inlineOnto
    (fun R p => (C.trieBinaryInline_readings Q γ c c' R p).2.1)
    (fun R p => ENNReal.coe_injective (((congrArg ENNReal.ofNNReal
      (C.trieBinaryInline_readings Q γ c c' R p).2.2).trans
      (C.coe_inlineOntoCharge_trieCharge_add γ c c' R p)).trans (ENNReal.coe_add ..).symm)) s

/-- **The expected charge of the trie form is the visit-weighted mean path charge.** At a law
that finishes from `s`, the law carried onto the choice trie of any prefix code has expected
charge, over finished derivations, `Σ_R Gr_Q(s, R)·Σ_p Q(p|R)·(γ(p) + helper charges on the path)`;
`Gr_Q(s, ·)` is the tree-law visitation of `Q` from `s`. -/
theorem trieFormExpectedCharge_eq (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) {s : V} (hs : G.extinctionVector Q.rows s = 1) :
    C.trieFormExpectedCharge γ c Q.rows s =
      ∑' R, G.treeLawVisitation Q.rows s R * C.meanPathCharge γ c Q.rows R := by
  rw [trieFormExpectedCharge_eq_tsum, tsum_derivMass_mul_accumulatedCharge_eq _ Q hs,
    expectedCharge_eq_tsum_treeLawVisitation_mul]
  rfl

/-- **The expected charge of the binary form is the visit-weighted mean path charge plus the
combs.** At a law that finishes from `s`, the law carried onto the binary form along any prefix
code has expected charge, over finished derivations,
`Σ_R Gr_Q(s, R)·(Σ_p Q(p|R)·pathCharge(p) + Σ_p Q(p|R)·combCharge(p))`. -/
theorem binaryFormExpectedCharge_eq (Q : G.ProperLaw) (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    C.binaryFormExpectedCharge γ c c' Q.rows s =
      ∑' R, G.treeLawVisitation Q.rows s R *
        (C.meanPathCharge γ c Q.rows R + ∑' p, Q.rows R p * C.combCharge c' R p) := by
  rw [binaryFormExpectedCharge_eq_tsum, tsum_derivMass_mul_accumulatedCharge_eq _ Q hs,
    expectedCharge_eq_tsum_treeLawVisitation_mul]
  refine tsum_congr fun R => ?_
  rw [chargePerNode, meanPathCharge, ← ENNReal.tsum_add]
  simp_rw [ENNReal.coe_add, mul_add]

/-! ### Bounds on the path and comb charges -/

theorem sum_Ico_le_mul {f : ℕ → ℝ≥0} {a : ℝ≥0} (hf : ∀ k, f k ≤ a) (L : ℕ) :
    ∑ k ∈ Finset.Ico 1 L, f k ≤ a * (L - 1 : ℕ) := by
  refine (Finset.sum_le_card_nsmul _ _ a fun k _ => hf k).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul, mul_comm]

/-- Helper charges at most `a` add at most `a` per helper rule passed. -/
theorem pathCharge_le (γ : ∀ R, G.Production R → ℝ≥0) {c : V → List Bool → ℝ≥0} {a : ℝ≥0}
    (hc : ∀ R w, c R w ≤ a) (R : V) (p : G.Production R) :
    C.pathCharge γ c R p ≤ γ R p + a * ((C.code R p).length - 1 : ℕ) := by
  rw [pathCharge]
  gcongr
  exact sum_Ico_le_mul (fun k => hc R _) _

/-- The number of references of the choice trie, scaled by `a`, is the trie charge with production
charge `a·|p|` and helper charge `a`. -/
theorem mul_refCount_eq_trieCharge (a : ℝ≥0) (r : C.TrieRule)
    (q : (choiceTrie C).Production r) :
    a * ((choiceTrie C).refCount q : ℝ≥0) =
      C.trieCharge (fun _ p => a * G.refCount p) (fun _ _ => a) r q := by
  classical
  rcases q with b | p
  · by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
    · obtain ⟨p, hp⟩ := h
      rw [C.trieCharge_inl_of_code_eq _ _ r b hp]
      congr 2
      change ((choiceTrie C).mult r (Sum.inl b)).degree = (G.mult r.1 p).degree
      rw [choiceTrie_mult, C.trieMult_inl_of_code_eq r b hp, Finsupp.degree_mapDomain]
    · rw [C.trieCharge_choice_of_not _ _ r b h]
      change a * ((((choiceTrie C).mult r (Sum.inl b)).degree : ℕ) : ℝ≥0) = a
      rw [choiceTrie_mult, C.trieMult_inl_of_not r b h, Finsupp.degree_single]
      simp
  · change a * ((((choiceTrie C).mult r (Sum.inr p)).degree : ℕ) : ℝ≥0) = a * G.refCount p.1
    rw [choiceTrie_mult]
    unfold trieMult
    rw [Finsupp.degree_mapDomain]
    rfl

end PrefixCode

/-- **The helper charges of a comb are at most `a` per reference** when each helper charge is at
most `a`. -/
theorem factorHelperCharge_le_mul_refCount {W : Type*} {H : CountableSkeleton W}
    {c : H.FactorRule → ℝ≥0} {a : ℝ≥0} (hc : ∀ f, c f ≤ a) (R : W) (p : H.Production R) :
    factorHelperCharge c R p ≤ a * H.refCount p := by
  unfold factorHelperCharge
  refine (PrefixCode.sum_Ico_le_mul (f := fun j => if h : 1 ≤ j ∧ j + 2 ≤ (refList p).length
    then c (.inr ⟨R, p, j, h⟩) else 0) (fun j => by
      split_ifs
      · exact hc _
      · exact zero_le) _).trans ?_
  rw [length_refList]
  gcongr
  omega

/-- **The accumulated charge is monotone in the charge.** -/
theorem Derivation.accumulatedCharge_mono {W : Type*} {H : CountableSkeleton W}
    {γ₁ γ₂ : ∀ R, H.Production R → ℝ≥0} (h : ∀ R p, γ₁ R p ≤ γ₂ R p) {R : W}
    (τ : H.Derivation R) : τ.accumulatedCharge γ₁ ≤ τ.accumulatedCharge γ₂ := by
  have : γ₂ = γ₁ + (γ₂ - γ₁) :=
    funext fun R => funext fun p => (add_tsub_cancel_of_le (h R p)).symm
  rw [this, Derivation.accumulatedCharge_add]
  exact le_self_add

namespace PrefixCode

variable (C : G.PrefixCode)

/-- **The comb charge of `p` is at most `a` per reference of `p` and per helper rule passed**
when each factor helper charge is at most `a`. -/
theorem combCharge_le {c' : (choiceTrie C).FactorRule → ℝ≥0} {a : ℝ≥0} (hc' : ∀ f, c' f ≤ a)
    (R : V) (p : G.Production R) :
    C.combCharge c' R p ≤ a * G.refCount p + a * ((C.code R p).length - 1 : ℕ) := by
  have h1 : (C.combCharge c' R p : ℝ≥0∞) ≤ C.pathCharge (fun _ p => a * G.refCount p)
      (fun _ _ => a) R p := by
    rw [combCharge, coe_inlineOntoCharge, ← C.accumulatedCharge_trieBlockEquiv]
    refine Derivation.accumulatedCharge_mono (fun r q => ?_) _
    rw [← C.mul_refCount_eq_trieCharge]
    exact factorHelperCharge_le_mul_refCount hc' r q
  exact (ENNReal.coe_le_coe.1 h1).trans (C.pathCharge_le _ (fun _ _ => le_rfl) R p)

/-- **The binary form's charge per visit, bounded above**: with every helper charge at most `a`,
the mean path charge and the mean comb charge of a row are at most the charge per node plus `a`
times (twice the mean helper count plus the mean number of references). -/
theorem meanPathCharge_add_tsum_mul_combCharge_le (γ : ∀ R, G.Production R → ℝ≥0)
    {c : V → List Bool → ℝ≥0} {c' : (choiceTrie C).FactorRule → ℝ≥0} {a : ℝ≥0}
    (hc : ∀ R w, c R w ≤ a) (hc' : ∀ f, c' f ≤ a) (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    C.meanPathCharge γ c Q R + ∑' p, Q R p * C.combCharge c' R p ≤
      G.chargePerNode γ Q R + a * 2 * C.meanHelperCount Q R +
        a * ∑' p, Q R p * (G.refCount p : ℝ≥0∞) := by
  rw [meanPathCharge, ← ENNReal.tsum_add, chargePerNode, meanHelperCount,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have h := add_le_add (C.pathCharge_le γ hc R p) (C.combCharge_le hc' R p)
  generalize (C.code R p).length - 1 = m at h ⊢
  have h' : (C.pathCharge γ c R p : ℝ≥0∞) + C.combCharge c' R p ≤
      γ R p + a * 2 * (m : ℝ≥0∞) + a * (G.refCount p : ℝ≥0∞) := by
    calc (C.pathCharge γ c R p : ℝ≥0∞) + C.combCharge c' R p
        = ((C.pathCharge γ c R p + C.combCharge c' R p : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_add ..).symm
      _ ≤ ((γ R p + a * (m : ℝ≥0) + (a * (G.refCount p : ℝ≥0) + a * (m : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 h
      _ = _ := by push_cast; ring
  calc Q R p * (C.pathCharge γ c R p : ℝ≥0∞) + Q R p * C.combCharge c' R p
      = Q R p * ((C.pathCharge γ c R p : ℝ≥0∞) + C.combCharge c' R p) := (mul_add ..).symm
    _ ≤ Q R p * (γ R p + a * 2 * (m : ℝ≥0∞) + a * (G.refCount p : ℝ≥0∞)) := by gcongr
    _ = _ := by ring

end PrefixCode

/-- **A prefix code within two choices of the entropy, at every law.** Every law `Q` (zero entries
allowed) has a prefix code on the productions of every rule with `ln 2 · Σ_p Q(p|R)|c(p)| ≤
H(Q(·|R)) + 2 ln 2`. -/
theorem exists_prefixCode_meanCodeLength_le (Q : G.ProperLaw) :
    ∃ C : G.PrefixCode, ∀ R, ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R ≤
      G.rowEntropy Q.rows R + 2 * ENNReal.ofReal (Real.log 2) := by
  have h : ∀ R, ∃ c : G.Production R → List Bool, Function.Injective c ∧
      InformationTheory.IsPrefixFree (Set.range c) ∧
      ENNReal.ofReal (Real.log 2) * ∑' p, Q.rows R p * (c p).length ≤
        G.rowEntropy Q.rows R + 2 * ENNReal.ofReal (Real.log 2) := fun R => by
    obtain ⟨c, hc, hpf, h1⟩ := InformationTheory.exists_isPrefixFree_tsum_mul_length_le
      (α := Bool) (by simp) (Q.rows R) (Q.tsum_rows R)
    rw [Fintype.card_bool] at h1
    exact ⟨c, hc, hpf, by exact_mod_cast h1⟩
  choose c hc hpf h1 using h
  exact ⟨⟨c, hc, hpf⟩, h1⟩

/-- **Binary forms of finite expected charge (any countable skeleton).** Let `Q` be a law of
finite expected size from `s` (so it finishes from `s`) and finite expected charge from `s` under
`γ`, and `0 < γ_min ≤ γ_max`. Some prefix code `C` with trie helper charges and factor helper
charges in `[γ_min, γ_max]` gives the law carried onto the binary form finite expected charge from
the root of `s`, summed over finished derivations, iff the visit-weighted row entropy
`Σ_R Gr_Q(s, R)·H(Q(·|R))` is finite; `Gr_Q(s, ·)` is the tree-law visitation of `Q` from `s`. -/
theorem exists_binaryFormExpectedCharge_ne_top_iff (Q : G.ProperLaw) {s : V}
    (hsize : G.expectedSize Q.rows s ≠ ⊤) (γ : ∀ R, G.Production R → ℝ≥0)
    (hγ : G.expectedCharge γ Q.rows s ≠ ⊤) {γmin γmax : ℝ≥0} (hmin : 0 < γmin)
    (hle : γmin ≤ γmax) :
    (∃ (C : G.PrefixCode) (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0),
        (∀ R w, γmin ≤ c R w ∧ c R w ≤ γmax) ∧ (∀ f, γmin ≤ c' f ∧ c' f ≤ γmax) ∧
        C.binaryFormExpectedCharge γ c c' Q.rows s ≠ ⊤) ↔
      ∑' R, G.treeLawVisitation Q.rows s R * G.rowEntropy Q.rows R ≠ ⊤ := by
  have hs := extinctionVector_eq_one_of_expectedSize_ne_top Q hsize
  have hv : ∑' R, G.treeLawVisitation Q.rows s R ≠ ⊤ := by
    rwa [expectedSize, potential_eq_tsum_treeLawVisitation_mul, tsum_congr fun R => by
      rw [Pi.one_apply, mul_one]] at hsize
  have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 := by simpa using Real.log_pos one_lt_two
  constructor
  · rintro ⟨C, c, c', hc, -, hfin⟩ htop
    rw [C.binaryFormExpectedCharge_eq Q γ c c' hs] at hfin
    have h1 : (γmin : ℝ≥0∞) * ∑' R, G.treeLawVisitation Q.rows s R * C.meanHelperCount Q.rows R ≤
        ∑' R, G.treeLawVisitation Q.rows s R *
          (C.meanPathCharge γ c Q.rows R + ∑' p, Q.rows R p * C.combCharge c' R p) := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun R => ?_
      rw [mul_left_comm]
      gcongr
      exact (C.mul_meanHelperCount_le_meanPathCharge γ (fun R w => (hc R w).1) Q.rows R).trans
        le_self_add
    have h2 : ∑' R, G.treeLawVisitation Q.rows s R * C.meanHelperCount Q.rows R ≠ ⊤ := fun h => by
      rw [h, ENNReal.mul_top (by exact_mod_cast hmin.ne'), top_le_iff] at h1
      exact hfin h1
    have h3 : ∑' R, G.treeLawVisitation Q.rows s R * G.rowEntropy Q.rows R ≤
        ENNReal.ofReal (Real.log 2) * (∑' R, G.treeLawVisitation Q.rows s R * C.meanHelperCount
            Q.rows R
          + ∑' R, G.treeLawVisitation Q.rows s R) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun R => ?_
      rw [← mul_add_one, mul_left_comm]
      exact mul_le_mul_right (C.rowEntropy_le_log_two_mul_meanHelperCount_add_one Q R) _
    rw [htop, top_le_iff] at h3
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨h2, hv⟩) h3
  · intro hH
    obtain ⟨C, hC⟩ := exists_prefixCode_meanCodeLength_le Q
    refine ⟨C, fun _ _ => γmin, fun _ => γmin, fun _ _ => ⟨le_rfl, hle⟩,
      fun _ => ⟨le_rfl, hle⟩, ?_⟩
    rw [C.binaryFormExpectedCharge_eq Q γ _ _ hs]
    have hL : ∑' R, G.treeLawVisitation Q.rows s R * C.meanCodeLength Q.rows R ≠ ⊤ := fun htop => by
      have hle' : ENNReal.ofReal (Real.log 2) *
          ∑' R, G.treeLawVisitation Q.rows s R * C.meanCodeLength Q.rows R ≤
          ∑' R, G.treeLawVisitation Q.rows s R * G.rowEntropy Q.rows R +
            2 * ENNReal.ofReal (Real.log 2) * ∑' R, G.treeLawVisitation Q.rows s R := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun R => ?_
        rw [mul_left_comm, mul_comm (2 * ENNReal.ofReal (Real.log 2)) (G.treeLawVisitation Q.rows s
            R),
          ← mul_add]
        exact mul_le_mul_right (hC R) _
      rw [htop, ENNReal.mul_top hlog, top_le_iff] at hle'
      exact ENNReal.add_ne_top.2 ⟨hH, ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hv⟩ hle'
    have hM : ∑' R, G.treeLawVisitation Q.rows s R * C.meanHelperCount Q.rows R ≠ ⊤ :=
      ne_top_of_le_ne_top hL (ENNReal.tsum_le_tsum fun R =>
        mul_le_mul_right (C.meanHelperCount_le_meanCodeLength Q.rows R) _)
    have hB := ne_top_of_le_ne_top hsize (tsum_treeLawVisitation_mul_tsum_mul_refCount_le Q.rows s)
    rw [expectedCharge_eq_tsum_treeLawVisitation_mul] at hγ
    refine ne_top_of_le_ne_top (b := ∑' R, G.treeLawVisitation Q.rows s R * G.chargePerNode γ Q.rows
        R +
      γmin * 2 * ∑' R, G.treeLawVisitation Q.rows s R * C.meanHelperCount Q.rows R +
      γmin * ∑' R, G.treeLawVisitation Q.rows s R * ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞))
      (by finiteness) ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add,
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun R => ?_
    calc G.treeLawVisitation Q.rows s R *
          (C.meanPathCharge γ (fun _ _ => γmin) Q.rows R +
            ∑' p, Q.rows R p * C.combCharge (fun _ => γmin) R p)
        ≤ G.treeLawVisitation Q.rows s R * (G.chargePerNode γ Q.rows R +
            γmin * 2 * C.meanHelperCount Q.rows R +
              γmin * ∑' p, Q.rows R p * (G.refCount p : ℝ≥0∞)) := by
          exact mul_le_mul_right (C.meanPathCharge_add_tsum_mul_combCharge_le γ
            (fun _ _ => le_rfl) (fun _ => le_rfl) Q.rows R) _
      _ = _ := by ring

/-- **The reading with finitely many rules.** On finitely many rules, for visits of finite total,
the visit-weighted row entropy is finite iff every row visited from `s` (positive expected visits)
has finite entropy. -/
theorem tsum_treeLawVisitation_mul_rowEntropy_ne_top_iff [Finite V] (Q : ∀ R, G.Production R → ℝ≥0∞)
    {s : V} (hv : ∑' R, G.treeLawVisitation Q s R ≠ ⊤) :
    ∑' R, G.treeLawVisitation Q s R * G.rowEntropy Q R ≠ ⊤ ↔
      ∀ R, G.treeLawVisitation Q s R ≠ 0 → G.rowEntropy Q R ≠ ⊤ := by
  have := Fintype.ofFinite V
  have hvR : ∀ R, G.treeLawVisitation Q s R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top hv (ENNReal.le_tsum R)
  rw [tsum_fintype, ENNReal.sum_ne_top]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun R => ?_
  constructor
  · intro h hR hH
    exact h (by rw [hH, ENNReal.mul_top hR])
  · intro h
    by_cases hR : G.treeLawVisitation Q s R = 0
    · simp [hR]
    · exact ENNReal.mul_ne_top (hvR R) (h hR)

/-- **Binary forms of finite expected charge (finitely many rules).** At a law `Q` of finite
expected size and finite expected charge from `s` under `γ`, with `0 < γ_min ≤ γ_max`, on finitely
many rules, some binary form with helper charges in `[γ_min, γ_max]` carries the law at finite
expected charge iff every rule visited from `s` (positive expected visits) has a row of finite
entropy. -/
theorem exists_binaryFormExpectedCharge_ne_top_iff_of_finite [Finite V] (Q : G.ProperLaw)
    {s : V} (hsize : G.expectedSize Q.rows s ≠ ⊤) (γ : ∀ R, G.Production R → ℝ≥0)
    (hγ : G.expectedCharge γ Q.rows s ≠ ⊤) {γmin γmax : ℝ≥0} (hmin : 0 < γmin)
    (hle : γmin ≤ γmax) :
    (∃ (C : G.PrefixCode) (c : V → List Bool → ℝ≥0) (c' : (choiceTrie C).FactorRule → ℝ≥0),
        (∀ R w, γmin ≤ c R w ∧ c R w ≤ γmax) ∧ (∀ f, γmin ≤ c' f ∧ c' f ≤ γmax) ∧
        C.binaryFormExpectedCharge γ c c' Q.rows s ≠ ⊤) ↔
      ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → G.rowEntropy Q.rows R ≠ ⊤ := by
  have hv : ∑' R, G.treeLawVisitation Q.rows s R ≠ ⊤ := by
    rwa [expectedSize, potential_eq_tsum_treeLawVisitation_mul, tsum_congr fun R => by
      rw [Pi.one_apply, mul_one]] at hsize
  exact (exists_binaryFormExpectedCharge_ne_top_iff Q hsize γ hγ hmin hle).trans
    (tsum_treeLawVisitation_mul_rowEntropy_ne_top_iff Q.rows hv)

/-- **Rows of infinite entropy and binary forms, whole.** For a law `Q` on a countable skeleton: the
row part (`CountableSkeleton.choiceTrie_entropy_bound`: at most two productions per rule of a choice
trie; mean code length at least the binary entropy and at most one more than the mean helper count;
under a helper floor `γ_min` the mean path charge is at least `γ_min` times the mean helper count;
at infinite entropy the mean length, the helper count and, under a positive floor, the path charge
are infinite; Shannon codes and the visit-weighted row iff, both at a strictly positive law); at a
law finishing from `s`, the expected charge of the law carried onto the trie form, or onto the
binary form, of any prefix code is the visit-weighted mean path charge (plus the mean comb charge);
bounded charges give finite expected charge from finite expected size; and, at finite expected size
and finite expected charge, `0 < γ_min ≤ γ_max`, a binary form with helper charges in
`[γ_min, γ_max]` of finite expected charge exists iff `Σ_R Gr_Q(s, R)·H(Q(·|R)) < ∞`, which on
finitely many rules reads: every rule visited from `s` has a row of finite entropy. -/
theorem binaryForm_entropy_readings (Q : G.ProperLaw) :
    ((∀ (C : G.PrefixCode) r, Nat.card ((choiceTrie C).Production r) ≤ 2) ∧
      (∀ (C : G.PrefixCode) R,
        G.rowEntropy Q.rows R ≤ ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R ∧
          C.meanCodeLength Q.rows R ≤ C.meanHelperCount Q.rows R + 1) ∧
      (∀ (C : G.PrefixCode) (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
        (γmin : ℝ≥0), (∀ R w, γmin ≤ c R w) → ∀ R,
          (γmin : ℝ≥0∞) * C.meanHelperCount Q.rows R ≤ C.meanPathCharge γ c Q.rows R ∧
            G.chargePerNode γ Q.rows R ≤ C.meanPathCharge γ c Q.rows R) ∧
      (∀ (C : G.PrefixCode) (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
        (γmin : ℝ≥0), 0 < γmin → (∀ R w, γmin ≤ c R w) → ∀ R, G.rowEntropy Q.rows R = ⊤ →
          C.meanCodeLength Q.rows R = ⊤ ∧ C.meanHelperCount Q.rows R = ⊤ ∧
            C.meanPathCharge γ c Q.rows R = ⊤) ∧
      (IsPositiveLaw Q → ∃ C : G.PrefixCode, ∀ R,
        ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R ≤
            G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) ∧
          (G.rowEntropy Q.rows R ≠ ⊤ →
            ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R <
              G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2))) ∧
      (IsPositiveLaw Q → ∀ v : V → ℝ≥0∞, ∑' R, v R ≠ ⊤ →
        (∑' R, v R * G.rowEntropy Q.rows R ≠ ⊤ ↔
          ∃ C : G.PrefixCode, ∑' R, v R * C.meanCodeLength Q.rows R ≠ ⊤))) ∧
    (∀ (C : G.PrefixCode) (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0) {s : V},
      G.extinctionVector Q.rows s = 1 →
        C.trieFormExpectedCharge γ c Q.rows s =
          ∑' R, G.treeLawVisitation Q.rows s R * C.meanPathCharge γ c Q.rows R) ∧
    (∀ (C : G.PrefixCode) (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
      (c' : (choiceTrie C).FactorRule → ℝ≥0) {s : V}, G.extinctionVector Q.rows s = 1 →
        C.binaryFormExpectedCharge γ c c' Q.rows s =
          ∑' R, G.treeLawVisitation Q.rows s R *
            (C.meanPathCharge γ c Q.rows R + ∑' p, Q.rows R p * C.combCharge c' R p)) ∧
    (∀ (γ : ∀ R, G.Production R → ℝ≥0) {b : ℝ≥0}, (∀ R p, γ R p ≤ b) → ∀ s,
      G.expectedCharge γ Q.rows s ≤ b * G.expectedSize Q.rows s) ∧
    (∀ {s : V}, G.expectedSize Q.rows s ≠ ⊤ → ∀ γ : ∀ R, G.Production R → ℝ≥0,
      G.expectedCharge γ Q.rows s ≠ ⊤ → ∀ {γmin γmax : ℝ≥0}, 0 < γmin → γmin ≤ γmax →
        ((∃ (C : G.PrefixCode) (c : V → List Bool → ℝ≥0)
            (c' : (choiceTrie C).FactorRule → ℝ≥0),
            (∀ R w, γmin ≤ c R w ∧ c R w ≤ γmax) ∧ (∀ f, γmin ≤ c' f ∧ c' f ≤ γmax) ∧
            C.binaryFormExpectedCharge γ c c' Q.rows s ≠ ⊤) ↔
          ∑' R, G.treeLawVisitation Q.rows s R * G.rowEntropy Q.rows R ≠ ⊤) ∧
        (Finite V → ((∃ (C : G.PrefixCode) (c : V → List Bool → ℝ≥0)
            (c' : (choiceTrie C).FactorRule → ℝ≥0),
            (∀ R w, γmin ≤ c R w ∧ c R w ≤ γmax) ∧ (∀ f, γmin ≤ c' f ∧ c' f ≤ γmax) ∧
            C.binaryFormExpectedCharge γ c c' Q.rows s ≠ ⊤) ↔
          ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → G.rowEntropy Q.rows R ≠ ⊤))) :=
  ⟨choiceTrie_entropy_bound Q,
    fun C γ c _ hs => C.trieFormExpectedCharge_eq Q γ c hs,
    fun C γ c c' _ hs => C.binaryFormExpectedCharge_eq Q γ c c' hs,
    fun _ _ hb s => expectedCharge_le_mul_expectedSize Q hb s,
    fun hsize γ hγ _ _ hmin hle =>
      ⟨exists_binaryFormExpectedCharge_ne_top_iff Q hsize γ hγ hmin hle,
        fun _ => exists_binaryFormExpectedCharge_ne_top_iff_of_finite Q hsize γ hγ hmin hle⟩⟩

end CountableSkeleton

end PricedGrammars

end
