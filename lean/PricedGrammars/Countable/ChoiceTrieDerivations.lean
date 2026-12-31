/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Census
public import PricedGrammars.Countable.ChoiceTrieInlining
public import PricedGrammars.Countable.InliningDerivations
import PricedGrammars.Countable.Finishing

/-!
# The derivations and the law of a choice trie

Replacing the productions of every rule by a tree of binary choices, along a prefix code, leaves at
most two productions at every rule. The derivations from a rule and the derivations from its root in
the choice trie correspond one to one, each with the same probability at the rows the trie carries,
so the counting function, the powered sums and the discovery exponent are the same. The rows carried
from a strictly positive law are a strictly positive law of the trie; where every production is
terminal and the mean code length is finite, it has finite expected size at every rule of the trie.

## Main definitions

* `CountableSkeleton.PrefixCode.trieDerivationEquiv` — the bijection of the derivations from a rule
  with those from its root in the choice trie.
* `CountableSkeleton.PrefixCode.trieLaw` — the rows the trie carries from a strictly positive law,
  as a law.
* `CountableSkeleton.PrefixCode.remaining` — `Σ_p Q(p)·(|c(p)| − |w| + 1)` over the
  productions below the node `w`: the nodes still to visit there, weighted by the mass.

## Main results

* `CountableSkeleton.PrefixCode.derivMass_trieDerivationEquiv` — the bijection keeps the
  probability of every derivation.
* `CountableSkeleton.PrefixCode.countingFunction_choiceTrie`,
  `CountableSkeleton.PrefixCode.poweredSum_choiceTrie`,
  `CountableSkeleton.PrefixCode.discoveryExponent_choiceTrie` — so the counting function, the
  powered sums and the discovery exponent are kept, at every law on every countable skeleton.
* `CountableSkeleton.PrefixCode.expectedSize_trieLaw_ne_top` — on terminal productions a finite mean
  code length gives finite expected size at every rule of the trie.

## Modeling decisions

* **The law on the trie** is built from a strictly positive law, so that no node has mass zero.

## Scope

* The bijection is stated from the roots of the trie, the rules of the base skeleton.

## Tags

countable skeleton, choice trie, prefix code, counting function, powered sum, discovery exponent
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace PrefixCode

variable {V : Type*} {G : CountableSkeleton V} (C : G.PrefixCode)

/-! ### The derivations -/

/-- **The bijection of derivations** from a rule `s` with those from its root in the choice trie:
each production is replaced by the path of choices that spells its codeword. -/
def trieDerivationEquiv (s : V) : G.Derivation s ≃ (choiceTrie C).Derivation (C.root s) :=
  (C.trieInlineIso.derivationEquiv s).trans
    ((choiceTrie C).inlineOntoDerivationEquiv C.trieCore C.nonempty_trieBlock
      (C.trieInlineIso.ruleEquiv s)).symm

/-- **The bijection keeps the probability of every derivation**, at the rows the trie carries from
a law. -/
theorem derivMass_trieDerivationEquiv (Q : G.ProperLaw) {s : V} (τ : G.Derivation s) :
    (choiceTrie C).derivMass (C.trieRows Q.rows) (C.trieDerivationEquiv s τ) =
      G.derivMass Q.rows τ := by
  have hE : (choiceTrie C).inlineOntoDerivationEquiv C.trieCore C.nonempty_trieBlock
      (C.trieInlineIso.ruleEquiv s) (C.trieDerivationEquiv s τ) =
        C.trieInlineIso.mapDerivation τ := Equiv.apply_symm_apply _ _
  refine ((choiceTrie C).derivMass_inlineOntoDerivationEquiv C.trieCore C.nonempty_trieBlock
    (C.trieRows Q.rows) (R := C.trieInlineIso.ruleEquiv s) (C.trieDerivationEquiv s τ)).symm.trans
      ((congrArg _ hE).trans ?_)
  exact C.trieInlineIso.derivMass_mapDerivation
    (Q' := fun R blk => (choiceTrie C).blockLaw (C.trieRows Q.rows) C.trieCore R blk)
    (fun R p => C.blockLaw_trieBlockEquiv_of_properLaw Q R p) τ

/-- **The choice trie keeps the counting function**: at every law, the counting function from the
root of `s`, at the rows the trie carries, is the counting function from `s`. -/
theorem countingFunction_choiceTrie (Q : G.ProperLaw) (s : V) (x : ℝ) :
    (choiceTrie C).countingFunction (C.trieRows Q.rows) (C.root s) x =
      G.countingFunction Q.rows s x := by
  have hset : ProbabilityTheory.Occupancy.heavySet
      (fun τ : G.Derivation s => (G.derivMass Q.rows τ).toReal) x =
      C.trieDerivationEquiv s ⁻¹' ProbabilityTheory.Occupancy.heavySet
        (fun σ : (choiceTrie C).Derivation (C.root s) =>
          ((choiceTrie C).derivMass (C.trieRows Q.rows) σ).toReal) x := by
    ext τ
    simp only [ProbabilityTheory.Occupancy.mem_heavySet_iff, Set.mem_preimage,
      derivMass_trieDerivationEquiv]
  rw [countingFunction, countingFunction, ProbabilityTheory.Occupancy.nu,
    ProbabilityTheory.Occupancy.nu, hset,
    Set.ncard_preimage_of_injective_subset_range (C.trieDerivationEquiv s).injective (by simp)]

/-- **The choice trie keeps the powered sums**, at every order. -/
theorem poweredSum_choiceTrie (Q : G.ProperLaw) (β : ℝ) (s : V) :
    (choiceTrie C).poweredSum (C.trieRows Q.rows) β (C.root s) = G.poweredSum Q.rows β s := by
  rw [poweredSum, poweredSum, ← (C.trieDerivationEquiv s).tsum_eq]
  exact tsum_congr fun τ => by rw [derivMass_trieDerivationEquiv]

/-- **The choice trie keeps the discovery exponent.** -/
theorem discoveryExponent_choiceTrie (Q : G.ProperLaw) (s : V) :
    (choiceTrie C).discoveryExponent (C.trieRows Q.rows) (C.root s) =
      G.discoveryExponent Q.rows s := by
  simp only [discoveryExponent, poweredSum_choiceTrie]

/-! ### The law on the trie -/

open Classical in
/-- **A sum over the productions below a node splits over the productions of the node**: along the
next letter, and at the codeword that ends there. -/
theorem tsum_below_eq (r : C.TrieRule) (f : G.Production r.1 → ℝ≥0∞) :
    ∑' p, (if r.2.1 <+: C.code r.1 p then f p else 0) =
      (∑' b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p},
        ∑' p, if r.2.1 ++ [b.1] <+: C.code r.1 p then f p else 0) +
        ∑' p : {p : G.Production r.1 // C.code r.1 p = r.2.1}, f p.1 := by
  have h2 : ∑' p : {p : G.Production r.1 // C.code r.1 p = r.2.1}, f p.1 =
      ∑' p, if C.code r.1 p = r.2.1 then f p else 0 :=
    (tsum_subtype {p : G.Production r.1 | C.code r.1 p = r.2.1} f).trans
      (tsum_congr fun p => by simp [Set.indicator_apply])
  rw [h2, ENNReal.tsum_comm, ← ENNReal.tsum_add]
  refine tsum_congr fun p => ?_
  by_cases hw : r.2.1 <+: C.code r.1 p
  · rw [if_pos hw]
    rcases List.eq_or_exists_append_singleton_prefix hw with h | ⟨b, hb⟩
    · rw [if_pos h, ENNReal.tsum_eq_zero.mpr fun b => if_neg fun hb => ?_, zero_add]
      have := hb.length_le
      rw [h, List.length_append] at this
      simp at this
    · have hne : C.code r.1 p ≠ r.2.1 := fun h => by
        have := hb.length_le
        rw [h, List.length_append] at this
        simp at this
      rw [if_neg hne, add_zero, tsum_eq_single ⟨b, p, hb⟩ fun b' hb' => if_neg fun h => hb' ?_,
        if_pos hb]
      have h3 := (List.prefix_of_prefix_length_le h hb (by simp)).eq_of_length (by simp)
      have h4 := List.append_cancel_left h3
      exact Subtype.ext (List.singleton_injective h4)
  · have hne : C.code r.1 p ≠ r.2.1 := fun h => hw (by rw [h])
    rw [if_neg hw, if_neg hne, add_zero]
    exact (ENNReal.tsum_eq_zero.mpr fun b => if_neg fun h =>
      hw ((List.prefix_append _ _).trans h)).symm

/-- Every node lies on the way to a production. -/
theorem exists_prefix_code (r : C.TrieRule) : ∃ p, r.2.1 <+: C.code r.1 p := by
  obtain ⟨R, w, hw⟩ := r
  rcases hw with h | ⟨p, hp, -⟩
  · exact ⟨Classical.arbitrary _, by subst h; exact List.nil_prefix⟩
  · exact ⟨p, hp⟩

/-- Under a law the mass of the productions below a word is finite. -/
theorem prefixMass_ne_top (Q : G.ProperLaw) (R : V) (w : List Bool) :
    C.prefixMass Q.rows R w ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [C.prefixMass_nil, Q.tsum_rows]; exact ENNReal.one_ne_top)
    (C.prefixMass_anti Q.rows (List.nil_prefix (l := w)))

/-- Under a strictly positive law the mass of the productions below a word is not zero, where the
word is a prefix of a codeword. -/
theorem prefixMass_ne_zero {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) {R : V} {w : List Bool}
    (hw : ∃ p, w <+: C.code R p) : C.prefixMass Q.rows R w ≠ 0 := by
  obtain ⟨p, hp⟩ := hw
  exact ((hQ R p).trans_le (C.le_prefixMass Q.rows hp)).ne'

/-- **The rows the trie carries from a strictly positive law sum to one.** -/
theorem tsum_trieRows {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) (r : C.TrieRule) :
    ∑' q, C.trieRows Q.rows r q = 1 := by
  classical
  have h : ∑' q : C.TrieProduction r, C.trieRows Q.rows r q =
      C.prefixMass Q.rows r.1 r.2.1 / C.prefixMass Q.rows r.1 r.2.1 := by
    refine (Summable.tsum_sum (f := fun q : C.TrieProduction r => C.trieRows Q.rows r q)
      ENNReal.summable ENNReal.summable).trans ?_
    change (∑' b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p},
      C.prefixMass Q.rows r.1 (r.2.1 ++ [b.1]) / C.prefixMass Q.rows r.1 r.2.1) +
        ∑' p : {p : G.Production r.1 // C.code r.1 p = r.2.1},
          Q.rows r.1 p.1 / C.prefixMass Q.rows r.1 r.2.1 = _
    simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← add_mul]
    refine congrArg (· * (C.prefixMass Q.rows r.1 r.2.1)⁻¹) ?_
    exact (C.tsum_below_eq r (Q.rows r.1)).symm
  exact h.trans (ENNReal.div_self (C.prefixMass_ne_zero hQ (C.exists_prefix_code r))
    (C.prefixMass_ne_top Q _ _))

/-- **The law of the choice trie**: the rows it carries from a strictly positive law. -/
def trieLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) : (choiceTrie C).ProperLaw :=
  ⟨fun r => ⟨C.trieRows Q.rows r, ENNReal.summable.hasSum_iff.mpr (C.tsum_trieRows hQ r)⟩⟩

/-- The rows of the law of the choice trie of a strictly positive law are the rows the trie carries.
-/
theorem trieLaw_rows {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    (C.trieLaw hQ).rows = C.trieRows Q.rows := rfl

/-- The law of the choice trie of a strictly positive law is strictly positive. -/
theorem isPositiveLaw_trieLaw {Q : G.ProperLaw} (hQ : IsPositiveLaw Q) :
    IsPositiveLaw (C.trieLaw hQ) := by
  rintro r (b | p)
  · exact ENNReal.div_pos (C.prefixMass_ne_zero hQ b.2) (C.prefixMass_ne_top Q _ _)
  · exact ENNReal.div_pos (hQ r.1 p.1).ne' (C.prefixMass_ne_top Q _ _)

/-! ### Finite expected size on terminal productions -/

/-- At the unit charge a production without references is charged one. -/
theorem _root_.PricedGrammars.CountableSkeleton.prodCharge_unitCharge_of_mult_eq_zero {W : Type*}
    {K : CountableSkeleton W} {R : W} (p : K.Production R) (y : W → ℝ≥0∞) (h : K.mult R p = 0) :
    K.prodCharge K.unitCharge y p = 1 := by
  rw [prodCharge_eq_tsum, h]
  simp [unitCharge]

/-- At the unit charge a production with the one reference `S` is charged `1 + y_S`. -/
theorem _root_.PricedGrammars.CountableSkeleton.prodCharge_unitCharge_of_mult_eq_single {W : Type*}
    {K : CountableSkeleton W} {R S : W} (p : K.Production R) (y : W → ℝ≥0∞)
    (h : K.mult R p = Finsupp.single S 1) : K.prodCharge K.unitCharge y p = 1 + y S := by
  rw [prodCharge_eq_tsum, h, tsum_eq_single S fun T hT => by rw [Finsupp.single_eq_of_ne hT]; simp]
  simp [unitCharge]

open Classical in
/-- What the productions below a node still cost: `Σ_p Q(p)·(|c(p)| − |w| + 1)` over the productions
`p` with `w ≤ c(p)`. -/
def remaining (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) (w : List Bool) : ℝ≥0∞ :=
  ∑' p, if w <+: C.code R p then Q R p * (((C.code R p).length - w.length + 1 : ℕ) : ℝ≥0∞) else 0

/-- Under a law, what the productions below a word still cost is finite where the mean code length
of the rule is. -/
theorem remaining_ne_top (Q : G.ProperLaw) {R : V} (hR : C.meanCodeLength Q.rows R ≠ ⊤)
    (w : List Bool) : C.remaining Q.rows R w ≠ ⊤ := by
  classical
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hR, ENNReal.one_ne_top⟩)
    (b := C.meanCodeLength Q.rows R + 1) ?_
  rw [meanCodeLength, ← Q.tsum_rows R, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  split_ifs
  · calc Q.rows R p * (((C.code R p).length - w.length + 1 : ℕ) : ℝ≥0∞)
        ≤ Q.rows R p * (((C.code R p).length + 1 : ℕ) : ℝ≥0∞) := by
          gcongr
          exact Nat.sub_le _ _
      _ = _ := by push_cast; rw [mul_add, mul_one]
  · exact zero_le

/-- **On terminal productions the expected size of the trie is finite where the mean code length
is**: if no production of `G` has a reference and every rule has a finite mean code length, the law
of the choice trie of a strictly positive law has finite expected size at every rule. -/
theorem expectedSize_trieLaw_ne_top {Q : G.ProperLaw} (hQ : IsPositiveLaw Q)
    (hG : ∀ R (p : G.Production R), G.mult R p = 0)
    (hlen : ∀ R, C.meanCodeLength Q.rows R ≠ ⊤) (r : C.TrieRule) :
    (choiceTrie C).expectedSize (C.trieLaw hQ).rows r ≠ ⊤ := by
  classical
  set M : C.TrieRule → ℝ≥0∞ := fun r => C.prefixMass Q.rows r.1 r.2.1 with hM
  have hM0 : ∀ r, M r ≠ 0 := fun r => C.prefixMass_ne_zero hQ (C.exists_prefix_code r)
  have hMt : ∀ r, M r ≠ ⊤ := fun r => C.prefixMass_ne_top Q _ _
  set y : C.TrieRule → ℝ≥0∞ := fun r => C.remaining Q.rows r.1 r.2.1 / M r with hy
  suffices h : (choiceTrie C).expectedCharge (choiceTrie C).unitCharge (C.trieLaw hQ).rows ≤ y by
    rw [← expectedCharge_unitCharge]
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top (C.remaining_ne_top Q (hlen r.1) _) (hM0 r)) (h r)
  refine expectedCharge_le_of_le fun r => ?_
  rw [chargePerNode_add_meanMatrix_smul_apply]
  have hsplit : y r = (∑' b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p},
      (∑' p, if r.2.1 ++ [b.1] <+: C.code r.1 p then
        Q.rows r.1 p * (((C.code r.1 p).length - r.2.1.length + 1 : ℕ) : ℝ≥0∞) else 0) * (M r)⁻¹) +
      ∑' p : {p : G.Production r.1 // C.code r.1 p = r.2.1},
        Q.rows r.1 p.1 * (((C.code r.1 p.1).length - r.2.1.length + 1 : ℕ) : ℝ≥0∞) *
          (M r)⁻¹ := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← add_mul, ← C.tsum_below_eq r]
    rfl
  rw [hsplit]
  refine (ENNReal.summable.tsum_sum (f := fun q : C.TrieProduction r =>
    C.trieRows Q.rows r q * (choiceTrie C).prodCharge (choiceTrie C).unitCharge y (R := r) q)
    ENNReal.summable).trans_le (add_le_add (ENNReal.tsum_le_tsum fun b => ?_)
      (ENNReal.tsum_le_tsum fun p => ?_))
  · -- a binary choice: the next node, or a codeword that ends there
    change C.prefixMass Q.rows r.1 (r.2.1 ++ [b.1]) / M r * _ ≤ _
    rw [div_eq_mul_inv, mul_right_comm]
    refine mul_le_mul' ?_ le_rfl
    have hlow : C.prefixMass Q.rows r.1 (r.2.1 ++ [b.1]) +
        C.remaining Q.rows r.1 (r.2.1 ++ [b.1]) =
        ∑' p, if r.2.1 ++ [b.1] <+: C.code r.1 p then
          Q.rows r.1 p * (((C.code r.1 p).length - r.2.1.length + 1 : ℕ) : ℝ≥0∞) else 0 := by
      rw [prefixMass, remaining, ← ENNReal.tsum_add]
      refine tsum_congr fun p => ?_
      split_ifs with hp
      · have hl := hp.length_le
        rw [List.length_append, List.length_singleton] at hl
        rw [List.length_append, List.length_singleton,
          show (C.code r.1 p).length - r.2.1.length + 1 =
            ((C.code r.1 p).length - (r.2.1.length + 1) + 1) + 1 by omega]
        push_cast
        ring
      · simp
    rw [← hlow]
    by_cases h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1]
    · obtain ⟨p, hp⟩ := h
      have hm : (choiceTrie C).mult r (Sum.inl b) = 0 := by
        rw [C.choiceTrie_mult, C.trieMult_inl_of_code_eq r b hp, hG]
        exact Finsupp.mapDomain_zero
      refine (mul_le_mul' le_rfl (prodCharge_unitCharge_of_mult_eq_zero _ y hm).le).trans ?_
      rw [mul_one]
      exact le_self_add
    · set r' : C.TrieRule := ⟨r.1, r.2.1 ++ [b.1], C.isNode_append b.2 h⟩ with hr'
      have hm : (choiceTrie C).mult r (Sum.inl b) = Finsupp.single r' 1 := by
        rw [C.choiceTrie_mult, C.trieMult_inl_of_not r b h]
      refine (mul_le_mul' le_rfl (prodCharge_unitCharge_of_mult_eq_single _ y hm).le).trans ?_
      rw [mul_add, mul_one]
      refine add_le_add le_rfl (le_of_eq ?_)
      exact ENNReal.mul_div_cancel (hM0 r') (hMt r')
  · -- the codeword `[]`
    have hm : (choiceTrie C).mult r (Sum.inr p) = 0 := by
      rw [C.choiceTrie_mult]
      change (G.mult r.1 p.1).mapDomain C.root = 0
      rw [hG]
      exact Finsupp.mapDomain_zero
    refine (mul_le_mul' le_rfl (prodCharge_unitCharge_of_mult_eq_zero _ y hm).le).trans ?_
    rw [mul_one]
    change Q.rows r.1 p.1 / M r ≤ _
    rw [div_eq_mul_inv]
    refine mul_le_mul' (le_mul_of_one_le_right zero_le ?_) le_rfl
    exact_mod_cast Nat.le_add_left 1 _

end PrefixCode

end CountableSkeleton

end PricedGrammars

end

end
