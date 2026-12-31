/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.InformationTheory.CountableKraft
public import PricedGrammars.Countable.RowEntropy

/-!
# The choice trie of a rule: binary forms and entropy

GROUP taken to the limit along a rule need not follow an enumeration: any binary prefix code on the
rule's productions gives a *choice trie*. Its rules are the pairs `(R, w)` with `w` the root `[]` or
a proper prefix of a codeword; at `(R, w)` the binary choice `b` passes to the helper rule
`(R, w ++ [b])`, or, when `w ++ [b]` is the codeword of `p`, carries `p`'s references. A visit of
`R` that derives `p` makes `|c(p)|` binary choices and passes `|c(p)| − 1` helper rules, so under a
law the expected number of choices per visit is the mean code length `Σ_p Q(p|R)|c(p)|`. By Kraft's
inequality and Gibbs's, that is at least the row's binary entropy for every prefix code; Shannon's
code is at most entropy plus one. So a row of infinite entropy has infinitely many helper rules per
visit in every binary form, and, under a positive floor on the helper charges, infinite expected
charge.

## Main definitions

* `CountableSkeleton.PrefixCode` — a binary prefix code on the productions of every rule.
* `CountableSkeleton.choiceTrie` — the choice trie along it; `PrefixCode.trieCharge` its charge
  (production charges kept, a helper charge `c R w` on each pass to a helper rule).
* `PrefixCode.pathNode`, `PrefixCode.pathChoice`, `PrefixCode.pathCharge` — the path to a
  production and its charge.
* `PrefixCode.meanCodeLength`, `PrefixCode.meanHelperCount`, `PrefixCode.meanPathCharge` — the
  expected choices, helper rules and charge per visit of a rule under a row function.

## Main results

* `CountableSkeleton.PrefixCode.natCard_production_choiceTrie_le_two` — at most two productions per
  rule; `PrefixCode.mult_pathChoice`, `PrefixCode.sum_trieCharge_pathChoice` — the path to `p` and
  its charge.
* `PrefixCode.rowEntropy_le_log_two_mul_meanCodeLength` — every prefix code, every law:
  `H(Q(·|R)) ≤ ln 2 · Σ_p Q(p|R)|c(p)|`; `PrefixCode.meanHelperCount_eq_top_of_rowEntropy_eq_top`,
  `PrefixCode.meanPathCharge_eq_top_of_rowEntropy_eq_top` (helper floor `γ_min > 0`) at infinite
  entropy.
* `CountableSkeleton.exists_prefixCode_shannon` — a strictly positive law: a prefix code with
  `ln 2 · Σ_p Q(p|R)|c(p)| ≤ H + ln 2`, strict where `H < ∞`.
* `CountableSkeleton.tsum_mul_rowEntropy_ne_top_iff` — strictly positive law, weights of finite
  total: finite weighted entropy iff a prefix code of finite weighted mean length.
* `CountableSkeleton.choiceTrie_entropy_bound` — the statements above in one.

## Modeling decisions

* A codeword is a `List Bool`; a prefix code is an injective map per row with prefix-free image
  (`InformationTheory.IsPrefixFree`). The node `(R, [])` is `R`: helper rules are the nonempty
  proper prefixes, so a codeword of length `ℓ` costs `ℓ` choices and `ℓ − 1` helper rules.
* The helper charges are a parameter `c : V → List Bool → ℝ≥0`; the production charges are kept.
* The expected counts and charge per visit are the row sums over the productions of the path
  counts and path charges, weighted by the row; the path lemmas tie them to the trie's rules and
  charges. Entropy is `CountableSkeleton.rowEntropy` (natural logarithm): `H/ln 2` is the binary
  entropy.
* The enumeration chain `CountableSkeleton.choiceChain` is, rule for rule, the choice trie of the
  unary code `p_k ↦ 1^k 0` (on a rule with finitely many productions the last helper has the one
  choice `0`): the isomorphism is `CountableSkeleton.ProductionEnumeration.chainTrieIso`, which
  carries the rows and the charges.

## Scope

* The law carried onto the trie (the rows `M(w ++ [b])/M(w)` of the prefix masses) and the
  identification of the mean counts with expected visits of the trie's helper rules under that law
  are not proved here; nor is the expected charge of the whole binary form of a skeleton, of which
  the visit-weighted statement is the row part.
* Shannon codes are stated for strictly positive laws; a law with zero entries is coded on its
  support (`CountableSkeleton.ProperLaw.supportLaw_readings`).

## Tags

countable skeleton, binary form, choice trie, prefix code, Kraft inequality, Shannon code, entropy
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **A prefix code on the productions of every rule**: an injective map of the productions of each
rule into binary words whose image is prefix-free. It is the data of a choice trie. -/
structure PrefixCode where
  /-- The codeword of each production. -/
  code : ∀ R, G.Production R → List Bool
  /-- Distinct productions of a rule get distinct codewords. -/
  injective : ∀ R, Function.Injective (code R)
  /-- No codeword of a row is a prefix of another. -/
  isPrefixFree : ∀ R, InformationTheory.IsPrefixFree (Set.range (code R))

variable {G}

namespace PrefixCode

variable (C : G.PrefixCode)

/-- A word is a **node** of the trie of `R` when it is the root `[]` or a proper prefix of a
codeword of `R`. -/
def IsNode (R : V) (w : List Bool) : Prop := w = [] ∨ ∃ p, w <+: C.code R p ∧ w ≠ C.code R p

/-- **The rules of the choice trie**: the pairs `(R, w)` with `w` a node of `R`'s trie; `(R, [])`
stands for `R`, every other pair is a helper rule. -/
abbrev TrieRule : Type _ := Σ R : V, {w : List Bool // C.IsNode R w}

/-- The rule `(R, [])` of the choice trie, standing for `R`. -/
def root (R : V) : C.TrieRule := ⟨R, [], Or.inl rfl⟩

/-- **The productions of a trie rule** `(R, w)`: a binary choice `b` leading towards a codeword
(`w ++ [b]` a prefix of one), or, when `w` is itself a codeword (a row of one production coded by
`[]`), that production. -/
abbrev TrieProduction (r : C.TrieRule) : Type _ :=
  {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p} ⊕ {p : G.Production r.1 // C.code r.1 p = r.2.1}

/-- A prefix of `l` is `l` itself or extends by one letter within `l`. -/
theorem _root_.List.eq_or_exists_append_singleton_prefix {α : Type*} {w l : List α} (h : w <+: l) :
    l = w ∨ ∃ b, w ++ [b] <+: l := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => exact Or.inl (List.append_nil w)
  | cons b t => exact Or.inr ⟨b, t, by simp⟩

theorem isNode_append {R : V} {w : List Bool} {b : Bool} (h : ∃ p, w ++ [b] <+: C.code R p)
    (hne : ¬ ∃ p, C.code R p = w ++ [b]) : C.IsNode R (w ++ [b]) := by
  obtain ⟨p, hp⟩ := h
  exact Or.inr ⟨p, hp, fun h' => hne ⟨p, h'.symm⟩⟩

/-- Every trie rule has a production. -/
theorem nonempty_trieProduction (r : C.TrieRule) : Nonempty (C.TrieProduction r) := by
  obtain ⟨R, w, hw⟩ := r
  have key : ∀ p, w <+: C.code R p → Nonempty (C.TrieProduction ⟨R, w, hw⟩) := fun p hp => by
    rcases List.eq_or_exists_append_singleton_prefix hp with h | ⟨b, hb⟩
    · exact ⟨Sum.inr ⟨p, h⟩⟩
    · exact ⟨Sum.inl ⟨b, p, hb⟩⟩
  obtain ⟨p, hp⟩ : ∃ p, w <+: C.code R p := by
    rcases hw with h | ⟨p, hp, -⟩
    · exact ⟨Classical.arbitrary _, h ▸ List.nil_prefix⟩
    · exact ⟨p, hp⟩
  exact key p hp

/-- **The reference multisets of the choice trie**: a choice that completes the codeword of `p`
carries `p`'s references, read at the roots `(S, [])`; a choice that stops short passes to the
helper rule `(R, w ++ [b])`; a codeword-root carries its production's references. -/
def trieMult (r : C.TrieRule) (q : C.TrieProduction r) : C.TrieRule →₀ ℕ := by
  classical
  exact match q with
  | Sum.inl b =>
      if h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] then (G.mult r.1 h.choose).mapDomain C.root
      else Finsupp.single ⟨r.1, r.2.1 ++ [b.1], C.isNode_append b.2 h⟩ 1
  | Sum.inr p => (G.mult r.1 p.1).mapDomain C.root

end PrefixCode

/-- **The choice trie** of a countable skeleton along a prefix code: GROUP taken along the trie of
every rule's codewords, each original production reached from its rule by the binary choices
spelling its codeword. -/
def choiceTrie (C : G.PrefixCode) : CountableSkeleton C.TrieRule where
  Production := C.TrieProduction
  countable _ := inferInstance
  nonempty := C.nonempty_trieProduction
  mult := C.trieMult

namespace PrefixCode

variable (C : G.PrefixCode)

theorem choiceTrie_mult (r : C.TrieRule) (q : C.TrieProduction r) :
    (choiceTrie C).mult r q = C.trieMult r q := rfl

theorem code_eq_of_prefix {R : V} {p p' : G.Production R} (h : C.code R p' <+: C.code R p) :
    p' = p :=
  C.injective R (C.isPrefixFree R ⟨p', rfl⟩ ⟨p, rfl⟩ h)

/-- **The choice trie has at most two productions per rule.** -/
theorem natCard_production_choiceTrie_le_two (r : C.TrieRule) :
    Nat.card ((choiceTrie C).Production r) ≤ 2 := by
  classical
  let f : C.TrieProduction r → Bool := fun q => match q with
    | Sum.inl b => b.1
    | Sum.inr _ => false
  have hinj : Function.Injective f := by
    have hmix : ∀ (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
        (p : {p : G.Production r.1 // C.code r.1 p = r.2.1}), False := by
      rintro ⟨b, p', hb⟩ ⟨p, hp⟩
      have h1 : C.code r.1 p <+: C.code r.1 p' :=
        hp ▸ (List.prefix_append _ _).trans hb
      have h2 := C.code_eq_of_prefix h1
      subst h2
      have := hb.length_le
      rw [List.length_append, hp] at this
      simp at this
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hmix a b).elim
    · exact (hmix b a).elim
    · exact congrArg Sum.inr (Subtype.ext (C.injective _ (a.2.trans b.2.symm)))
  exact (Nat.card_le_card_of_injective f hinj).trans (by simp)

/-! ### The path to a production -/

/-- Every proper prefix of a codeword is a node. -/
theorem isNode_take (R : V) (p : G.Production R) {k : ℕ} (hk : k < (C.code R p).length) :
    C.IsNode R ((C.code R p).take k) :=
  Or.inr ⟨p, List.take_prefix _ _, fun h => by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega⟩

/-- The rule of the choice trie at depth `k` on the way to `p`: the prefix of length `k` of the
codeword of `p` (the root at `k = 0`). -/
def pathNode (R : V) (p : G.Production R) (k : ℕ) (hk : k < (C.code R p).length) :
    C.TrieRule :=
  ⟨R, (C.code R p).take k, C.isNode_take R p hk⟩

theorem take_append_getElem_prefix (R : V) (p : G.Production R) {k : ℕ}
    (hk : k < (C.code R p).length) :
    (C.code R p).take k ++ [(C.code R p)[k]] <+: C.code R p := by
  rw [List.take_concat_get']
  exact List.take_prefix _ _

/-- The binary choice at depth `k` on the way to `p`: the `k`-th letter of its codeword. -/
def pathChoice (R : V) (p : G.Production R) (k : ℕ) (hk : k < (C.code R p).length) :
    (choiceTrie C).Production (C.pathNode R p k hk) :=
  Sum.inl ⟨(C.code R p)[k], p, C.take_append_getElem_prefix R p hk⟩

theorem trieMult_inl_of_not (r : C.TrieRule) (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p})
    (h : ¬ ∃ p, C.code r.1 p = r.2.1 ++ [b.1]) :
    C.trieMult r (Sum.inl b) = Finsupp.single ⟨r.1, r.2.1 ++ [b.1], C.isNode_append b.2 h⟩ 1 := by
  unfold trieMult
  exact dif_neg h

theorem trieMult_inl_of_code_eq (r : C.TrieRule)
    (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) {p : G.Production r.1}
    (hp : C.code r.1 p = r.2.1 ++ [b.1]) :
    C.trieMult r (Sum.inl b) = (G.mult r.1 p).mapDomain C.root := by
  have h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] := ⟨p, hp⟩
  unfold trieMult
  exact (dif_pos h).trans (by rw [C.injective _ (h.choose_spec.trans hp.symm)])

/-- **The path to a production**: at depth `k < |c(p)|` on the way to `p`, the choice of the `k`-th
letter passes to the next node, or, at the last letter, carries `p`'s references. So the path to `p`
makes `|c(p)|` binary choices and passes `|c(p)| − 1` helper rules. -/
theorem mult_pathChoice (R : V) (p : G.Production R) (k : ℕ) (hk : k < (C.code R p).length) :
    (choiceTrie C).mult (C.pathNode R p k hk) (C.pathChoice R p k hk) =
      if h : k + 1 < (C.code R p).length then Finsupp.single (C.pathNode R p (k + 1) h) 1
      else (G.mult R p).mapDomain C.root := by
  have htake : (C.code R p).take k ++ [(C.code R p)[k]] = (C.code R p).take (k + 1) :=
    List.take_concat_get' _ _ _
  by_cases h2 : k + 1 < (C.code R p).length
  · rw [dif_pos h2]
    have h1 : ¬ ∃ p', C.code R p' = (C.code R p).take k ++ [(C.code R p)[k]] := by
      rintro ⟨p', hp'⟩
      have hpre : C.code R p' <+: C.code R p := by rw [hp', htake]; exact List.take_prefix _ _
      have := C.code_eq_of_prefix hpre
      subst this
      have hl := congrArg List.length hp'
      rw [htake, List.length_take] at hl
      omega
    refine (C.trieMult_inl_of_not (C.pathNode R p k hk)
      ⟨(C.code R p)[k], p, C.take_append_getElem_prefix R p hk⟩ h1).trans ?_
    congr 1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext htake))
  · rw [dif_neg h2]
    have hp : C.code R p = (C.code R p).take k ++ [(C.code R p)[k]] := by
      rw [htake, List.take_of_length_le (by omega)]
    exact C.trieMult_inl_of_code_eq (C.pathNode R p k hk)
      ⟨(C.code R p)[k], p, C.take_append_getElem_prefix R p hk⟩ hp


/-! ### Charges on the choice trie -/

/-- **The charge on the choice trie**: a choice completing the codeword of `p` carries `γ(p)`; a
choice passing to the helper rule `(R, v)` carries the helper charge `c R v`. -/
def trieCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0) :
    ∀ r, (choiceTrie C).Production r → ℝ≥0 := by
  classical
  exact fun r q => match q with
  | Sum.inl b =>
      if h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] then γ r.1 h.choose else c r.1 (r.2.1 ++ [b.1])
  | Sum.inr p => γ r.1 p.1

theorem trieCharge_inl_of_code_eq (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (r : C.TrieRule) (b : {b : Bool // ∃ p, r.2.1 ++ [b] <+: C.code r.1 p}) {p : G.Production r.1}
    (hp : C.code r.1 p = r.2.1 ++ [b.1]) : C.trieCharge γ c r (Sum.inl b) = γ r.1 p := by
  have h : ∃ p, C.code r.1 p = r.2.1 ++ [b.1] := ⟨p, hp⟩
  unfold trieCharge
  exact (dif_pos h).trans (by rw [C.injective _ (h.choose_spec.trans hp.symm)])

/-- The charge of the `k`-th choice on the way to `p`. -/
theorem trieCharge_pathChoice (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (R : V) (p : G.Production R) (k : ℕ) (hk : k < (C.code R p).length) :
    C.trieCharge γ c (C.pathNode R p k hk) (C.pathChoice R p k hk) =
      if k + 1 < (C.code R p).length then c R ((C.code R p).take (k + 1)) else γ R p := by
  have htake : (C.code R p).take k ++ [(C.code R p)[k]] = (C.code R p).take (k + 1) :=
    List.take_concat_get' _ _ _
  by_cases h2 : k + 1 < (C.code R p).length
  · rw [if_pos h2]
    have h1 : ¬ ∃ p', C.code R p' = (C.code R p).take k ++ [(C.code R p)[k]] := by
      rintro ⟨p', hp'⟩
      have hpre : C.code R p' <+: C.code R p := by rw [hp', htake]; exact List.take_prefix _ _
      have := C.code_eq_of_prefix hpre
      subst this
      have hl := congrArg List.length hp'
      rw [htake, List.length_take] at hl
      omega
    unfold trieCharge
    exact (dif_neg h1).trans (by rw [← htake]; rfl)
  · rw [if_neg h2]
    have hp : C.code R p = (C.code R p).take k ++ [(C.code R p)[k]] := by
      rw [htake, List.take_of_length_le (by omega)]
    exact C.trieCharge_inl_of_code_eq γ c (C.pathNode R p k hk)
      ⟨(C.code R p)[k], p, C.take_append_getElem_prefix R p hk⟩ hp

/-- **The charge along the path to a production**: the production's own charge and the helper
charges `c R w` of the helper rules `w` it passes, the nonempty proper prefixes of its codeword. -/
def pathCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0) (R : V)
    (p : G.Production R) : ℝ≥0 :=
  γ R p + ∑ k ∈ Finset.Ico 1 (C.code R p).length, c R ((C.code R p).take k)

/-- **The charge along the path** to `p` (a nonempty codeword) is `γ(p)` plus the helper charges of
the helper rules passed. -/
theorem sum_trieCharge_pathChoice (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (R : V) (p : G.Production R) (hne : C.code R p ≠ []) :
    ∑ k : Fin (C.code R p).length, C.trieCharge γ c _ (C.pathChoice R p k k.2) =
      C.pathCharge γ c R p := by
  obtain ⟨m, hm⟩ : ∃ m, (C.code R p).length = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by simpa using hne)
  simp_rw [trieCharge_pathChoice]
  rw [pathCharge, add_comm, Fin.sum_univ_eq_sum_range (fun k => if k + 1 < (C.code R p).length
    then c R ((C.code R p).take (k + 1)) else γ R p), hm, Finset.sum_range_succ,
    if_neg (lt_irrefl _),
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [if_pos (by simpa using hk), add_comm]


/-! ### Mean counts and charges per visit -/

/-- **The mean code length** `Σ_p Q(p|R)·|c(p)|`: under a law, the expected number of binary choices
per visit of `R` in its choice trie. -/
def meanCodeLength (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, Q R p * (C.code R p).length

/-- **The mean helper count** `Σ_p Q(p|R)·(|c(p)| − 1)`: under a law, the expected number of helper
rules passed per visit of `R`. -/
def meanHelperCount (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, Q R p * ((C.code R p).length - 1 : ℕ)

/-- **The mean path charge** `Σ_p Q(p|R)·(γ(p) + Σ helper charges on the path)`: under a law, the
expected charge per visit of `R` carried by its choice trie. -/
def meanPathCharge (γ : ∀ R, G.Production R → ℝ≥0) (c : V → List Bool → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) : ℝ≥0∞ :=
  ∑' p, Q R p * C.pathCharge γ c R p

/-- **Kraft–McMillan and Gibbs: the mean code length is at least the binary entropy.** For every
prefix code and every law, `H(Q(·|R)) ≤ ln 2 · Σ_p Q(p|R)|c(p)|`. -/
theorem rowEntropy_le_log_two_mul_meanCodeLength (Q : G.ProperLaw) (R : V) :
    G.rowEntropy Q.rows R ≤ ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R := by
  have h := InformationTheory.IsPrefixFree.tsum_negMulLog_le_log_mul_tsum_length (α := Bool)
    (C.injective R) (C.isPrefixFree R) (Q.rows R) (Q.tsum_rows R)
  rw [Fintype.card_bool] at h
  exact h

/-- Under a law the mean code length exceeds the mean helper count by at most one. -/
theorem meanCodeLength_le_meanHelperCount_add_one (Q : G.ProperLaw) (R : V) :
    C.meanCodeLength Q.rows R ≤ C.meanHelperCount Q.rows R + 1 := by
  rw [meanCodeLength, meanHelperCount, ← Q.tsum_rows R, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [← mul_add_one]
  gcongr
  exact_mod_cast (by omega : (C.code R p).length ≤ (C.code R p).length - 1 + 1)

/-- The mean helper count is at most the mean code length. -/
theorem meanHelperCount_le_meanCodeLength (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    C.meanHelperCount Q R ≤ C.meanCodeLength Q R :=
  ENNReal.tsum_le_tsum fun p => by gcongr; exact_mod_cast Nat.sub_le _ _

/-- **Under a law the helper rules per visit are at least the binary entropy less one**:
`H(Q(·|R)) ≤ ln 2 · (Σ_p Q(p|R)(|c(p)| − 1) + 1)`. -/
theorem rowEntropy_le_log_two_mul_meanHelperCount_add_one (Q : G.ProperLaw) (R : V) :
    G.rowEntropy Q.rows R ≤ ENNReal.ofReal (Real.log 2) * (C.meanHelperCount Q.rows R + 1) :=
  (C.rowEntropy_le_log_two_mul_meanCodeLength Q R).trans
    (mul_le_mul_right (C.meanCodeLength_le_meanHelperCount_add_one Q R) _)

/-- At a row of a law with infinite entropy every prefix code has infinite mean length. -/
theorem meanCodeLength_eq_top_of_rowEntropy_eq_top (Q : G.ProperLaw) {R : V}
    (h : G.rowEntropy Q.rows R = ⊤) : C.meanCodeLength Q.rows R = ⊤ := by
  have := C.rowEntropy_le_log_two_mul_meanCodeLength Q R
  rw [h, top_le_iff] at this
  by_contra hne
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne this

/-- **At a row of a law with infinite entropy every choice trie passes infinitely many helper rules
per visit**, in expectation. -/
theorem meanHelperCount_eq_top_of_rowEntropy_eq_top (Q : G.ProperLaw) {R : V}
    (h : G.rowEntropy Q.rows R = ⊤) : C.meanHelperCount Q.rows R = ⊤ := by
  have := C.rowEntropy_le_log_two_mul_meanHelperCount_add_one Q R
  rw [h, top_le_iff] at this
  by_contra hne
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩) this

/-- The trie keeps the production charges: the charge per node is at most the mean path charge. -/
theorem chargePerNode_le_meanPathCharge (γ : ∀ R, G.Production R → ℝ≥0)
    (c : V → List Bool → ℝ≥0) (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    G.chargePerNode γ Q R ≤ C.meanPathCharge γ c Q R :=
  ENNReal.tsum_le_tsum fun p => by
    gcongr
    exact_mod_cast le_self_add

/-- **Under a floor `γ_min` on the helper charges**, the mean path charge is at least `γ_min` times
the mean helper count. -/
theorem mul_meanHelperCount_le_meanPathCharge (γ : ∀ R, G.Production R → ℝ≥0)
    {c : V → List Bool → ℝ≥0} {γmin : ℝ≥0} (hc : ∀ R w, γmin ≤ c R w)
    (Q : ∀ R, G.Production R → ℝ≥0∞) (R : V) :
    (γmin : ℝ≥0∞) * C.meanHelperCount Q R ≤ C.meanPathCharge γ c Q R := by
  rw [meanHelperCount, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [mul_left_comm]
  gcongr
  have : (γmin : ℝ≥0) * ((C.code R p).length - 1 : ℕ) ≤ C.pathCharge γ c R p := by
    calc (γmin : ℝ≥0) * ((C.code R p).length - 1 : ℕ)
        = ∑ _k ∈ Finset.Ico 1 (C.code R p).length, γmin := by simp [mul_comm]
      _ ≤ ∑ k ∈ Finset.Ico 1 (C.code R p).length, c R ((C.code R p).take k) :=
          Finset.sum_le_sum fun k _ => hc R _
      _ ≤ _ := le_add_self
  exact_mod_cast this

/-- **A row of infinite entropy has no choice trie of finite expected charge** under a positive
floor on the helper charges. -/
theorem meanPathCharge_eq_top_of_rowEntropy_eq_top (γ : ∀ R, G.Production R → ℝ≥0)
    {c : V → List Bool → ℝ≥0} {γmin : ℝ≥0} (hγmin : 0 < γmin) (hc : ∀ R w, γmin ≤ c R w)
    (Q : G.ProperLaw) {R : V} (h : G.rowEntropy Q.rows R = ⊤) :
    C.meanPathCharge γ c Q.rows R = ⊤ := by
  have := C.mul_meanHelperCount_le_meanPathCharge γ hc Q.rows R
  rw [C.meanHelperCount_eq_top_of_rowEntropy_eq_top Q h,
    ENNReal.mul_top (by exact_mod_cast hγmin.ne')] at this
  exact top_unique this

end PrefixCode

/-- **Shannon codes.** A strictly positive law has a prefix code on the productions of every rule
whose mean length is at most the binary entropy plus one:
`ln 2 · Σ_p Q(p|R)|c(p)| ≤ H(Q(·|R)) + ln 2`, strictly where the entropy is finite. -/
theorem exists_prefixCode_shannon (Q : G.ProperLaw) (hQ : IsPositiveLaw Q) :
    ∃ C : G.PrefixCode, ∀ R,
      ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R ≤
          G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) ∧
        (G.rowEntropy Q.rows R ≠ ⊤ →
          ENNReal.ofReal (Real.log 2) * C.meanCodeLength Q.rows R <
            G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2)) := by
  have h : ∀ R, ∃ c : G.Production R → List Bool, Function.Injective c ∧
      InformationTheory.IsPrefixFree (Set.range c) ∧
      ENNReal.ofReal (Real.log 2) * ∑' p, Q.rows R p * (c p).length ≤
          G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) ∧
        (G.rowEntropy Q.rows R ≠ ⊤ →
          ENNReal.ofReal (Real.log 2) * ∑' p, Q.rows R p * (c p).length <
            G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2)) := fun R => by
    obtain ⟨c, hc, hpf, -, h1, h2⟩ := InformationTheory.exists_shannonCode (α := Bool)
      (by simp) (Q.rows R) (Q.tsum_rows R) fun p => (hQ R p).ne'
    rw [Fintype.card_bool] at h1 h2
    exact ⟨c, hc, hpf, h1, h2⟩
  choose c hc hpf h1 h2 using h
  exact ⟨⟨c, hc, hpf⟩, fun R => ⟨h1 R, h2 R⟩⟩

/-- **Weighted by visits.** For a strictly positive law and weights `v` of finite total (the
expected visits of a law of finite expected size), `Σ_R v(R)·H(Q(·|R)) < ∞` iff some prefix code has
`Σ_R v(R)·Σ_p Q(p|R)|c(p)| < ∞`. -/
theorem tsum_mul_rowEntropy_ne_top_iff (Q : G.ProperLaw) (hQ : IsPositiveLaw Q)
    (v : V → ℝ≥0∞) (hv : ∑' R, v R ≠ ⊤) :
    ∑' R, v R * G.rowEntropy Q.rows R ≠ ⊤ ↔
      ∃ C : G.PrefixCode, ∑' R, v R * C.meanCodeLength Q.rows R ≠ ⊤ := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := exists_prefixCode_shannon Q hQ
    refine ⟨C, fun htop => ?_⟩
    have hle : ENNReal.ofReal (Real.log 2) * ∑' R, v R * C.meanCodeLength Q.rows R ≤
        ∑' R, v R * G.rowEntropy Q.rows R + ENNReal.ofReal (Real.log 2) * ∑' R, v R := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun R => ?_
      rw [mul_left_comm, mul_comm (ENNReal.ofReal (Real.log 2)) (v R), ← mul_add]
      exact mul_le_mul_right (hC R).1 _
    rw [htop, ENNReal.mul_top (by simpa using Real.log_pos one_lt_two), top_le_iff] at hle
    exact ENNReal.add_ne_top.mpr ⟨h, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv⟩ hle
  · rintro ⟨C, hC⟩ htop
    have hle : ∑' R, v R * G.rowEntropy Q.rows R ≤
        ENNReal.ofReal (Real.log 2) * ∑' R, v R * C.meanCodeLength Q.rows R := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun R => ?_
      rw [mul_left_comm]
      exact mul_le_mul_right (C.rowEntropy_le_log_two_mul_meanCodeLength Q R) _
    rw [htop, top_le_iff] at hle
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC hle



/-- **Binary forms of rules and entropy, whole.** For a law: choice tries have at most two
productions per rule; every prefix code has mean length at least the binary entropy, and at most one
more than its mean helper count; under a helper floor `γ_min` the mean path charge is at least
`γ_min` times the mean helper count and at least the charge per node; at infinite entropy the mean
length, the helper count and, under a positive floor, the path charge are infinite; a strictly
positive law has Shannon codes of mean length at most entropy plus one (strictly at finite entropy);
and, for a strictly positive law and weights by visits of finite total, finite weighted entropy is
equivalent to a prefix code of finite weighted mean length. -/
theorem choiceTrie_entropy_bound (Q : G.ProperLaw) :
    (∀ (C : G.PrefixCode) r, Nat.card ((choiceTrie C).Production r) ≤ 2) ∧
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
        ∃ C : G.PrefixCode, ∑' R, v R * C.meanCodeLength Q.rows R ≠ ⊤)) :=
  ⟨fun C r => C.natCard_production_choiceTrie_le_two r,
    fun C R => ⟨C.rowEntropy_le_log_two_mul_meanCodeLength Q R,
      C.meanCodeLength_le_meanHelperCount_add_one Q R⟩,
    fun C γ _ _ hc R => ⟨C.mul_meanHelperCount_le_meanPathCharge γ hc Q.rows R,
      C.chargePerNode_le_meanPathCharge γ _ Q.rows R⟩,
    fun C γ _ _ hγ hc _ h => ⟨C.meanCodeLength_eq_top_of_rowEntropy_eq_top Q h,
      C.meanHelperCount_eq_top_of_rowEntropy_eq_top Q h,
      C.meanPathCharge_eq_top_of_rowEntropy_eq_top γ hγ hc Q h⟩,
    fun hQ => exists_prefixCode_shannon Q hQ,
    fun hQ v hv => tsum_mul_rowEntropy_ne_top_iff Q hQ v hv⟩

end CountableSkeleton

end PricedGrammars
