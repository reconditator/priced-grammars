/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.FlatLaw
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import PricedGrammars.Countable.EscapeEquation

/-!
# The flat law's cap engages: a level tree whose counting series converges at its singular point

For an integer `wd ≥ 2`, level `n` has `nl_n = ⌈wd^n/(n+1)^3⌉` rules `R_{n,i}`, the start is
`R_{0,0}`, and `R_{n,i}` has one terminal production and one production `⟨R_{n+1,i'}⟩` for every
`i' < nl_{n+1}` with `i' ≡ i (mod nl_n)`; the charge is the unit charge. Every rule of level
`n + 1` has exactly one parent, so the derivations of size `k + 1` from the start are the paths to
the `nl_k` rules of level `k`: `𝒞_s(x) = Σ_k nl_k·x^{k+1}`. The singular point is `x_G = 1/wd`,
where `nl_k/wd^{k+1} ≍ 1/(wd(k+1)^3)` keeps `𝒞_s` and `𝒞′_s` finite: the flat law at the singular
point exists, is safe, and has finite expected size. Against the unit base (equal shares at the unit
charge), the flat law's mean size at `x_G` lies above the unit base's expected size at `wd = 2` and
below it at `wd = 16`.

## Main definitions

* `CountableSkeleton.FlatCapWitness.levelCount` — `nl_n = ⌈wd^n/(n+1)^3⌉`.
* `CountableSkeleton.FlatCapWitness.flatCap`, `CountableSkeleton.FlatCapWitness.root`,
  `CountableSkeleton.FlatCapWitness.parent` — the skeleton, its start, the parent of a rule.

## Main results

* `CountableSkeleton.FlatCapWitness.flatCap_witness` — the skeleton's facts at every
  `wd ≥ 2`: level counts, between one and `wd` children, productive, reached, one parent,
  `|Der_{k+1}(s)| = nl_k`, `x_G = 1/wd` with `𝒞_s(x_G)` and `𝒞′_s(x_G)` finite, and at the unit
  base terminal shares at least `1/(wd+1)`, least fixed point at most `wd + 1`, least spine killing
  at least `1/(wd+1)`.
* `CountableSkeleton.FlatCapWitness.flatLaw_singularPoint_bounded` — at every `wd ≥ 2`: `x_G =
  1/wd`, `𝒞_s(x_G)` and `𝒞′_s(x_G)` finite, the mean size bounded on `(0, x_G]` by its finite value
  at `x_G`, and the flat law at `x_G` safe with that expected size.
* `CountableSkeleton.FlatCapWitness.flatLaw_cap_engages` — at `wd = 2`, `n̄_U < n̄(x_G)`; at
  `wd = 16`, `n̄(x) < n̄_U` for every `x ∈ (0, x_G]`, the flat law at `x_G` is safe and priced at
  the unit charge by exactly one exact share profile (its read-off), and the unit base is exact with
  `n̄_U` the expected size of the law it prices.
* `CountableSkeleton.FlatCapWitness.flatLaw_cap_engages_bounds` — the same comparison with the
  rational bounds that decide it in the statement: `n̄_U ≤ 2 < n̄(x_G)` at `wd = 2` and
  `n̄(x_G) < 21/13 ≤ n̄_U` at `wd = 16`.
* `CountableSkeleton.FlatCapWitness.two_mul_tsum_lt_tsum_two`,
  `CountableSkeleton.FlatCapWitness.thirteen_mul_tsum_lt_sixteen` — the two comparisons of the
  real series behind the mean sizes at `x_G`.

## Modeling decisions

* **Rules and children.** A rule is `⟨n, i⟩ : Σ n, Fin (nl n)`; the children of `⟨n, i⟩` are the
  `i' : Fin (nl (n+1))` with `i' % nl n = i`, that is `i' = i + j·nl_n`.
* **`n̄_U` is the least fixed point** `chargedLfp unitCharge equalShares` at the start;
  `expectedSize_pricedLaw_unitBase` identifies it with the expected size of the unit base's
  priced law.
* **Decimals.** The values `n̄(x_G) ≈ 2.0366` (`wd = 2`), `≈ 1.3712` (`wd = 16`) and the bracket
  `[1.9267, 1.9405]` of `n̄_U` at `wd = 16` are numerical values, not stated; what is proved is the
  comparison each claim uses, through the rational bounds `n̄_U ≤ 2 < n̄(x_G)` at `wd = 2` and
  `n̄(x_G) < 21/13 ≤ n̄_U` at `wd = 16` (`flatLaw_cap_engages_bounds`). The value `n̄_U = √2` at
  `wd = 2` is not asserted.

## Scope

This module is a witness: one hand-built family of skeletons, at the unit charge; nothing here is a
result about every skeleton. Only `wd = 2` and `wd = 16` are compared against the unit base; the
mean size's value at `x_G` is bracketed only as far as those comparisons need. The bound at
`wd = 16` is one-sided (`21/13 ≤ n̄_U`); no upper bound on `n̄_U` sharper than `wd + 1`
(`CountableSkeleton.FlatCapWitness.chargedLfp_le`) is stated. That the mean size below `x_G` is
strictly smaller than at `x_G`, so that the parameter rule's choice of `x_G` is unique, is
`CountableSkeleton.FlatCapWitness.flatMeanSize_root_lt` in
`PricedGrammars/Witness/CountableFlatCapStrictWitness.lean`; that `n̄` increases strictly up to
`x_G` is `CountableSkeleton.flatMeanSize_lt_of_lt`, the start having derivations of sizes `1` and
`2`.

## Tags

witness, countable skeleton, counting series, flat law, singular point, unit base
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace FlatCapWitness

/-! ### The level counts -/

/-- **The level count** `nl_n = ⌈wd^n/(n+1)^3⌉`, the number of rules at level `n`. -/
def levelCount (wd n : ℕ) : ℕ := (wd ^ n + (n + 1) ^ 3 - 1) / (n + 1) ^ 3

/-- The two sides of the ceiling: `(n+1)^3·(nl_n − 1) < wd^n ≤ (n+1)^3·nl_n`. -/
theorem le_mul_levelCount_and_lt (wd n : ℕ) :
    wd ^ n ≤ (n + 1) ^ 3 * levelCount wd n ∧
      (n + 1) ^ 3 * levelCount wd n < wd ^ n + (n + 1) ^ 3 := by
  have hd : 0 < (n + 1) ^ 3 := by positivity
  have h1 := Nat.div_add_mod (wd ^ n + (n + 1) ^ 3 - 1) ((n + 1) ^ 3)
  have h2 := Nat.mod_lt (wd ^ n + (n + 1) ^ 3 - 1) hd
  rw [levelCount]
  generalize (n + 1) ^ 3 * ((wd ^ n + (n + 1) ^ 3 - 1) / (n + 1) ^ 3) = P at *
  generalize (wd ^ n + (n + 1) ^ 3 - 1) % (n + 1) ^ 3 = r at *
  generalize (n + 1) ^ 3 = d at *
  generalize wd ^ n = a at *
  omega

theorem le_mul_levelCount (wd n : ℕ) : wd ^ n ≤ (n + 1) ^ 3 * levelCount wd n :=
  (le_mul_levelCount_and_lt wd n).1

theorem mul_levelCount_lt (wd n : ℕ) : (n + 1) ^ 3 * levelCount wd n < wd ^ n + (n + 1) ^ 3 :=
  (le_mul_levelCount_and_lt wd n).2

/-- Level `0` has one rule. -/
@[simp]
theorem levelCount_zero (wd : ℕ) : levelCount wd 0 = 1 := by
  simp [levelCount]

/-- Every level has a rule, for `wd ≥ 1`. -/
theorem levelCount_pos {wd : ℕ} (hwd : 1 ≤ wd) (n : ℕ) : 0 < levelCount wd n := by
  have h := le_mul_levelCount wd n
  have : 1 ≤ wd ^ n := Nat.one_le_pow _ _ hwd
  rcases Nat.eq_zero_or_pos (levelCount wd n) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

/-- `nl_{n+1} ≤ wd·nl_n`. -/
theorem levelCount_succ_le (wd n : ℕ) :
    levelCount wd (n + 1) ≤ wd * levelCount wd n := by
  have h1 := mul_levelCount_lt wd (n + 1)
  have h2 := le_mul_levelCount wd n
  have hd : (n + 1) ^ 3 ≤ (n + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : wd ^ (n + 1) ≤ (n + 1 + 1) ^ 3 * (wd * levelCount wd n) := by
    calc wd ^ (n + 1) = wd * wd ^ n := by ring
      _ ≤ wd * ((n + 1) ^ 3 * levelCount wd n) := Nat.mul_le_mul_left _ h2
      _ = (n + 1) ^ 3 * (wd * levelCount wd n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  have h4 : (n + 1 + 1) ^ 3 * levelCount wd (n + 1) <
      (n + 1 + 1) ^ 3 * (wd * levelCount wd n + 1) := by
    rw [mul_add, mul_one]; omega
  have := Nat.lt_of_mul_lt_mul_left h4
  omega

/-- Past the levels with one rule, `(n+2)^3 ≤ wd·(n+1)^3`. -/
theorem cube_succ_le_of_lt {wd n : ℕ} (h : (n + 1) ^ 3 < wd ^ n) :
    (n + 2) ^ 3 ≤ wd * (n + 1) ^ 3 := by
  have hwd : 2 ≤ wd := by
    by_contra hlt
    have h1 : wd ^ n ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    have h2 : 0 < (n + 1) ^ 3 := by positivity
    omega
  rcases n with _ | _ | _ | n
  · simp at h
  · norm_num at h ⊢; omega
  · norm_num at h ⊢
    by_contra hc
    have : wd ≤ 2 := by omega
    nlinarith
  · have h3 : (n + 3 + 2) ^ 3 ≤ 2 * (n + 3 + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
    calc (n + 3 + 2) ^ 3 ≤ 2 * (n + 3 + 1) ^ 3 := h3
      _ ≤ wd * (n + 3 + 1) ^ 3 := Nat.mul_le_mul_right _ hwd

/-- `nl_n ≤ nl_{n+1}`. -/
theorem levelCount_le_succ {wd : ℕ} (hwd : 2 ≤ wd) (n : ℕ) :
    levelCount wd n ≤ levelCount wd (n + 1) := by
  have hpos := levelCount_pos (by omega : 1 ≤ wd) (n + 1)
  by_cases h : wd ^ n ≤ (n + 1) ^ 3
  · have := mul_levelCount_lt wd n
    have hd : 0 < (n + 1) ^ 3 := by positivity
    have : levelCount wd n < 2 := by
      by_contra hc
      have : (n + 1) ^ 3 * 2 ≤ (n + 1) ^ 3 * levelCount wd n :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  · push Not at h
    have key := cube_succ_le_of_lt h
    have h1 := mul_levelCount_lt wd n
    have h2 := le_mul_levelCount wd (n + 1)
    have hL := levelCount_pos (by omega : 1 ≤ wd) n
    have h5 : (n + 1) ^ 3 * (levelCount wd n - 1) < wd ^ n := by
      rw [Nat.mul_sub_one]; omega
    have h6 : (n + 1 + 1) ^ 3 * (levelCount wd n - 1) <
        (n + 1 + 1) ^ 3 * levelCount wd (n + 1) :=
      calc (n + 1 + 1) ^ 3 * (levelCount wd n - 1)
          ≤ wd * (n + 1) ^ 3 * (levelCount wd n - 1) := Nat.mul_le_mul_right _ key
        _ = wd * ((n + 1) ^ 3 * (levelCount wd n - 1)) := by ring
        _ < wd * wd ^ n := Nat.mul_lt_mul_of_pos_left h5 (by omega)
        _ = wd ^ (n + 1) := by ring
        _ ≤ _ := h2
    have := Nat.lt_of_mul_lt_mul_left h6
    omega

/-! ### The skeleton -/

/-- The rules: `R_{n,i}` is `⟨n, i⟩` with `i < nl_n`. -/
abbrev Rule (wd : ℕ) : Type := Σ n : ℕ, Fin (levelCount wd n)

/-- The children of `R_{n,i}`: the rules `R_{n+1,i'}` with `i' ≡ i (mod nl_n)`, that is
`i' = i + j·nl_n` for some `j ≥ 0`. -/
abbrev Child (wd : ℕ) (r : Rule wd) : Type :=
  {c : Fin (levelCount wd (r.1 + 1)) // c.val % levelCount wd r.1 = r.2.val}

/-- **The level tree** at `wd`: `R_{n,i}` has the terminal production `none` and one
production `⟨R_{n+1,c}⟩` for every child `c`. -/
abbrev flatCap (wd : ℕ) : CountableSkeleton (Rule wd) where
  Production r := Option (Child wd r)
  countable _ := inferInstance
  nonempty _ := ⟨none⟩
  mult r p := match p with
    | none => 0
    | some c => Finsupp.single ⟨r.1 + 1, c.1⟩ 1

/-- The start `R_{0,0}`. -/
def root (wd : ℕ) : Rule wd := ⟨0, ⟨0, by simp⟩⟩

@[simp]
theorem mult_none (wd : ℕ) (r : Rule wd) : (flatCap wd).mult r none = 0 := rfl

@[simp]
theorem mult_some (wd : ℕ) (r : Rule wd) (c : Child wd r) :
    (flatCap wd).mult r (some c) = Finsupp.single ⟨r.1 + 1, c.1⟩ 1 := rfl

/-! ### Structure: productive, reached, children -/

/-- Every rule of the level tree has its terminal production, so every rule is productive. -/
theorem productive (wd : ℕ) : (flatCap wd).Productive := fun r =>
  .step (G := flatCap wd) none fun S h => (h (by simp)).elim

/-- **Every rule of the level tree is reached from the start**, for `wd ≥ 1`: `R_{n+1,i}` is
referenced by `R_{n, i mod nl_n}`, `nl_n` the number of rules of level `n`. -/
theorem reach_root {wd : ℕ} (hwd : 1 ≤ wd) (r : Rule wd) : (flatCap wd).Reach (root wd) r := by
  obtain ⟨n, i⟩ := r
  induction n with
  | zero =>
    have hi : (i : ℕ) = 0 := by have := i.2; simp at this; omega
    have : (⟨0, i⟩ : Rule wd) = root wd := Sigma.ext rfl (heq_of_eq (Fin.ext hi))
    rw [this]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hL := levelCount_pos hwd n
    refine (ih ⟨i % levelCount wd n, Nat.mod_lt _ hL⟩).tail ⟨some ⟨i, rfl⟩, ?_⟩
    simp

/-- The parent `R_{n, i mod nl_n}` of a rule `R_{n+1,i}`. -/
def parent {wd : ℕ} (hwd : 1 ≤ wd) (n : ℕ) (i : Fin (levelCount wd (n + 1))) : Rule wd :=
  ⟨n, ⟨i % levelCount wd n, Nat.mod_lt _ (levelCount_pos hwd n)⟩⟩

/-- **Every rule of level `n + 1` of the level tree has exactly one parent**, for `wd ≥ 1`: a rule
`R` references `R_{n+1,i}` exactly when `R = R_{n, i mod nl_n}`, `nl_n` the number of rules of level
`n`. -/
theorem refs_iff_eq_parent {wd : ℕ} (hwd : 1 ≤ wd) (r : Rule wd) (n : ℕ)
    (i : Fin (levelCount wd (n + 1))) :
    (flatCap wd).Refs r ⟨n + 1, i⟩ ↔ r = parent hwd n i := by
  constructor
  · rintro ⟨p, hp⟩
    rcases p with _ | c
    · simp at hp
    · rw [mult_some, Finsupp.single_apply] at hp
      split_ifs at hp with h
      swap
      · exact absurd rfl hp
      obtain ⟨rn, ri⟩ := r
      simp only [Sigma.mk.injEq, add_left_inj] at h
      obtain ⟨rfl, h2⟩ := h
      have hci : c.1 = i := eq_of_heq h2
      subst hci
      exact Sigma.ext rfl (heq_of_eq (Fin.ext c.2.symm))
  · rintro rfl
    exact ⟨some ⟨i, rfl⟩, by simp [parent]⟩

/-- No rule of the level tree references a rule of level `0`. -/
theorem not_refs_zero (wd : ℕ) (r : Rule wd) (i : Fin (levelCount wd 0)) :
    ¬(flatCap wd).Refs r ⟨0, i⟩ := by
  rintro ⟨_ | c, hp⟩
  · simp at hp
  · rw [mult_some, Finsupp.single_apply] at hp
    split_ifs at hp with h
    · exact absurd (congrArg Sigma.fst h) (Nat.succ_ne_zero _)
    · exact hp rfl

/-- **Every rule has a child**, for `wd ≥ 2`: `R_{n,i}` references `R_{n+1,i}`. -/
theorem nonempty_child {wd : ℕ} (hwd : 2 ≤ wd) (r : Rule wd) : Nonempty (Child wd r) :=
  ⟨⟨⟨r.2.val, lt_of_lt_of_le r.2.2 (levelCount_le_succ hwd r.1)⟩, Nat.mod_eq_of_lt r.2.2⟩⟩

/-- **Every rule has at most `wd` children**, for `wd ≥ 1`. -/
theorem card_child_le {wd : ℕ} (hwd : 1 ≤ wd) (r : Rule wd) : Fintype.card (Child wd r) ≤ wd := by
  have hL := levelCount_pos hwd r.1
  let f : Child wd r → Fin wd := fun c => ⟨c.1.val / levelCount wd r.1, by
    rw [Nat.div_lt_iff_lt_mul hL]
    exact lt_of_lt_of_le c.1.2 (levelCount_succ_le wd r.1)⟩
  have hf : Function.Injective f := by
    intro c d hcd
    have h1 : c.1.val / levelCount wd r.1 = d.1.val / levelCount wd r.1 := congrArg Fin.val hcd
    have hc := Nat.div_add_mod c.1.val (levelCount wd r.1)
    have hd := Nat.div_add_mod d.1.val (levelCount wd r.1)
    rw [c.2] at hc
    rw [d.2, ← h1] at hd
    exact Subtype.ext (Fin.ext (hc.symm.trans hd))
  simpa using Fintype.card_le_of_injective f hf

/-- At the start every rule of level `1` is a child: the start has `nl_1` children. -/
theorem card_child_root (wd : ℕ) : Fintype.card (Child wd (root wd)) = levelCount wd 1 := by
  rw [Fintype.card_subtype]
  simp only [root, levelCount_zero, Nat.mod_one, Finset.filter_true]
  exact Finset.card_fin _

/-! ### Derivations by size: the paths down the tree -/

/-- No derivation of the level tree has size zero. -/
theorem exactCount_zero (wd : ℕ) (r : Rule wd) : (flatCap wd).exactCount r 0 = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun τ => if_neg ?_
  have := τ.one_le_nodeCount
  omega

/-- **The derivation counts of the level tree recurse along the children**: a derivation of size
`m + 1` from a rule `r` is the terminal production (`m = 0`) or a child `c` followed by a derivation
of size `m` from `c`. -/
theorem exactCount_succ (wd : ℕ) (r : Rule wd) (m : ℕ) :
    (flatCap wd).exactCount r (m + 1) =
      (if m = 0 then 1 else 0) + ∑ c : Child wd r, (flatCap wd).exactCount ⟨r.1 + 1, c.1⟩ m := by
  rw [exactCount_eq_tsum_node, tsum_fintype]
  change ∑ p : Option (Child wd r), _ = _
  rw [Fintype.sum_option]
  congr 1
  · let ch0 : ∀ S, Fin ((flatCap wd).mult r none S) → (flatCap wd).Derivation S :=
      fun S i => (Fin.cast (by simp) i).elim0
    have hch : ∀ ch, ch = ch0 := fun ch => funext fun S => funext fun i =>
      (Fin.cast (by simp) i).elim0
    rw [tsum_eq_single ch0 fun ch h => (h (hch ch)).elim]
    have : (Derivation.node (G := flatCap wd) none ch0).nodeCount = 1 := by
      rw [Derivation.nodeCount_node, Finset.sum_eq_zero fun S hS => absurd hS (by simp),
        add_zero]
    rw [this]
    by_cases hm : m = 0 <;> simp [hm]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hp := mult_some wd r c
    rw [← (childrenEquivOfMultEqSingle (G := flatCap wd) (some c) hp).symm.tsum_eq]
    refine tsum_congr fun t => ?_
    rw [nodeCount_node_of_mult_eq_single (G := flatCap wd) (some c) hp,
      Equiv.apply_symm_apply]
    by_cases h : t.nodeCount = m <;> simp [h] <;> omega

/-- Summing over the rules of level `n` and their children is summing over level `n + 1`, for
`wd ≥ 1`. -/
theorem sum_sum_child {wd : ℕ} (hwd : 1 ≤ wd) (n : ℕ) (f : Fin (levelCount wd (n + 1)) → ℝ≥0∞) :
    ∑ i : Fin (levelCount wd n), ∑ c : Child wd ⟨n, i⟩, f c.1 = ∑ c, f c := by
  have hL := levelCount_pos hwd n
  rw [← Finset.sum_fiberwise Finset.univ
    (fun c : Fin (levelCount wd (n + 1)) => (⟨c % levelCount wd n, Nat.mod_lt _ hL⟩ :
      Fin (levelCount wd n))) f]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.sum_subtype _ (fun c => ?_) f).symm
  simp [Fin.ext_iff]

/-- **The paths down the level tree**: the derivations of size `k + 1` from the rules of level `n`
are as many as the rules of level `n + k`, for `wd ≥ 1`. -/
theorem sum_exactCount {wd : ℕ} (hwd : 1 ≤ wd) (k n : ℕ) :
    ∑ i : Fin (levelCount wd n), (flatCap wd).exactCount ⟨n, i⟩ (k + 1) =
      levelCount wd (n + k) := by
  induction k generalizing n with
  | zero => simp [exactCount_succ, exactCount_zero]
  | succ k ih =>
    have h : ∀ i : Fin (levelCount wd n), (flatCap wd).exactCount ⟨n, i⟩ (k + 1 + 1) =
        ∑ c : Child wd ⟨n, i⟩, (flatCap wd).exactCount ⟨n + 1, c.1⟩ (k + 1) := fun i => by
      rw [exactCount_succ, if_neg (Nat.succ_ne_zero k), zero_add]
    simp only [h]
    rw [sum_sum_child hwd n fun c => (flatCap wd).exactCount ⟨n + 1, c⟩ (k + 1), ih (n + 1)]
    ring_nf

/-- **The derivations from the start of size `k + 1` are as many as the rules of level `k`**:
`|Der_{k+1}(s)| = nl_k`, `s` the start, for `wd ≥ 1`. Here `nl_k` is the number of rules of level
`k` of the level tree. -/
theorem exactCount_root_succ {wd : ℕ} (hwd : 1 ≤ wd) (k : ℕ) :
    (flatCap wd).exactCount (root wd) (k + 1) = levelCount wd k := by
  have h := sum_exactCount hwd k 0
  have hr : ∀ i : Fin (levelCount wd 0), (⟨0, i⟩ : Rule wd) = root wd := fun i =>
    Sigma.ext rfl (heq_of_eq (Fin.ext (by have := i.2; simp at this; simp [root, this])))
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, levelCount_zero,
    one_smul, zero_add] at h
  exact h

/-- **The counting series from the start**: `𝒞_s(x) = Σ_k nl_k·x^{k+1}`, for `wd ≥ 1`. Here `nl_k`
is the number of rules of level `k` of the level tree. -/
theorem countingSeries_root {wd : ℕ} (hwd : 1 ≤ wd) (x : ℝ≥0∞) :
    (flatCap wd).countingSeries x (root wd) = ∑' k : ℕ, (levelCount wd k : ℝ≥0∞) * x ^ (k + 1) := by
  rw [countingSeries_eq_tsum_exactCount, tsum_eq_zero_add' ENNReal.summable, exactCount_zero,
    zero_mul, zero_add]
  exact tsum_congr fun k => by rw [exactCount_root_succ hwd]

/-- **The size-weighted counting series from the start**: `x·𝒞′_s(x) = Σ_k (k+1)·nl_k·x^{k+1}`, for
`wd ≥ 1`. Here `nl_k` is the number of rules of level `k` of the level tree. -/
theorem mul_countingSeriesDeriv_root {wd : ℕ} (hwd : 1 ≤ wd) (x : ℝ≥0∞) :
    x * (flatCap wd).countingSeriesDeriv x (root wd) =
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * levelCount wd k * x ^ (k + 1) := by
  rw [mul_countingSeriesDeriv_eq_tsum_exactCount, tsum_eq_zero_add' ENNReal.summable,
    exactCount_zero, mul_zero, zero_mul, zero_add]
  exact tsum_congr fun k => by rw [exactCount_root_succ hwd]

/-! ### The counting series at `1/wd`, as real series -/

/-- The level count against its ceiling: `wd^k/(k+1)^3 ≤ nl_k ≤ wd^k/(k+1)^3 + 1`. -/
theorem levelCount_real_bounds (wd k : ℕ) :
    (wd : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 ≤ levelCount wd k ∧
      (levelCount wd k : ℝ) ≤ (wd : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 + 1 := by
  have hd : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  have h1 : ((wd ^ k : ℕ) : ℝ) ≤ (((k + 1) ^ 3 * levelCount wd k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (le_mul_levelCount wd k)
  have h2 : (((k + 1) ^ 3 * levelCount wd k : ℕ) : ℝ) ≤ ((wd ^ k + (k + 1) ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (mul_levelCount_lt wd k).le
  push_cast at h1 h2
  constructor
  · rw [div_le_iff₀ hd]; linarith
  · rw [div_add_one hd.ne', le_div_iff₀ hd]; linarith

/-- A term of the counting series at `1/wd` as a real number, for `wd ≥ 1`. -/
theorem natCast_mul_inv_pow (wd c k : ℕ) (hwd : 1 ≤ wd) :
    (c : ℝ≥0∞) * ((wd : ℝ≥0∞)⁻¹) ^ (k + 1) = ENNReal.ofReal ((c : ℝ) / (wd : ℝ) ^ (k + 1)) := by
  have hw : (0 : ℝ) < (wd : ℝ) ^ (k + 1) := by positivity
  rw [ENNReal.ofReal_div_of_pos hw, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, div_eq_mul_inv, ENNReal.inv_pow]

/-- The terms `nl_k/wd^{k+1}` are summable for `wd ≥ 2`, below `1/(wd(k+1)^3) + wd^{−(k+1)}`. -/
theorem summable_levelCount_div {wd : ℕ} (hwd : 2 ≤ wd) :
    Summable fun k : ℕ => (levelCount wd k : ℝ) / (wd : ℝ) ^ (k + 1) := by
  have hw : (0 : ℝ) < wd := by positivity
  have hr : (wd : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hwd)
  have h3 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 3 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h3.mul_left (wd : ℝ)⁻¹).add
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left (wd : ℝ)⁻¹))
  have hb := (levelCount_real_bounds wd k).2
  have hp : (0 : ℝ) < (wd : ℝ) ^ (k + 1) := by positivity
  calc (levelCount wd k : ℝ) / (wd : ℝ) ^ (k + 1)
      ≤ ((wd : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 + 1) / (wd : ℝ) ^ (k + 1) := by gcongr
    _ = (wd : ℝ)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) + (wd : ℝ)⁻¹ * (wd : ℝ)⁻¹ ^ k := by
      push_cast
      simp only [inv_pow]
      field_simp
      ring

/-- The terms `(k+1)·nl_k/wd^{k+1}` are summable for `wd ≥ 2`, below
`1/(wd(k+1)^2) + (k+1)·wd^{−(k+1)}`. -/
theorem summable_succ_mul_levelCount_div {wd : ℕ} (hwd : 2 ≤ wd) :
    Summable fun k : ℕ => ((k : ℝ) + 1) * levelCount wd k / (wd : ℝ) ^ (k + 1) := by
  have hw : (0 : ℝ) < wd := by positivity
  have hr : ‖(wd : ℝ)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hwd)
  have hg : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 1 * (wd : ℝ)⁻¹ ^ (k + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * (wd : ℝ)⁻¹ ^ n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 1 hr)
  have h2 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h2.mul_left (wd : ℝ)⁻¹).add hg)
  have hb := (levelCount_real_bounds wd k).2
  have hp : (0 : ℝ) < (wd : ℝ) ^ (k + 1) := by positivity
  calc ((k : ℝ) + 1) * levelCount wd k / (wd : ℝ) ^ (k + 1)
      ≤ ((k : ℝ) + 1) * ((wd : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 + 1) / (wd : ℝ) ^ (k + 1) := by
        gcongr
    _ = (wd : ℝ)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) +
        ((k + 1 : ℕ) : ℝ) ^ 1 * (wd : ℝ)⁻¹ ^ (k + 1) := by
      push_cast
      simp only [inv_pow]
      field_simp
      ring

/-- **The counting series from the start at `1/wd`** is the real series `Σ_k nl_k/wd^{k+1}`, for
`wd ≥ 2`. Here `nl_k` is the number of rules of level `k` of the level tree. -/
theorem countingSeries_root_inv {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ (root wd) =
      ENNReal.ofReal (∑' k : ℕ, (levelCount wd k : ℝ) / (wd : ℝ) ^ (k + 1)) := by
  rw [countingSeries_root (by omega), ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (summable_levelCount_div hwd)]
  exact tsum_congr fun k => natCast_mul_inv_pow wd _ k (by omega)

/-- **The size-weighted counting series from the start at `1/wd`** is the real series
`Σ_k (k+1)·nl_k/wd^{k+1}`, for `wd ≥ 2`. Here `nl_k` is the number of rules of level `k` of the
level tree. -/
theorem mul_countingSeriesDeriv_root_inv {wd : ℕ} (hwd : 2 ≤ wd) :
    (wd : ℝ≥0∞)⁻¹ * (flatCap wd).countingSeriesDeriv (wd : ℝ≥0∞)⁻¹ (root wd) =
      ENNReal.ofReal (∑' k : ℕ, ((k : ℝ) + 1) * levelCount wd k / (wd : ℝ) ^ (k + 1)) := by
  rw [mul_countingSeriesDeriv_root (by omega), ENNReal.ofReal_tsum_of_nonneg
    (fun k => by positivity) (summable_succ_mul_levelCount_div hwd)]
  refine tsum_congr fun k => ?_
  rw [← Nat.cast_mul, natCast_mul_inv_pow wd _ k (by omega)]
  push_cast
  rfl

/-! ### The singular point is `1/wd`, and the series converge there -/

theorem countingSeries_root_inv_ne_top {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ := by
  rw [countingSeries_root_inv hwd]; exact ENNReal.ofReal_ne_top

theorem countingSeriesDeriv_root_inv_ne_top {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).countingSeriesDeriv (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ := by
  have h := mul_countingSeriesDeriv_root_inv hwd
  have hx : (wd : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top wd)
  intro htop
  rw [htop, ENNReal.mul_top hx] at h
  exact ENNReal.ofReal_ne_top h.symm

/-- **Above `1/wd` the counting series from the start diverges**, for `wd ≥ 2`: its terms
`nl_k·y^{k+1} ≥ y·(wd·y)^k/(k+1)^3` do not tend to zero. Here `y > 1/wd`, and `nl_k` is the number
of rules of level `k` of the level tree. -/
theorem countingSeries_root_eq_top {wd : ℕ} (hwd : 2 ≤ wd) {y : ℝ≥0∞} (hy : (wd : ℝ≥0∞)⁻¹ < y) :
    (flatCap wd).countingSeries y (root wd) = ⊤ := by
  by_cases hyt : y = ⊤
  · rw [hyt]; exact countingSeries_top (productive wd _)
  by_contra hfin
  rw [countingSeries_root (by omega)] at hfin
  have hto := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin
  set y' := y.toReal with hy'
  have hyy : y = ENNReal.ofReal y' := (ENNReal.ofReal_toReal hyt).symm
  have hw : (0 : ℝ) < wd := by positivity
  have hr : 1 < (wd : ℝ) * y' := by
    have h1 : ENNReal.ofReal (wd : ℝ)⁻¹ < ENNReal.ofReal y' := by
      rw [← hyy, ENNReal.ofReal_inv_of_pos hw, ENNReal.ofReal_natCast]; exact hy
    have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp h1
    rw [inv_lt_iff_one_lt_mul₀ hw] at h2
    linarith
  have hy0 : 0 < y' := by
    by_contra hc
    nlinarith
  have hlim : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 3 / ((wd : ℝ) * y') ^ k)
      Filter.atTop (nhds 0) := by
    have h0 := (Filter.tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_const_div_const_pow_of_one_lt 3 hr)
    have h1 := h0.const_mul ((wd : ℝ) * y')
    rw [mul_zero] at h1
    refine h1.congr fun k => ?_
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hev := (hlim.eventually (gt_mem_nhds hy0))
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop, (levelCount wd k : ℝ≥0∞) * y ^ (k + 1) < 1 :=
    hto.eventually (gt_mem_nhds one_pos)
  obtain ⟨k, hk1, hk2⟩ := (hev.and hev2).exists
  apply (not_le.mpr hk2)
  rw [hyy, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hy0.le, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _), ENNReal.one_le_ofReal]
  have hb := (levelCount_real_bounds wd k).1
  have hd : (0 : ℝ) < ((k : ℝ) + 1) ^ 3 := by positivity
  have hpk : (0 : ℝ) < ((wd : ℝ) * y') ^ k := by positivity
  rw [div_lt_iff₀ hpk] at hk1
  calc (1 : ℝ) ≤ y' * ((wd : ℝ) * y') ^ k / ((k : ℝ) + 1) ^ 3 := by
        rw [le_div_iff₀ hd]; linarith
    _ = (wd : ℝ) ^ k / ((k : ℝ) + 1) ^ 3 * y' ^ (k + 1) := by ring
    _ ≤ _ := by gcongr

/-- **The singular point of the level tree is `1/wd`**, for `wd ≥ 2`. -/
theorem flatSingularPoint_root {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).flatSingularPoint (root wd) = (wd : ℝ≥0∞)⁻¹ := by
  refine le_antisymm (iSup₂_le fun y hy => ?_)
    (le_flatSingularPoint (countingSeries_root_inv_ne_top hwd))
  by_contra h
  exact hy (countingSeries_root_eq_top hwd (not_le.mp h))

/-! ### The unit base: equal shares at the unit charge -/

/-- **The charged operator of the unit base at a constant vector** `c ≥ 0`:
`Φ(c)(R) = (k+1)/(1 + k/(1+c))`, `k` the number of children of `R`. Here the unit base is the level
tree at the unit charge and equal shares. -/
theorem chargedPhiAtShares_const (wd : ℕ) (r : Rule wd) {c : ℝ} (hc : 0 ≤ c) :
    (flatCap wd).chargedPhiAtShares (flatCap wd).unitCharge (flatCap wd).equalShares
        (fun _ => ENNReal.ofReal c) r =
      ENNReal.ofReal (((Fintype.card (Child wd r) : ℝ) + 1) /
        (1 + (Fintype.card (Child wd r) : ℝ) / (1 + c))) := by
  set k := Fintype.card (Child wd r) with hk
  rw [chargedPhiAtShares_apply, tsum_fintype, Fintype.sum_option]
  have hn : Fintype.card ((flatCap wd).Production r) = k + 1 := Fintype.card_option
  have h1 : ∀ c' : Child wd r, (flatCap wd).prodCharge (flatCap wd).unitCharge
      (fun _ => ENNReal.ofReal c) (some c') = ENNReal.ofReal (1 + c) := fun c' => by
    rw [ENNReal.ofReal_add zero_le_one hc, ENNReal.ofReal_one]
    simp [prodCharge, unitCharge]
  have h0 : (flatCap wd).prodCharge (flatCap wd).unitCharge (fun _ => ENNReal.ofReal c)
      (none : (flatCap wd).Production r) = 1 := by
    simp [prodCharge, unitCharge]
  simp only [equalShares, hn, h0, h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_one]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hc1 : (0 : ℝ) < 1 + c := by linarith
  rw [← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_inv_of_pos
    (by exact_mod_cast hk1), ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hc1,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos
    (by positivity)]
  congr 1
  push_cast
  field_simp

/-- At the unit charge the charged operator at zero is `1`: the unit base's least fixed point is at
least `1` at every rule. Here the unit base is the level tree at the unit charge and equal shares.
-/
theorem one_le_chargedLfp (wd : ℕ) (r : Rule wd) :
    1 ≤ (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares r := by
  set Φ := (flatCap wd).chargedPhiAtShares (flatCap wd).unitCharge (flatCap wd).equalShares
    with hΦ
  have hfix := Φ.map_lfp
  have hmono : Φ 0 ≤ Φ (OrderHom.lfp Φ) := Φ.monotone fun _ => bot_le
  have h := chargedPhiAtShares_const wd r (le_refl 0)
  simp only [ENNReal.ofReal_zero, add_zero, div_one] at h
  have hk : ((Fintype.card (Child wd r) : ℝ) + 1) / (1 + (Fintype.card (Child wd r) : ℝ)) = 1 :=
    by rw [add_comm]; exact div_self (by positivity)
  rw [hk, ENNReal.ofReal_one] at h
  calc (1 : ℝ≥0∞) = _ := h.symm
    _ ≤ _ := hmono r
    _ = _ := congrFun hfix r

/-- **The unit base's least fixed point is at most `wd + 1`** at every rule, for `wd ≥ 1`: `wd + 1`
is a supersolution, every rule having at most `wd` children. Here the unit base is the level tree at
the unit charge and equal shares. -/
theorem chargedLfp_le {wd : ℕ} (hwd : 1 ≤ wd) (r : Rule wd) :
    (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares r ≤
      ENNReal.ofReal ((wd : ℝ) + 1) := by
  refine OrderHom.lfp_le (a := fun _ => ENNReal.ofReal ((wd : ℝ) + 1)) _ (fun r' => ?_) r
  rw [chargedPhiAtShares_const wd r' (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : (Fintype.card (Child wd r') : ℝ) ≤ wd := by exact_mod_cast card_child_le hwd r'
  have hk0 : (0 : ℝ) ≤ Fintype.card (Child wd r') := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  have : 0 ≤ ((wd : ℝ) + 1) * ((Fintype.card (Child wd r') : ℝ) / (1 + ((wd : ℝ) + 1))) := by
    positivity
  nlinarith

/-- At `wd = 2` the unit base's least fixed point is at most `2` at every rule. Here the unit base
is the level tree at the unit charge and equal shares. -/
theorem chargedLfp_le_two (r : Rule 2) :
    (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares r ≤ 2 := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2]
  refine OrderHom.lfp_le (a := fun _ => ENNReal.ofReal 2) _ (fun r' => ?_) r
  rw [chargedPhiAtShares_const 2 r' (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : (Fintype.card (Child 2 r') : ℝ) ≤ 2 := by exact_mod_cast card_child_le (by norm_num) r'
  have hk0 : (0 : ℝ) ≤ Fintype.card (Child 2 r') := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  norm_num
  linarith

/-- **The unit base's least fixed point is at least `4/3`** at every rule, for `wd ≥ 2` (every rule
has a child): it lies above the second iterate of the charged operator from zero. Here the unit base
is the level tree at the unit charge and equal shares. -/
theorem four_thirds_le_chargedLfp {wd : ℕ} (hwd : 2 ≤ wd) (r : Rule wd) :
    ENNReal.ofReal (4 / 3) ≤
      (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares r := by
  set Φ := (flatCap wd).chargedPhiAtShares (flatCap wd).unitCharge (flatCap wd).equalShares
    with hΦ
  have hone : (fun _ => ENNReal.ofReal 1) ≤ OrderHom.lfp Φ := fun r' => by
    rw [ENNReal.ofReal_one]; exact one_le_chargedLfp wd r'
  have hmono := Φ.monotone hone r
  rw [Φ.map_lfp, hΦ, chargedPhiAtShares_const wd r zero_le_one] at hmono
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmono
  have hk : (1 : ℝ) ≤ Fintype.card (Child wd r) := by
    have := Fintype.card_pos_iff.mpr (nonempty_child hwd r)
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  norm_num
  linarith

/-- At `wd = 16` the start has two children. -/
theorem card_child_root_sixteen : Fintype.card (Child 16 (root 16)) = 2 := by
  rw [card_child_root]; decide

/-- **At `wd = 16` the unit base's least fixed point at the start is at least `21/13`**: the third
iterate of the charged operator from zero at the start, whose two children are priced at least
`4/3`. Here the unit base is the level tree at the unit charge and equal shares. -/
theorem twentyOne_thirteenths_le_chargedLfp_root :
    ENNReal.ofReal (21 / 13) ≤
      (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
        (root 16) := by
  set Φ := (flatCap 16).chargedPhiAtShares (flatCap 16).unitCharge (flatCap 16).equalShares
    with hΦ
  have h43 : (fun _ => ENNReal.ofReal (4 / 3)) ≤ OrderHom.lfp Φ := fun r' =>
    four_thirds_le_chargedLfp (by norm_num) r'
  have hmono := Φ.monotone h43 (root 16)
  rw [Φ.map_lfp, hΦ, chargedPhiAtShares_const 16 (root 16) (by norm_num),
    card_child_root_sixteen] at hmono
  refine le_trans (le_of_eq ?_) hmono
  norm_num

/-- The unit base's least fixed point is a solved charge (finite, at least one), for `wd ≥ 1`. Here
the unit base is the level tree at the unit charge and equal shares. -/
theorem isSolvedCharge_unitBase {wd : ℕ} (hwd : 1 ≤ wd) :
    (flatCap wd).IsSolvedCharge (flatCap wd).unitCharge (flatCap wd).equalShares
      ((flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares) :=
  ⟨fun r => lt_of_lt_of_le one_pos (one_le_chargedLfp wd r),
    fun r => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (chargedLfp_le hwd r),
    chargedPhiAtShares_chargedLfp _ _⟩

/-- **The spine's least killing at the unit base is at least `1/(wd + 1)`**: the least charge `1`
over the largest value of the least fixed point, at most `wd + 1`; here `wd ≥ 1`, and the unit base
is the level tree at the unit charge and equal shares. -/
theorem inv_le_leastSpineKilling_unitBase {wd : ℕ} (hwd : 1 ≤ wd) :
    (ENNReal.ofReal ((wd : ℝ) + 1))⁻¹ ≤ (flatCap wd).leastSpineKilling (flatCap wd).unitCharge
      (flatCap wd).equalShares
      ((flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares) := by
  have hne : Nonempty (Rule wd) := ⟨root wd⟩
  have hlc : (flatCap wd).leastCharge (flatCap wd).unitCharge = 1 := by
    simp [leastCharge, unitCharge]
  refine le_trans ?_ ((isSolvedCharge_unitBase hwd).leastCharge_div_iSup_le_leastSpineKilling)
  rw [hlc, one_div]
  exact ENNReal.inv_le_inv.mpr (iSup_le fun r => chargedLfp_le hwd r)

/-- **The unit base is exact**, its spine's killing being bounded below, for `wd ≥ 1`. Here the unit
base is the level tree at the unit charge and equal shares. -/
theorem isExactProfile_unitBase {wd : ℕ} (hwd : 1 ≤ wd) :
    (flatCap wd).IsExactProfile (flatCap wd).unitCharge (flatCap wd).equalShares :=
  (isSolvedCharge_unitBase hwd).isExactAt_of_leastSpineKilling_pos
    (isShareProfile_equalShares (G := flatCap wd)).isClosedShareProfile
    (lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)
      (inv_le_leastSpineKilling_unitBase hwd))

/-- **`n̄_U` is the expected size of the unit base's priced law**: the unit base being exact, its
least fixed point `n̄_U` is the expected size of the law it prices, for `wd ≥ 1`. Here the unit base
is the level tree at the unit charge and equal shares. -/
theorem expectedSize_pricedLaw_unitBase {wd : ℕ} (hwd : 1 ≤ wd) :
    (flatCap wd).expectedSize (isSolvedCharge_unitBase hwd).pricedLaw.rows =
      (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares := by
  rw [← expectedCharge_unitCharge, IsSolvedCharge.pricedLaw_rows]
  exact ((isSolvedCharge_unitBase hwd).isExactAt_iff_expectedCharge_eq
    (isShareProfile_equalShares (G := flatCap wd)).isClosedShareProfile).mp
      (isExactProfile_unitBase hwd)

/-! ### The flat law's mean size at the singular point, against the unit base -/

/-- `Σ_k (k+1)/2^{k+1} = 2`. -/
theorem tsum_succ_div_two_pow : ∑' k : ℕ, ((k : ℝ) + 1) / 2 ^ (k + 1) = 2 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h := tsum_coe_mul_geometric_of_norm_lt_one hr
  simp only [pow_one] at hs
  rw [hs.tsum_eq_zero_add] at h
  norm_num at h
  calc ∑' k : ℕ, ((k : ℝ) + 1) / 2 ^ (k + 1) = ∑' k : ℕ, ((k : ℝ) + 1) * (1 / 2) ^ (k + 1) :=
        tsum_congr fun k => by rw [one_div_pow]; field_simp
    _ = 2 := h

/-- `Σ_k 1/2^{k+1} = 1`. -/
theorem tsum_one_div_two_pow_succ : ∑' k : ℕ, (1 : ℝ) / 2 ^ (k + 1) = 1 := by
  calc ∑' k : ℕ, (1 : ℝ) / 2 ^ (k + 1) = ∑' k : ℕ, (1 : ℝ) / 2 / 2 ^ k :=
        tsum_congr fun k => by rw [pow_succ]; field_simp
    _ = 1 := tsum_geometric_two' 1

/-- At `wd = 2`, `nl_{11} = 2`. -/
theorem levelCount_two_eleven : levelCount 2 11 = 2 := by decide

/-- **At `wd = 2`, `n̄(x_G) > 2`, as series**: `Σ_k (k+1)·nl_k/2^{k+1} > 2·Σ_k nl_k/2^{k+1}`.
Against the all-ones counts the two sides are equal (`2 = 2·1`); the extra rule of level `11`
tips it. -/
theorem two_mul_tsum_lt_tsum_two :
    2 * ∑' k : ℕ, (levelCount 2 k : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1) <
      ∑' k : ℕ, ((k : ℝ) + 1) * levelCount 2 k / ((2 : ℕ) : ℝ) ^ (k + 1) := by
  have hsC := summable_levelCount_div (wd := 2) le_rfl
  have hsW := summable_succ_mul_levelCount_div (wd := 2) le_rfl
  have hgeo : Summable fun k : ℕ => (1 : ℝ) / 2 ^ (k + 1) := by
    have := (summable_geometric_two).mul_left (1 / 2 : ℝ)
    refine this.congr fun k => ?_
    rw [pow_succ, one_div_pow]; field_simp
  have hlin : Summable fun k : ℕ => ((k : ℝ) + 1) / 2 ^ (k + 1) := by
    have h := summable_succ_mul_levelCount_div (wd := 2) le_rfl
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
    have h1 : (1 : ℝ) ≤ levelCount 2 k := by exact_mod_cast levelCount_pos (by norm_num) k
    push_cast
    gcongr
    nlinarith
  have hf : Summable fun k : ℕ => ((k : ℝ) + 1) / 2 ^ (k + 1) - 2 * (1 / 2 ^ (k + 1)) :=
    hlin.sub (hgeo.mul_left 2)
  have hg : Summable fun k : ℕ => ((k : ℝ) + 1) * levelCount 2 k / ((2 : ℕ) : ℝ) ^ (k + 1) -
      2 * ((levelCount 2 k : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1)) := hsW.sub (hsC.mul_left 2)
  have hf0 : ∑' k : ℕ, (((k : ℝ) + 1) / 2 ^ (k + 1) - 2 * (1 / 2 ^ (k + 1))) = 0 := by
    rw [hlin.tsum_sub (hgeo.mul_left 2), tsum_mul_left, tsum_succ_div_two_pow,
      tsum_one_div_two_pow_succ]
    norm_num
  have hle : ∀ k : ℕ, ((k : ℝ) + 1) / 2 ^ (k + 1) - 2 * (1 / 2 ^ (k + 1)) ≤
      ((k : ℝ) + 1) * levelCount 2 k / ((2 : ℕ) : ℝ) ^ (k + 1) -
        2 * ((levelCount 2 k : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1)) := by
    intro k
    rcases k with _ | k
    · simp
    · have h1 : (1 : ℝ) ≤ levelCount 2 (k + 1) := by
        exact_mod_cast levelCount_pos (by norm_num) (k + 1)
      have hp : (0 : ℝ) < 2 ^ (k + 1 + 1) := by positivity
      push_cast
      rw [← sub_nonneg]
      have : ((k + 1 : ℕ) : ℝ) + 1 - 2 = k := by push_cast; ring
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt : ((11 : ℕ) + 1 : ℝ) / 2 ^ (11 + 1) - 2 * (1 / 2 ^ (11 + 1)) <
      (((11 : ℕ) : ℝ) + 1) * levelCount 2 11 / ((2 : ℕ) : ℝ) ^ (11 + 1) -
        2 * ((levelCount 2 11 : ℝ) / ((2 : ℕ) : ℝ) ^ (11 + 1)) := by
    rw [levelCount_two_eleven]; norm_num
  have := Summable.tsum_lt_tsum hle hlt hf hg
  rw [hf0, hsW.tsum_sub (hsC.mul_left 2), tsum_mul_left] at this
  linarith

/-- `Σ_k 1/(k+5)^2 ≤ 2/5`. -/
theorem tsum_one_div_add_five_sq_le :
    ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 5) ^ 2 ≤ 2 / 5 := by
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun n => ?_
  have h := sum_Ioo_inv_sq_le (α := ℝ) 4 (5 + n)
  rw [← Finset.Ico_succ_left_eq_Ioo, Finset.sum_Ico_eq_sum_range] at h
  simp only [Order.succ_eq_add_one, Nat.reduceAdd, Nat.add_sub_cancel_left] at h
  norm_num at h
  calc ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 5) ^ 2
      = ∑ k ∈ Finset.range n, (((5 + k : ℕ) : ℝ) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun k _ => by push_cast; rw [one_div, add_comm]
    _ ≤ 2 / 5 := by simpa using h

/-- `(k+5)/16^{k+5} ≤ (1/8)^{k+5}`. -/
theorem add_five_div_sixteen_pow_le (k : ℕ) :
    ((k : ℝ) + 5) / 16 ^ (k + 5) ≤ (1 / 8 : ℝ) ^ (k + 5) := by
  have h : ((k + 5 : ℕ) : ℝ) ≤ 2 ^ (k + 5) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h16 : (1 / 8 : ℝ) ^ (k + 5) * 16 ^ (k + 5) = 2 ^ (k + 5) := by
    rw [← mul_pow]; norm_num
  rw [div_le_iff₀ (by positivity), h16]
  push_cast at h
  exact h

/-- At `wd = 16` the first four level counts are `1, 2, 10, 64`. -/
theorem levelCount_sixteen_values :
    levelCount 16 0 = 1 ∧ levelCount 16 1 = 2 ∧ levelCount 16 2 = 10 ∧ levelCount 16 3 = 64 := by
  decide

/-- **At `wd = 16`, `n̄(x_G) < 21/13`, as series**:
`13·Σ_k (k+1)·nl_k/16^{k+1} < 21·Σ_k nl_k/16^{k+1}`. The levels `k < 4` give `99/256`; the
tail is at most `13·(1/40 + 1/28672)`. -/
theorem thirteen_mul_tsum_lt_sixteen :
    13 * ∑' k : ℕ, ((k : ℝ) + 1) * levelCount 16 k / ((16 : ℕ) : ℝ) ^ (k + 1) <
      21 * ∑' k : ℕ, (levelCount 16 k : ℝ) / ((16 : ℕ) : ℝ) ^ (k + 1) := by
  have hsC := summable_levelCount_div (wd := 16) (by norm_num)
  have hsW := summable_succ_mul_levelCount_div (wd := 16) (by norm_num)
  set t : ℕ → ℝ := fun k => 21 * ((levelCount 16 k : ℝ) / ((16 : ℕ) : ℝ) ^ (k + 1)) -
    13 * (((k : ℝ) + 1) * levelCount 16 k / ((16 : ℕ) : ℝ) ^ (k + 1)) with ht_def
  have ht : Summable t := (hsC.mul_left 21).sub (hsW.mul_left 13)
  have hsum : ∑' k, t k = 21 * ∑' k : ℕ, (levelCount 16 k : ℝ) / ((16 : ℕ) : ℝ) ^ (k + 1) -
      13 * ∑' k : ℕ, ((k : ℝ) + 1) * levelCount 16 k / ((16 : ℕ) : ℝ) ^ (k + 1) := by
    rw [(hsC.mul_left 21).tsum_sub (hsW.mul_left 13), tsum_mul_left, tsum_mul_left]
  have hsplit := ht.sum_add_tsum_nat_add 4
  obtain ⟨h0, h1, h2, h3⟩ := levelCount_sixteen_values
  have hhead : ∑ k ∈ Finset.range 4, t k = 99 / 256 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ht_def, h0, h1, h2, h3]
    norm_num
  set b : ℕ → ℝ := fun k => 1 / 16 * (1 / ((k : ℝ) + 5) ^ 2) + (1 / 8 : ℝ) ^ (k + 5) with hb_def
  have hb2 : Summable fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 5) ^ 2 := by
    have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 5).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num))
    exact this.congr fun k => by push_cast; rfl
  have hg8 : Summable fun k : ℕ => (1 / 8 : ℝ) ^ (k + 5) := by
    have := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num)).mul_left ((1 / 8 : ℝ) ^ 5)
    exact this.congr fun k => by rw [pow_add]; ring
  have hb : Summable b := (hb2.mul_left (1 / 16)).add hg8
  have htail : ∀ k, -13 * b k ≤ t (k + 4) := by
    intro k
    have hL := (levelCount_real_bounds 16 (k + 4)).2
    have hL0 : (0 : ℝ) ≤ levelCount 16 (k + 4) := Nat.cast_nonneg _
    have h5 := add_five_div_sixteen_pow_le k
    have hp : (0 : ℝ) < 16 ^ (k + 5) := by positivity
    have hk : (0 : ℝ) < (k : ℝ) + 5 := by positivity
    simp only [ht_def, hb_def]
    push_cast
    have e1 : ((k : ℝ) + 4 + 1) = (k : ℝ) + 5 := by ring
    have e2 : k + 4 + 1 = k + 5 := by ring
    rw [e1, e2]
    push_cast at hL
    rw [e1] at hL
    have key : ((k : ℝ) + 5) * levelCount 16 (k + 4) / 16 ^ (k + 5) ≤
        1 / 16 * (1 / ((k : ℝ) + 5) ^ 2) + ((k : ℝ) + 5) / 16 ^ (k + 5) := by
      rw [div_le_iff₀ hp]
      calc ((k : ℝ) + 5) * levelCount 16 (k + 4)
          ≤ ((k : ℝ) + 5) * ((16 : ℝ) ^ (k + 4) / ((k : ℝ) + 5) ^ 3 + 1) := by gcongr
        _ = (1 / 16 * (1 / ((k : ℝ) + 5) ^ 2) + ((k : ℝ) + 5) / 16 ^ (k + 5)) *
            16 ^ (k + 5) := by
          rw [pow_succ (16 : ℝ) (k + 4)]
          field_simp
    have hnn : 0 ≤ 21 * ((levelCount 16 (k + 4) : ℝ) / 16 ^ (k + 5)) := by positivity
    nlinarith
  have hle := Summable.tsum_le_tsum htail (hb.mul_left (-13)) ((summable_nat_add_iff 4).mpr ht)
  rw [tsum_mul_left] at hle
  have hbsum : ∑' k, b k ≤ 1 / 16 * (2 / 5) + 1 / 28672 := by
    rw [hb_def, (hb2.mul_left (1 / 16)).tsum_add hg8, tsum_mul_left]
    have hgeo : ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 5) = 1 / 28672 := by
      have := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      calc ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 5) = ∑' k : ℕ, (1 / 8 : ℝ) ^ 5 * (1 / 8) ^ k :=
            tsum_congr fun k => by rw [pow_add]; ring
        _ = 1 / 28672 := by rw [tsum_mul_left, this]; norm_num
    rw [hgeo]
    gcongr
    exact tsum_one_div_add_five_sq_le
  have hpos : 0 < ∑' k, t k := by
    rw [← hsplit, hhead]
    linarith
  linarith

/-! ### The clauses -/

theorem countingSeries_inv_ne_zero {wd : ℕ} (r : Rule wd) :
    (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ r ≠ 0 :=
  countingSeries_ne_zero (productive wd r) (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top wd))

theorem countingSeries_inv_ne_top {wd : ℕ} (hwd : 2 ≤ wd) (r : Rule wd) :
    (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ r ≠ ⊤ :=
  countingSeries_ne_top_of_reach (productive wd) (ENNReal.inv_ne_zero.mpr
    (ENNReal.natCast_ne_top wd)) (reach_root (by omega) r) (countingSeries_root_inv_ne_top hwd)

/-- The mean size of the flat law of the level tree at `1/wd`, from the start, is the ratio of the
real series `Σ_k (k+1)·nl_k/wd^{k+1}` to `Σ_k nl_k/wd^{k+1}`, `nl_k` the number of rules of level
`k`, for `wd ≥ 2`. -/
theorem flatMeanSize_root_inv {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).flatMeanSize (wd : ℝ≥0∞)⁻¹ (root wd) =
      ENNReal.ofReal ((∑' k : ℕ, ((k : ℝ) + 1) * levelCount wd k / (wd : ℝ) ^ (k + 1)) /
        ∑' k : ℕ, (levelCount wd k : ℝ) / (wd : ℝ) ^ (k + 1)) := by
  have hpos : 0 < ∑' k : ℕ, (levelCount wd k : ℝ) / (wd : ℝ) ^ (k + 1) :=
    (summable_levelCount_div hwd).tsum_pos (fun k => by positivity) 0
      (by rw [levelCount_zero]; positivity)
  rw [flatMeanSize, mul_countingSeriesDeriv_root_inv hwd, countingSeries_root_inv hwd,
    ENNReal.ofReal_div_of_pos hpos]

/-- **The bounded case**: at every `wd ≥ 2` the singular point of the level tree from the start is
`x_G = 1/wd`; the counting series `𝒞_s(x_G)` from the start and its derivative `𝒞′_s(x_G)` are
finite; the mean size of the flat law from the start is bounded on `(0, x_G]` by its finite value
`n̄(x_G)` at `x_G`; and the flat law at `x_G` is safe (proper by type, strictly positive and of
finite expected size from every rule), with expected size `n̄(x_G)` from the start. -/
theorem flatLaw_singularPoint_bounded {wd : ℕ} (hwd : 2 ≤ wd) :
    (flatCap wd).flatSingularPoint (root wd) = (wd : ℝ≥0∞)⁻¹ ∧
      (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ ∧
      (flatCap wd).countingSeriesDeriv (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ ∧
      (∀ x : ℝ≥0∞, x ≠ 0 → x ≤ (wd : ℝ≥0∞)⁻¹ →
        (flatCap wd).flatMeanSize x (root wd) ≤
          (flatCap wd).flatMeanSize (wd : ℝ≥0∞)⁻¹ (root wd)) ∧
      (flatCap wd).flatMeanSize (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ ∧
      (flatCap wd).IsSafeLaw ((flatCap wd).flatLaw (wd : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
        (countingSeries_inv_ne_top hwd)) ∧
      (flatCap wd).expectedSize ((flatCap wd).flatLaw (wd : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
        (countingSeries_inv_ne_top hwd)).rows (root wd) =
          (flatCap wd).flatMeanSize (wd : ℝ≥0∞)⁻¹ (root wd) := by
  have hx : (wd : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top wd)
  refine ⟨flatSingularPoint_root hwd, countingSeries_root_inv_ne_top hwd,
    countingSeriesDeriv_root_inv_ne_top hwd, fun x hx0 hxle => ?_, ?_, ?_,
    expectedSize_flatLaw _ _ _⟩
  · exact flatMeanSize_le_of_le hxle (countingSeries_ne_zero (productive wd _) hx0)
      (countingSeries_root_inv_ne_top hwd)
  · rw [flatMeanSize_root_inv hwd]; exact ENNReal.ofReal_ne_top
  · exact isSafeLaw_flatLaw (productive wd) (reach_root (by omega)) hx
      (countingSeriesDeriv_root_inv_ne_top hwd) _ _

/-- **The cap is idle at `wd = 2`**: the unit base's least fixed point at the start, its expected
size there (`expectedSize_pricedLaw_unitBase`), is at most `2`, strictly below the flat law's mean
size `n̄(x_G)` at the singular point `1/2`. Here the unit base is the level tree at the unit charge
and equal shares, and the mean size is from the start. -/
theorem chargedLfp_lt_flatMeanSize_two :
    (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares (root 2) ≤ 2 ∧
      2 < (flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2) := by
  refine ⟨chargedLfp_le_two _, ?_⟩
  rw [flatMeanSize_root_inv le_rfl]
  have hpos : 0 < ∑' k : ℕ, (levelCount 2 k : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1) :=
    (summable_levelCount_div (wd := 2) le_rfl).tsum_pos (fun k => by positivity) 0
      (by simp)
  have h := two_mul_tsum_lt_tsum_two
  have : (2 : ℝ) < (∑' k : ℕ, ((k : ℝ) + 1) * levelCount 2 k / ((2 : ℕ) : ℝ) ^ (k + 1)) /
      ∑' k : ℕ, (levelCount 2 k : ℝ) / ((2 : ℕ) : ℝ) ^ (k + 1) := by
    rw [lt_div_iff₀ hpos]; linarith
  calc (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr this

/-- **The cap engages at `wd = 16`**: the flat law's mean size from the start at the singular point
`1/16` is below `21/13`, and the unit base's least fixed point at the start, its expected size there
(`expectedSize_pricedLaw_unitBase`), is at least `21/13`. Here the unit base is the level tree at
the unit charge and equal shares. -/
theorem flatMeanSize_lt_chargedLfp_sixteen :
    (flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16) < ENNReal.ofReal (21 / 13) ∧
      ENNReal.ofReal (21 / 13) ≤
        (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16) := by
  refine ⟨?_, twentyOne_thirteenths_le_chargedLfp_root⟩
  rw [flatMeanSize_root_inv (by norm_num)]
  have hpos : 0 < ∑' k : ℕ, (levelCount 16 k : ℝ) / ((16 : ℕ) : ℝ) ^ (k + 1) :=
    (summable_levelCount_div (wd := 16) (by norm_num)).tsum_pos (fun k => by positivity) 0
      (by simp)
  have h := thirteen_mul_tsum_lt_sixteen
  refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
  rw [div_lt_iff₀ hpos]
  linarith

/-- **The cap engages**. At `wd = 2` the unit base's least fixed point `n̄_U` at the start lies
strictly below the flat law's mean size `n̄(x_G)` at the singular point `x_G = 1/2`, so the
parameter rule's target `min(n̄_U, n̄(x_G))` is `n̄_U` (the cap is idle). At `wd = 16` every
`x ∈ (0, x_G]`, `x_G = 1/16`, has `n̄(x) < n̄_U`, so the target is `n̄(x_G)` and no flat law below
the singular point reaches `n̄_U`; the flat law at `x_G` is safe and is the pricing output at the
unit charge of its read-off, an exact profile, and of no other exact share profile; the unit base is
exact and `n̄_U` is the expected size of the law it prices. Here the unit base is the level tree at
the unit charge and equal shares, and `n̄(x)` is the mean size of the flat law at `x` from the
start.
-/
theorem flatLaw_cap_engages :
    ((flatCap 2).flatSingularPoint (root 2) = ((2 : ℕ) : ℝ≥0∞)⁻¹ ∧
      (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares (root 2) <
        (flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2) ∧
      min ((flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ((flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2)) =
        (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ∧
    ((flatCap 16).flatSingularPoint (root 16) = ((16 : ℕ) : ℝ≥0∞)⁻¹ ∧
      (∀ x : ℝ≥0∞, x ≠ 0 → x ≤ ((16 : ℕ) : ℝ≥0∞)⁻¹ →
        (flatCap 16).flatMeanSize x (root 16) <
          (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
            (root 16)) ∧
      min ((flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16)) ((flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16)) =
        (flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16) ∧
      (flatCap 16).IsSafeLaw ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹
        countingSeries_inv_ne_zero (countingSeries_inv_ne_top (by norm_num))) ∧
      (((flatCap 16).IsShareProfile ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).IsExactProfile (flatCap 16).unitCharge ((flatCap 16).chartInv
          (flatCap 16).unitCharge ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹
            countingSeries_inv_ne_zero (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).chart (flatCap 16).unitCharge ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) =
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num))).rows) ∧
        ∀ m, (flatCap 16).IsShareProfile m → (flatCap 16).IsExactProfile (flatCap 16).unitCharge m →
          (flatCap 16).chart (flatCap 16).unitCharge m =
            ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
              (countingSeries_inv_ne_top (by norm_num))).rows →
          m = (flatCap 16).chartInv (flatCap 16).unitCharge ((flatCap 16).flatLaw
            ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
              (countingSeries_inv_ne_top (by norm_num)))) ∧
      (flatCap 16).IsExactProfile (flatCap 16).unitCharge (flatCap 16).equalShares ∧
      (flatCap 16).expectedSize (isSolvedCharge_unitBase (wd := 16) (by norm_num)).pricedLaw.rows
          (root 16) =
        (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16)) := by
  obtain ⟨h2a, h2b⟩ := chargedLfp_lt_flatMeanSize_two
  obtain ⟨h16a, h16b⟩ := flatMeanSize_lt_chargedLfp_sixteen
  obtain ⟨hs16, -, -, hmono16, -, hsafe16, -⟩ :=
    flatLaw_singularPoint_bounded (wd := 16) (by norm_num)
  have hlt2 := lt_of_le_of_lt h2a h2b
  have hlt16 := lt_of_lt_of_le h16a h16b
  refine ⟨⟨flatSingularPoint_root le_rfl, hlt2, min_eq_left hlt2.le⟩,
    ⟨hs16, fun x hx0 hxle => lt_of_le_of_lt (hmono16 x hx0 hxle) hlt16, min_eq_right hlt16.le,
      hsafe16, ?_, isExactProfile_unitBase (by norm_num),
      congrFun (expectedSize_pricedLaw_unitBase (wd := 16) (by norm_num)) _⟩⟩
  set Q := (flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
    (countingSeries_inv_ne_top (by norm_num))
  have hmem : Q ∈ (flatCap 16).lawsOfFiniteExpectedCharge (flatCap 16).unitCharge :=
    ⟨hsafe16.1, fun R => by rw [expectedCharge_unitCharge]; exact hsafe16.2 R⟩
  have huniq : ∀ m, (flatCap 16).IsShareProfile m →
      (flatCap 16).IsExactProfile (flatCap 16).unitCharge m →
      (flatCap 16).chart (flatCap 16).unitCharge m = Q.rows →
      m = (flatCap 16).chartInv (flatCap 16).unitCharge Q := fun m hm he hc =>
    (chartInv_eq_of_isExactProfile (productive 16) hasChargeFloor_unitCharge hm he hc).symm
  obtain ⟨m, ⟨hm, he⟩, hc⟩ :=
    (bijOn_chart (productive 16) hasChargeFloor_unitCharge).surjOn ⟨Q, hmem, rfl⟩
  obtain rfl := huniq m hm he hc
  exact ⟨⟨hm, he, hc⟩, huniq⟩

/-- **The cap engages, with its deciding bounds**. At `wd = 2`: `x_G = 1/2` and
`n̄_U ≤ 2 < n̄(x_G)`, so the target `min(n̄_U, n̄(x_G))` is `n̄_U` (the cap is idle). At `wd = 16`:
`x_G = 1/16` and `n̄(x_G) < 21/13 ≤ n̄_U`; every `x ∈ (0, x_G]` has `n̄(x) < n̄_U`; the target is
`n̄(x_G)`; the flat law at `x_G` is safe and is the pricing output at the unit charge of its
read-off, an exact profile, and of no other exact share profile; the unit base is exact and `n̄_U`
is the expected size of the law it prices. Here the unit base is the level tree at the unit charge
and equal shares, `n̄_U` is its least fixed point at the start, `x_G` is the singular point and
`n̄(x)` the mean size of the flat law at `x`, both from the start. -/
theorem flatLaw_cap_engages_bounds :
    ((flatCap 2).flatSingularPoint (root 2) = ((2 : ℕ) : ℝ≥0∞)⁻¹ ∧
      (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares (root 2) ≤
        2 ∧
      2 < (flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2) ∧
      min ((flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ((flatCap 2).flatMeanSize ((2 : ℕ) : ℝ≥0∞)⁻¹ (root 2)) =
        (flatCap 2).chargedLfp (flatCap 2).unitCharge (flatCap 2).equalShares
          (root 2)) ∧
    ((flatCap 16).flatSingularPoint (root 16) = ((16 : ℕ) : ℝ≥0∞)⁻¹ ∧
      (flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16) < ENNReal.ofReal (21 / 13) ∧
      ENNReal.ofReal (21 / 13) ≤
        (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16) ∧
      (∀ x : ℝ≥0∞, x ≠ 0 → x ≤ ((16 : ℕ) : ℝ≥0∞)⁻¹ →
        (flatCap 16).flatMeanSize x (root 16) <
          (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
            (root 16)) ∧
      min ((flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16)) ((flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16)) =
        (flatCap 16).flatMeanSize ((16 : ℕ) : ℝ≥0∞)⁻¹ (root 16) ∧
      (flatCap 16).IsSafeLaw ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹
        countingSeries_inv_ne_zero (countingSeries_inv_ne_top (by norm_num))) ∧
      (((flatCap 16).IsShareProfile ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).IsExactProfile (flatCap 16).unitCharge ((flatCap 16).chartInv
          (flatCap 16).unitCharge ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹
            countingSeries_inv_ne_zero (countingSeries_inv_ne_top (by norm_num)))) ∧
        (flatCap 16).chart (flatCap 16).unitCharge ((flatCap 16).chartInv (flatCap 16).unitCharge
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num)))) =
          ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
            (countingSeries_inv_ne_top (by norm_num))).rows) ∧
        ∀ m, (flatCap 16).IsShareProfile m → (flatCap 16).IsExactProfile (flatCap 16).unitCharge m →
          (flatCap 16).chart (flatCap 16).unitCharge m =
            ((flatCap 16).flatLaw ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
              (countingSeries_inv_ne_top (by norm_num))).rows →
          m = (flatCap 16).chartInv (flatCap 16).unitCharge ((flatCap 16).flatLaw
            ((16 : ℕ) : ℝ≥0∞)⁻¹ countingSeries_inv_ne_zero
              (countingSeries_inv_ne_top (by norm_num)))) ∧
      (flatCap 16).IsExactProfile (flatCap 16).unitCharge (flatCap 16).equalShares ∧
      (flatCap 16).expectedSize (isSolvedCharge_unitBase (wd := 16) (by norm_num)).pricedLaw.rows
          (root 16) =
        (flatCap 16).chargedLfp (flatCap 16).unitCharge (flatCap 16).equalShares
          (root 16)) := by
  obtain ⟨⟨h2s, -, h2m⟩, ⟨h16s, h16x, h16m, h16safe, h16p, h16e, h16z⟩⟩ := flatLaw_cap_engages
  obtain ⟨h2a, h2b⟩ := chargedLfp_lt_flatMeanSize_two
  obtain ⟨h16a, h16b⟩ := flatMeanSize_lt_chargedLfp_sixteen
  exact ⟨⟨h2s, h2a, h2b, h2m⟩, ⟨h16s, h16a, h16b, h16x, h16m, h16safe, h16p, h16e, h16z⟩⟩

/-- **The level tree's facts**, at every `wd ≥ 2`, `nl_n` the number of rules of level `n`:
`nl_n ≤ nl_{n+1} ≤ wd·nl_n`; every rule has at least one and at most `wd` one-reference productions
besides its terminal one; every rule is productive and reached from the start; every rule of level
`n + 1` has exactly one parent; the derivations of size `k + 1` from the start `s` number
`|Der_{k+1}(s)| = nl_k`; the singular point from the start is `x_G = 1/wd`, with the counting series
`𝒞_s(x_G)` and its derivative `𝒞′_s(x_G)` finite; at the unit base every terminal production has
share at least `1/(wd + 1)`, the least fixed point is at most `wd + 1` at every rule, and the
spine's least killing is at least `1/(wd + 1)`. Here the unit base is the level tree at the unit
charge and equal shares. -/
theorem flatCap_witness {wd : ℕ} (hwd : 2 ≤ wd) :
    (∀ n, levelCount wd n ≤ levelCount wd (n + 1) ∧ levelCount wd (n + 1) ≤ wd * levelCount wd n) ∧
    (∀ r : Rule wd, 1 ≤ Fintype.card (Child wd r) ∧ Fintype.card (Child wd r) ≤ wd) ∧
    (flatCap wd).Productive ∧ (∀ r, (flatCap wd).Reach (root wd) r) ∧
    (∀ (r : Rule wd) (n : ℕ) (i : Fin (levelCount wd (n + 1))),
      (flatCap wd).Refs r ⟨n + 1, i⟩ ↔ r = parent (by omega) n i) ∧
    (∀ k, (flatCap wd).exactCount (root wd) (k + 1) = levelCount wd k) ∧
    (flatCap wd).flatSingularPoint (root wd) = (wd : ℝ≥0∞)⁻¹ ∧
    (flatCap wd).countingSeries (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ ∧
    (flatCap wd).countingSeriesDeriv (wd : ℝ≥0∞)⁻¹ (root wd) ≠ ⊤ ∧
    (∀ r, (ENNReal.ofReal ((wd : ℝ) + 1))⁻¹ ≤
      (flatCap wd).equalShares r (none : (flatCap wd).Production r)) ∧
    (∀ r, (flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares r ≤
      ENNReal.ofReal ((wd : ℝ) + 1)) ∧
    (ENNReal.ofReal ((wd : ℝ) + 1))⁻¹ ≤ (flatCap wd).leastSpineKilling (flatCap wd).unitCharge
      (flatCap wd).equalShares
      ((flatCap wd).chargedLfp (flatCap wd).unitCharge (flatCap wd).equalShares) := by
  have hwd1 : 1 ≤ wd := by omega
  refine ⟨fun n => ⟨levelCount_le_succ hwd n, levelCount_succ_le wd n⟩,
    fun r => ⟨Fintype.card_pos_iff.mpr (nonempty_child hwd r), card_child_le hwd1 r⟩,
    productive wd, reach_root hwd1, fun r n i => refs_iff_eq_parent hwd1 r n i,
    exactCount_root_succ hwd1, flatSingularPoint_root hwd, countingSeries_root_inv_ne_top hwd,
    countingSeriesDeriv_root_inv_ne_top hwd, fun r => ?_, chargedLfp_le hwd1,
    inv_le_leastSpineKilling_unitBase hwd1⟩
  have hk := card_child_le hwd1 r
  change _ ≤ (Fintype.card (Option (Child wd r)) : ℝ≥0∞)⁻¹
  rw [Fintype.card_option, ENNReal.inv_le_inv, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  exact_mod_cast Nat.add_le_add_right hk 1

end FlatCapWitness

end CountableSkeleton

end PricedGrammars

end
