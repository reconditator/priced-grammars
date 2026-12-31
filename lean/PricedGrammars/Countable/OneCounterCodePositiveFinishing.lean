/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Computability.RE
public import PricedGrammars.Countable.OneCounterLinearCode
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.Computability.PrimrecBoundedQuantifier
import PricedGrammars.Countable.DerivationLaw
import PricedGrammars.Countable.OneCounterStripKernel

/-!
# Whether every rule of a coded linear one-counter law finishes with positive probability

For codes of linear one-counter patterns with rational laws, it is a computable predicate of the
code that every rule finishes with positive probability. Both answers have finite certificates.
For the answer yes, it is enough to look at the rules of the levels up to `n_∂`, and each has a
finite chain of productions of positive weight that ends. For the answer no, the rules that never
finish can be replaced by a set of rules that is periodic in the level from some level on, and
finitely many levels show that no production of positive weight leaves this set.

## Main definitions

* `LinearOneCounterCode.IsRanking`, `LinearOneCounterCode.IsPeriodicTrap` — the certificates for yes
  and for no.

## Main results

* `CountableSkeleton.extinctionVector_eq_zero_iff_forall` — any countable skeleton, any rows:
  `q(R) = 0` iff every production of positive mass of `R` references a rule with `q = 0`.
* `LinearOneCounterCode.forall_extinctionVector_ne_zero_of_le_nBd` — if every rule at a level at
  most `n_∂` finishes with positive probability, every rule does.
* `LinearOneCounterCode.forall_extinctionVector_ne_zero_iff_exists_ranking`,
  `LinearOneCounterCode.exists_extinctionVector_eq_zero_iff_exists_periodic` — the two
  certificates.
* `LinearOneCounterCode.computablePred_forall_extinctionVector_ne_zero` — the predicate is
  computable.

## Modeling decisions

* Finishing with positive probability is `q(R) ≠ 0` with `q` the extinction vector; it depends only
  on which weights are positive.
* A certificate for yes is a list of rules with natural ranks that holds every rule at a level at
  most `n_∂`, each with a production of positive weight that ends or whose reference has a smaller
  rank in the list; a certificate for no is a list of rules with a level and a period.

## Scope

* No bound on the size of a certificate, and none on the time of the decision, is stated.
* The number `m` of rules per level is fixed.

## Tags

one-counter pattern, probabilistic one-counter automaton, extinction probability, decidable,
certificate
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V} {Q : ∀ R, G.Production R → ℝ≥0∞}

/-- One step of the finishing probability at zero: `T_Q(x)(R) = 0` iff every production of positive
mass of `R` references a rule where `x` is zero. -/
theorem generatingMap_eq_zero_iff (x : V → ℝ≥0∞) (R : V) :
    G.generatingMap Q x R = 0 ↔ ∀ p, Q R p ≠ 0 → ∃ S, G.mult R p S ≠ 0 ∧ x S = 0 := by
  rw [generatingMap_apply, ENNReal.tsum_eq_zero]
  refine forall_congr' fun p => ?_
  rw [mul_eq_zero, or_iff_not_imp_left, Finsupp.prod, Finset.prod_eq_zero_iff]
  refine imp_congr_right fun _ => exists_congr fun S => ?_
  rw [Finsupp.mem_support_iff]
  exact and_congr_right fun h => pow_eq_zero_iff h

/-- **Where the finishing probability is zero**: `q(R) = 0` iff every production of positive mass of
`R` references a rule with `q = 0`. -/
theorem extinctionVector_eq_zero_iff_forall (R : V) :
    G.extinctionVector Q R = 0 ↔
      ∀ p, Q R p ≠ 0 → ∃ S, G.mult R p S ≠ 0 ∧ G.extinctionVector Q S = 0 := by
  conv_lhs => rw [← generatingMap_extinctionVector Q]
  exact generatingMap_eq_zero_iff _ R

end CountableSkeleton

open CountableSkeleton

namespace LinearOneCounterCode

variable {m : ℕ} (c : LinearOneCounterCode m)

/-- A property of the productions of positive weight of a rule, read on its list of entries. -/
theorem forall_production_iff (X : ℕ × Fin m → Prop) (R : ℕ × Fin m) :
    (∀ p, c.law.rows R p ≠ 0 → ∃ S, (oneCounter c.pattern).mult R p S ≠ 0 ∧ X S) ↔
      ∀ e ∈ c.entries R, e.1 ≠ 0 → ∃ S, e.2 = some S ∧ X S := by
  obtain ⟨g, t, ht, -, h⟩ := c.exists_productionEquiv R
  have h1 : ∀ p, c.law.rows R p ≠ 0 ↔ ((c.entries R).get (g p)).1 ≠ 0 := fun p => by
    rw [(h p).2, ENNReal.div_ne_zero]
    simp
  have h2 : ∀ p S, (oneCounter c.pattern).mult R p S ≠ 0 ↔
      ((c.entries R).get (g p)).2 = some S := fun p S => by
    rw [(h p).1]
    rcases ((c.entries R).get (g p)).2 with _ | T
    · simp
    · simp [Finsupp.single_apply]
  constructor
  · intro H e he hw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
    obtain ⟨p, rfl⟩ := g.surjective i
    obtain ⟨S, hS, hX⟩ := H p ((h1 p).2 hw)
    exact ⟨S, (h2 p S).1 hS, hX⟩
  · intro H p hp
    obtain ⟨S, hS, hX⟩ := H _ (List.get_mem _ (g p)) ((h1 p).1 hp)
    exact ⟨S, (h2 p S).2 hS, hX⟩

/-- **Where the finishing probability of a coded law is zero**: iff every entry of positive weight
has a reference where it is zero. -/
theorem extinctionVector_eq_zero_iff (R : ℕ × Fin m) :
    (oneCounter c.pattern).extinctionVector c.law.rows R = 0 ↔ ∀ e ∈ c.entries R, e.1 ≠ 0 →
      ∃ S, e.2 = some S ∧ (oneCounter c.pattern).extinctionVector c.law.rows S = 0 := by
  rw [extinctionVector_eq_zero_iff_forall, c.forall_production_iff]

/-- The finishing probability of a coded law vanishes on a set of rules that no entry of positive
weight leaves. -/
theorem extinctionVector_eq_zero_of_closed {N : ℕ × Fin m → Prop}
    (hN : ∀ R, N R → ∀ e ∈ c.entries R, e.1 ≠ 0 → ∃ S, e.2 = some S ∧ N S) {R : ℕ × Fin m}
    (hR : N R) : (oneCounter c.pattern).extinctionVector c.law.rows R = 0 :=
  CountableSkeleton.extinctionVector_eq_zero_of_closed (N := {R | N R}) (fun R hR p hp => by
    obtain ⟨S, h1, h2⟩ := (c.forall_production_iff N R).2 (hN R hR) p hp
    exact ⟨S, h2, h1⟩) hR

/-- The entries of an interior rule `d` levels higher are those of the rule, every reference `d`
levels higher. -/
theorem entries_add {n : ℕ} (hn : c.nBd ≤ n) (d : ℕ) (φ : Fin m) :
    c.entries (n + d, φ) =
      (c.entries (n, φ)).map fun e => (e.1, e.2.map fun S => (S.1 + d, S.2)) := by
  rw [c.entries_of_le hn, c.entries_of_le (hn.trans (Nat.le_add_right n d)), List.map_map]
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, Option.map_map]
  congr 2
  funext S
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

/-- **The levels up to `n_∂` decide**: if every rule at a level at most `n_∂` finishes with positive
probability, every rule does. -/
theorem forall_extinctionVector_ne_zero_of_le_nBd
    (h : ∀ n ≤ c.nBd, ∀ φ, (oneCounter c.pattern).extinctionVector c.law.rows (n, φ) ≠ 0) :
    ∀ R, (oneCounter c.pattern).extinctionVector c.law.rows R ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ n, ∃ φ, (oneCounter c.pattern).extinctionVector c.law.rows (n, φ) = 0 := by
    obtain ⟨R, hR⟩ := hcon
    exact ⟨R.1, R.2, hR⟩
  obtain ⟨φ, hφ⟩ := Nat.find_spec hex
  have hmin : ∀ n, (∃ φ, (oneCounter c.pattern).extinctionVector c.law.rows (n, φ) = 0) →
      Nat.find hex ≤ n := fun n hn => Nat.find_min' hex hn
  set n₀ := Nat.find hex
  have hn₀ : c.nBd < n₀ := by
    by_contra hle
    exact h n₀ (not_lt.1 hle) φ hφ
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hn₀
  refine h c.nBd le_rfl φ (c.extinctionVector_eq_zero_of_closed (N := fun R => c.nBd ≤ R.1 ∧
    (oneCounter c.pattern).extinctionVector c.law.rows (R.1 + (d + 1), R.2) = 0) ?_
    ⟨le_rfl, by rwa [← add_assoc, ← hd]⟩)
  rintro ⟨n, ψ⟩ ⟨hn, hq⟩ e he hw
  rw [c.extinctionVector_eq_zero_iff, c.entries_add hn] at hq
  obtain ⟨S, hS, hS0⟩ := hq _ (List.mem_map_of_mem he) hw
  rcases he2 : e.2 with _ | T
  · simp [he2] at hS
  · simp only [he2, Option.map_some, Option.some.injEq] at hS
    subst hS
    refine ⟨T, rfl, ?_, hS0⟩
    have := hmin _ ⟨_, hS0⟩
    omega

/-! ### The certificate for yes -/

/-- **A ranking** of a code: a list of rules with natural ranks that holds every rule at a level at
most `n_∂`, each of whose rules has an entry of positive weight with no reference or with a
reference of smaller rank in the list. -/
def IsRanking (L : List ((ℕ × Fin m) × ℕ)) : Prop :=
  (∀ n < c.nBd + 1, ∀ φ, ∃ x ∈ L, x.1 = (n, φ)) ∧
    ∀ x ∈ L, ∃ e ∈ c.entries x.1, e.1 ≠ 0 ∧ (e.2 = none ∨ ∃ y ∈ L, e.2 = some y.1 ∧ y.2 < x.2)

/-- A rule that finishes with positive probability has a list of ranked rules that leads to an end,
and holds the rule. -/
theorem exists_ranked_list {R : ℕ × Fin m}
    (hR : (oneCounter c.pattern).extinctionVector c.law.rows R ≠ 0) :
    ∃ L : List ((ℕ × Fin m) × ℕ), (∃ x ∈ L, x.1 = R) ∧
      ∀ x ∈ L, ∃ e ∈ c.entries x.1, e.1 ≠ 0 ∧
        (e.2 = none ∨ ∃ y ∈ L, e.2 = some y.1 ∧ y.2 < x.2) := by
  rw [extinctionVector_apply_eq_iSup, Ne, ENNReal.iSup_eq_zero, not_forall] at hR
  obtain ⟨k, hk⟩ := hR
  suffices h : ∃ L : List ((ℕ × Fin m) × ℕ), (R, k) ∈ L ∧
      ∀ x ∈ L, ∃ e ∈ c.entries x.1, e.1 ≠ 0 ∧
        (e.2 = none ∨ ∃ y ∈ L, e.2 = some y.1 ∧ y.2 < x.2) by
    obtain ⟨L, h1, h2⟩ := h
    exact ⟨L, ⟨_, h1, rfl⟩, h2⟩
  induction k generalizing R with
  | zero => exact absurd rfl hk
  | succ k ih =>
    rw [Function.iterate_succ_apply', generatingMap_eq_zero_iff, c.forall_production_iff] at hk
    push Not at hk
    obtain ⟨e, he, hw, hS⟩ := hk
    rcases he2 : e.2 with _ | T
    · refine ⟨[(R, k + 1)], List.mem_singleton_self _, fun x hx => ?_⟩
      rw [List.mem_singleton.1 hx]
      exact ⟨e, he, hw, Or.inl he2⟩
    · obtain ⟨L, hL1, hL2⟩ := ih (hS T he2)
      refine ⟨(R, k + 1) :: L, List.mem_cons_self, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨e, he, hw, Or.inr ⟨_, List.mem_cons_of_mem _ hL1, he2, Nat.lt_succ_self k⟩⟩
      · obtain ⟨e', h1, h2, h3⟩ := hL2 x hx
        exact ⟨e', h1, h2, h3.imp_right fun ⟨y, hy, h⟩ => ⟨y, List.mem_cons_of_mem _ hy, h⟩⟩

/-- **The certificate for yes**: every rule of a coded law finishes with positive probability iff
the code has a ranking. -/
theorem forall_extinctionVector_ne_zero_iff_exists_ranking :
    (∀ R, (oneCounter c.pattern).extinctionVector c.law.rows R ≠ 0) ↔ ∃ L, c.IsRanking L := by
  constructor
  · intro h
    have key : ∀ s : Finset (ℕ × Fin m), ∃ L : List ((ℕ × Fin m) × ℕ),
        (∀ R ∈ s, ∃ x ∈ L, x.1 = R) ∧ ∀ x ∈ L, ∃ e ∈ c.entries x.1, e.1 ≠ 0 ∧
          (e.2 = none ∨ ∃ y ∈ L, e.2 = some y.1 ∧ y.2 < x.2) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | insert R s _ ih =>
        obtain ⟨L, h1, h2⟩ := ih
        obtain ⟨L', h1', h2'⟩ := c.exists_ranked_list (h R)
        refine ⟨L ++ L', fun S hS => ?_, fun x hx => ?_⟩
        · rcases Finset.mem_insert.1 hS with rfl | hS
          · obtain ⟨x, hx, h⟩ := h1'
            exact ⟨x, List.mem_append_right _ hx, h⟩
          · obtain ⟨x, hx, h⟩ := h1 S hS
            exact ⟨x, List.mem_append_left _ hx, h⟩
        · rcases List.mem_append.1 hx with hx | hx
          · obtain ⟨e, he, hw, h⟩ := h2 x hx
            exact ⟨e, he, hw, h.imp_right fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_left _ hy, h⟩⟩
          · obtain ⟨e, he, hw, h⟩ := h2' x hx
            exact ⟨e, he, hw, h.imp_right fun ⟨y, hy, h⟩ => ⟨y, List.mem_append_right _ hy, h⟩⟩
    obtain ⟨L, h1, h2⟩ := key (Finset.range (c.nBd + 1) ×ˢ Finset.univ)
    exact ⟨L, fun n hn φ => h1 _ (by simpa using hn), h2⟩
  · rintro ⟨L, h1, h2⟩
    refine c.forall_extinctionVector_ne_zero_of_le_nBd fun n hn φ => ?_
    obtain ⟨x, hx, hxR⟩ := h1 n (Nat.lt_succ_of_le hn) φ
    rw [← hxR]
    clear hxR
    induction hk : x.2 using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      subst hk
      intro h0
      obtain ⟨e, he, hw, h⟩ := h2 x hx
      obtain ⟨S, hS, hS0⟩ := (c.extinctionVector_eq_zero_iff _).1 h0 e he hw
      rcases h with h | ⟨y, hy, hyS, hlt⟩
      · rw [h] at hS
        exact Option.some_ne_none _ hS.symm
      · rw [hyS, Option.some.injEq] at hS
        subst hS
        exact ih _ hlt y hy rfl hS0

/-! ### The certificate for no -/

/-- The level `n` folded back below `s + p`: `n` itself below `s`, and `s + (n - s) mod p` from `s`
on; at `p = 0` it is `n`. -/
def foldLevel (s p n : ℕ) : ℕ := if n < s then n else s + (n - s) % p

theorem foldLevel_add {s p n : ℕ} (hn : s ≤ n) : foldLevel s p (n + p) = foldLevel s p n := by
  rw [foldLevel, foldLevel, if_neg (by omega), if_neg (by omega),
    show n + p - s = n - s + p by omega, Nat.add_mod_right]

theorem foldLevel_of_lt {s p n : ℕ} (hn : n < s + p) : foldLevel s p n = n := by
  rw [foldLevel]
  split_ifs with h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **A periodic set of rules that is not left** by a code, from the level `s ≥ n_∂` on with the
period `p > 0`: a list of rules with one below the level `s + p`, such that every entry of positive
weight of a rule below `s + n_∂ + p` whose folded rule is in the list has a reference whose folded
rule is in the list. -/
def IsPeriodicTrap (x : List (ℕ × Fin m) × ℕ × ℕ) : Prop :=
  (0 < x.2.2 ∧ c.nBd ≤ x.2.1) ∧ (∃ R ∈ x.1, R.1 < x.2.1 + x.2.2) ∧
    ∀ n < x.2.1 + c.nBd + x.2.2, ∀ φ, (foldLevel x.2.1 x.2.2 n, φ) ∈ x.1 →
      ∀ e ∈ c.entries (n, φ), e.1 ≠ 0 →
        ∃ S ∈ e.2.toList, (foldLevel x.2.1 x.2.2 S.1, S.2) ∈ x.1

/-- Every reference of a code rises by a bounded number of levels. -/
theorem exists_entries_le_add : ∃ U : ℕ, ∀ R, ∀ e ∈ c.entries R, ∀ S, e.2 = some S →
    S.1 ≤ R.1 + U := by
  obtain ⟨U, hU⟩ := c.pattern.exists_level_le_add
  refine ⟨U, fun R e he S hS => ?_⟩
  obtain ⟨g, t, -, -, h⟩ := c.exists_productionEquiv R
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 he
  obtain ⟨p, rfl⟩ := g.surjective i
  refine hU R p S ?_
  rw [(h p).1, hS]
  simp

/-- **The certificate for no**: some rule of a coded law never finishes iff the code has a periodic
set of rules that is not left. -/
theorem exists_extinctionVector_eq_zero_iff_exists_periodic :
    (∃ R, (oneCounter c.pattern).extinctionVector c.law.rows R = 0) ↔
      ∃ x, c.IsPeriodicTrap x := by
  classical
  constructor
  · rintro ⟨R₀, hR₀⟩
    obtain ⟨U, hU⟩ := c.exists_entries_le_add
    set q := (oneCounter c.pattern).extinctionVector c.law.rows with hq
    set W := c.nBd + U + 1 with hW
    -- two equal windows
    obtain ⟨i, i', hii', hg⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => fun (j : Fin W) (φ : Fin m) => decide (q (c.nBd + R₀.1 + i + j, φ) = 0))
    wlog hlt : i < i' generalizing i i'
    · exact this i' i hii'.symm hg.symm (lt_of_le_of_ne (not_lt.1 hlt) hii'.symm)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt hlt
    set s := c.nBd + R₀.1 + i with hs
    have hwin : ∀ j < W, ∀ φ, q (s + j, φ) = 0 ↔ q (s + j + (p + 1), φ) = 0 := fun j hj φ => by
      have h := congrFun (congrFun hg ⟨j, hj⟩) φ
      simp only [decide_eq_decide] at h
      have e : c.nBd + R₀.1 + i' + j = s + j + (p + 1) := by omega
      rw [e] at h
      exact h
    have hfold : ∀ n < s + (p + 1) + W, ∀ φ,
        q (foldLevel s (p + 1) n, φ) = 0 ↔ q (n, φ) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn φ
        by_cases h1 : n < s + (p + 1)
        · rw [foldLevel_of_lt h1]
        · obtain ⟨n', rfl⟩ : ∃ n', n = n' + (p + 1) := ⟨n - (p + 1), by omega⟩
          rw [foldLevel_add (by omega), ih n' (by omega) (by omega)]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ n' by omega)
          exact hwin j (by omega) φ
    have hfoldlt : ∀ n, foldLevel s (p + 1) n < s + (p + 1) := fun n => by
      rw [foldLevel]
      split_ifs with h
      · omega
      · have := Nat.mod_lt (n - s) (show p + 1 > 0 from Nat.succ_pos p)
        omega
    set A : List (ℕ × Fin m) :=
      ((Finset.range (s + (p + 1)) ×ˢ Finset.univ).filter fun R => q R = 0).toList with hA
    have hmem : ∀ R, R ∈ A ↔ R.1 < s + (p + 1) ∧ q R = 0 := fun R => by simp [hA]
    refine ⟨(A, s, p + 1), ⟨Nat.succ_pos p, by simp only; omega⟩,
      ⟨R₀, (hmem _).2 ⟨by omega, hR₀⟩, by simp only; omega⟩, fun n hn φ hnφ e he hw => ?_⟩
    simp only at hn hnφ ⊢
    have h0 : q (n, φ) = 0 := (hfold n (by omega) φ).1 ((hmem _).1 hnφ).2
    obtain ⟨S, hS, hS0⟩ := (c.extinctionVector_eq_zero_iff _).1 h0 e he hw
    have hSU := hU _ e he S hS
    simp only at hSU
    exact ⟨S, by simp [hS], (hmem _).2 ⟨hfoldlt _, (hfold S.1 (by omega) S.2).2 hS0⟩⟩
  · rintro ⟨⟨A, s, p⟩, ⟨hp, hs⟩, ⟨R, hR, hRlt⟩, hcl⟩
    simp only at hp hs hRlt hcl hR
    refine ⟨R, c.extinctionVector_eq_zero_of_closed
      (N := fun R => (foldLevel s p R.1, R.2) ∈ A) ?_ (by rwa [foldLevel_of_lt hRlt])⟩
    rintro ⟨n, φ⟩ hn
    simp only at hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h1 : n < s + c.nBd + p
      · intro e he hw
        obtain ⟨S, hS, hSA⟩ := hcl n h1 φ hn e he hw
        exact ⟨S, by simpa using hS, hSA⟩
      · obtain ⟨n', rfl⟩ : ∃ n', n = n' + p := ⟨n - p, by omega⟩
        rw [foldLevel_add (by omega)] at hn
        intro e he hw
        rw [c.entries_add (by omega)] at he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        obtain ⟨S, hS, hSA⟩ := ih n' (by omega) hn e' he' hw
        refine ⟨(S.1 + p, S.2), by simp [hS], ?_⟩
        have hSs : s ≤ S.1 := by
          rw [c.entries_of_le (by omega)] at he'
          obtain ⟨e'', -, rfl⟩ := List.mem_map.1 he'
          simp only [Option.map_eq_some_iff] at hS
          obtain ⟨T, -, rfl⟩ := hS
          simp only
          omega
        simp only
        rwa [foldLevel_add hSs]

end LinearOneCounterCode

/-! ### The decision -/

section Primrec

open Primrec

namespace LinearOneCounterCode

variable {m : ℕ}

theorem primrec_nBd : Primrec (nBd (m := m)) :=
  succ.comp (list_length.comp (snd.comp fst))

/-- The list of a row is a primitive recursive function of its code. -/
theorem _root_.PricedGrammars.LinearRowCode.primrec_toList :
    Primrec (LinearRowCode.toList (m := m)) :=
  list_cons.comp ((succ.comp (fst.comp fst)).pair (snd.comp fst)) snd

/-- The interior row is a primitive recursive function of the code and the index. -/
theorem primrec₂_interiorCode : Primrec₂ (interiorCode (m := m)) :=
  fin_app.comp (snd.comp fst) snd

/-- The rows of a rule are a primitive recursive function of the code and the rule. -/
theorem primrec₂_entries : Primrec₂ (entries (m := m)) := by
  have hb : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) =>
      (z.1.boundaryRow z.2.1 z.2.2).toList := by
    refine LinearRowCode.primrec_toList.comp (fin_app.comp ?_ (snd.comp snd))
    have h : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) =>
        ((z.1.1.1 :: z.1.1.2)[z.2.1]?).getD z.1.1.1 :=
      option_getD.comp (list_getElem?.comp (list_cons.comp (fst.comp (fst.comp fst))
        (snd.comp (fst.comp fst))) (fst.comp snd)) (fst.comp (fst.comp fst))
    exact h.of_eq fun z => (List.getD_eq_getElem?_getD ..).symm
  have hi : Primrec fun z : LinearOneCounterCode m × (ℕ × Fin m) =>
      (z.1.interiorCode z.2.2).toList.map fun e =>
        (e.1, e.2.map fun S => (z.2.1 - z.1.nBd + S.1, S.2)) := by
    refine list_map (LinearRowCode.primrec_toList.comp
      (primrec₂_interiorCode.comp fst (snd.comp snd))) ?_
    refine Primrec.pair (fst.comp snd) (option_map (snd.comp snd) ?_)
    exact Primrec.pair (nat_add.comp (nat_sub.comp (fst.comp (snd.comp (fst.comp fst)))
      (primrec_nBd.comp (fst.comp (fst.comp fst)))) (fst.comp snd)) (snd.comp snd)
  exact ite (nat_lt.comp (fst.comp snd) (primrec_nBd.comp fst)) hb hi

theorem primrecPred_isRanking :
    PrimrecPred fun z : LinearOneCounterCode m × List ((ℕ × Fin m) × ℕ) => z.1.IsRanking z.2 := by
  refine PrimrecPred.and ?_ ?_
  · refine (PrimrecPred.forall_mem_of (f := fun z : LinearOneCounterCode m × _ =>
      List.range (z.1.nBd + 1)) (R := fun z n => ∀ φ, ∃ x ∈ z.2, x.1 = (n, φ))
      (list_range.comp (succ.comp (primrec_nBd.comp fst))) (PrimrecPred.forall_fin
        (PrimrecPred.exists_mem_of (snd.comp (fst.comp fst)) ?_))).of_eq fun z => by simp
    exact Primrec.eq.comp (fst.comp snd) (Primrec.pair (snd.comp (fst.comp fst)) (snd.comp fst))
  · refine PrimrecPred.forall_mem_of snd (PrimrecPred.exists_mem_of
      (primrec₂_entries.comp (fst.comp fst) (fst.comp snd)) (PrimrecPred.and ?_
        (PrimrecPred.or ?_ (PrimrecPred.exists_mem_of (snd.comp (fst.comp fst))
          (PrimrecPred.and ?_ ?_)))))
    · exact (Primrec.eq.comp (fst.comp snd) (const 0)).not
    · exact Primrec.eq.comp (snd.comp snd) (const none)
    · exact Primrec.eq.comp (snd.comp (snd.comp fst)) (option_some.comp (fst.comp snd))
    · exact nat_lt.comp (snd.comp snd) (snd.comp (snd.comp (fst.comp fst)))

theorem primrec_foldLevel : Primrec fun z : (ℕ × ℕ) × ℕ => foldLevel z.1.1 z.1.2 z.2 :=
  ite (nat_lt.comp snd (fst.comp fst)) snd (nat_add.comp (fst.comp fst)
    (nat_mod.comp (nat_sub.comp snd (fst.comp fst)) (snd.comp fst)))

theorem primrecPred_isPeriodicTrap :
    PrimrecPred fun z : LinearOneCounterCode m × (List (ℕ × Fin m) × ℕ × ℕ) =>
      z.1.IsPeriodicTrap z.2 := by
  have hmem : PrimrecPred fun z : (List (ℕ × Fin m) × ℕ × ℕ) × (ℕ × Fin m) =>
      (foldLevel z.1.2.1 z.1.2.2 z.2.1, z.2.2) ∈ z.1.1 :=
    (PrimrecPred.exists_mem_of (fst.comp fst) (R := fun z b =>
      b = (foldLevel z.1.2.1 z.1.2.2 z.2.1, z.2.2)) (Primrec.eq.comp snd
        (Primrec.pair (primrec_foldLevel.comp ((snd.comp (fst.comp fst)).pair
          (fst.comp (snd.comp fst)))) (snd.comp (snd.comp fst))))).of_eq fun z => by simp
  refine PrimrecPred.and (PrimrecPred.and ?_ ?_) (PrimrecPred.and ?_ ?_)
  · exact nat_lt.comp (const 0) (snd.comp (snd.comp snd))
  · exact nat_le.comp (primrec_nBd.comp fst) (fst.comp (snd.comp snd))
  · exact PrimrecPred.exists_mem_of (fst.comp snd) (nat_lt.comp (fst.comp snd)
      (nat_add.comp (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst)))))
  · refine (PrimrecPred.forall_mem_of
      (f := fun z : LinearOneCounterCode m × (List (ℕ × Fin m) × ℕ × ℕ) =>
        List.range (z.2.2.1 + z.1.nBd + z.2.2.2))
      (R := fun z n => ∀ φ, ¬ (foldLevel z.2.2.1 z.2.2.2 n, φ) ∈ z.2.1 ∨
        ∀ e ∈ z.1.entries (n, φ), e.1 = 0 ∨
          ∃ S ∈ e.2.toList, (foldLevel z.2.2.1 z.2.2.2 S.1, S.2) ∈ z.2.1)
      (list_range.comp (nat_add.comp (nat_add.comp (fst.comp (snd.comp snd))
        (primrec_nBd.comp fst)) (snd.comp (snd.comp snd))))
      (PrimrecPred.forall_fin (PrimrecPred.or ?_ (PrimrecPred.forall_mem_of
        (primrec₂_entries.comp (fst.comp (fst.comp fst)) ((snd.comp fst).pair snd))
        (PrimrecPred.or ?_ (PrimrecPred.exists_mem_of ?_ ?_)))))).of_eq fun z => ?_
    · exact (hmem.comp ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))).not
    · exact Primrec.eq.comp (fst.comp snd) (const 0)
    · exact (option_casesOn (snd.comp snd) (const []) (list_cons.comp snd (const [])).to₂).of_eq
        fun z => by rcases z.2.2 with _ | S <;> rfl
    · exact hmem.comp ((snd.comp (fst.comp (fst.comp (fst.comp fst)))).pair snd)
    · simp only [List.mem_range]
      refine forall_congr' fun n => imp_congr_right fun _ => forall_congr' fun φ => ?_
      rw [← imp_iff_not_or]
      refine imp_congr_right fun _ => forall_congr' fun e => imp_congr_right fun _ => ?_
      exact or_iff_not_imp_left

/-- **Whether every rule of a coded linear one-counter law finishes with positive probability is a
computable predicate of the code.** -/
theorem computablePred_forall_extinctionVector_ne_zero :
    ComputablePred fun c : LinearOneCounterCode m =>
      ∀ R, (oneCounter c.pattern).extinctionVector c.law.rows R ≠ 0 := by
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨?_, ?_⟩
  · exact (REPred.of_primrecPred_exists primrecPred_isRanking).of_eq fun c =>
      c.forall_extinctionVector_ne_zero_iff_exists_ranking.symm
  · exact (REPred.of_primrecPred_exists primrecPred_isPeriodicTrap).of_eq fun c => by
      rw [← c.exists_extinctionVector_eq_zero_iff_exists_periodic]
      simp

end LinearOneCounterCode

end Primrec

end PricedGrammars

end
