/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.Star
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# An effective bound for a numerical semigroup of gcd one

For a finite nonempty set `s` of positive naturals with `s.gcd id = 1`, all bounded by `N`, and
`a₀ = s.min'`, every `m ≥ (a₀ − 1) · N` lies in `AddSubmonoid.closure s`: an effective threshold,
never smaller than the classical bound `(a₁ − 1)(a_k − 1)` (smallest and largest generator).
Compare `Nat.exists_mem_closure_of_ge`, whose threshold is only asserted to exist, and
`frobeniusNumber_pair`, which is effective for two coprime generators only.

## Main definitions

* `Nat.sumsAtMost` — the sums of at most `k` generators.
* `Nat.resid` — their residues modulo `a`.

## Main results

* `Nat.mem_closure_of_gcd_eq_one` — **the effective bound**, under the four hypotheses above
  (nonempty, positive, gcd one, bounded by `N`).
* `Nat.exists_int_sum_eq_one` — Bézout for a finite set of naturals of gcd one.
* `Nat.eq_univ_of_add_mem` — a finset of `ZMod a` (`a ≠ 0`) containing `0` and closed under
  translation by the residue of every generator of a gcd-one set is all of `ZMod a`.

## Modeling decisions

* Generators form a `Finset ℕ`; "gcd one" is `s.gcd id = 1`; the conclusion is membership in
  mathlib's `AddSubmonoid.closure`, i.e. a nonnegative integer combination.
* `Nat.sumsAtMost s k` counts sums of at most `k` generators with repetition, with the empty
  sum `0` included; `Nat.resid s a k` is its image in `ZMod a`.

## Scope

* The threshold `(a₀ − 1)·N` is an upper bound for the conductor, not the Frobenius number
  itself; it is not claimed to be sharp, and it is weaker than the classical bound
  `(a₁ − 1)(a_k − 1)` (smallest and largest generator), which is not proved here.
* Positivity of the generators is a hypothesis; the statement is for finite generating sets
  only.

## Implementation notes

The residues of the sums of at most `k` generators form an increasing chain in `ZMod a₀`, which
stabilises within `a₀ − 1` steps; the stable set is closed under translation by the generators'
residues and is therefore all of `ZMod a₀` (`Nat.eq_univ_of_add_mem`).

## References

A. Brauer, *On a problem of partitions*, Amer. J. Math. **64** (1942), 299–312.
J. B. Roberts, *Note on linear forms*, Proc. Amer. Math. Soc. **7** (1956).
Textbook source: J. L. Ramírez Alfonsín, *The Diophantine Frobenius Problem*, OUP 2005,
Chapter 3 (upper bounds for the Frobenius number).

## Tags

numerical semigroup, Frobenius number, conductor bound, gcd

-/

@[expose] public section

open scoped BigOperators

namespace Nat

/-! ## Sums of at most `k` generators -/

/-- The set of sums of at most `k` elements of `s`, with repetition. -/
def sumsAtMost (s : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => sumsAtMost s k ∪ s.biUnion fun b => (sumsAtMost s k).image (b + ·)

/-- **One more summand.** A sum of at most `k + 1` generators is either a sum of at
most `k`, or a generator added to one. -/
theorem mem_sumsAtMost_succ {s : Finset ℕ} {k m : ℕ} :
    m ∈ sumsAtMost s (k + 1) ↔
      m ∈ sumsAtMost s k ∨ ∃ b ∈ s, ∃ m' ∈ sumsAtMost s k, m = b + m' := by
  simp only [sumsAtMost, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (h | ⟨b, hb, m', hm', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, m', hm', rfl⟩
  · rintro (h | ⟨b, hb, m', hm', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, m', hm', rfl⟩

/-- The empty sum is a sum of at most `k` generators, for every `k`. -/
theorem zero_mem_sumsAtMost (s : Finset ℕ) (k : ℕ) : 0 ∈ sumsAtMost s k := by
  induction k with
  | zero => simp [sumsAtMost]
  | succ k ih => exact mem_sumsAtMost_succ.mpr (Or.inl ih)

/-- Allowing one more summand can only enlarge the set of sums reached. -/
theorem sumsAtMost_subset_succ (s : Finset ℕ) (k : ℕ) :
    sumsAtMost s k ⊆ sumsAtMost s (k + 1) :=
  fun _ hm => mem_sumsAtMost_succ.mpr (Or.inl hm)

/-- A sum of at most `k` generators lies in the additive submonoid they generate. -/
theorem mem_closure_of_mem_sumsAtMost {s : Finset ℕ} {k m : ℕ}
    (hm : m ∈ sumsAtMost s k) : m ∈ AddSubmonoid.closure (↑s : Set ℕ) := by
  induction k generalizing m with
  | zero =>
      rw [sumsAtMost, Finset.mem_singleton] at hm
      exact hm ▸ zero_mem _
  | succ k ih =>
      rcases mem_sumsAtMost_succ.mp hm with h | ⟨b, hb, m', hm', rfl⟩
      · exact ih h
      · exact add_mem (AddSubmonoid.subset_closure (by exact_mod_cast hb)) (ih hm')

/-- A sum of at most `k` generators, each at most `N`, is at most `k · N`. -/
theorem le_of_mem_sumsAtMost {s : Finset ℕ} {N : ℕ} (hN : ∀ a ∈ s, a ≤ N) {k m : ℕ}
    (hm : m ∈ sumsAtMost s k) : m ≤ k * N := by
  induction k generalizing m with
  | zero =>
      rw [sumsAtMost, Finset.mem_singleton] at hm
      omega
  | succ k ih =>
      rcases mem_sumsAtMost_succ.mp hm with h | ⟨b, hb, m', hm', rfl⟩
      · have := ih h
        nlinarith [Nat.zero_le N]
      · have h1 := hN b hb
        have h2 := ih hm'
        nlinarith

/-! ## The residues realised -/

variable {s : Finset ℕ} {a : ℕ}

/-- The residues mod `a` realised by sums of at most `k` generators. -/
noncomputable def resid (s : Finset ℕ) (a : ℕ) (k : ℕ) : Finset (ZMod a) :=
  (sumsAtMost s k).image (fun m : ℕ => ((m : ℕ) : ZMod a))

/-- Membership in the residue set: `x` is the class of some sum of at most `k`
generators. -/
theorem mem_resid {k : ℕ} {x : ZMod a} :
    x ∈ resid s a k ↔ ∃ m ∈ sumsAtMost s k, (m : ZMod a) = x := by
  simp [resid]

/-- Allowing one more summand can only enlarge the set of residues reached. -/
theorem resid_subset_succ (k : ℕ) : resid s a k ⊆ resid s a (k + 1) :=
  Finset.image_subset_image (sumsAtMost_subset_succ s k)

/-- **One more summand, in residues.** The recursion of
`Nat.mem_sumsAtMost_succ`, pushed forward to `ZMod a`. -/
theorem mem_resid_succ {k : ℕ} {x : ZMod a} :
    x ∈ resid s a (k + 1) ↔
      x ∈ resid s a k ∨ ∃ b ∈ s, ∃ y ∈ resid s a k, x = (b : ZMod a) + y := by
  constructor
  · rintro hx
    obtain ⟨m, hm, rfl⟩ := mem_resid.mp hx
    rcases mem_sumsAtMost_succ.mp hm with h | ⟨b, hb, m', hm', rfl⟩
    · exact Or.inl (mem_resid.mpr ⟨m, h, rfl⟩)
    · refine Or.inr ⟨b, hb, (m' : ZMod a), mem_resid.mpr ⟨m', hm', rfl⟩, ?_⟩
      push_cast
      ring
  · rintro (hx | ⟨b, hb, y, hy, rfl⟩)
    · exact resid_subset_succ k hx
    · obtain ⟨m', hm', rfl⟩ := mem_resid.mp hy
      refine mem_resid.mpr ⟨b + m', mem_sumsAtMost_succ.mpr (Or.inr ⟨b, hb, m', hm', rfl⟩), ?_⟩
      push_cast
      ring

/-- Once the chain of residues stops growing it never grows again. -/
theorem resid_eq_of_eq {k : ℕ} (h : resid s a (k + 1) = resid s a k) (t : ℕ) :
    resid s a (k + t) = resid s a k := by
  induction t with
  | zero => rfl
  | succ t ih =>
      ext x
      rw [show k + (t + 1) = (k + t) + 1 from by omega, mem_resid_succ, ih]
      conv_rhs => rw [← h]
      rw [mem_resid_succ]

/-- If the residue set has not stabilised by step `k` it has at least `k + 1`
elements — the counting that makes the bound effective. -/
theorem le_card_resid {N : ℕ}
    (h : ∀ k, k < N → resid s a (k + 1) ≠ resid s a k) :
    ∀ k, k ≤ N → k + 1 ≤ (resid s a k).card := by
  intro k
  induction k with
  | zero =>
      intro _
      have : (0 : ZMod a) ∈ resid s a 0 :=
        mem_resid.mpr ⟨0, zero_mem_sumsAtMost s 0, by push_cast; ring⟩
      exact Finset.card_pos.mpr ⟨0, this⟩
  | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : (resid s a k).card < (resid s a (k + 1)).card :=
        Finset.card_lt_card
          (lt_of_le_of_ne (resid_subset_succ k) fun hh => h k (by omega) hh.symm)
      omega

/-! ## Bézout for a `Finset` of naturals -/

/-- **Bézout.** A finite set of naturals with gcd one has `1` as an integer
combination of its elements. -/
theorem exists_int_sum_eq_one {s : Finset ℕ} (hgcd : s.gcd id = 1) :
    ∃ f : ℕ → ℤ, ∑ b ∈ s, f b * (b : ℤ) = 1 := by
  classical
  have hset : Nat.setGcd (↑s : Set ℕ) = 1 := by
    refine Nat.dvd_one.mp ?_
    rw [← hgcd]
    exact Finset.dvd_gcd fun b hb => Nat.setGcd_dvd_of_mem (by exact_mod_cast hb)
  have hspan : Ideal.span {((1 : ℕ) : ℤ)} = Ideal.span (Nat.cast '' (↑s : Set ℕ)) := by
    rw [← hset]
    exact Nat.span_singleton_setGcd _
  have hone : (1 : ℤ) ∈ Ideal.span (Nat.cast '' (↑s : Set ℕ)) := by
    rw [← hspan]
    simp
  have himg : Nat.cast '' (↑s : Set ℕ) = (↑(s.image (fun b : ℕ => (b : ℤ))) : Set ℤ) := by
    simp [Set.image_eq_range, Finset.coe_image]
  rw [himg] at hone
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp hone
  refine ⟨fun b => g ((b : ℕ) : ℤ), ?_⟩
  rw [← hg, Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
  exact Finset.sum_congr rfl fun b _ => by simp

/-! ## The stable residue set is everything -/

/-- A finite set of `ZMod a`, `a ≠ 0`, containing `0` and closed under translation by the residue of
each element of `s`, a finite set of naturals with `s.gcd id = 1`, is everything. The translations
generate a subgroup — closure under negation comes from translation being an injective self-map of a
finite set — and Bézout puts `1` in it. -/
theorem eq_univ_of_add_mem {s : Finset ℕ} {a : ℕ} [NeZero a] (hgcd : s.gcd id = 1)
    {T : Finset (ZMod a)} (h0 : (0 : ZMod a) ∈ T)
    (hclosed : ∀ b ∈ s, ∀ t ∈ T, t + ((b : ℕ) : ZMod a) ∈ T) : T = Finset.univ := by
  classical
  set G : AddSubgroup (ZMod a) :=
    { carrier := {y | ∀ t ∈ T, t + y ∈ T}
      zero_mem' := by intro t ht; simpa using ht
      add_mem' := by
        intro x y hx hy t ht
        have : t + x + y ∈ T := hy _ (hx t ht)
        simpa [add_assoc] using this
      neg_mem' := by
        intro y hy t ht
        have hsub : T.image (fun u => u + y) ⊆ T := by
          intro u hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
          exact hy w hw
        have hcard : (T.image (fun u => u + y)).card = T.card :=
          Finset.card_image_of_injective _ (add_left_injective y)
        have heq : T.image (fun u => u + y) = T := Finset.eq_of_subset_of_card_le hsub hcard.ge
        obtain ⟨w, hw, hwt⟩ := Finset.mem_image.mp (heq ▸ ht)
        have : t + -y = w := by rw [← hwt]; ring
        exact this ▸ hw } with hG
  have hgen : ∀ b ∈ s, ((b : ℕ) : ZMod a) ∈ G := fun b hb => hclosed b hb
  obtain ⟨f, hf⟩ := exists_int_sum_eq_one hgcd
  have hone : (1 : ZMod a) ∈ G := by
    have hcast : ((∑ b ∈ s, f b * (b : ℤ) : ℤ) : ZMod a) = ((1 : ℤ) : ZMod a) := by rw [hf]
    push_cast at hcast
    rw [← hcast]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    have : ((f b : ZMod a)) * (((b : ℕ) : ZMod a)) = (f b) • (((b : ℕ) : ZMod a)) := by
      rw [zsmul_eq_mul]
    rw [this]
    exact AddSubgroup.zsmul_mem _ (hgen b hb) _
  have hall : ∀ x : ZMod a, x ∈ G := by
    intro x
    have h1 : (x.val : ℕ) • (1 : ZMod a) = x := by
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [← h1]
    exact AddSubgroup.nsmul_mem _ hone _
  refine Finset.eq_univ_iff_forall.mpr fun x => ?_
  simpa using hall x 0 h0

/-! ## The effective bound -/

/-- **An effective threshold.** For a finite set of positive generators with
gcd one, all at most `N`, every integer at least `(min − 1)·N` lies in the
additive submonoid they generate.

Compare `Nat.exists_mem_closure_of_ge`, which gives the same conclusion with a threshold only
asserted to exist, and `frobeniusNumber_pair`, which names one for two coprime generators. -/
theorem mem_closure_of_gcd_eq_one {s : Finset ℕ} {N : ℕ} (hne : s.Nonempty)
    (hpos : ∀ b ∈ s, 0 < b) (hgcd : s.gcd id = 1) (hN : ∀ b ∈ s, b ≤ N)
    {m : ℕ} (hm : (s.min' hne - 1) * N ≤ m) :
    m ∈ AddSubmonoid.closure (↑s : Set ℕ) := by
  classical
  set a := s.min' hne with ha
  have hamem : a ∈ s := s.min'_mem hne
  have ha0 : 0 < a := hpos a hamem
  have : NeZero a := ⟨ha0.ne'⟩
  -- the chain of residues stabilises below `a`
  have hstop : ∃ k, k < a ∧ resid s a (k + 1) = resid s a k := by
    by_contra hcon
    have hgrow := le_card_resid (s := s) (a := a) (N := a)
      (fun k hk hh => hcon ⟨k, hk, hh⟩) a le_rfl
    have hle : (resid s a a).card ≤ Fintype.card (ZMod a) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    omega
  obtain ⟨k, hka, hstab⟩ := hstop
  have hconst : ∀ t, k ≤ t → resid s a t = resid s a k := by
    intro t ht
    obtain ⟨d, rfl⟩ : ∃ d, t = k + d := ⟨t - k, by omega⟩
    exact resid_eq_of_eq hstab d
  -- the stable set is closed under the generators, hence everything
  have h0 : (0 : ZMod a) ∈ resid s a k :=
    mem_resid.mpr ⟨0, zero_mem_sumsAtMost s k, by push_cast; ring⟩
  have hclosed : ∀ b ∈ s, ∀ t ∈ resid s a k, t + ((b : ℕ) : ZMod a) ∈ resid s a k := by
    intro b hb t ht
    rw [← hconst (k + 1) (by omega)]
    exact mem_resid_succ.mpr (Or.inr ⟨b, hb, t, ht, by ring⟩)
  have hfull : resid s a k = Finset.univ := eq_univ_of_add_mem hgcd h0 hclosed
  have hfull' : resid s a (a - 1) = Finset.univ := by
    rw [hconst (a - 1) (by omega), hfull]
  -- pick a representative of `m`'s residue and add multiples of `a`
  obtain ⟨m', hm'mem, hm'res⟩ :=
    mem_resid.mp (hfull' ▸ Finset.mem_univ ((m : ZMod a)))
  have hm'le : m' ≤ (a - 1) * N := le_of_mem_sumsAtMost hN hm'mem
  have hm'm : m' ≤ m := le_trans hm'le hm
  have hmod : m' ≡ m [MOD a] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hm'res
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hm'm).mp hmod
  have hmq : m = m' + a * q := by omega
  rw [hmq]
  refine add_mem (mem_closure_of_mem_sumsAtMost hm'mem) ?_
  have : a * q = q • a := by rw [smul_eq_mul, Nat.mul_comm]
  rw [this]
  exact nsmul_mem (AddSubmonoid.subset_closure (by exact_mod_cast hamem)) q

end Nat
