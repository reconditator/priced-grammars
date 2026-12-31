/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Computability.ArithmeticalHierarchy
public import PricedGrammars.Classical.Computability.FractionCode
import Mathlib.Data.List.GetD
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import PricedGrammars.Classical.Computability.EventSequence
import PricedGrammars.Classical.Computability.LocalRecursion

/-!
# Levels of a value read by its cuts

A point of `[0, ∞]` that no computation approximates may still have a level: the level of the
question "does the fraction `q` lie below it". A value read from below has this question at the
first level, and each change of side costs one level. Together with a finite conjunction, which
costs none, this places any quantity that is built from finitely many such values at a time.

## Main results

* `ComputablePred.isSigma`, `ComputablePred.isPi` — a computable question is at every level.
* `ArithmeticalHierarchy.IsSigma.of_le` — the levels increase.
* `ArithmeticalHierarchy.IsSigma.forall_mem_list` — "at every entry of this finite list" does not
  raise the level, from the first level on.
* `ENNReal.isSigma_cut_below_of_above`, `ENNReal.isSigma_cut_above_of_below` — from the fractions
  below a value to those above it, and back, one level higher.
* `ENNReal.isSigma_cut_below_iSup` — a supremum over a coded index keeps the level, from the first
  level on.
* `ENNReal.isPi_forall_le_of_cuts` — "at every index the one value lies below the other", for two
  values with the fractions below each at level `n + 1`, is `Π⁰ₙ₊₂`.
* `ArithmeticalHierarchy.exists_isPiComplete_infinite_forall_eq_false` — over the codes of programs,
  a `Π⁰₃`-complete question of the form "infinitely many of these searches never succeed", where
  every search succeeds at most once.
* `ArithmeticalHierarchy.IsPiComplete.exists_forall_not` — from a `Π⁰ₙ₊₁`-complete question, one at
  the next level: "at no `m`" over a computable double family of codes.

## Modeling decisions

* A cut is asked at the finite fractions, named by pairs of numbers.
* A search is a computable sequence of truth values.

## Scope

* The cuts of one value or of a family; no claim is made that a level is attained by a cut.

## Tags

arithmetical hierarchy, Dedekind cut, semicomputable, finite conjunction, normal form
-/

@[expose] public section

open Nat.Partrec Encodable
open scoped ENNReal

universe u v

/-- **A computable question is at every level `Σ⁰ₙ`.** -/
theorem ComputablePred.isSigma {α : Type*} [Primcodable α] {p : α → Prop} (h : ComputablePred p) :
    ∀ n, ArithmeticalHierarchy.IsSigma n p
  | 0 => h
  | n + 1 => (ComputablePred.isSigma h n).succ

/-- **A computable question is at every level `Π⁰ₙ`.** -/
theorem ComputablePred.isPi {α : Type*} [Primcodable α] {p : α → Prop} (h : ComputablePred p)
    (n : ℕ) : ArithmeticalHierarchy.IsPi n p :=
  ArithmeticalHierarchy.isSigma_not_iff.1 (h.not.isSigma n)

namespace ArithmeticalHierarchy

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β] {n : ℕ}

/-- **The levels increase**, over any number of steps. -/
theorem IsSigma.of_le {p : α → Prop} {m : ℕ} (h : IsSigma n p) (hnm : n ≤ m) : IsSigma m p := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- **A finite conjunction does not raise the level**: for a `Σ⁰ₙ₊₁` question on pairs, "it holds at
every entry of this list" is `Σ⁰ₙ₊₁`. -/
theorem IsSigma.forall_mem_list {p : α → β → Prop}
    (h : IsSigma (n + 1) fun x : α × β ↦ p x.1 x.2) :
    IsSigma (n + 1) fun x : α × List β ↦ ∀ b ∈ x.2, p x.1 b := by
  obtain ⟨r, hr, hp⟩ := h
  have hr' : IsPi n fun x : (α × β) × ℕ ↦ r x.1 x.2 := hr
  have h1 : ComputablePred fun x : (α × List β) × List (β × ℕ) ↦ x.2.map Prod.fst = x.1.2 := by
    have hm : Computable fun x : (α × List β) × List (β × ℕ) ↦ x.2.map Prod.fst :=
      Computable.list_map Computable.snd (Computable.fst.comp Computable.snd).to₂
    refine ComputablePred.computable_iff.2 ⟨_, Primrec.eq.decide.to_comp.comp
      (Computable.encode.comp hm) (Computable.encode.comp (Computable.snd.comp Computable.fst)), ?_⟩
    funext x
    simp [encode_inj]
  have h2 : IsPi n fun x : (α × List β) × List (β × ℕ) ↦ ∀ e ∈ x.2, r (x.1.1, e.1) e.2 := by
    cases n with
    | zero =>
      obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.1
        (isSigma_not_iff.2 hr' : ComputablePred _)
      have he' : ∀ x : (α × β) × ℕ, r x.1 x.2 ↔ f x = false := fun x ↦ by
        have := congrFun he x
        rw [← not_iff_not, Bool.not_eq_false]
        exact iff_of_eq this
      refine isSigma_not_iff.1 (ComputablePred.not (ComputablePred.computable_iff.2
        ⟨fun x ↦ x.2.all fun e ↦ !f ((x.1.1, e.1), e.2), Computable.list_all Computable.snd
          (Primrec.not.to_comp.comp (hf.comp (((Computable.fst.comp (Computable.fst.comp
            Computable.fst)).pair (Computable.fst.comp Computable.snd)).pair
              (Computable.snd.comp Computable.snd)))).to₂, ?_⟩))
      funext x
      simp only [List.all_eq_true, Bool.not_eq_true']
      exact propext (forall₂_congr fun e _ ↦ he' ((x.1.1, e.1), e.2))
    | succ n =>
      have hmem : ComputablePred fun y : ((α × List β) × List (β × ℕ)) × (β × ℕ) ↦
          y.2 ∉ y.1.2 := by
        refine ComputablePred.computable_iff.2 ⟨fun y ↦ y.1.2.all fun e ↦
          !decide (encode e = encode y.2), Computable.list_all (Computable.snd.comp Computable.fst)
            (Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp (Computable.encode.comp
              Computable.snd) (Computable.encode.comp (Computable.snd.comp
                Computable.fst)))).to₂, ?_⟩
        funext y
        simp only [List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, encode_inj]
        exact propext ⟨fun h e he hc ↦ h (hc ▸ he), fun h hc ↦ h _ hc rfl⟩
      refine (IsPi.forall (p := fun (x : (α × List β) × List (β × ℕ)) (e : β × ℕ) ↦
        e ∉ x.2 ∨ r (x.1.1, e.1) e.2) ((hmem.isPi _).or
          (hr'.comp (f := fun y : ((α × List β) × List (β × ℕ)) × (β × ℕ) ↦
            ((y.1.1.1, y.2.1), y.2.2)) (((Computable.fst.comp (Computable.fst.comp
              Computable.fst)).pair (Computable.fst.comp Computable.snd)).pair
                (Computable.snd.comp Computable.snd))))).of_eq fun x ↦ ?_
      exact forall_congr' fun e ↦ by tauto
  refine (IsPi.exists (p := fun (x : α × List β) (L : List (β × ℕ)) ↦
    L.map Prod.fst = x.2 ∧ ∀ e ∈ L, r (x.1, e.1) e.2) ((h1.isPi n).and h2)).of_eq fun x ↦ ?_
  constructor
  · rintro ⟨L, hL, he⟩ b hb
    rw [← hL] at hb
    obtain ⟨e, heL, rfl⟩ := List.mem_map.1 hb
    exact (hp (x.1, e.1)).2 ⟨e.2, he e heL⟩
  · intro hx
    choose! k hk using fun b hb ↦ (hp (x.1, b)).1 (hx b hb)
    refine ⟨x.2.map fun b ↦ (b, k b), by simp [Function.comp_def], fun e he ↦ ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact hk b hb

/-- **From a complete question to one at the next level**: for a `Π⁰ₙ₊₁`-complete question on the
codes of programs there is a computable double family of codes on which "at no `m`" is
`Π⁰ₙ₊₂`-complete. -/
theorem IsPiComplete.exists_forall_not {q : Code → Prop} (hq : IsPiComplete (n + 1) q) :
    ∃ g : Code × ℕ → Code, Computable g ∧
      IsPiComplete (n + 2) fun c : Code ↦ ∀ m, ¬ q (g (c, m)) := by
  obtain ⟨p, hp⟩ := exists_isSigmaComplete_code (n + 1)
  obtain ⟨r, hr, h⟩ := isPi_succ_iff.1 hp.not.1
  obtain ⟨g, hg, hgr⟩ := hq.2 (fun x : Code × ℕ ↦ ¬ r x.1 x.2) (isPi_not_iff.2 hr)
  exact ⟨g, hg, hp.not.of_eq fun c ↦ (h c).trans (forall_congr' fun m ↦ by
    rw [← hgr (c, m), not_not])⟩

/-- **Infinitely many searches that never succeed**: over the codes of programs there is a
computable family of searches, each successful at most once, for which "infinitely many of the
searches of `c` never succeed" is `Π⁰₃`-complete. -/
theorem exists_isPiComplete_infinite_forall_eq_false : ∃ ev : Code × ℕ → ℕ → Bool,
    Computable₂ ev ∧ (∀ x k l, ev x k = true → ev x l = true → k = l) ∧
      IsPiComplete 3 fun c ↦ {m | ∀ k, ev (c, m) k = false}.Infinite := by
  obtain ⟨ev, hev, he⟩ := exists_isPiComplete_forall_finite_events
  -- the list `L` coded by `m` proposes, for every `i` below its length, the stage `L[i]` after the
  -- last event of the `i`-th sequence; `bad` says that stage `k` refutes one of the proposals
  let bad : Code × ℕ → ℕ → Bool := fun x k ↦
    (List.range (Denumerable.ofNat (List ℕ) x.2).length).any fun i ↦
      (decide ((Denumerable.ofNat (List ℕ) x.2).getD i 0 ≤ k) && ev (x.1, i) k) ||
        !(decide ((Denumerable.ofNat (List ℕ) x.2).getD i 0 = 0) ||
          ev (x.1, i) ((Denumerable.ofNat (List ℕ) x.2).getD i 0 - 1))
  have hbad : Computable₂ bad := by
    have hL : Computable fun y : (Code × ℕ) × ℕ ↦ Denumerable.ofNat (List ℕ) y.1.2 :=
      (Primrec.ofNat _).to_comp.comp (Computable.snd.comp Computable.fst)
    have hi : Computable fun z : ((Code × ℕ) × ℕ) × ℕ ↦
        (Denumerable.ofNat (List ℕ) z.1.1.2).getD z.2 0 :=
      (Primrec.list_getD 0).to_comp.comp (hL.comp Computable.fst) Computable.snd
    have hc : Computable fun z : ((Code × ℕ) × ℕ) × ℕ ↦ (z.1.1.1, z.2) :=
      (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair Computable.snd
    exact (Computable.list_any (Primrec.list_range.to_comp.comp (Computable.list_length.comp hL))
      (Primrec.or.to_comp.comp (Primrec.and.to_comp.comp (Primrec.nat_le.decide.to_comp.comp hi
        (Computable.snd.comp Computable.fst)) (hev.comp hc (Computable.snd.comp Computable.fst)))
        (Primrec.not.to_comp.comp (Primrec.or.to_comp.comp (Primrec.eq.decide.to_comp.comp hi
          (Computable.const 0)) (hev.comp hc (Primrec.pred.to_comp.comp hi))))).to₂).to₂
  let good : Code → ℕ → Prop := fun c m ↦ ∀ i < (Denumerable.ofNat (List ℕ) m).length,
    (∀ k, (Denumerable.ofNat (List ℕ) m).getD i 0 ≤ k → ev (c, i) k = false) ∧
      ((Denumerable.ofNat (List ℕ) m).getD i 0 = 0 ∨
        ev (c, i) ((Denumerable.ofNat (List ℕ) m).getD i 0 - 1) = true)
  have hgood : ∀ c m, (∀ k, bad (c, m) k = false) ↔ good c m := by
    intro c m
    simp only [bad, good, List.any_eq_false, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or,
      not_and, Bool.not_eq_true]
    constructor
    · intro h i hi
      refine ⟨fun k hk ↦ (h k i hi).1 hk, ?_⟩
      by_contra hc
      rw [not_or, Bool.not_eq_true] at hc
      exact absurd hc.2 (by simpa using (h 0 i hi).2 hc.1)
    · intro h k i hi
      refine ⟨(h i hi).1 k, fun h0 ↦ ?_⟩
      simpa using (h i hi).2.resolve_left h0
  -- two good proposals agree wherever both speak
  have huniq : ∀ c i s s', (∀ k, s ≤ k → ev (c, i) k = false) → (s = 0 ∨ ev (c, i) (s - 1) = true) →
      (∀ k, s' ≤ k → ev (c, i) k = false) → (s' = 0 ∨ ev (c, i) (s' - 1) = true) → s = s' := by
    intro c i s s' h1 h2 h3 h4
    rcases lt_trichotomy s s' with h | h | h
    · have := h1 (s' - 1) (by omega)
      rcases h4 with h4 | h4
      · omega
      · simp [this] at h4
    · exact h
    · have := h3 (s - 1) (by omega)
      rcases h2 with h2 | h2
      · omega
      · simp [this] at h2
  have hiff : ∀ c, {m | good c m}.Infinite ↔ ∀ i, {t | ev (c, i) t = true}.Finite := by
    intro c
    constructor
    · intro h i
      have hinj : Set.InjOn (fun m ↦ (Denumerable.ofNat (List ℕ) m).length) {m | good c m} := by
        intro m hm m' hm' hl
        have hl' : (Denumerable.ofNat (List ℕ) m).length = (Denumerable.ofNat (List ℕ) m').length :=
          hl
        have : Denumerable.ofNat (List ℕ) m = Denumerable.ofNat (List ℕ) m' := by
          refine List.ext_getElem hl' fun j h1 h2 ↦ ?_
          have a := hm j h1
          have b := hm' j h2
          rw [List.getD_eq_getElem _ _ h1] at a
          rw [List.getD_eq_getElem _ _ h2] at b
          exact huniq c j _ _ a.1 a.2 b.1 b.2
        simpa using congrArg encode this
      obtain ⟨l, ⟨m, hm, rfl⟩, hl⟩ := (h.image hinj).exists_gt i
      refine (Set.finite_lt_nat ((Denumerable.ofNat (List ℕ) m).getD i 0)).subset fun t ht ↦ ?_
      by_contra hc
      have := (hm i hl).1 t (not_lt.1 hc)
      simp [this] at ht
    · intro h
      have hs : ∀ i, ∃ s, (∀ k, s ≤ k → ev (c, i) k = false) ∧
          (s = 0 ∨ ev (c, i) (s - 1) = true) := by
        intro i
        classical
        have hex : ∃ s, ∀ k, s ≤ k → ev (c, i) k = false := by
          obtain ⟨b, hb⟩ := (h i).bddAbove
          refine ⟨b + 1, fun k hk ↦ ?_⟩
          by_contra hc
          have : k ≤ b := hb (show ev (c, i) k = true by simpa using hc)
          omega
        refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
        by_cases h0 : Nat.find hex = 0
        · exact Or.inl h0
        · right
          by_contra hc
          refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) fun k hk ↦ ?_
          rcases Nat.lt_or_ge k (Nat.find hex) with hl | hl
          · have : k = Nat.find hex - 1 := by omega
            rw [this]; simpa using hc
          · exact Nat.find_spec hex k hl
      choose s hs1 hs2 using hs
      refine Set.infinite_of_injective_forall_mem
        (f := fun l ↦ encode ((List.range l).map s)) (fun l l' e ↦ ?_) fun l i hi ↦ ?_
      · simpa using congrArg List.length (encode_injective e)
      · simp only [Denumerable.ofNat_encode, List.length_map, List.length_range] at hi ⊢
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]
        simpa using ⟨hs1 i, hs2 i⟩
  -- keep only the first refutation
  refine ⟨fun x k ↦ bad x k && (List.range k).all fun j ↦ !bad x j, ?_, ?_, he.of_eq fun c ↦ ?_⟩
  · exact (Primrec.and.to_comp.comp hbad (Computable.list_all (Primrec.list_range.to_comp.comp
      Computable.snd) (Primrec.not.to_comp.comp (hbad.comp (Computable.fst.comp Computable.fst)
        Computable.snd)).to₂)).to₂
  · intro x k l hk hl
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hk hl
    rcases lt_trichotomy k l with h | h | h
    · simp [hl.2 k h] at hk
    · exact h
    · simp [hk.2 l h] at hl
  · rw [← hiff c]
    refine iff_of_eq (congrArg Set.Infinite (Set.ext fun m ↦ ?_))
    refine (hgood c m).symm.trans ⟨fun h k ↦ by simp [h k], fun h k ↦ ?_⟩
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_contra hc
      have := h k
      simp only [Bool.and_eq_false_iff] at this
      rcases this with h1 | h1
      · exact hc h1
      · rw [List.all_eq_false] at h1
        obtain ⟨j, hj, hj'⟩ := h1
        exact hj' (by simpa using ih j (List.mem_range.1 hj))

end ArithmeticalHierarchy

namespace ENNReal

open ArithmeticalHierarchy

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β] {n : ℕ}

/-- The order between two named fractions is a computable question. -/
theorem computablePred_ofFracCode_some_lt {f g : α → ℕ × ℕ} (hf : Computable f)
    (hg : Computable g) :
    ComputablePred fun a ↦ ofFracCode (some (f a)) < ofFracCode (some (g a)) :=
  ComputablePred.computable_iff.2 ⟨fun a ↦ FracCode.blt (some (f a)) (some (g a)),
    FracCode.primrec₂_blt.to_comp.comp (Computable.option_some.comp hf)
      (Computable.option_some.comp hg), funext fun _ ↦ propext FracCode.blt_iff.symm⟩

/-- **From the fractions below a value to those above it, one level higher.** -/
theorem isSigma_cut_above_of_below {x : α → ℝ≥0∞}
    (h : IsSigma n fun p : α × (ℕ × ℕ) ↦ ofFracCode (some p.2) < x p.1) :
    IsSigma (n + 1) fun p : α × (ℕ × ℕ) ↦ x p.1 < ofFracCode (some p.2) := by
  refine (IsPi.exists (p := fun (p : α × (ℕ × ℕ)) (q : ℕ × ℕ) ↦
    ofFracCode (some q) < ofFracCode (some p.2) ∧ ¬ ofFracCode (some q) < x p.1)
    (((computablePred_ofFracCode_some_lt Computable.snd (Computable.snd.comp
      Computable.fst)).isPi n).and (isPi_not_iff.2 (h.comp ((Computable.fst.comp
        Computable.fst).pair Computable.snd))))).of_eq fun p ↦ ?_
  constructor
  · rintro ⟨q, hq, hx⟩
    exact (not_lt.1 hx).trans_lt hq
  · intro hx
    obtain ⟨q, h1, h2⟩ := exists_ofFracCode_some_btwn hx
    exact ⟨q, h2, not_lt.2 h1.le⟩

/-- **From the fractions above a value to those below it, one level higher.** -/
theorem isSigma_cut_below_of_above {x : α → ℝ≥0∞}
    (h : IsSigma n fun p : α × (ℕ × ℕ) ↦ x p.1 < ofFracCode (some p.2)) :
    IsSigma (n + 1) fun p : α × (ℕ × ℕ) ↦ ofFracCode (some p.2) < x p.1 := by
  refine (IsPi.exists (p := fun (p : α × (ℕ × ℕ)) (q : ℕ × ℕ) ↦
    ofFracCode (some p.2) < ofFracCode (some q) ∧ ¬ x p.1 < ofFracCode (some q))
    (((computablePred_ofFracCode_some_lt (Computable.snd.comp Computable.fst)
      Computable.snd).isPi n).and (isPi_not_iff.2 (h.comp ((Computable.fst.comp
        Computable.fst).pair Computable.snd))))).of_eq fun p ↦ ?_
  constructor
  · rintro ⟨q, hq, hx⟩
    exact hq.trans_le (not_lt.1 hx)
  · intro hx
    obtain ⟨q, h1, h2⟩ := exists_ofFracCode_some_btwn hx
    exact ⟨q, h1, not_lt.2 h2.le⟩

/-- **The fractions below a supremum over a coded index are at the level of those below the
members**, at each level `Σ⁰ₙ₊₁`. -/
theorem isSigma_cut_below_iSup {y : α → β → ℝ≥0∞}
    (h : IsSigma (n + 1) fun p : (α × β) × (ℕ × ℕ) ↦ ofFracCode (some p.2) < y p.1.1 p.1.2) :
    IsSigma (n + 1) fun p : α × (ℕ × ℕ) ↦ ofFracCode (some p.2) < ⨆ b, y p.1 b :=
  (IsSigma.exists (p := fun (p : α × (ℕ × ℕ)) (b : β) ↦ ofFracCode (some p.2) < y p.1 b)
    (h.comp (f := fun x : (α × (ℕ × ℕ)) × β ↦ ((x.1.1, x.2), x.1.2))
      (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        (Computable.snd.comp Computable.fst)))).of_eq fun _ ↦ lt_iSup_iff.symm

/-- **"At every index the one value lies below the other" is `Π⁰ₙ₊₂`**, for two families of points
of `[0, ∞]` with the fractions below each at the level `Σ⁰ₙ₊₁`. -/
theorem isPi_forall_le_of_cuts {x y : α → β → ℝ≥0∞}
    (hy : IsSigma (n + 1) fun p : (α × β) × (ℕ × ℕ) ↦ ofFracCode (some p.2) < y p.1.1 p.1.2)
    (hx : IsSigma (n + 1) fun p : (α × β) × (ℕ × ℕ) ↦ ofFracCode (some p.2) < x p.1.1 p.1.2) :
    IsPi (n + 2) fun a ↦ ∀ b, y a b ≤ x a b := by
  have hf : Computable fun z : α × (β × (ℕ × ℕ)) ↦ ((z.1, z.2.1), z.2.2) :=
    (Computable.fst.pair (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)
  refine (IsPi.forall (p := fun (a : α) (z : β × (ℕ × ℕ)) ↦
    ¬ ofFracCode (some z.2) < y a z.1 ∨ ofFracCode (some z.2) < x a z.1)
    ((isPi_not_iff.2 (hy.comp hf)).succ.or (hx.comp hf).isPi_succ)).of_eq fun a ↦ ?_
  refine ⟨fun h b ↦ ?_, fun h z ↦ ?_⟩
  · by_contra hlt
    obtain ⟨q, h1, h2⟩ := exists_ofFracCode_some_btwn (not_le.1 hlt)
    exact (h (b, q)).elim (fun h ↦ h h2) fun h ↦ lt_asymm h h1
  · by_cases hz : ofFracCode (some z.2) < y a z.1
    · exact Or.inr (hz.trans_le (h z.1))
    · exact Or.inl hz

end ENNReal
