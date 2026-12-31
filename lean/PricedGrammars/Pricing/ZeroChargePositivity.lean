/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.ZeroChargeChart

/-!
# When the charged operator is positive, and the Jacobi first-positive round

At a charge `γ ≥ 0` and positive unnormalised shares, on a nonnegative state, the charged operator
at shares is positive at a rule exactly when some production of the rule has a positive production
charge (zero-reading `n/0 = 0`); it is zero exactly when every production charge is zero. Hence a
scheduled run updates a rule to a positive value exactly when it is scheduled and one of its
productions is positive, and leaves it otherwise. From the zero state under the synchronous
schedule, a rule that has a reach depth is positive at round `t ≥ 1` exactly when its reach depth
is at most `t − 1`: the first positive round is `1 + λ(R)`.

## Main results

* `ZeroCharge.chargedPhiAtShares_pos_iff`, `ZeroCharge.chargedPhiAtShares_eq_zero_iff` — the
  positivity characterisation of the operator, both directions.
* `ZeroCharge.chargedIter_succ_pos_iff` — one scheduled step, both directions.
* `ZeroCharge.chargedIter_jacobi_pos_iff` — Jacobi from zero: `0 < x_{t+1}(R) ↔ ReachWithin γ t R`.
* `ZeroCharge.chargedIter_jacobi_pos_iff_reachDepth` — positive exactly from round `1 + λ(R)`, for
  a rule with a reach depth (a rule without one is zero at every round,
  `ZeroCharge.chargedIter_jacobi_eq_zero_of_not_reach`).

* `ZeroCharge.reachDepth_le_iff` — reach depth at most `L` iff `ReachWithin γ L R`, when a reach
  depth exists.
* `ZeroCharge.isLeast_lstepGap_pos` — on a productive skeleton, at a terminal-positive charge, a
  share vector and a strictly positive `Γ`, the least `L` with `δ_L > 0` is `1 + max_R λ(R)`, and
  it is at most the number of rules.

## Modeling decisions

* The reach depth `λ(R)` is the least `j` with `ReachWithin γ j R` (`reachDepth`, `0` when none).
* The iff with `ReachWithin` asks that a depth exist, `reachDepth` being `0` when none does.
* The Jacobi schedule is the constant schedule `fun _ => Finset.univ`.

## Scope

Finite skeletons; a nonnegative charge and positive unnormalised shares; no productivity or
positivity at the productions without references is needed for the characterisations (a rule
with no reach depth stays zero: `ZeroCharge.chargedIter_jacobi_eq_zero_of_not_reach`).
-/

@[expose] public section

namespace PricedGrammars

namespace ZeroCharge

open Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}
variable {γ m : G.ProdFun}

/-- A production charge is positive exactly when the charge is, or a referenced rule is. Here `γ`
and `x` are nonnegative. -/
lemma prodCharge_pos_iff (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) {R : V} (p : G.Production R) :
    0 < G.prodCharge γ x p ↔ 0 < γ R p ∨ ∃ S, G.mult R p S ≠ 0 ∧ 0 < x S := by
  unfold Skeleton.prodCharge
  have hs : ∀ S ∈ Finset.univ, 0 ≤ (G.mult R p S : ℝ) * x S :=
    fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have h0 : ∀ S ∈ Finset.univ, (G.mult R p S : ℝ) * x S = 0 := fun S _ => by
      by_cases hS : G.mult R p S = 0
      · simp [hS]
      · have := le_antisymm (h2 S hS) (hx S)
        simp [this]
    have hz : γ R p = 0 := le_antisymm h1 (hγ R p)
    have : (0:ℝ) < γ R p + ∑ S, (G.mult R p S : ℝ) * x S := h
    rw [Finset.sum_eq_zero h0, hz] at this
    simp at this
  · rintro (h | ⟨S, hS, hxS⟩)
    · exact lt_of_lt_of_le h (le_add_of_nonneg_right (Finset.sum_nonneg hs))
    · refine add_pos_of_nonneg_of_pos (hγ R p) (Finset.sum_pos' hs
        ⟨S, Finset.mem_univ _, mul_pos ?_ hxS⟩)
      exact_mod_cast Nat.pos_of_ne_zero hS

/-- **The operator is positive exactly when some production charge is.** Here `m` is strictly
positive, and `γ` and `x` are nonnegative. -/
theorem chargedPhiAtShares_pos_iff (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    0 < G.chargedPhiAtShares γ m x R ↔ ∃ p : G.Production R, 0 < G.prodCharge γ x p := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => chargedPhiAtShares_pos_of_exists hm hγ hx p hp⟩
  by_contra hc
  push Not at hc
  have h0 : ∀ p : G.Production R, G.prodCharge γ x p = 0 := fun p =>
    le_antisymm (hc p) (prodCharge_nonneg hγ hx p)
  rw [chargedPhiAtShares_apply] at h
  simp [h0] at h

/-- **The operator is zero exactly when every production charge is zero** (zero-reading). Here `m`
is strictly positive, and `γ` and `x` are nonnegative. -/
theorem chargedPhiAtShares_eq_zero_iff (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) :
    G.chargedPhiAtShares γ m x R = 0 ↔ ∀ p : G.Production R, G.prodCharge γ x p = 0 := by
  have h0 := chargedPhiAtShares_nonneg (fun R p => (hm R p).le) hγ hx R
  have hp := chargedPhiAtShares_pos_iff hm hγ hx R
  constructor
  · intro h p
    refine le_antisymm ?_ (prodCharge_nonneg hγ hx p)
    by_contra hc
    exact absurd (hp.2 ⟨p, not_le.1 hc⟩) (by rw [h]; exact lt_irrefl _)
  · intro h
    refine le_antisymm (not_lt.1 fun hc => ?_) h0
    obtain ⟨p, hp'⟩ := hp.1 hc
    rw [h p] at hp'
    exact lt_irrefl _ hp'

/-- **Reach depth `λ(R)`**: the least `j` with `ReachWithin γ j R` (`0` when there is none). -/
noncomputable def reachDepth (γ : G.ProdFun) (R : V) : ℕ :=
  open Classical in sInf {j | ReachWithin γ j R}

variable [DecidableEq V]

/-- **One scheduled step, both directions**: a rule is positive after the step exactly when it is
scheduled and one of its production charges is positive, or it is not scheduled and was positive.
Here `m` is strictly positive, and `γ` and the start are nonnegative. -/
theorem chargedIter_succ_pos_iff (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (U : ℕ → Finset V) {x₀ : V → ℝ}
    (hx₀ : ∀ S, 0 ≤ x₀ S) (t : ℕ) (R : V) :
    0 < G.chargedIter γ m U x₀ (t + 1) R ↔
      (R ∈ U t ∧ ∃ p : G.Production R, 0 < G.prodCharge γ (G.chargedIter γ m U x₀ t) p) ∨
        (R ∉ U t ∧ 0 < G.chargedIter γ m U x₀ t R) := by
  rw [chargedIter_succ]
  by_cases h : R ∈ U t
  · simp only [h, true_and, not_true_eq_false, false_and, or_false]
    exact chargedPhiAtShares_pos_iff hm hγ
      (chargedIter_nonneg (fun R p => (hm R p).le) hγ U hx₀ t) R
  · simp [h]

/-- **The Jacobi round of positivity**: from the zero state, along the schedule updating every rule
every round, rule `R` is positive after round `t + 1` exactly when its reach depth is at most `t`.
Here `m` is strictly positive and `γ` is nonnegative. -/
theorem chargedIter_jacobi_pos_iff (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) (t : ℕ) (R : V) :
    0 < G.chargedIter γ m (fun _ => Finset.univ) 0 (t + 1) R ↔ ReachWithin γ t R := by
  have hnn := chargedIter_nonneg (fun R p => (hm R p).le) hγ (fun _ => Finset.univ)
    (x₀ := 0) (fun _ => le_rfl)
  induction t generalizing R with
  | zero =>
      rw [chargedIter_succ_pos_iff hm hγ (fun _ => Finset.univ) (x₀ := 0) (fun _ => le_rfl)]
      simp only [Finset.mem_univ, true_and, not_true_eq_false, false_and, or_false]
      refine exists_congr fun p => ?_
      rw [prodCharge_pos_iff hγ (hnn 0) p]
      simp [chargedIter_zero]
  | succ j ih =>
      rw [chargedIter_succ_pos_iff hm hγ (fun _ => Finset.univ) (x₀ := 0) (fun _ => le_rfl)]
      simp only [Finset.mem_univ, true_and, not_true_eq_false, false_and, or_false]
      change _ ↔ (∃ p : G.Production R, 0 < γ R p) ∨
        ∃ (p : G.Production R) (S : V), G.mult R p S ≠ 0 ∧ ReachWithin γ j S
      simp only [prodCharge_pos_iff hγ (hnn (j + 1)) _]
      constructor
      · rintro ⟨p, hp | ⟨S, hS, hx⟩⟩
        · exact Or.inl ⟨p, hp⟩
        · exact Or.inr ⟨p, S, hS, (ih S).1 hx⟩
      · rintro (⟨p, hp⟩ | ⟨p, S, hS, hr⟩)
        · exact ⟨p, Or.inl hp⟩
        · exact ⟨p, Or.inr ⟨S, hS, (ih S).2 hr⟩⟩

/-- **The first positive round is `1 + λ(R)`** (and the rule is zero through round `λ(R)`): for a
rule with some finite reach depth, from the zero state under the Jacobi schedule, the rule is
positive after round `t` exactly when `1 + λ(R) ≤ t`. A rule with no finite reach depth is zero at
every round (`chargedIter_jacobi_eq_zero_of_not_reach`). Here `m` is strictly positive and `γ` is
nonnegative. -/
theorem chargedIter_jacobi_pos_iff_reachDepth (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {R : V} (hR : ∃ j, ReachWithin γ j R) (t : ℕ) :
    0 < G.chargedIter γ m (fun _ => Finset.univ) 0 t R ↔ reachDepth γ R + 1 ≤ t := by
  have hmem : ReachWithin γ (reachDepth γ R) R := by
    classical
    exact Nat.sInf_mem (s := {j | ReachWithin γ j R}) hR
  have hle : ∀ j, ReachWithin γ j R → reachDepth γ R ≤ j := fun j hj => by
    classical
    exact Nat.sInf_le (s := {j | ReachWithin γ j R}) hj
  cases t with
  | zero => simp [chargedIter_zero]
  | succ t =>
      rw [chargedIter_jacobi_pos_iff hm hγ]
      exact ⟨fun h => by have := hle t h; omega,
        fun h => reachWithin_mono_le (by omega) hmem⟩

/-- A rule with no finite reach depth is zero at every round of the Jacobi run from zero (every rule
updated every round). Here `m` is strictly positive and `γ` is nonnegative. -/
theorem chargedIter_jacobi_eq_zero_of_not_reach (hm : ∀ R (p : G.Production R), 0 < m R p)
    (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {R : V} (hR : ¬ ∃ j, ReachWithin γ j R) (t : ℕ) :
    G.chargedIter γ m (fun _ => Finset.univ) 0 t R = 0 := by
  have hnn := chargedIter_nonneg (fun R p => (hm R p).le) hγ (fun _ => Finset.univ)
    (x₀ := 0) (fun _ => le_rfl) t R
  refine le_antisymm (not_lt.1 fun h => hR ?_) hnn
  cases t with
  | zero => exact absurd h (by simp)
  | succ t => exact ⟨t, (chargedIter_jacobi_pos_iff hm hγ t R).1 h⟩

omit [DecidableEq V] in
/-- **Reach depth at most `L` iff `ReachWithin γ L R`**, when a reach depth exists. -/
theorem reachDepth_le_iff {R : V} (hR : ∃ j, ReachWithin γ j R) (L : ℕ) :
    reachDepth γ R ≤ L ↔ ReachWithin γ L R := by
  classical
  have hmem : ReachWithin γ (reachDepth γ R) R := Nat.sInf_mem (s := {j | ReachWithin γ j R}) hR
  constructor
  · exact fun h => reachWithin_mono_le h hmem
  · exact fun h => Nat.sInf_le (s := {j | ReachWithin γ j R}) h

omit [DecidableEq V] in
/-- The `0`-step floor is `0`. -/
theorem lstepGap_lstepSum_zero [DecidableEq V] [Nonempty V] (M : Matrix V V ℝ) (d Γ : V → ℝ) :
    lstepGap Γ (lstepSum M d 0) = 0 := by
  simp [lstepGap, lstepSum]

omit [DecidableEq V] in
/-- **The least positive floor.** At a terminal-positive charge and a share vector, with `Γ`
strictly positive, the least `L` with `δ_L > 0` is `1 + max_R λ(R)`, and that is at most the number
of rules. Here `G` is productive. -/
theorem isLeast_lstepGap_pos [DecidableEq V] [Nonempty V] (hG : G.Productive)
    (hγ : IsTerminalPositive G γ) (hm : G.IsShareVector m) {Γ : V → ℝ} (hpos : ∀ R, 0 < Γ R) :
    IsLeast {L : ℕ | 0 < lstepGap Γ (lstepSum (G.meanMat γ m Γ) (G.chargePerNodeOfOutput γ m Γ) L)}
      (1 + Finset.univ.sup (reachDepth γ)) ∧
      1 + Finset.univ.sup (reachDepth γ) ≤ Fintype.card V := by
  have key : ∀ L : ℕ, 0 < lstepGap Γ (lstepSum (G.meanMat γ m Γ)
      (G.chargePerNodeOfOutput γ m Γ) (L + 1)) ↔ Finset.univ.sup (reachDepth γ) ≤ L := by
    intro L
    rw [lstepGap_succ_pos_iff hγ hm hpos L, Finset.sup_le_iff]
    exact forall_congr' fun R => ((reachDepth_le_iff (exists_reachWithin hG hγ R) L).symm).trans
      (by simp)
  refine ⟨⟨?_, fun L hL => ?_⟩, ?_⟩
  · rw [Set.mem_ofPred_eq, Nat.add_comm]
    exact (key _).2 le_rfl
  · cases L with
    | zero =>
      rw [Set.mem_ofPred_eq, lstepGap_lstepSum_zero] at hL
      exact absurd hL (lt_irrefl _)
    | succ L => have := (key L).1 hL; omega
  · have hs : Finset.univ.sup (reachDepth γ) ≤ Fintype.card V - 1 :=
      Finset.sup_le fun R _ => (reachDepth_le_iff (exists_reachWithin hG hγ R) _).2
        (exists_reachWithin_card hG hγ R)
    have := Fintype.card_pos (α := V)
    omega

end ZeroCharge

end PricedGrammars
