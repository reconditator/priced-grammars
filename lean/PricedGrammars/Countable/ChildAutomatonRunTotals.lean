/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import PricedGrammars.DerivationLaw.BranchingProcess.AutomatonRow

/-!
# Sums over the runs of a child automaton, and automata side by side

A child automaton moves from state to state, emits children at every transition and stops or goes
on. This module reads sums over its runs: the probability that it stops, the expected total of a
charge on the transitions over the runs that stop, and expectations of multiplicative functions of
the emitted children. Each such sum is computed one transition at a time, and each lies below every
solution of the corresponding one-transition inequality. The module also puts a family of automata
side by side as one automaton, with the same runs from every state.

## Main definitions

* `ChildAutomaton.stopMass` — the probability that the automaton stops from a state.
* `ChildAutomaton.Run.total` — the total of a function of the transitions along a run.
* `ChildAutomaton.sigma` — a family of automata side by side.

## Main results

* `ChildAutomaton.tsum_run_eq` — a sum over the runs, split at the first transition.
* `ChildAutomaton.tsum_rowLaw_mul` — sums against the automaton row are sums over the runs.
* `ChildAutomaton.tsum_mass_mul_total_le` — the expected total over the runs that stop is at most
  every solution of the one-transition inequality; no hypothesis on stopping.
* `ChildAutomaton.tsum_mass_mul_total_eq` — it solves the one-transition equation at every state
  from which the automaton stops almost surely.
* `ChildAutomaton.stopMass_sigma`, `ChildAutomaton.rowLaw_sigma`,
  `ChildAutomaton.tsum_mass_mul_total_sigma` — side by side, each automaton keeps its probability of
  stopping, its row and its expected totals.

## Modeling decisions

* A run is finite by definition: it ends at a stopping transition. A sum over the runs therefore
  leaves out what happens when the automaton never stops.
* Totals and masses are read in `[0, ∞]`.
* The states form any type; a finite automaton is the case of finitely many. Every state has
  finitely many transitions, as `ChildAutomaton` asks.

## Scope

* The one-transition equation of the expected total is proved only where the automaton stops almost
  surely.
* Nothing is said here about the skeletons in which an automaton stands for a rule.

## Tags

child automaton, run, almost sure stopping, expected total
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace ChildAutomaton

variable {σ W : Type*} {A : ChildAutomaton σ W}

/-- The number of moves of a run before its stopping transition. -/
def Run.moves : ∀ {i : σ}, A.Run i → ℕ
  | _, .stop _ _ => 0
  | _, .step _ _ r => r.moves + 1

/-- The **total of a function of the transitions along a run**: the sum of its values at the
transitions the run takes. -/
def Run.total (e : ∀ i, A.Transition i → ℝ≥0∞) : ∀ {i : σ}, A.Run i → ℝ≥0∞
  | i, .stop t _ => e i t
  | i, .step t _ r => e i t + r.total e

variable (A) in
/-- The **probability that the automaton stops** from a state: the mass of its runs. -/
def stopMass (i : σ) : ℝ≥0∞ := ∑' r : A.Run i, r.mass

/-- The runs from a state are the stopping transitions and the moves followed by a run. -/
def runEquiv (i : σ) : A.Run i ≃
    (Σ t : A.Transition i, PLift (A.next i t = none) ⊕
      Σ j : σ, PLift (A.next i t = some j) × A.Run j) where
  toFun
    | .stop t h => ⟨t, .inl ⟨h⟩⟩
    | .step t h r => ⟨t, .inr ⟨_, ⟨h⟩, r⟩⟩
  invFun
    | ⟨t, .inl h⟩ => .stop t h.down
    | ⟨t, .inr ⟨_, h, r⟩⟩ => .step t h.down r
  left_inv r := by cases r <;> rfl
  right_inv x := by
    obtain ⟨t, h | ⟨j, h, r⟩⟩ := x <;> rfl

/-- **A sum over the runs, split at the first transition**: a stopping transition contributes its
own term, a move to `j` the sum over the runs from `j`. -/
theorem tsum_run_eq {i : σ} {F : A.Run i → ℝ≥0∞} {u : A.Transition i → ℝ≥0∞}
    {v : A.Transition i → ∀ j, A.Run j → ℝ≥0∞} (hu : ∀ t h, F (.stop t h) = u t)
    (hv : ∀ t j (h : A.next i t = some j) (r : A.Run j), F (.step t h r) = v t j r) :
    ∑' r, F r = ∑ t, (A.next i t).elim (u t) fun j => ∑' r, v t j r := by
  rw [← (runEquiv i).symm.tsum_eq F, ENNReal.tsum_sigma', tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, ENNReal.tsum_sigma']
  have h1 : ∀ h : PLift (A.next i t = none), F ((runEquiv i).symm ⟨t, .inl h⟩) = u t :=
    fun h => hu t h.down
  have h2 : ∀ (j : σ) (x : PLift (A.next i t = some j) × A.Run j),
      F ((runEquiv i).symm ⟨t, .inr ⟨j, x⟩⟩) = v t j x.2 := fun j x => hv t j x.1.down x.2
  simp only [h1, h2]
  cases hn : A.next i t with
  | none =>
    have : Unique (PLift ((none : Option σ) = none)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
    have h0 : ∀ j, IsEmpty (PLift ((none : Option σ) = some j) × A.Run j) :=
      fun j => ⟨fun x => nomatch x.1.down⟩
    simp
  | some k =>
    have : IsEmpty (PLift ((some k : Option σ) = none)) := ⟨fun h => nomatch h.down⟩
    rw [tsum_eq_single k fun j hj => ?_]
    · have : Unique (PLift ((some k : Option σ) = some k)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
      rw [ENNReal.tsum_prod']
      simp
    · have : IsEmpty (PLift ((some k : Option σ) = some j) × A.Run j) :=
        ⟨fun x => hj (Option.some.inj x.1.down).symm⟩
      simp

/-- The expectation of a multiplicative function of the emitted children, split at the first
transition. -/
theorem tsum_mass_mul_mult_eq {φ : (W →₀ ℕ) → ℝ≥0∞} (hφ : ∀ m n, φ (m + n) = φ m * φ n) (i : σ) :
    ∑' r : A.Run i, r.mass * φ r.mult = ∑ t, ENNReal.ofReal (A.prob i t) *
      (φ (A.emit i t) * (A.next i t).elim 1 fun j => ∑' r : A.Run j, r.mass * φ r.mult) := by
  rw [tsum_run_eq (u := fun t => ENNReal.ofReal (A.prob i t) * φ (A.emit i t))
    (v := fun t j r => ENNReal.ofReal (A.prob i t) * (φ (A.emit i t) * (r.mass * φ r.mult)))
    (fun t h => rfl) fun t j h r => by simp only [Run.mass, Run.mult, hφ]; ring]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases A.next i t <;> simp [ENNReal.tsum_mul_left]

/-- The expectation of a multiplicative function of the emitted children is at most every solution
of its one-transition inequality. -/
theorem tsum_mass_mul_mult_le {φ : (W →₀ ℕ) → ℝ≥0∞} (hφ : ∀ m n, φ (m + n) = φ m * φ n)
    {z : σ → ℝ≥0∞} (hz : ∀ i, ∑ t, ENNReal.ofReal (A.prob i t) *
      (φ (A.emit i t) * (A.next i t).elim 1 z) ≤ z i) (i : σ) :
    ∑' r : A.Run i, r.mass * φ r.mult ≤ z i := by
  have key : ∀ n i, ∑' r : A.Run i, (if r.moves < n then r.mass * φ r.mult else 0) ≤ z i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      rw [tsum_run_eq (u := fun t => ENNReal.ofReal (A.prob i t) * φ (A.emit i t))
        (v := fun t j r => ENNReal.ofReal (A.prob i t) *
          (φ (A.emit i t) * if r.moves < n then r.mass * φ r.mult else 0))
        (fun t h => by simp [Run.moves, Run.mass, Run.mult]) fun t j h r => by
          simp only [Run.moves, Run.mass, Run.mult, hφ, add_lt_add_iff_right]
          split_ifs
          · ring
          · simp]
      refine (Finset.sum_le_sum fun t _ => ?_).trans (hz i)
      cases A.next i t with
      | none => simp
      | some j =>
        simp only [Option.elim, ENNReal.tsum_mul_left]
        gcongr
        exact ih j
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (key (s.sup Run.moves + 1) i)
  refine le_trans (Finset.sum_le_sum fun r hr => ?_) (ENNReal.sum_le_tsum s)
  rw [if_pos (Nat.lt_succ_of_le (Finset.le_sup (f := Run.moves) hr))]

/-- The probabilities out of a state sum to one in `[0, ∞]`. -/
theorem sum_ofReal_prob (i : σ) : ∑ t, ENNReal.ofReal (A.prob i t) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => A.prob_nonneg i t, A.sum_prob, ENNReal.ofReal_one]

/-- The probability that the automaton stops, split at the first transition. -/
theorem stopMass_eq (i : σ) :
    A.stopMass i = ∑ t, ENNReal.ofReal (A.prob i t) * (A.next i t).elim 1 A.stopMass := by
  have h := tsum_mass_mul_mult_eq (A := A) (φ := fun _ => 1) (fun _ _ => (one_mul 1).symm) i
  simp only [mul_one, one_mul] at h
  exact h

/-- The probability that the automaton stops is at most one. -/
theorem stopMass_le_one (i : σ) : A.stopMass i ≤ 1 := by
  have h := tsum_mass_mul_mult_le (A := A) (φ := fun _ => 1) (fun _ _ => (one_mul 1).symm)
    (z := fun _ => 1) (fun i => by
      refine le_of_eq (Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (sum_ofReal_prob (A := A) i))
      cases A.next i t <;> simp) i
  simpa [stopMass] using h

/-- From a state where the automaton stops almost surely, every move of positive probability leads
to such a state. -/
theorem stopMass_eq_one_of_next {i j : σ} (hi : A.stopMass i = 1) {t : A.Transition i}
    (ht : ENNReal.ofReal (A.prob i t) ≠ 0) (hn : A.next i t = some j) : A.stopMass j = 1 := by
  classical
  refine le_antisymm (stopMass_le_one j) (not_lt.1 fun hj => ?_)
  have hle : ∀ t, ENNReal.ofReal (A.prob i t) * (A.next i t).elim 1 A.stopMass ≤
      ENNReal.ofReal (A.prob i t) := fun t => by
    refine mul_le_of_le_one_right' ?_
    cases A.next i t with
    | none => exact le_rfl
    | some k => exact stopMass_le_one k
  have hlt : ENNReal.ofReal (A.prob i t) * (A.next i t).elim 1 A.stopMass <
      ENNReal.ofReal (A.prob i t) := by
    rw [hn]
    calc _ < ENNReal.ofReal (A.prob i t) * 1 :=
          (ENNReal.mul_lt_mul_iff_right ht ENNReal.ofReal_ne_top).2 hj
      _ = _ := mul_one _
  have : A.stopMass i < 1 := by
    refine (?_ : A.stopMass i < ∑ t, ENNReal.ofReal (A.prob i t)).trans_eq (sum_ofReal_prob i)
    rw [stopMass_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ t),
      ← Finset.add_sum_erase _ (fun t => ENNReal.ofReal (A.prob i t)) (Finset.mem_univ t)]
    exact ENNReal.add_lt_add_of_lt_of_le
      (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)
        (Finset.sum_le_sum fun t _ => hle t)) hlt (Finset.sum_le_sum fun t _ => hle t)
  exact this.ne hi

/-- **Sums against the automaton row** are sums over the runs. -/
theorem tsum_rowLaw_mul [DecidableEq W] (i : σ) (f : (W →₀ ℕ) → ℝ≥0∞) :
    ∑' b, A.rowLaw i b * f b = ∑' r : A.Run i, r.mass * f r.mult := by
  simp only [rowLaw, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [tsum_eq_single r.mult fun b hb => by rw [if_neg hb.symm, zero_mul], if_pos rfl]

/-- The total mass of the automaton row is the probability that it stops. -/
theorem tsum_rowLaw [DecidableEq W] (i : σ) : ∑' b, A.rowLaw i b = A.stopMass i := by
  simpa [stopMass] using tsum_rowLaw_mul (A := A) i fun _ => 1

/-! ### Expected totals over the runs that stop -/

/-- The expected total over the runs that stop, split at the first transition. -/
theorem tsum_mass_mul_total_eq_sum (e : ∀ i, A.Transition i → ℝ≥0∞) (i : σ) :
    ∑' r : A.Run i, r.mass * r.total e = ∑ t, ENNReal.ofReal (A.prob i t) *
      (e i t * (A.next i t).elim 1 A.stopMass +
        (A.next i t).elim 0 fun j => ∑' r : A.Run j, r.mass * r.total e) := by
  rw [tsum_run_eq (u := fun t => ENNReal.ofReal (A.prob i t) * e i t)
    (v := fun t j r => ENNReal.ofReal (A.prob i t) * (e i t * r.mass + r.mass * r.total e))
    (fun t h => rfl) fun t j h r => by simp only [Run.mass, Run.total]; ring]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases A.next i t <;> simp [ENNReal.tsum_mul_left, ENNReal.tsum_add, stopMass]

/-- **The expected total solves the one-transition equation** at a state from which the automaton
stops almost surely. -/
theorem tsum_mass_mul_total_eq (e : ∀ i, A.Transition i → ℝ≥0∞) {i : σ} (hi : A.stopMass i = 1) :
    ∑' r : A.Run i, r.mass * r.total e = ∑ t, ENNReal.ofReal (A.prob i t) *
      (e i t + (A.next i t).elim 0 fun j => ∑' r : A.Run j, r.mass * r.total e) := by
  rw [tsum_mass_mul_total_eq_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : ENNReal.ofReal (A.prob i t) = 0
  · simp [ht]
  · cases hn : A.next i t with
    | none => simp
    | some j => simp [stopMass_eq_one_of_next hi ht hn]

/-- **The expected total over the runs that stop is at most every solution of the one-transition
inequality**, whatever the probability that the
automaton stops. -/
theorem tsum_mass_mul_total_le (e : ∀ i, A.Transition i → ℝ≥0∞) {z : σ → ℝ≥0∞}
    (hz : ∀ i, ∑ t, ENNReal.ofReal (A.prob i t) * (e i t + (A.next i t).elim 0 z) ≤ z i) (i : σ) :
    ∑' r : A.Run i, r.mass * r.total e ≤ z i := by
  have key : ∀ n i, ∑' r : A.Run i, (if r.moves < n then r.mass * r.total e else 0) ≤ z i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      have hrun : ∑' r : A.Run i, (if r.moves < n + 1 then r.mass * r.total e else 0) =
          ∑ t, (A.next i t).elim (ENNReal.ofReal (A.prob i t) * e i t) fun j => ∑' r : A.Run j,
            ENNReal.ofReal (A.prob i t) *
              (if r.moves < n then e i t * r.mass + r.mass * r.total e else 0) :=
        tsum_run_eq (fun t h => by simp [Run.moves, Run.mass, Run.total]) fun t j h r => by
          simp only [Run.moves, Run.mass, Run.total, add_lt_add_iff_right]
          split_ifs
          · ring
          · simp
      rw [hrun]
      refine (Finset.sum_le_sum fun t _ => ?_).trans (hz i)
      cases A.next i t with
      | none => simp
      | some j =>
        simp only [Option.elim, ENNReal.tsum_mul_left]
        gcongr
        calc ∑' r : A.Run j, (if r.moves < n then e i t * r.mass + r.mass * r.total e else 0)
            ≤ ∑' r : A.Run j,
                (e i t * r.mass + if r.moves < n then r.mass * r.total e else 0) :=
              ENNReal.tsum_le_tsum fun r => by split_ifs <;> simp
          _ = e i t * A.stopMass j +
                ∑' r : A.Run j, (if r.moves < n then r.mass * r.total e else 0) := by
              rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, stopMass]
          _ ≤ e i t + z j :=
              add_le_add (mul_le_of_le_one_right' (stopMass_le_one j)) (ih j)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  refine le_trans ?_ (key (s.sup Run.moves + 1) i)
  refine le_trans (Finset.sum_le_sum fun r hr => ?_) (ENNReal.sum_le_tsum s)
  rw [if_pos (Nat.lt_succ_of_le (Finset.le_sup (f := Run.moves) hr))]

/-- A total whose terms are a charge plus an additive reading of the emitted children is the total
charge plus the reading of all children the run emits. -/
theorem Run.total_add_emit (c : ∀ i, A.Transition i → ℝ≥0∞) {ψ : (W →₀ ℕ) → ℝ≥0∞}
    (hψ : ∀ m n, ψ (m + n) = ψ m + ψ n) {i : σ} (r : A.Run i) :
    r.total (fun i t => c i t + ψ (A.emit i t)) = r.total c + ψ r.mult := by
  induction r with
  | stop t h => rfl
  | step t h r ih => simp only [Run.total, Run.mult, hψ, ih]; ring

/-! ### Automata side by side -/

section Sigma

variable {ι : Type*} {τ : ι → Type*}

/-- A **family of automata side by side**: the states are the pairs of an index and a state of its
automaton, and every transition stays in its automaton. -/
def sigma (B : ∀ a, ChildAutomaton (τ a) W) : ChildAutomaton (Σ a, τ a) W where
  Transition x := (B x.1).Transition x.2
  transitionFintype x := (B x.1).transitionFintype x.2
  prob x := (B x.1).prob x.2
  prob_nonneg x := (B x.1).prob_nonneg x.2
  sum_prob x := (B x.1).sum_prob x.2
  emit x := (B x.1).emit x.2
  next x t := ((B x.1).next x.2 t).map (Sigma.mk x.1)

variable (B : ∀ a, ChildAutomaton (τ a) W)

/-- A run of one automaton of the family, read as a run side by side. -/
def Run.toSigma {a : ι} : ∀ {i : τ a}, (B a).Run i → (sigma B).Run ⟨a, i⟩
  | _, .stop t h => .stop (A := sigma B) t (by simp [sigma, h])
  | _, .step t h r => .step (A := sigma B) t (by simp [sigma, h]) r.toSigma

theorem Run.toSigma_injective {a : ι} {i : τ a} :
    Function.Injective (Run.toSigma B : (B a).Run i → _) := by
  intro r
  induction r with
  | stop t h =>
    intro r' hr
    cases r' with
    | stop t' h' => injection hr with _ ht; subst ht; rfl
    | step t' h' r' => injection hr
  | step t h r ih =>
    intro r' hr
    cases r' with
    | stop t' h' => injection hr
    | step t' h' r' =>
      injection hr with _ hj ht hrr
      subst ht
      obtain rfl := Option.some.inj (h.symm.trans h')
      rw [ih (eq_of_heq hrr)]

theorem Run.toSigma_surjective {x : Σ a, τ a} (r : (sigma B).Run x) :
    ∃ r' : (B x.1).Run x.2, r'.toSigma B = r := by
  induction r with
  | @stop x t h => exact ⟨.stop t (Option.map_eq_none_iff.1 h), rfl⟩
  | @step x y t h r ih =>
    obtain ⟨r', hr'⟩ := ih
    obtain ⟨j, hj, hy⟩ := Option.map_eq_some_iff.1 h
    subst hy
    subst hr'
    exact ⟨.step t hj r', rfl⟩

/-- The runs of one automaton of the family are its runs side by side. -/
def runSigmaEquiv (a : ι) (i : τ a) : (B a).Run i ≃ (sigma B).Run ⟨a, i⟩ :=
  Equiv.ofBijective (Run.toSigma B)
    ⟨Run.toSigma_injective B, fun r => Run.toSigma_surjective B r⟩

theorem Run.mass_toSigma {a : ι} {i : τ a} (r : (B a).Run i) : (r.toSigma B).mass = r.mass := by
  induction r with
  | stop t h => rfl
  | step t h r ih => simp only [toSigma, Run.mass, ih]; rfl

theorem Run.mult_toSigma {a : ι} {i : τ a} (r : (B a).Run i) : (r.toSigma B).mult = r.mult := by
  induction r with
  | stop t h => rfl
  | step t h r ih => simp only [toSigma, Run.mult, ih]; rfl

theorem Run.total_toSigma (e : ∀ x, (sigma B).Transition x → ℝ≥0∞) {a : ι} {i : τ a}
    (r : (B a).Run i) : (r.toSigma B).total e = r.total fun i t => e ⟨a, i⟩ t := by
  induction r with
  | stop t h => rfl
  | step t h r ih => simp only [toSigma, Run.total, ih]

/-- Side by side, every automaton keeps its probability of stopping. -/
theorem stopMass_sigma (a : ι) (i : τ a) : (sigma B).stopMass ⟨a, i⟩ = (B a).stopMass i := by
  rw [stopMass, ← (runSigmaEquiv B a i).tsum_eq]
  exact tsum_congr fun r => Run.mass_toSigma B r

/-- Side by side, every automaton keeps its row. -/
theorem rowLaw_sigma [DecidableEq W] (a : ι) (i : τ a) :
    (sigma B).rowLaw ⟨a, i⟩ = (B a).rowLaw i := by
  funext b
  rw [rowLaw, ← (runSigmaEquiv B a i).tsum_eq]
  refine tsum_congr fun r => ?_
  change (if (r.toSigma B).mult = b then (r.toSigma B).mass else 0) = _
  rw [Run.mult_toSigma, Run.mass_toSigma]

/-- Side by side, every automaton keeps its expected totals over the runs that stop. -/
theorem tsum_mass_mul_total_sigma (e : ∀ x, (sigma B).Transition x → ℝ≥0∞) (a : ι) (i : τ a) :
    ∑' r : (sigma B).Run ⟨a, i⟩, r.mass * r.total e =
      ∑' r : (B a).Run i, r.mass * r.total fun i t => e ⟨a, i⟩ t := by
  rw [← (runSigmaEquiv B a i).tsum_eq]
  refine tsum_congr fun r => ?_
  change (r.toSigma B).mass * (r.toSigma B).total e = _
  rw [Run.mass_toSigma, Run.total_toSigma]

end Sigma

end ChildAutomaton

end PricedGrammars
