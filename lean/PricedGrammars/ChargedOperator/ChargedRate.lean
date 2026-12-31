/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.ChargedOperator.Epochs
public import PricedGrammars.Classical.Order.TsumMax
public import PricedGrammars.Solver.SolverCalculus
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.ChargedSolveDynamics

/-!
# Two-sided geometric envelopes for the charged operator at shares

The charged operator at shares `Φ_{γ,m}` at a positive charge `γ` and positive unnormalised shares
`m` is concave through the origin and takes a strictly positive value at the zero state on a
skeleton. Those two facts alone force a *global* two-sided linear rate around a
nonnegative fixed point `Γ̄`: with the floor modulus

    `υ_min = min_R Φ_{γ,m}(0)(R)/Γ̄(R)`,

the distance below `Γ̄` and the excess above `Γ̄` are each multiplied by `(1 − υ_min)` across every
epoch of the schedule, in whatever order the coordinates are recomputed inside the epoch.

This file is the counterpart, at a general charge and share vector, of the rate theory at unit
shares `m ≡ 1`: nothing here is obtained by specialising that theory, because at a general `(γ, m)`
the two operators are unrelated; the inductions are redone against the charged concavity and
monotonicity inputs.

## Main results

* `ChargedRate.chargedFloorModulus_mul_le` — `υ_min·Γ̄ ≤ Φ_{γ,m}(0)` pointwise: the modulus really
  is a modulus of the floor. `ChargedRate.chargedFloorModulus_nonneg`,
  `ChargedRate.chargedFloorModulus_le_one` and `ChargedRate.div_le_chargedFloorModulus` place it
  in `[0, 1]` and bound it below by `c/B` for any uniform floor `c ≤ Φ_{γ,m}(0)` and any uniform
  cap `Γ̄ ≤ B`.
* `ChargedRate.floorModulus_bounds` — the bundle, on a productive skeleton at a positive charge and
  a share vector: `υ_min ∈ (0, 1]`, `υ_min ≥ γ_min/Γ̄_max` and `υ_min ≥ γ_min/max_R bnd_{γ,m}(R)`
  for the structural bound `bnd_{γ,m}`, the last of which is available before any solved charge is
  computed.
* `ChargedRate.chargedPhiAtShares_smul_fixedPoint_le_sub` — the scaling inequality above a fixed
  point, `Φ_{γ,m}(s·Γ̄) ≤ s·Γ̄ − (s−1)·Φ_{γ,m}(0)` for `s ≥ 1`.
* `ChargedRate.smul_le_chargedIter_of_isEpoch`,
  `ChargedRate.chargedIter_gap_geometric_of_isEpoch` — the per-epoch envelope from below,
  `Γ̄ − y_{b j} ≤ (1−δ)^j·Γ̄`, along ANY sequence of consecutive epochs.
* `ChargedRate.chargedIter_smul_le_of_isEpoch`,
  `ChargedRate.chargedIter_smul_gap_geometric_of_isEpoch` — the per-epoch envelope from
  above, `y_{b j} − Γ̄ ≤ (1−δ)^j·(a−1)·Γ̄` from the start `a·Γ̄`.
* `ChargedRate.chargedIter_start_mono` — the scheduled run is monotone in its start;
  `ChargedRate.chargedIter_trial_envelopes` — hence the two-sided envelope from any nonnegative
  start below `a·Γ̄`.
* `ChargedRate.iterate_envelopes`, `ChargedRate.epoch_envelopes`, `ChargedRate.warmStart_envelopes`
  — the packaged statements at the floor modulus, at a positive charge and a share vector:
  synchronously on the iterates `Φ_{γ,m}^{[j]}`, per epoch from the zero state and from `a·Γ̄`, and
  per epoch from an arbitrary trial state under `a·Γ̄`.

## Modeling decisions

* **The modulus is an argument of the core theorems.** Every rate theorem below takes an abstract
  `δ` with `0 ≤ δ ≤ 1` and `δ·Γ̄ ≤ Φ_{γ,m}(0)`; the named modulus `G.chargedFloorModulus γ m Γ`
  enters only in the packaged statements, which prove those three side conditions for it. A
  caller holding a better (larger) modulus gets the better rate from the same theorem.
* **Per epoch, not per step.** The envelopes are stated at the ends of a sequence of consecutive
  epochs. Steps taken before the first boundary are allowed and only help, the run from
  below being monotone and the run from above antitone.
* **The start `a·Γ̄` is written `fun S => a * Γ S`** rather than `a • Γ`; the two are the same
  term, and the explicit form is the one the later statements use.
* **The empty rule type is not excluded.** With no rule the modulus is `0` by the junk-value
  convention of a real infimum over an empty family, which is still in `[0, 1]`, and every
  pointwise claim is vacuous; no nonemptiness hypothesis is therefore needed by the rate
  theorems.

## Scope

The rate proved here is the *linear* one carried by the floor modulus; no quadratic or superlinear
acceleration is proved, and no lower bound on the rate (no sharpness) is claimed. Existence and
uniqueness of the nonnegative fixed point are not proved here — `Γ̄` is a hypothesis. The
structural-bound clause bounds the modulus below by a quantity computable from the skeleton, the
charge and the unnormalised shares; it does not claim that quantity is the best such bound.
Convergence of the scheduled run to `Γ̄` is not restated: only the two envelopes are.

## Tags

harmonic mean, fixed point, asynchronous iteration, epoch, geometric rate, concavity
-/

@[expose] public section

namespace PricedGrammars

namespace ChargedRate

open Skeleton Epochs

section Floor

variable {V : Type*} [Fintype V] {G : Skeleton V} {γ m : G.ProdFun}

/-- The value at the zero state is below a nonnegative fixed point: `Φ_{γ,m}(0) ≤ Γ`. Here `γ` is a
positive charge and `m` unnormalised shares. -/
theorem chargedPhiAtShares_zero_le (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ :
    V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) : G.chargedPhiAtShares γ m 0 R ≤ Γ R := by
  have h := chargedPhiAtShares_mono_of_nonneg (x := (0 : V → ℝ)) (y := Γ) hγ hm (fun _ =>
      le_rfl) hΓ.1 R
  rwa [hΓ.2 R] at h

/-- The floor modulus is below every per-rule ratio `Φ_{γ,m}(0)(R)/x(R)`. -/
theorem chargedFloorModulus_le_div (γ m : G.ProdFun) (x : V → ℝ) (R : V) :
    G.chargedFloorModulus γ m x ≤ G.chargedPhiAtShares γ m 0 R / x R := by
  rw [G.chargedFloorModulus_eq]
  exact ciInf_le (Set.finite_range _).bddBelow R

/-- The floor modulus is nonnegative. Here `γ` and `m` are nonnegative, as is the reference vector
`x`. -/
theorem chargedFloorModulus_nonneg (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p)
    (hm : ∀ R (p : G.Production R), 0 ≤ m R p) {x : V → ℝ} (hx : ∀ R, 0 ≤ x R) :
    0 ≤ G.chargedFloorModulus γ m x := by
  rw [G.chargedFloorModulus_eq]
  rcases isEmpty_or_nonempty V with _ | _
  · rw [Real.iInf_of_isEmpty]
  · exact le_ciInf fun R =>
      div_nonneg (chargedPhiAtShares_nonneg hm hγ (fun _ => le_rfl) R) (hx R)

/-- The floor modulus is at most one: the value at the zero state never exceeds the fixed point.
Here `γ` is a positive charge, `m` unnormalised shares and `Γ` a nonnegative fixed point of the
charged operator at `γ` and `m`. -/
theorem chargedFloorModulus_le_one (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    G.chargedFloorModulus γ m Γ ≤ 1 := by
  rcases isEmpty_or_nonempty V with _ | _
  · rw [G.chargedFloorModulus_eq, Real.iInf_of_isEmpty]
    exact zero_le_one
  · have hR : V := Classical.arbitrary V
    refine (chargedFloorModulus_le_div γ m Γ hR).trans ?_
    exact (div_le_one (UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ hR)).2
      (chargedPhiAtShares_zero_le hγ hm hΓ hR)

/-- **The floor modulus is a modulus of the floor**: `υ_min·Γ ≤ Φ_{γ,m}(0)` pointwise. This is the
side condition every rate theorem below consumes. Here `Γ` is a nonnegative fixed point of
`Φ_{γ,m}`, `γ` is a positive charge and `m` unnormalised shares. -/
theorem chargedFloorModulus_mul_le (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) (R : V) :
    G.chargedFloorModulus γ m Γ * Γ R ≤ G.chargedPhiAtShares γ m 0 R := by
  have hpos := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm hΓ R
  have h := chargedFloorModulus_le_div γ m Γ R
  rwa [le_div_iff₀ hpos] at h

/-- **A computable floor for the modulus.** Any uniform floor `c ≤ Φ_{γ,m}(0)` and any uniform cap
`x ≤ B` give `c/B ≤ υ_min`. Here `0 ≤ c` and `x` is positive at every rule. -/
theorem div_le_chargedFloorModulus [Nonempty V] {x : V → ℝ} {c B : ℝ} (hc : 0 ≤ c)
    (hfloor : ∀ R, c ≤ G.chargedPhiAtShares γ m 0 R) (hxpos : ∀ R, 0 < x R) (hcap : ∀ R, x R ≤ B) :
    c / B ≤ G.chargedFloorModulus γ m x := by
  rw [G.chargedFloorModulus_eq]
  refine le_ciInf fun R => ?_
  have hB : 0 < B := lt_of_lt_of_le (hxpos R) (hcap R)
  have h0 : 0 ≤ G.chargedPhiAtShares γ m 0 R := hc.trans (hfloor R)
  rw [div_le_div_iff₀ hB (hxpos R)]
  nlinarith [hfloor R, hcap R, hxpos R, hc, h0]

/-- **The scaling inequality above a fixed point.** For `s ≥ 1`, `Φ_{γ,m}(s·Γ) ≤ s·Γ −
(s−1)·Φ_{γ,m}(0)`: a scaled fixed point is a supersolution, with the slack measured by the value at
the zero state. It is concavity through the origin read at `1/s`. Here `γ` is a positive charge, `m`
unnormalised shares and `Γ` a nonnegative fixed point of `Φ_{γ,m}`. -/
theorem chargedPhiAtShares_smul_fixedPoint_le_sub (hγ : G.IsPositiveCharge γ) (hm :
    G.IsUnnormalizedShares m)
    {Γ : V → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {s : ℝ} (hs : 1 ≤ s) (R : V) :
    G.chargedPhiAtShares γ m (fun S =>
        s * Γ S) R ≤ s * Γ R - (s - 1) * G.chargedPhiAtShares γ m 0 R := by
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le one_pos hs
  have hx : ∀ S, (0 : ℝ) ≤ s * Γ S := fun S => mul_nonneg hs0.le (hΓ.1 S)
  have hkey : 1 / s * G.chargedPhiAtShares γ m (fun S => s * Γ S) R
      + (1 - 1 / s) * G.chargedPhiAtShares γ m 0 R ≤ Γ R := by
    have h := chargedPhiAtShares_smul_concave (x := fun S => s * Γ S) hγ hm hx
      (a := 1 / s) (by positivity) ((div_le_one hs0).2 hs) R
    have hrw : ((1 / s) • fun S => s * Γ S) = Γ := by
      funext S
      change 1 / s * (s * Γ S) = Γ S
      field_simp
    rwa [hrw, hΓ.2 R] at h
  have hexp : s * (1 / s * G.chargedPhiAtShares γ m (fun S => s * Γ S) R
      + (1 - 1 / s) * G.chargedPhiAtShares γ m 0 R)
      = G.chargedPhiAtShares γ m (fun S => s * Γ S) R + (s - 1) * G.chargedPhiAtShares γ m 0 R := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hkey hs0.le
  rw [hexp] at h2
  linarith

end Floor

section Rate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {γ m : G.ProdFun}

/-- **The per-epoch rate from below.** Let `Γ` be a nonnegative fixed point of `Φ_{γ,m}` and `δ ∈
[0,1]` any modulus of the floor `δ·Γ ≤ Φ_{γ,m}(0)`. Along ANY sequence of consecutive epochs `[b j,
b (j+1))` the scheduled run from the zero state satisfies `(1 − (1−δ)^j)·Γ ≤ y_{b j}` pointwise:
recomputing a coordinate inside the block replaces the factor of its distance below `Γ` by `(1−δ)`
times it, through the chord inequality at the fixed point, and untouched coordinates only improve.
Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem smul_le_chargedIter_of_isEpoch (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ R, δ * Γ R ≤ G.chargedPhiAtShares γ m 0 R) {U : ℕ → Finset V} {b : ℕ → ℕ}
    (hb : ∀ j, IsEpoch G U (b j) (b (j + 1))) (j : ℕ) (R : V) :
    (1 - (1 - δ) ^ j) * Γ R ≤ G.chargedIter γ m U 0 (b j) R := by
  have h1δ : (0 : ℝ) ≤ 1 - δ := by linarith
  have hmono := ChargedSolveDynamics.monotone_chargedIter_of_isSubsolution (U := U) hγ hm
    (ChargedSolveDynamics.isSubsolution_zero hγ hm)
  have hnn : ∀ (t : ℕ) (S : V), (0 : ℝ) ≤ G.chargedIter γ m U 0 t S := fun t S =>
    chargedIter_nonneg (fun _ _ => (hm _ _).le) (fun _ _ => (hγ _ _).le) U (fun _ => le_rfl) t S
  suffices h : ∀ j, ∀ R, (1 - (1 - δ) ^ j) * Γ R ≤ G.chargedIter γ m U 0 (b j) R from h j R
  intro j
  induction j with
  | zero =>
      intro R
      simpa using hnn (b 0) R
  | succ j ih =>
      intro R
      have hpow0 : (0 : ℝ) ≤ (1 - δ) ^ j := pow_nonneg h1δ j
      have hpow1 : (1 - δ) ^ j ≤ 1 := pow_le_one₀ h1δ (by linarith)
      have ht0 : (0 : ℝ) ≤ 1 - (1 - δ) ^ j := by linarith
      have ht1 : 1 - (1 - δ) ^ j ≤ 1 := by linarith
      obtain ⟨s, hs0, hs1, hsmem⟩ := (hb j).exists_mem
      have hle : ∀ S, (1 - (1 - δ) ^ j) * Γ S ≤ G.chargedIter γ m U 0 s S := fun S =>
        (ih S).trans (hmono hs0 S)
      have hnn' : ∀ S, (0 : ℝ) ≤ (1 - (1 - δ) ^ j) * Γ S := fun S => mul_nonneg ht0 (hΓ.1 S)
      have hstep : G.chargedPhiAtShares γ m (fun S => (1 - (1 - δ) ^ j) * Γ S) R
          ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U 0 s) R :=
        chargedPhiAtShares_mono_of_nonneg hγ hm hnn' hle R
      have hconc : (1 - (1 - δ) ^ j) * Γ R + (1 - δ) ^ j * G.chargedPhiAtShares γ m 0 R
          ≤ G.chargedPhiAtShares γ m (fun S => (1 - (1 - δ) ^ j) * Γ S) R := by
        have h := chargedPhiAtShares_smul_concave hγ hm hΓ.1 ht0 ht1 R
        rw [hΓ.2 R] at h
        have hrw : (1 : ℝ) - (1 - (1 - δ) ^ j) = (1 - δ) ^ j := by ring
        rwa [hrw] at h
      have hupd : G.chargedPhiAtShares γ m (G.chargedIter γ m U 0 s) R
          = G.chargedIter γ m U 0 (s + 1) R := by
        rw [G.chargedIter_succ, if_pos hsmem]
      have hlast : G.chargedIter γ m U 0 (s + 1) R ≤ G.chargedIter γ m U 0 (b (j + 1)) R :=
        hmono hs1 R
      have hfl2 : (1 - δ) ^ j * (δ * Γ R) ≤ (1 - δ) ^ j * G.chargedPhiAtShares γ m 0 R :=
        mul_le_mul_of_nonneg_left (hδ R) hpow0
      have hexp : (1 - (1 - δ) ^ (j + 1)) * Γ R
          = (1 - (1 - δ) ^ j) * Γ R + (1 - δ) ^ j * (δ * Γ R) := by
        rw [pow_succ]; ring
      rw [hexp]
      calc (1 - (1 - δ) ^ j) * Γ R + (1 - δ) ^ j * (δ * Γ R)
          ≤ (1 - (1 - δ) ^ j) * Γ R + (1 - δ) ^ j * G.chargedPhiAtShares γ m 0 R := by linarith
        _ ≤ G.chargedPhiAtShares γ m (fun S => (1 - (1 - δ) ^ j) * Γ S) R := hconc
        _ ≤ G.chargedPhiAtShares γ m (G.chargedIter γ m U 0 s) R := hstep
        _ = G.chargedIter γ m U 0 (s + 1) R := hupd
        _ ≤ G.chargedIter γ m U 0 (b (j + 1)) R := hlast

/-- **The per-epoch rate from below, gap form**: `Γ − y_{b j} ≤ (1−δ)^j·Γ` pointwise. Here `Γ` is a
nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge and `m`
unnormalised shares. `y` is the run from the zero state, read at the ends `b j` of consecutive
epochs, and `0 ≤ δ ≤ 1` with `δ·Γ` at most the value of that operator at the zero state. -/
theorem chargedIter_gap_geometric_of_isEpoch (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ R, δ * Γ R ≤ G.chargedPhiAtShares γ m 0 R) {U : ℕ → Finset V} {b : ℕ → ℕ}
    (hb : ∀ j, IsEpoch G U (b j) (b (j + 1))) (j : ℕ) (R : V) :
    Γ R - G.chargedIter γ m U 0 (b j) R ≤ (1 - δ) ^ j * Γ R := by
  have h := smul_le_chargedIter_of_isEpoch hγ hm hΓ hδ0 hδ1 hδ hb j R
  nlinarith [h]

/-- **The per-epoch envelope from above.** From the start `a·Γ` with `a ≥ 1`, along ANY sequence of
consecutive epochs, `y_{b j} ≤ (1 + (1−δ)^j·(a−1))·Γ` pointwise: recomputing a coordinate replaces
its excess factor by `(1−δ)` times it through the scaling inequality at the fixed point, and
untouched coordinates only improve. Here `γ` is a positive charge, `m` unnormalised shares, `Γ` a
nonnegative fixed point of the charged operator at `γ` and `m`, and `δ ≤ 1` is such that `δ Γ` is at
most the value of that operator at zero. -/
theorem chargedIter_smul_le_of_isEpoch (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {a δ : ℝ} (ha : 1 ≤ a)
    (hδ1 : δ ≤ 1) (hδ : ∀ R, δ * Γ R ≤ G.chargedPhiAtShares γ m 0 R) {U : ℕ → Finset V} {b : ℕ → ℕ}
    (hb : ∀ j, IsEpoch G U (b j) (b (j + 1))) (j : ℕ) (R : V) :
    G.chargedIter γ m U (fun S => a * Γ S) (b j) R ≤ (1 + (1 - δ) ^ j * (a - 1)) * Γ R := by
  have h1δ : (0 : ℝ) ≤ 1 - δ := by linarith
  have ha1 : (0 : ℝ) ≤ a - 1 := by linarith
  have hapos : (0 : ℝ) < a := lt_of_lt_of_le one_pos ha
  have hx₀ : ∀ S, (0 : ℝ) ≤ a * Γ S := fun S => mul_nonneg hapos.le (hΓ.1 S)
  have hsup : G.IsSupersolution γ m (fun S => a * Γ S) :=
    ChargedSolveBracket.isSupersolution_smul_of_one_le hγ hm hΓ.isSupersolution ha
  have hanti : Antitone (G.chargedIter γ m U fun S => a * Γ S) :=
    ChargedSolveDynamics.antitone_chargedIter_of_isSupersolution hγ hm hsup
  have hnn : ∀ (t : ℕ) (S : V), (0 : ℝ) ≤ G.chargedIter γ m U (fun T => a * Γ T) t S :=
    fun t S => chargedIter_nonneg (fun _ _ => (hm _ _).le) (fun _ _ => (hγ _ _).le) U hx₀ t S
  suffices h : ∀ j, ∀ R, G.chargedIter γ m U (fun S => a * Γ S) (b j) R
      ≤ (1 + (1 - δ) ^ j * (a - 1)) * Γ R from h j R
  intro j
  induction j with
  | zero =>
      intro R
      have h0 : G.chargedIter γ m U (fun S => a * Γ S) (b 0) R ≤ a * Γ R :=
        hanti (Nat.zero_le (b 0)) R
      calc G.chargedIter γ m U (fun S => a * Γ S) (b 0) R ≤ a * Γ R := h0
        _ = (1 + (1 - δ) ^ 0 * (a - 1)) * Γ R := by rw [pow_zero]; ring
  | succ j ih =>
      intro R
      set σ : ℝ := 1 + (1 - δ) ^ j * (a - 1) with hσdef
      have hpow0 : (0 : ℝ) ≤ (1 - δ) ^ j := pow_nonneg h1δ j
      have hσ1 : (1 : ℝ) ≤ σ := by
        have hprod := mul_nonneg hpow0 ha1
        rw [hσdef]
        linarith
      have hσ0 : (0 : ℝ) ≤ σ - 1 := by linarith
      obtain ⟨s, hs0, hs1, hsmem⟩ := (hb j).exists_mem
      have hle : ∀ S, G.chargedIter γ m U (fun T => a * Γ T) s S ≤ σ * Γ S := fun S =>
        (hanti hs0 S).trans (ih S)
      have hstep : G.chargedPhiAtShares γ m (G.chargedIter γ m U (fun T => a * Γ T) s) R
          ≤ G.chargedPhiAtShares γ m (fun S => σ * Γ S) R :=
        chargedPhiAtShares_mono_of_nonneg hγ hm (fun S => hnn s S) hle R
      have hupper := chargedPhiAtShares_smul_fixedPoint_le_sub hγ hm hΓ hσ1 R
      have hfloor := mul_le_mul_of_nonneg_left (hδ R) hσ0
      have hupd : G.chargedPhiAtShares γ m (G.chargedIter γ m U (fun T => a * Γ T) s) R
          = G.chargedIter γ m U (fun T => a * Γ T) (s + 1) R := by
        rw [G.chargedIter_succ, if_pos hsmem]
      have hlast : G.chargedIter γ m U (fun T => a * Γ T) (b (j + 1)) R
          ≤ G.chargedIter γ m U (fun T => a * Γ T) (s + 1) R := hanti hs1 R
      have hexp : (1 + (1 - δ) ^ (j + 1) * (a - 1)) * Γ R = σ * Γ R - (σ - 1) * (δ * Γ R) := by
        rw [hσdef, pow_succ]; ring
      rw [hexp]
      calc G.chargedIter γ m U (fun T => a * Γ T) (b (j + 1)) R
          ≤ G.chargedIter γ m U (fun T => a * Γ T) (s + 1) R := hlast
        _ = G.chargedPhiAtShares γ m (G.chargedIter γ m U (fun T => a * Γ T) s) R := hupd.symm
        _ ≤ G.chargedPhiAtShares γ m (fun S => σ * Γ S) R := hstep
        _ ≤ σ * Γ R - (σ - 1) * G.chargedPhiAtShares γ m 0 R := hupper
        _ ≤ σ * Γ R - (σ - 1) * (δ * Γ R) := by linarith

/-- **The per-epoch envelope from above, gap form**: `y_{b j} − Γ ≤ (1−δ)^j·(a−1)·Γ` pointwise. Here
`Γ` is a nonnegative fixed point of the charged operator at `γ` and `m`, `γ` is a positive charge,
`m` unnormalised shares, `a ≥ 1`, `δ ≤ 1` is such that `δ Γ` is at most the value of that operator
at zero, and the steps from `b j` to `b (j + 1)` form an epoch for every `j`. -/
theorem chargedIter_smul_gap_geometric_of_isEpoch
    (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m) {Γ : V → ℝ}
    (hΓ : G.IsNonnegFixedPoint γ m Γ) {a δ : ℝ} (ha : 1 ≤ a) (hδ1 : δ ≤ 1)
    (hδ : ∀ R, δ * Γ R ≤ G.chargedPhiAtShares γ m 0 R) {U : ℕ → Finset V} {b : ℕ → ℕ}
    (hb : ∀ j, IsEpoch G U (b j) (b (j + 1))) (j : ℕ) (R : V) :
    G.chargedIter γ m U (fun S => a * Γ S) (b j) R - Γ R ≤ (1 - δ) ^ j * (a - 1) * Γ R := by
  have h := chargedIter_smul_le_of_isEpoch hγ hm hΓ ha hδ1 hδ hb j R
  nlinarith [h]

/-- **The scheduled run is monotone in its start**: a larger nonnegative start stays larger at every
time, whatever the schedule. Here `γ` is a positive charge and `m` unnormalised shares. -/
theorem chargedIter_start_mono (hγ : G.IsPositiveCharge γ) (hm : G.IsUnnormalizedShares m)
    {x₀ y₀ : V → ℝ} (hx₀ : ∀ S, 0 ≤ x₀ S) (hle : ∀ S, x₀ S ≤ y₀ S) (U : ℕ → Finset V) (t : ℕ)
    (R : V) : G.chargedIter γ m U x₀ t R ≤ G.chargedIter γ m U y₀ t R := by
  suffices h : ∀ t, ∀ R, G.chargedIter γ m U x₀ t R ≤ G.chargedIter γ m U y₀ t R from h t R
  intro t
  induction t with
  | zero => exact hle
  | succ t ih =>
      intro R
      rw [G.chargedIter_succ, G.chargedIter_succ]
      by_cases hR : R ∈ U t
      · rw [if_pos hR, if_pos hR]
        exact chargedPhiAtShares_mono_of_nonneg hγ hm
          (fun S => chargedIter_nonneg (fun _ _ => (hm _ _).le) (fun _ _ => (hγ _ _).le) U hx₀ t S)
          ih R
      · rw [if_neg hR, if_neg hR]
        exact ih R

/-- **The two-sided envelope from an arbitrary trial state.** A nonnegative start `x₀ ≤ a·Γ` (`a ≥
1`) is sandwiched between the start `0` and the start `a·Γ`, so, for `0 ≤ δ ≤ 1` with `δ·Γ ≤
Φ_{γ,m}(0)`, after `j` epochs the error obeys `−(1−δ)^j·Γ ≤ y_{b j} − Γ ≤ (1−δ)^j·(a−1)·Γ`
pointwise. Here `Γ` is a nonnegative fixed point of `Φ_{γ,m}`, `γ` is a positive charge and `m`
unnormalised shares. -/
theorem chargedIter_trial_envelopes (hγ : G.IsPositiveCharge γ)
    (hm : G.IsUnnormalizedShares m) {Γ : V
        → ℝ} (hΓ : G.IsNonnegFixedPoint γ m Γ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ R,
        δ * Γ R ≤ G.chargedPhiAtShares γ m 0 R) {x₀ : V → ℝ} {a : ℝ} (ha : 1 ≤ a)
    (hx₀ : IsTrialState x₀) (hxa : ∀ R, x₀ R ≤ a * Γ R) {U : ℕ → Finset V} {b : ℕ → ℕ}
    (hb : ∀ j, IsEpoch G U (b j) (b (j + 1))) (j : ℕ) (R : V) :
    -((1 - δ) ^ j * Γ R) ≤ G.chargedIter γ m U x₀ (b j) R - Γ R ∧
      G.chargedIter γ m U x₀ (b j) R - Γ R ≤ (1 - δ) ^ j * (a - 1) * Γ R := by
  have hlow : G.chargedIter γ m U 0 (b j) R ≤ G.chargedIter γ m U x₀ (b j) R :=
    chargedIter_start_mono hγ hm (fun _ => le_rfl) hx₀ U (b j) R
  have hhigh : G.chargedIter γ m U x₀ (b j) R ≤ G.chargedIter γ m U (fun S => a * Γ S) (b j) R :=
    chargedIter_start_mono hγ hm hx₀ hxa U (b j) R
  have hbelow := smul_le_chargedIter_of_isEpoch hγ hm hΓ hδ0 hδ1 hδ hb j R
  have habove := chargedIter_smul_le_of_isEpoch hγ hm hΓ ha hδ1 hδ hb j R
  exact ⟨by nlinarith [hlow, hbelow], by nlinarith [hhigh, habove]⟩

end Rate

/-! ### The packaged statements at the floor modulus -/

section Envelopes

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-- **The floor modulus of a nonnegative fixed point.** On a productive skeleton, at
a positive charge and a share vector, `υ_min = min_R Φ_{γ,m}(0)(R)/Γ(R)` lies in `(0, 1]`, is at
least `γ_min/Γ_max`, and is at least `γ_min/max_R bnd_{γ,m}(R)` for the structural bound `bnd_{γ,m}`
— a floor available before any solved charge is computed. -/
theorem floorModulus_bounds [Nonempty ((R : V) × G.Production R)] (hG :
    G.Productive)
    (γ m : G.ProdFun) (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    0 < G.chargedFloorModulus γ m Γ ∧ G.chargedFloorModulus γ m Γ ≤ 1 ∧
      G.leastCharge γ / Real.vectorMax Γ ≤ G.chargedFloorModulus γ m Γ ∧
      G.leastCharge γ / Real.vectorMax (G.structuralBound γ m) ≤ G.chargedFloorModulus γ m Γ
          := by
  have hne : Nonempty V := ⟨(Classical.arbitrary ((R : V) × G.Production R)).1⟩
  have hc : 0 < G.leastCharge γ := (leastCharge_pos_iff γ).2 hγ
  have hfloor : ∀ R, G.leastCharge γ ≤ G.chargedPhiAtShares γ m 0 R := fun R =>
    Skeleton.leastCharge_le_chargedPhiAtShares hγ hm (fun _ => le_rfl)
  have hΓpos : ∀ R, 0 < Γ R := UnnormalizedSharePricing.nonnegFixedPoint_pos hγ hm.1 hΓ
  have hcapΓ : ∀ R, Γ R ≤ Real.vectorMax Γ := le_vectorMax Γ
  have hΓB : ∀ R, Γ R ≤ G.structuralBound γ m R := fun R =>
    ((ChargedSolveDynamics.isNonnegFixedPoint_bounds G hG γ m hγ hm Γ hΓ).1 R).2
  have hcapB : ∀ R, Γ R ≤ Real.vectorMax (G.structuralBound γ m) := fun R => (hΓB R).trans
      (le_vectorMax _ R)
  have h3 := div_le_chargedFloorModulus (m := m) hc.le hfloor hΓpos hcapΓ
  have h4 := div_le_chargedFloorModulus (m := m) hc.le hfloor hΓpos hcapB
  refine ⟨lt_of_lt_of_le ?_ h3, chargedFloorModulus_le_one hγ hm.1 hΓ, h3, h4⟩
  exact div_pos hc (lt_of_lt_of_le (hΓpos (Classical.arbitrary V)) (hcapΓ _))

/-- **The two synchronous envelopes** at the floor modulus: `Γ − Φ^{[j]}(0) ≤ (1−υ_min)^j·Γ` and
`Φ^{[j]}(a·Γ) − Γ ≤ (1−υ_min)^j·(a−1)·Γ` for `a ≥ 1`, entrywise. Here `Γ` is a nonnegative fixed
point of `Φ_{γ,m}`, `γ` is a positive charge and `m` a share vector. -/
theorem iterate_envelopes (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    (∀ (j : ℕ) (R : V), Γ R - (G.chargedPhiAtShares γ m)^[j] 0 R ≤
        (1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R) ∧
      ∀ a : ℝ, 1 ≤ a → ∀ (j : ℕ) (R : V),
        (G.chargedPhiAtShares γ m)^[j] (fun S => a * Γ S) R - Γ R ≤
          (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  classical
  have hδ0 := chargedFloorModulus_nonneg (γ := γ) (m := m) (fun R p => (hγ R p).le)
    (fun R p => (hm.1 R p).le) hΓ.1
  have hδ1 := chargedFloorModulus_le_one hγ hm.1 hΓ
  have hδ := chargedFloorModulus_mul_le hγ hm.1 hΓ
  have hb : ∀ j : ℕ, IsEpoch G (fun _ => Finset.univ) j (j + 1) :=
    isEpoch_const_univ G
  constructor
  · intro j R
    have h := chargedIter_gap_geometric_of_isEpoch (U := fun _ => Finset.univ)
      (b := fun j => j) hγ hm.1 hΓ hδ0 hδ1 hδ hb j R
    rwa [G.chargedIter_univ_eq_iterate] at h
  · intro a ha j R
    have h := chargedIter_smul_gap_geometric_of_isEpoch (U := fun _ => Finset.univ)
      (b := fun j => j) hγ hm.1 hΓ ha hδ1 hδ hb j R
    rwa [G.chargedIter_univ_eq_iterate] at h

variable [DecidableEq V]

/-- **The two envelopes per epoch**, at the floor modulus: from the zero state the distance below
`Γ` is at most `(1−υ_min)^j·Γ` after `j` epochs, and from the start `a·Γ` (`a ≥ 1`) the excess above
`Γ` is at most `(1−υ_min)^j·(a−1)·Γ`. Both hold along any sequence of consecutive epochs of any
schedule, in whatever order the coordinates are recomputed inside an epoch. Here `γ` is a positive
charge, `m` a share vector and `Γ` a nonnegative fixed point of the charged operator at `γ` and `m`.
-/
theorem epoch_envelopes (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ U : ℕ → Finset V, ∀ b : ℕ → ℕ,
      (∀ j, Epochs.IsEpoch G U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V),
        Γ R - G.chargedIter γ m U 0 (b j) R ≤ (1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R ∧
        ∀ a : ℝ, 1 ≤ a →
          G.chargedIter γ m U (fun S => a * Γ S) (b j) R - Γ R ≤
            (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  have hδ0 := chargedFloorModulus_nonneg (γ := γ) (m := m) (fun R p => (hγ R p).le)
    (fun R p => (hm.1 R p).le) hΓ.1
  have hδ1 := chargedFloorModulus_le_one hγ hm.1 hΓ
  have hδ := chargedFloorModulus_mul_le hγ hm.1 hΓ
  exact fun U b hb j R =>
    ⟨chargedIter_gap_geometric_of_isEpoch hγ hm.1 hΓ hδ0 hδ1 hδ hb j R,
      fun a ha => chargedIter_smul_gap_geometric_of_isEpoch hγ hm.1 hΓ ha hδ1 hδ hb j R⟩

/-- **The warm-start envelope.** From any trial state `x₀ ≤ a·Γ` (`a ≥ 1`) and along any sequence of
consecutive epochs of any schedule, the error after `j` blocks obeys `−(1−υ_min)^j·Γ ≤ y_{b j} − Γ ≤
(1−υ_min)^j·(a−1)·Γ` entrywise. Here `γ` is a positive charge, `m` a share vector and `Γ` a
nonnegative fixed point of the charged operator at `γ` and `m`. -/
theorem warmStart_envelopes (γ m : G.ProdFun)
    (hγ : G.IsPositiveCharge γ) (hm : G.IsShareVector m) (Γ : V → ℝ)
    (hΓ : G.IsNonnegFixedPoint γ m Γ) :
    ∀ (x₀ : V → ℝ) (a : ℝ), 1 ≤ a → IsTrialState x₀ → (∀ R, x₀ R ≤ a * Γ R) →
      ∀ U : ℕ → Finset V, ∀ b : ℕ → ℕ,
        (∀ j, Epochs.IsEpoch G U (b j) (b (j + 1))) → ∀ (j : ℕ) (R : V),
          -((1 - G.chargedFloorModulus γ m Γ) ^ j * Γ R) ≤
              G.chargedIter γ m U x₀ (b j) R - Γ R ∧
            G.chargedIter γ m U x₀ (b j) R - Γ R ≤
              (1 - G.chargedFloorModulus γ m Γ) ^ j * (a - 1) * Γ R := by
  have hδ0 := chargedFloorModulus_nonneg (γ := γ) (m := m) (fun R p => (hγ R p).le)
    (fun R p => (hm.1 R p).le) hΓ.1
  have hδ1 := chargedFloorModulus_le_one hγ hm.1 hΓ
  have hδ := chargedFloorModulus_mul_le hγ hm.1 hΓ
  exact fun x₀ a ha hx₀ hxa U b hb j R =>
    chargedIter_trial_envelopes hγ hm.1 hΓ hδ0 hδ1 hδ ha hx₀ hxa hb j R

end Envelopes

end ChargedRate

end PricedGrammars
