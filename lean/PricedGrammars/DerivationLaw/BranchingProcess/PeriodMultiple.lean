/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.Cyclic
public import PricedGrammars.Classical.NonnegMatrix.NearLinearOrbit
public import PricedGrammars.DerivationLaw.Growth.PowerLimits
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegMatrix.BlockPowerSeries
import PricedGrammars.Classical.NonnegMatrix.BoundedReachability
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.DepthTail.NearLinearOrbitLimits

/-!
# Powers of a nonnegative matrix along a common multiple of the periods

Let `A` be a nonnegative matrix of spectral radius at most one. Its critical classes are the classes
whose block has radius one. This module names the moduli along which the powers of `A` converge: the
common multiples `H ≥ 1` of the periods of the critical classes.

## Main definitions

* `IsPeriodMultiple` — `H` is a common multiple of the periods of the critical classes,
  written out on closed walks: at every rule of a critical class, every large multiple of `H` is the
  length of a closed walk.

## Main results

* `isPeriodMultiple_iff` — for `H ≥ 1` this is divisibility by `Matrix.IsPeriod` of the
  block of every critical class.
* `isPeriodMultiple_of_loop`, `exists_isPeriodMultiple` — a common length of closed walks is a
  common multiple; one always exists, for all classes at once.
* `isPeriodMultiple_one_iff` — `H = 1` exactly when the critical classes are aperiodic.
* `exists_pow_pos` — the critical classes of `A ^ H` are aperiodic.
* `ruleHeight_pow` — for every `H ≥ 1` the critical heights in `A ^ H` are those in `A`.
* `isCriticalClass_pow_mul_iff` — further powers do not cut the critical classes of `A ^ H` any
  finer.
* `nearLinearOrbit_limits` — a near-linear orbit of `A` bounded below by a positive number at each
  rule of the critical classes is geometrically small at a rule of critical height zero and, at a
  rule of critical height `k + 1`, has along each residue class modulo `H` a positive limit at the
  scale `C(m + k, k)`.
* `hasPowerLimitsMod` — the powers of `A` have limits along the residue classes modulo `H`.

## Modeling decisions

* A class is `Matrix.IsClass`, a critical class `DepthTail.IsCriticalClass`, the critical height of
  a rule `DepthTail.ruleHeight`.
* A closed walk of length `n` at `c` is a positive entry `(A ^ n) c c`.

## Scope

* Finitely many rules, radius at most one.

## Tags

nonnegative matrix, period, critical class, powers
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-- **`H` is a common multiple of the periods of the critical classes of `A`**: at every rule `c` of
a critical class, every large multiple of `H` is the length of a closed walk at `c`. For `H ≥ 1`
this says that the period of every critical class divides `H` (`isPeriodMultiple_iff`). At `H = 0`
the condition holds trivially. -/
def IsPeriodMultiple (A : Matrix V V ℝ) (H : ℕ) : Prop :=
  ∀ C, IsCriticalClass A C → ∀ c ∈ C, ∀ᶠ m in atTop, 0 < (A ^ (H * m)) c c

/-- **A common multiple of the periods, read on the periods**: for `H ≥ 1`, `IsPeriodMultiple A H`
says that the period of the block of every critical class divides `H`. Here `A` is nonnegative. -/
theorem isPeriodMultiple_iff (hA : ∀ i j, 0 ≤ A i j) {H : ℕ} (hH : 0 < H) :
    IsPeriodMultiple A H ↔ ∀ C : Set V, IsCriticalClass A C → ∀ [Fintype C] (c₀ : C) (h : ℕ),
      (A.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod c₀ h → h ∣ H := by
  constructor
  · intro hM C hC _ c h hper
    obtain ⟨m, hm⟩ := (hM C hC c c.2).exists_forall_of_atTop
    have h1 :=
      hper.dvd_of_apply_pos _ ((IsClass.pow_submatrix_pos_iff hA hC.1 _ c c).2 (hm m le_rfl))
    have h2 := hper.dvd_of_apply_pos _
      ((IsClass.pow_submatrix_pos_iff hA hC.1 _ c c).2 (hm (m + 1) (Nat.le_succ m)))
    rw [Nat.mul_succ] at h2
    exact (Nat.dvd_add_right h1).1 h2
  · intro hdvd C hC c hc
    classical
    have hB : ∀ x y : C, 0 ≤ (A.submatrix (Subtype.val : C → V) Subtype.val) x y :=
      fun x y => hA _ _
    obtain ⟨h, hper⟩ : ∃ h, (A.submatrix (Subtype.val : C → V) Subtype.val).IsPeriod ⟨c, hc⟩ h := by
      have : Nonempty C := ⟨⟨c, hc⟩⟩
      refine Matrix.exists_isPeriod ((Matrix.isIrreducible_iff_exists_pow_pos
        hB).2 fun a b => ?_) _
      obtain ⟨k, hk, hkp⟩ := hC.1.connected (a : V) a.2 (b : V) b.2
      exact ⟨k, hk, hC.1.pow_pos_submatrix hA k a b hkp⟩
    obtain ⟨q, hq⟩ := hdvd C hC ⟨c, hc⟩ h hper
    have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hq; omega
    obtain ⟨N, hN⟩ := Matrix.exists_pow_apply_pos_diag_of_isPeriod_one
      (Matrix.pow_apply_nonneg hB h) hper.pow_period_eq_one
    refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have h1 := hN (q * m) (hm.trans (Nat.le_mul_of_pos_left m hq0))
    rw [← pow_mul, ← mul_assoc, ← hq] at h1
    exact (IsClass.pow_submatrix_pos_iff hA hC.1 _ ⟨c, hc⟩ ⟨c, hc⟩).1 h1

/-- A common length of closed walks of the rules of the critical classes of a nonnegative matrix is
a common multiple of the periods. -/
theorem isPeriodMultiple_of_loop (hA : ∀ i j, 0 ≤ A i j) {H : ℕ}
    (hloop : ∀ C, IsCriticalClass A C → ∀ c ∈ C, 0 < (A ^ H) c c) : IsPeriodMultiple A H :=
  fun C hC c hc => Eventually.of_forall fun m => pow_mul_apply_self_pos hA (hloop C hC c hc) m

/-- **A common multiple of the periods exists**, and one `H ≥ 1` serves at every rule that reaches
itself: every large multiple of it is the length of a closed walk there. Here `A` is nonnegative. -/
theorem exists_isPeriodMultiple (hA : ∀ i j, 0 ≤ A i j) :
    ∃ H : ℕ, 0 < H ∧ (∀ c, A.Reachable c c → ∀ᶠ m in atTop, 0 < (A ^ (H * m)) c c) ∧
      IsPeriodMultiple A H := by
  obtain ⟨H, hH, h⟩ := exists_pos_forall_pow_apply_self_pos hA
  have h' : ∀ c, A.Reachable c c → ∀ᶠ m in atTop, 0 < (A ^ (H * m)) c c := fun c hc =>
    Eventually.of_forall fun m => pow_mul_apply_self_pos hA (h c hc) m
  exact ⟨H, hH, h', fun C hC c hc => h' c (hC.1.connected c hc c hc)⟩

/-- Along a common multiple `H ≥ 1` of the periods the critical classes of `A ^ H` are aperiodic:
for each of them some power of `A ^ H` is positive on every pair of its rules. Here `A` is
nonnegative with spectral radius at most one. -/
theorem IsPeriodMultiple.exists_pow_pos (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple A H) {C : Set V} (hC : IsCriticalClass (A ^ H) C) :
    ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < ((A ^ H) ^ k) a b := by
  have hN : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
  have hev : ∀ a : V, ∃ N, a ∈ C → ∀ m, N ≤ m → 0 < ((A ^ H) ^ m) a a := fun a => by
    by_cases ha : a ∈ C
    · obtain ⟨N, hN⟩ := (hM D hD a (hsub ha)).exists_forall_of_atTop
      exact ⟨N, fun _ m hm => by rw [← pow_mul]; exact hN m hm⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose N hNa using hev
  obtain ⟨x, hx⟩ := hC.1.nonempty
  refine ⟨∑ a, N a + Fintype.card V, Nat.add_pos_right _ (Fintype.card_pos_iff.2 ⟨x⟩),
    fun a ha b hb => ?_⟩
  obtain ⟨m, -, hmle, hmp⟩ :=
    (Matrix.reachable_iff_exists_pow_le_card hN).1 (hC.1.connected a ha b hb)
  have hle : N a ≤ ∑ a, N a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have h2 := Matrix.pow_add_apply_pos hN
    (hNa a ha (∑ a, N a + Fintype.card V - m) (by omega)) hmp
  rwa [show ∑ a, N a + Fintype.card V - m + m = ∑ a, N a + Fintype.card V by omega] at h2

/-- **`H = 1` serves exactly when the critical classes are aperiodic**: some power of the matrix is
positive on every critical class. Here `A` is nonnegative with spectral radius at most one. -/
theorem isPeriodMultiple_one_iff (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) :
    IsPeriodMultiple A 1 ↔
      ∀ C, IsCriticalClass A C → ∃ k, 0 < k ∧ ∀ a ∈ C, ∀ b ∈ C, 0 < (A ^ k) a b := by
  constructor
  · intro hM C hC
    have h := hM.exists_pow_pos hA hrad one_pos (C := C) (by rwa [pow_one])
    rwa [pow_one] at h
  · intro hprim C hC c hc
    obtain ⟨k, hk, hkp⟩ := hprim C hC
    refine eventually_atTop.2 ⟨k, fun m hm => ?_⟩
    rw [one_mul]
    obtain ⟨x, hx, hcx⟩ := IsClass.exists_pow_pos_of_mem hA hC.1 hc (m - k)
    have h := Matrix.pow_add_apply_pos hA hcx (hkp x hx c hc)
    rwa [Nat.sub_add_cancel hm] at h

/-- **A rule of a critical class of `A` lies in a critical class of `A ^ H`**, for every `H ≥ 1`,
inside its class. Here `A` is nonnegative with spectral radius at most one. -/
theorem exists_isCriticalClass_pow (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H) {D : Set V}
    (hD : IsCriticalClass A D) {x : V} (hx : x ∈ D) :
    ∃ C, IsCriticalClass (A ^ H) C ∧ x ∈ C ∧ C ⊆ D := by
  have hN : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  obtain ⟨p, hp, hxx⟩ := hD.1.connected x hx x hx
  have hloop : 0 < (A ^ (H * p)) x x := by
    rw [mul_comm]; exact pow_mul_apply_self_pos hA hxx H
  obtain ⟨C₁, hC₁, hx₁, -⟩ :=
    IsCriticalClass.exists_pow_of_loop hA hrad (Nat.mul_pos hH hp) hD hx hloop
  rw [pow_mul] at hC₁
  obtain ⟨C, hC, hsub⟩ :=
    exists_isCriticalClass_of_pow hN (spectralRadius_pow_le_one hrad hH) hp hC₁
  obtain ⟨D', hD', hsub'⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
  exact ⟨C, hC, hsub hx₁, IsClass.eq_of_mem hD'.1 hD.1 (hsub' (hsub hx₁)) hx ▸ hsub'⟩

/-- **The critical heights in `A ^ H` are those in `A`**, for every `H ≥ 1`. Here `A` is nonnegative
with spectral radius at most one. -/
theorem ruleHeight_pow (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H) (R : V) :
    ruleHeight (A ^ H) R = ruleHeight A R := by
  have hN : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  obtain ⟨K, hK, hKl⟩ := exists_pos_forall_pow_apply_self_pos hN
  rw [← ruleHeight_pow_of_loop hN (spectralRadius_pow_le_one hrad hH) hK
      (fun C hC c hc => hKl c (hC.1.connected c hc c hc)) R, ← pow_mul,
    ruleHeight_pow_of_loop hA hrad (Nat.mul_pos hH hK) (fun D hD c hc => ?_) R]
  obtain ⟨C, hC, hcC, -⟩ := exists_isCriticalClass_pow hA hrad hH hD hc
  rw [pow_mul]
  exact hKl c (hC.1.connected c hcC c hcC)

/-- **Along a multiple of the periods the critical classes stop splitting**: when `H ≥ 1` is a
common multiple of the periods, the critical classes of `A ^ (H K)` are those of `A ^ H` for every
`K ≥ 1`. Here `A` is nonnegative with spectral radius at most one. -/
theorem IsPeriodMultiple.isCriticalClass_pow_mul_iff (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H K : ℕ} (hH : 0 < H) (hK : 0 < K)
    (hM : IsPeriodMultiple A H) (C : Set V) :
    IsCriticalClass (A ^ (H * K)) C ↔ IsCriticalClass (A ^ H) C := by
  have hN : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  have hradN := spectralRadius_pow_le_one hrad hH
  have key : ∀ C, IsCriticalClass ((A ^ H) ^ K) C → IsCriticalClass (A ^ H) C := fun C hC => by
    obtain ⟨C', hC', hsub⟩ := exists_isCriticalClass_of_pow hN hradN hK hC
    obtain ⟨k, hk, hkp⟩ := hM.exists_pow_pos hA hrad hH hC'
    have hpow : ∀ q, ∀ a ∈ C', ∀ b ∈ C', 0 < ((A ^ H) ^ (k * (q + 1))) a b := fun q => by
      induction q with
      | zero => intro a ha b hb; rw [zero_add, mul_one]; exact hkp a ha b hb
      | succ q ih =>
        intro a ha b hb
        rw [Nat.mul_succ]
        exact Matrix.pow_add_apply_pos hN (ih a ha a ha) (hkp a ha b hb)
    have hreach : ∀ a ∈ C', ∀ b ∈ C', ((A ^ H) ^ K).Reachable a b := fun a ha b hb => by
      refine ⟨k, hk, ?_⟩
      rw [← pow_mul, mul_comm]
      have h := hpow (K - 1) a ha b hb
      rwa [Nat.sub_add_cancel hK] at h
    obtain ⟨x, hx⟩ := hC.1.nonempty
    rw [show C = C' from Set.Subset.antisymm hsub fun y hy => hC.1.maximal y
      ⟨x, hx, hreach y hy x (hsub hx)⟩ ⟨x, hx, hreach x (hsub hx) y hy⟩]
    exact hC'
  rw [pow_mul]
  refine ⟨key C, fun hC => ?_⟩
  obtain ⟨x, hx⟩ := hC.1.nonempty
  obtain ⟨C', hC', hx', -⟩ := exists_isCriticalClass_pow hN hradN hK hC hx
  exact IsClass.eq_of_mem (key C' hC').1 hC.1 hx' hx ▸ hC'

/-- **A near-linear orbit of `A`, along the residue classes of a multiple of the periods.** `A` has
radius at most one, `H ≥ 1` is a common multiple of the periods of its critical classes, and the
orbit is bounded below by a positive number at each rule of these classes. At a rule of critical
height zero it is geometrically small; at a rule of critical height `k + 1` it has, along every
residue class modulo `H`, a positive limit at the scale `C(m + k, k)`. -/
theorem IsPeriodMultiple.nearLinearOrbit_limits {w : ℕ → V → ℝ} {K θ : ℝ}
    (hD : IsNearLinearOrbit A w K θ)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1)
    (hpos : ∀ C, IsCriticalClass A C → ∀ c ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ w n c) {H : ℕ}
    (hH : 0 < H) (hM : IsPeriodMultiple A H) (R : V) :
    (ruleHeight A R = 0 → ∃ K₁ r : ℝ, 0 ≤ K₁ ∧ 0 < r ∧ r < 1 ∧ ∀ n, w n R ≤ K₁ * r ^ n) ∧
    (∀ k, ruleHeight A R = k + 1 → ∀ r, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m => w (H * m + r) R / Real.binomScale k m) atTop (𝓝 c)) := by
  have hA := hD.nonneg
  refine ⟨fun h0 => ?_, fun k hk r => ?_⟩
  · obtain ⟨K₁, r, hK, hr0, hr1, hgeo⟩ := IsNearLinearOrbit.exists_le_geometric hD hrad
    exact ⟨K₁, r, hK, hr0, hr1, fun n => hgeo n R h0.le⟩
  · obtain ⟨K', hD'⟩ := hD.pow hH
    refine (IsNearLinearOrbit.limit_of_ruleHeight (hD' r) (spectralRadius_pow_le_one hrad hH)
      (fun C hC => hM.exists_pow_pos hA hrad hH hC) (fun C hC c hc => ?_) R).2 k
      (by rw [ruleHeight_pow hA hrad hH]; exact hk)
    obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
    obtain ⟨δ, hδ, h⟩ := hpos D hD c (hsub hc)
    exact ⟨δ, hδ, fun m => h _⟩

/-- **The powers of `A` have limits along the residue classes of every common multiple `H ≥ 1` of
the periods, for a nonnegative `A` with spectral radius at most one.** -/
theorem IsPeriodMultiple.hasPowerLimitsMod (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) {H : ℕ} (hH : 0 < H)
    (hM : IsPeriodMultiple A H) : HasPowerLimitsMod A H := fun _ hx j r R hR =>
  exists_tendsto_pow_mulVec_div_powScale hA hH (fun S => (hx S).le)
    (hM.nearLinearOrbit_limits (isNearLinearOrbit_pow_mulVec hA fun S => (hx S).le) hrad
      (fun _ hC _ hc => exists_pos_le_pow_mulVec_of_critical hA hx hC hc) hH R) j r hR

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A rule of a nonnegative matrix whose diagonal entry is one, and to which no other rule it
reaches leads back, is a critical class.** -/
theorem isCriticalClass_singleton_of_apply_eq_one {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) {i : V}
    (hi : A i i = 1) (h : ∀ v, A.Reachable i v → A.Reachable v i → v = i) :
    IsCriticalClass A {i} := by
  refine ⟨⟨⟨i, rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro a rfl b rfl
    exact Matrix.reachable_of_apply_pos (by rw [hi]; exact one_pos)
  · rintro v ⟨a, rfl, h1⟩ ⟨b, rfl, h2⟩
    exact h v h2 h1
  · rw [← Finset.coe_singleton, ← Matrix.ofReal_componentRadius,
      Matrix.componentRadius_singleton hA, hi, ENNReal.ofReal_one]

end

end PricedGrammars.DepthTail
