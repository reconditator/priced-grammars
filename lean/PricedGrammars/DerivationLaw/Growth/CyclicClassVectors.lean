/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegMatrix.RealRadius
public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.StopOutsideProcess
public import PricedGrammars.DerivationLaw.BranchingProcess.ClassWalks
public import PricedGrammars.DerivationLaw.Growth.GrowthLimit
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.NonnegMatrix.LinearRecursionLimits
import PricedGrammars.Classical.NonnegMatrix.ReachabilityByPowers
import PricedGrammars.DerivationLaw.BranchingProcess.CriticalHeightPowers
import PricedGrammars.DerivationLaw.Growth.GrowthInsideClass
import PricedGrammars.DerivationLaw.Growth.GrowthLimitMeans
import PricedGrammars.DerivationLaw.Growth.GrowthLimitZeroSet
import PricedGrammars.DerivationLaw.Growth.GrowthPeriodMultiple
import PricedGrammars.DerivationLaw.Growth.PowerLimitSupport

/-!
# The vectors of the cyclic classes: fixed vectors, support, uniqueness

`A` is a nonnegative matrix of radius at most one and `H ≥ 1` a common multiple of the periods of
its critical classes. At a rule of critical height `j + 1` the limits of the powers of `A ^ H` at
the scale `n ^ j` are combinations of vectors, one for each critical class `C` of `A ^ H` of height
`j + 1`. This module says what these vectors are: fixed vectors from the left, with a support
described by walks, unique up to a factor as images under `(A ^ H - 1) ^ j`. It then applies this
to the vectors of the growth statement for a probabilistic polynomial system.

## Main definitions

* `IsCyclicClassVector` — a vector that is, up to positive factors, the row of the limit of the
  powers at every rule of a class.

## Main results

* `HasCyclicClassLimitsAt.isCyclicClassVector` — the vectors of the growth statement are such
  vectors.
* `IsCyclicClassVector.vecMul_pow` — each is a fixed vector of `A ^ H` from the left.
* `IsCyclicClassVector.pos_iff` — `0 < v S` exactly when some walk from a rule of the class to `S`,
  of length a multiple of `H`, meets `j + 1` critical classes. At `j = 0` the vector is positive on
  the class (`IsCyclicClassVector.pos_of_mem`); at `j ≥ 1` it is zero there
  (`IsCyclicClassVector.eq_zero_of_mem`).
* `IsCyclicClassVector.vecMul_pow_sub_one` and
  `IsCyclicClassVector.exists_vecMul_pow_sub_one_eq` — `v` spans the image under `(B - 1) ^ j`,
  with `B = A ^ H`, of the vectors `x` carried by the class and the rules below it with
  `x (B - 1) ^ (j + 1) = 0`. At `j = 0` this is uniqueness of the fixed vector
  (`IsCyclicClassVector.eq_smul_of_fixed`).
* `HasCyclicClassLimitsAt.exists_vecMul_pow_eq` — `w C` times `(ρ⁻¹ M) ^ r` is a positive multiple
  of the vector of a class that `C` reaches in `r` generations modulo `H`.
* `ae_growthLimit_succ_eq_vecMul` — almost surely the limit vector at the residue `r + 1` is the
  limit vector at the residue `r` times `ρ⁻¹ M`.

## Modeling decisions

* The rules below a class are read in steps of `H` generations: they are those that `A ^ H` reaches
  from the class.
* Vectors are rows, multiplied by the matrix from the right, as counts of rules are.

## Scope

* For `j ≥ 1` a class may carry, on the rules below it, fixed vectors that are not multiples of
  its vector (`FixedVectorsWitness.not_forall_eq_smul_of_fixed`); the characterization is then
  through `(B - 1) ^ j`.

## Tags

branching process, left eigenvector, generalized eigenvector, cyclic class, period
-/

@[expose] public section

open Filter Matrix PricedGrammars MeasureTheory PricedGrammars.DepthTail
open scoped Topology

namespace PricedGrammars.DepthTail

section

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

/-! ### Vectors of a class -/

/-- **A vector of the class `C`**: at every rule `c` of `C` the row `c` of the limit of the
powers of `A ^ H` at the scale `n ^ j` (residue zero) is a positive multiple of `v`. -/
def IsCyclicClassVector (A : Matrix V V ℝ) (H j : ℕ) (C : Set V) (v : V → ℝ) : Prop :=
  ∀ c ∈ C, ∃ a : ℝ, 0 < a ∧ ∀ S, powerLimit A H j 0 c S = a * v S

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {H j : ℕ} {C : Set V}
  {v : V → ℝ}

/-- **The vector of a class is a fixed vector of `A ^ H` from the left**, for a nonempty class of
rules of critical height `j + 1`. Here `A` is nonnegative of spectral radius at most one and `H ≥ 1`
is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.vecMul_pow (hv : IsCyclicClassVector A H j C v) (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : C.Nonempty) (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) : v ᵥ* A ^ H = v := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨a, ha, hac⟩ := hv c hc
  have hOL := hM.hasPowerLimitsMod hA hrad hH
  funext S
  have h := sum_powerLimit_mul_pow hA hH hOL j 0 H (hCj c hc).le S
  rw [powerLimit_add_period hA hOL, hac S] at h
  simp only [hac, mul_assoc] at h
  rw [← Finset.mul_sum] at h
  exact mul_left_cancel₀ ha.ne' h

/-- **Where the vector of a class is positive**: for a rule `c` of the class of critical height
`j + 1`, `0 < v S` exactly when some walk from `c` to `S`, of length a multiple of `H`, meets
`j + 1` critical classes of `A`. Here `v` is a vector of the class, `A` is nonnegative of spectral
radius at most one and `H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.pos_iff (hv : IsCyclicClassVector A H j C v) (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    {c : V} (hc : c ∈ C) (hcj : ruleHeight A c = j + 1) (S : V) :
    0 < v S ↔ ∃ n, H ∣ n ∧ HasClassWalk A (j + 1) n c S := by
  obtain ⟨a, ha, hac⟩ := hv c hc
  have h := powerLimit_pos_iff hA hrad hH hM (r := 0) (S := S) hcj.le
  rw [hac S, mul_pos_iff_of_pos_left ha] at h
  rw [h]
  exact exists_congr fun n => and_congr_left fun _ => by rw [Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]

/-- The vector of a nonempty class is nonnegative. Here `A` is nonnegative of spectral radius at
most one and `H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.nonneg (hv : IsCyclicClassVector A H j C v) (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : C.Nonempty) (S : V) : 0 ≤ v S := by
  obtain ⟨c, hc⟩ := hC
  obtain ⟨a, ha, hac⟩ := hv c hc
  have h := powerLimit_nonneg hA (hM.hasPowerLimitsMod hA hrad hH) j 0 c S
  rw [hac S] at h
  exact nonneg_of_mul_nonneg_right h ha

/-- **At `j = 0` the vector of a critical class of `A ^ H` of height one is positive on the class.**
Here `A` is nonnegative of spectral radius at most one and `H ≥ 1` is a common multiple of the
periods of its critical classes. -/
theorem IsCyclicClassVector.pos_of_mem (hv : IsCyclicClassVector A H 0 C v) (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : IsCriticalClass (A ^ H) C) (hCj : ∀ c ∈ C, ruleHeight A c = 1) {S : V} (hS : S ∈ C) :
    0 < v S := by
  obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
  refine (hv.pos_iff hA hrad hH hM hS (hCj S hS) S).2 ⟨0, Nat.dvd_zero H, fun _ => S, rfl, rfl,
    fun i hi => absurd hi (Nat.not_lt_zero i), {D}, Finset.card_singleton D, fun E hE => ?_⟩
  rw [Finset.mem_singleton.1 hE]
  exact ⟨hD, 0, le_rfl, hsub hS⟩

/-- **At `j ≥ 1` the vector of a critical class of `A ^ H` of height `j + 1` is zero on the class.**
Here `A` is nonnegative of spectral radius at most one and `H ≥ 1` is a common multiple of the
periods of its critical classes. -/
theorem IsCyclicClassVector.eq_zero_of_mem (hv : IsCyclicClassVector A H j C v) (hj : 0 < j)
    (hA : ∀ i j, 0 ≤ A i j) (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H)
    (hM : IsPeriodMultiple A H) (hC : IsCriticalClass (A ^ H) C)
    (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) {S : V} (hS : S ∈ C) : v S = 0 := by
  refine le_antisymm (not_lt.1 fun hpos => ?_) (hv.nonneg hA hrad hH hM hC.1.nonempty S)
  obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
  obtain ⟨n, -, w, h0, hn, hw, s, hs, hsE⟩ :=
    (hv.pos_iff hA hrad hH hM hS (hCj S hS) S).1 hpos
  have hall : ∀ E ∈ s, E = D := fun E hE => by
    obtain ⟨hEc, i, hi, hiE⟩ := hsE E hE
    refine IsClass.eq_of_mem hEc.1 hD.1 hiE ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 ▸ hsub hS
    · rcases Nat.eq_or_lt_of_le hi with rfl | hin
      · exact hn ▸ hsub hS
      · exact hD.1.maximal _
          ⟨S, hsub hS, hn ▸ reachable_of_forall_apply_pos hA hw hin le_rfl⟩
          ⟨S, hsub hS, h0 ▸ reachable_of_forall_apply_pos hA hw hi0 hi⟩
  have hcard : s.card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => (hall a ha).trans (hall b hb).symm
  omega

/-- Let `c` lie in a critical class `C` of `A ^ H` of height `j + 1`, and `T` outside `C` be reached
from `c` by `A ^ H`. Then `T` has critical height at most `j` and the row `T` of the limit at scale
`n ^ j` is zero, at every residue. Here `A` is nonnegative of spectral radius at most one and
`H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem powerLimit_eq_zero_below (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : IsCriticalClass (A ^ H) C) (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) {c T : V}
    (hc : c ∈ C) (hcT : (A ^ H).Reachable c T) (hT : T ∉ C) (r : ℕ) (S : V) :
    ruleHeight A T ≤ j ∧ powerLimit A H j r T S = 0 := by
  have hOL := hM.hasPowerLimitsMod hA hrad hH
  have hle : ruleHeight A T ≤ j := by
    by_contra hlt
    obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad hH hC
    obtain ⟨k, hk, hp⟩ := hcT
    have hp' := hp
    rw [← pow_mul] at hp'
    have hTD := IsCriticalClass.mem_of_pow_pos hA hD (hsub hc) hp' (by rw [hCj c hc]; omega)
    exact hT (hC.1.maximal T
      ⟨c, hc, reachable_pow_symm hA hH ⟨k, hk, hp⟩ (hD.1.connected T hTD c (hsub hc))⟩
      ⟨c, hc, ⟨k, hk, hp⟩⟩)
  refine ⟨hle, le_antisymm (not_lt.1 fun hpos => ?_) (powerLimit_nonneg hA hOL j r T S)⟩
  have h := (sum_powerLimit_pos_iff hA hOL j r (hle.trans (Nat.le_succ j))).1
    (hpos.trans_le (Finset.single_le_sum (f := fun S => powerLimit A H j r T S)
      (fun S _ => powerLimit_nonneg hA hOL j r T S) (Finset.mem_univ S)))
  omega

/-- **A vector carried by a class and the rules below it, under the powers of `B = A ^ H`**: there
are factors `a`, positive on the class and zero outside it, such that for every `x` supported there,
`x B ^ m` at scale `m ^ j` tends to `H ^ j * (∑ c, x c * a c)` times `v`. Here `v` is a vector of
the class `C`, a critical class of `B` of critical height `j + 1`, `A` is nonnegative of spectral
radius at most one and `H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.exists_tendsto_vecMul_pow (hv : IsCyclicClassVector A H j C v)
    (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : IsCriticalClass (A ^ H) C) (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) :
    ∃ a : V → ℝ, (∀ c ∈ C, 0 < a c) ∧ (∀ c, c ∉ C → a c = 0) ∧ ∀ x : V → ℝ,
      (∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (A ^ H).Reachable c T) → ∀ S,
      Tendsto (fun m : ℕ => (x ᵥ* (A ^ H) ^ m) S / Real.powScale j m) atTop
        (𝓝 ((H : ℝ) ^ j * (∑ c, x c * a c) * v S)) := by
  classical
  have hOL := hM.hasPowerLimitsMod hA hrad hH
  have hex : ∀ c, ∃ a : ℝ, (c ∈ C → 0 < a ∧ ∀ S, powerLimit A H j 0 c S = a * v S) ∧
      (c ∉ C → a = 0) := fun c => by
    by_cases hc : c ∈ C
    · obtain ⟨a, ha⟩ := hv c hc
      exact ⟨a, fun _ => ha, fun h => absurd hc h⟩
    · exact ⟨0, fun h => absurd h hc, fun _ => rfl⟩
  choose a ha ha0 using hex
  refine ⟨a, fun c hc => (ha c hc).1, ha0, fun x hx S => ?_⟩
  have h1 : Tendsto (fun m : ℕ => ∑ T, x T * ((A ^ (H * m + 0)) T S / Real.powScale j (H * m + 0) *
      (Real.powScale j (H * m + 0) / Real.powScale j m))) atTop
        (𝓝 (∑ T, x T * (a T * v S * (H : ℝ) ^ j))) := by
    refine tendsto_finsetSum _ fun T _ => ?_
    by_cases hxT : x T = 0
    · simp only [hxT, zero_mul]
      exact tendsto_const_nhds
    · refine Tendsto.const_mul _ ?_
      have hrow : ruleHeight A T ≤ j + 1 ∧ powerLimit A H j 0 T S = a T * v S := by
        by_cases hT : T ∈ C
        · exact ⟨(hCj T hT).le, (ha T hT).2 S⟩
        · obtain ⟨c, hc, hcT⟩ := (hx T hxT).resolve_left hT
          have h := powerLimit_eq_zero_below hA hrad hH hM hC hCj hc hcT hT 0 S
          exact ⟨h.1.trans (Nat.le_succ j), by rw [h.2, ha0 T hT, zero_mul]⟩
      have h := tendsto_powerLimit hA hOL j 0 hrow.1 S
      rw [hrow.2] at h
      exact h.mul (Real.tendsto_powScale_mul_add_div j hH 0)
  have e : ∑ T, x T * (a T * v S * (H : ℝ) ^ j) = (H : ℝ) ^ j * (∑ c, x c * a c) * v S := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [e] at h1
  refine h1.congr fun m => ?_
  rw [Matrix.vecMul, dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h2 := (Real.powScale_pos j (H * m + 0)).ne'
  rw [div_mul_div_cancel₀ h2, add_zero, pow_mul, mul_div_assoc]

/-- **Uniqueness.** There are factors `b`, positive on the class and zero outside it, such that
every `x` carried by the class and the rules `B = A ^ H` reaches from it, with
`x (B - 1) ^ (j + 1) = 0`, has `x (B - 1) ^ j = (∑ c, x c * b c) • v`. Here `v` is a vector of the
class `C`, a critical class of `B` of critical height `j + 1`, `A` is nonnegative of spectral radius
at most one and `H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.vecMul_pow_sub_one (hv : IsCyclicClassVector A H j C v)
    (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : IsCriticalClass (A ^ H) C) (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) :
    ∃ b : V → ℝ, (∀ c ∈ C, 0 < b c) ∧ (∀ c, c ∉ C → b c = 0) ∧ ∀ x : V → ℝ,
      (∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (A ^ H).Reachable c T) →
      x ᵥ* (A ^ H - 1) ^ (j + 1) = 0 → x ᵥ* (A ^ H - 1) ^ j = (∑ c, x c * b c) • v := by
  obtain ⟨a, ha, ha0, hlim⟩ := hv.exists_tendsto_vecMul_pow hA hrad hH hM hC hCj
  have hf : 0 < (j.factorial : ℝ) := Nat.cast_pos.2 j.factorial_pos
  refine ⟨fun c => j.factorial * (H : ℝ) ^ j * a c, fun c hc => mul_pos (mul_pos hf
    (pow_pos (Nat.cast_pos.2 hH) j)) (ha c hc), fun c hc => mul_eq_zero_of_right _ (ha0 c hc),
    fun x hx hx0 => funext fun S => ?_⟩
  have h := tendsto_nhds_unique (tendsto_vecMul_pow_div_powScale (A ^ H) hx0 S) (hlim x hx S)
  rw [inv_mul_eq_iff_eq_mul₀ hf.ne'] at h
  rw [h, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_assoc, Finset.mul_sum]
  exact congrArg (· * v S) (Finset.sum_congr rfl fun c _ => by ring)

/-- **At `j = 0` the vector of the class is the fixed vector, up to a factor**: every `x` carried by
the class and the rules below it, with `x A ^ H = x`, is a multiple of it. Here the class is a
critical class of `A ^ H` of height one, `A` is nonnegative of spectral radius at most one and
`H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.eq_smul_of_fixed (hv : IsCyclicClassVector A H 0 C v)
    (hA : ∀ i j, 0 ≤ A i j)
    (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H) (hM : IsPeriodMultiple A H)
    (hC : IsCriticalClass (A ^ H) C) (hCj : ∀ c ∈ C, ruleHeight A c = 1) {x : V → ℝ}
    (hx : ∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (A ^ H).Reachable c T) (hfix : x ᵥ* A ^ H = x) :
    ∃ t : ℝ, x = t • v := by
  obtain ⟨b, -, -, h⟩ := hv.vecMul_pow_sub_one hA hrad hH hM hC hCj
  have h1 := h x hx (by
    rw [zero_add, pow_one, Matrix.vecMul_sub, hfix, Matrix.vecMul_one, sub_self])
  rw [pow_zero, Matrix.vecMul_one] at h1
  exact ⟨_, h1⟩

/-- **Existence.** The vector of the class is itself `x (B - 1) ^ j`, `B = A ^ H`, for an `x`
carried by the class and the rules below it with `x (B - 1) ^ (j + 1) = 0`. Here the class is a
critical class of `B` of critical height `j + 1`, `A` is nonnegative of spectral radius at most one
and `H ≥ 1` is a common multiple of the periods of its critical classes. -/
theorem IsCyclicClassVector.exists_vecMul_pow_sub_one_eq (hv : IsCyclicClassVector A H j C v)
    (hA : ∀ i j, 0 ≤ A i j) (hrad : spectralRadius ℂ (A.map Complex.ofReal) ≤ 1) (hH : 0 < H)
    (hM : IsPeriodMultiple A H) (hC : IsCriticalClass (A ^ H) C)
    (hCj : ∀ c ∈ C, ruleHeight A c = j + 1) :
    ∃ x : V → ℝ, (∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (A ^ H).Reachable c T) ∧
      x ᵥ* (A ^ H - 1) ^ (j + 1) = 0 ∧ x ᵥ* (A ^ H - 1) ^ j = v := by
  have hOL := hM.hasPowerLimitsMod hA hrad hH
  have hB : ∀ i j, 0 ≤ (A ^ H) i j := Matrix.pow_apply_nonneg hA H
  obtain ⟨c, hc⟩ := hC.1.nonempty
  obtain ⟨a, ha, hac⟩ := hv c hc
  have hH' : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hH.ne'
  obtain ⟨B, hBdef⟩ : ∃ B, B = A ^ H := ⟨_, rfl⟩
  obtain ⟨q, hq, hq1⟩ := B.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    B.charpoly_monic.ne_zero 1
  obtain ⟨e, he⟩ : ∃ e, e = B.charpoly.rootMultiplicity 1 := ⟨_, rfl⟩
  rw [← he] at hq
  have hq1' : q.eval 1 ≠ 0 := fun h => hq1 (Polynomial.dvd_iff_isRoot.2 h)
  -- the vector `e_c q(B)`
  obtain ⟨x, hx⟩ : ∃ x : V → ℝ, x = Pi.single c 1 ᵥ* Polynomial.aeval B q := ⟨_, rfl⟩
  have hxB : ∀ (m : ℕ) (S : V), (x ᵥ* B ^ m) S =
      ∑ i ∈ q.support, q.coeff i * (B ^ (m + i)) c S := fun m S => by
    rw [hx, Matrix.vecMul_vecMul, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self _),
      Finset.sum_mul, Matrix.single_one_vecMul]
    change (∑ i ∈ Finset.range (q.natDegree + 1), (q.coeff i • B ^ i) * B ^ m) c S = _
    rw [Matrix.sum_apply]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.sum_subset
      (Polynomial.supp_subset_range (Nat.lt_succ_self _)) fun i _ hi => ?_).symm
    · rw [Matrix.smul_mul, ← pow_add, Matrix.smul_apply, smul_eq_mul, add_comm i m]
    · rw [Polynomial.notMem_support_iff.1 hi, zero_mul]
  have hsupp : ∀ T, x T ≠ 0 → T ∈ C ∨ ∃ c ∈ C, (A ^ H).Reachable c T := fun T hT => by
    have h := hxB 0 T
    rw [pow_zero, Matrix.vecMul_one] at h
    rw [h] at hT
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
    have hi' := (mul_ne_zero_iff.1 hi).2
    rw [zero_add, hBdef] at hi'
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [pow_zero, Matrix.one_apply] at hi'
      by_cases hcT : c = T
      · exact Or.inl (hcT ▸ hc)
      · rw [if_neg hcT] at hi'; exact absurd rfl hi'
    · exact Or.inr ⟨c, hc, i, hi0,
        lt_of_le_of_ne (Matrix.pow_apply_nonneg hB i c T) hi'.symm⟩
  have hkill : x ᵥ* (B - 1) ^ e = 0 := by
    have h1 : Polynomial.aeval B ((Polynomial.X - Polynomial.C (1 : ℝ)) ^ e) = (B - 1) ^ e := by
      rw [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_one]
    rw [hx, Matrix.vecMul_vecMul, ← h1, ← map_mul, mul_comm q, ← hq, Matrix.aeval_self_charpoly,
      Matrix.vecMul_zero]
  -- the limit at the scale `m ^ j`
  have hlim : ∀ S, Tendsto (fun m : ℕ => (x ᵥ* B ^ m) S / Real.powScale j m) atTop
      (𝓝 (q.eval 1 * a * (H : ℝ) ^ j * v S)) := fun S => by
    have h1 : Tendsto (fun m : ℕ => ∑ i ∈ q.support, q.coeff i *
        ((A ^ (H * m + (0 + H * i))) c S / Real.powScale j (H * m + (0 + H * i)) *
          (Real.powScale j (H * m + (0 + H * i)) / Real.powScale j m))) atTop
        (𝓝 (∑ i ∈ q.support, q.coeff i * (a * v S * (H : ℝ) ^ j))) := by
      refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
      have h := tendsto_powerLimit hA hOL j (0 + H * i) (hCj c hc).le S
      rw [powerLimit_add_mul hA hOL, hac S] at h
      exact h.mul (Real.tendsto_powScale_mul_add_div j hH _)
    have e1 : ∑ i ∈ q.support, q.coeff i * (a * v S * (H : ℝ) ^ j) =
        q.eval 1 * a * (H : ℝ) ^ j * v S := by
      rw [← Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.sum]
      simp only [one_pow, mul_one]
      ring
    rw [e1] at h1
    refine h1.congr fun m => ?_
    rw [hxB m S, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_div_cancel₀ (Real.powScale_pos j _).ne', hBdef, ← pow_mul, mul_div_assoc,
      show H * m + (0 + H * i) = H * (m + i) by ring]
  -- `x (B - 1) ^ (j + 1) = 0`
  have hzero : x ᵥ* (B - 1) ^ (j + 1) = 0 := by
    by_contra hne
    have hex : ∃ d, x ᵥ* (B - 1) ^ (d + 1) = 0 := ⟨e, by
      rw [pow_succ, ← Matrix.vecMul_vecMul, hkill, Matrix.zero_vecMul]⟩
    classical
    have hd := Nat.find_spec hex
    have hmin := fun d hd' => Nat.find_min hex (m := d) hd'
    obtain ⟨d, hdd⟩ : ∃ d, d = Nat.find hex := ⟨_, rfl⟩
    rw [← hdd] at hd hmin
    have hjd : j < d := by
      by_contra hle
      refine hne ?_
      rw [show j + 1 = d + 1 + (j - d) by omega, pow_add, ← Matrix.vecMul_vecMul, hd,
        Matrix.zero_vecMul]
    refine hmin (d - 1) (by omega) ?_
    rw [show d - 1 + 1 = d by omega]
    funext S
    have h1 := tendsto_vecMul_pow_div_powScale B hd S
    have h2 : Tendsto (fun m : ℕ => Real.powScale j m / Real.powScale d m) atTop (𝓝 0) := by
      have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.pow (d - j)
      rw [zero_pow (by omega)] at h
      refine h.congr fun m => ?_
      have hp : ((m : ℝ) + 1) ≠ 0 := by positivity
      unfold Real.powScale
      rw [Pi.inv_apply, inv_pow, eq_div_iff (pow_ne_zero d hp), inv_mul_eq_div,
        div_eq_iff (pow_ne_zero _ hp), ← pow_add, Nat.add_sub_cancel' hjd.le]
    have h3 := (hlim S).mul h2
    rw [mul_zero] at h3
    have h4 := tendsto_nhds_unique h1 (h3.congr fun m => by
      rw [div_mul_div_cancel₀ (Real.powScale_pos j m).ne'])
    exact (mul_eq_zero.1 h4).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 d.factorial_ne_zero))
  -- scale it
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = j.factorial * (q.eval 1 * a * (H : ℝ) ^ j) := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := ht ▸ mul_ne_zero (Nat.cast_ne_zero.2 j.factorial_ne_zero)
    (mul_ne_zero (mul_ne_zero hq1' ha.ne') (pow_ne_zero j hH'))
  have hmain : x ᵥ* (B - 1) ^ j = t • v := funext fun S => by
    have h := tendsto_nhds_unique (tendsto_vecMul_pow_div_powScale B hzero S) (hlim S)
    rw [inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 j.factorial_ne_zero)] at h
    rw [h, Pi.smul_apply, smul_eq_mul, ht]
    ring
  subst hBdef
  refine ⟨t⁻¹ • x, fun T hT => hsupp T fun h0 => hT (by rw [Pi.smul_apply, h0, smul_zero]), ?_, ?_⟩
  · rw [Matrix.smul_vecMul, hzero, smul_zero]
  · rw [Matrix.smul_vecMul, hmain, smul_smul, inv_mul_cancel₀ ht0, one_smul]

end

end PricedGrammars.DepthTail

namespace MultitypeGaltonWatson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The vectors of the growth statement -/

/-- Let the growth statement hold at a rule `R` of a critical class of `ρ⁻¹ M` of height `j + 1`,
and let `R` reach the class `C₁` in `k ≡ r` steps modulo `H`. Then the row `R` of the limit of the
means at residue `r` is a positive multiple of the vector `w C₁` of that class. Here `M` is
nonnegative of spectral radius at most `ρ`, `ρ > 0`, `H ≥ 1` is a common multiple of the periods of
the critical classes of `ρ⁻¹ M`, and the classes of the statement, `C₁` among them, are the critical
classes of `(ρ⁻¹ M) ^ H` of height `j + 1`. -/
theorem HasCyclicClassLimitsAt.exists_powerLimit_eq {μ : V → Measure (V → ℕ)}
    {M : Matrix V V ℝ} {ρ : ℝ} {H j : ℕ} {tops : Finset (Set V)} {w : Set V → V → ℝ} {R : V}
    (hT : HasCyclicClassLimitsAt μ M ρ H j tops w R) (hMnn : ∀ i j, 0 ≤ M i j) (hρ : 0 < ρ)
    (hrad : M.realRadius ≤ ρ) (hH : 0 < H) (hM : IsPeriodMultiple (ρ⁻¹ • M) H)
    (htops : ∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • M) ^ H) C ∧
      ∀ c ∈ C, ruleHeight (ρ⁻¹ • M) c = j + 1))
    {D : Set V} (hD : DepthTail.IsCriticalClass (ρ⁻¹ • M) D) (hR : R ∈ D)
    (hRj : ruleHeight (ρ⁻¹ • M) R = j + 1) {r : ℕ} {C₁ : Set V} (hC₁ : C₁ ∈ tops)
    (hin : ∃ c ∈ C₁, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) R c) :
    ∃ b : ℝ, 0 < b ∧ ∀ S, powerLimit (ρ⁻¹ • M) H j r R S = b * w C₁ S := by
  have hA := inv_smul_apply_nonneg hMnn hρ
  have hrad' := spectralRadius_inv_smul_le_one hMnn hρ hrad
  obtain ⟨C₂, -, -, huniq⟩ := exists_unique_cyclicClass_residue_pow hA hrad' hH htops hD hR hRj r
  obtain ⟨W, h1, -, -, h4⟩ := hT
  refine ⟨∫ ω, W r C₁ ω ∂offspringArrayLaw μ, ((h4 r).1 C₁ hC₁).2 hin, fun S => ?_⟩
  refine tendsto_nhds_unique (tendsto_pow_apply_div_powerLimit hMnn hρ hH
    (hM.hasPowerLimitsMod hA hrad' hH) j r hRj.le S) ?_
  have h := (h4 r).2 S
  rwa [Finset.sum_eq_single_of_mem C₁ hC₁ fun C hC hne => by
    rw [integral_eq_zero_of_ae ((h1 r).1.mono fun ω hω => hω.2.1 C hC fun hin' =>
      hne ((huniq C hC hin').trans (huniq C₁ hC₁ hin).symm)), zero_mul]] at h

/-- **The vectors of the growth statement are vectors of their classes** in the sense of
`IsCyclicClassVector`: `w C` is one for `ρ⁻¹ M` and the class `C`, when the growth statement holds
at every rule of `C`. Here `M` is nonnegative of spectral radius at most `ρ`, `ρ > 0`, `H ≥ 1` is a
common multiple of the periods of the critical classes of `ρ⁻¹ M`, and `C` is one of the classes of
the statement, the critical classes of `(ρ⁻¹ M) ^ H` of height `j + 1`. -/
theorem HasCyclicClassLimitsAt.isCyclicClassVector {μ : V → Measure (V → ℕ)}
    {M : Matrix V V ℝ} {ρ : ℝ} {H j : ℕ} {tops : Finset (Set V)} {w : Set V → V → ℝ}
    (hMnn : ∀ i j, 0 ≤ M i j) (hρ : 0 < ρ)
    (hrad : M.realRadius ≤ ρ) (hH : 0 < H) (hM : IsPeriodMultiple (ρ⁻¹ • M) H)
    (htops : ∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • M) ^ H) C ∧
      ∀ c ∈ C, ruleHeight (ρ⁻¹ • M) c = j + 1)) {C : Set V} (hC : C ∈ tops)
    (hT : ∀ c ∈ C, HasCyclicClassLimitsAt μ M ρ H j tops w c) :
    IsCyclicClassVector (ρ⁻¹ • M) H j C (w C) := fun c hc => by
  have hA := inv_smul_apply_nonneg hMnn hρ
  obtain ⟨hCc, hCj⟩ := (htops C).1 hC
  obtain ⟨D, hD, hsub⟩ :=
    exists_isCriticalClass_of_pow hA (spectralRadius_inv_smul_le_one hMnn hρ hrad) hH hCc
  exact (hT c hc).exists_powerLimit_eq hMnn hρ hrad hH hM htops hD (hsub hc) (hCj c hc) hC
    ⟨c, hc, 0, rfl, by rw [pow_zero, Matrix.one_apply_eq]; exact one_pos⟩

/-- **The vectors of the classes a class moves through.** If some rule of the class `C` reaches some
rule of the class `C₁` in `k ≡ r` steps modulo `H`, then `w C` times `(ρ⁻¹ M) ^ r` is a positive
multiple of `w C₁`. Here the growth statement holds at every rule of `C`, `M` is nonnegative of
spectral radius at most `ρ`, `ρ > 0`, `H ≥ 1` is a common multiple of the periods of the critical
classes of `ρ⁻¹ M`, and `C` and `C₁` are classes of the statement, the critical classes of
`(ρ⁻¹ M) ^ H` of height `j + 1`. -/
theorem HasCyclicClassLimitsAt.exists_vecMul_pow_eq {μ : V → Measure (V → ℕ)}
    {M : Matrix V V ℝ} {ρ : ℝ} {H j : ℕ}
    {tops : Finset (Set V)} {w : Set V → V → ℝ} (hMnn : ∀ i j, 0 ≤ M i j) (hρ : 0 < ρ)
    (hrad : M.realRadius ≤ ρ) (hH : 0 < H) (hM : IsPeriodMultiple (ρ⁻¹ • M) H)
    (htops : ∀ C, C ∈ tops ↔ (DepthTail.IsCriticalClass ((ρ⁻¹ • M) ^ H) C ∧
      ∀ c ∈ C, ruleHeight (ρ⁻¹ • M) c = j + 1)) {C : Set V} (hC : C ∈ tops)
    (hT : ∀ c ∈ C, HasCyclicClassLimitsAt μ M ρ H j tops w c) {r : ℕ} {C₁ : Set V} (hC₁ : C₁ ∈ tops)
    (hin : ∃ c ∈ C, ∃ c₁ ∈ C₁, ∃ k, k % H = r % H ∧ 0 < ((ρ⁻¹ • M) ^ k) c c₁) :
    ∃ b : ℝ, 0 < b ∧ w C ᵥ* (ρ⁻¹ • M) ^ r = b • w C₁ := by
  have hA := inv_smul_apply_nonneg hMnn hρ
  have hrad' := spectralRadius_inv_smul_le_one hMnn hρ hrad
  obtain ⟨c, hc, c₁, hc₁, k, hk, hp⟩ := hin
  obtain ⟨hCc, hCj⟩ := (htops C).1 hC
  obtain ⟨D, hD, hsub⟩ := exists_isCriticalClass_of_pow hA hrad' hH hCc
  obtain ⟨a, ha, hac⟩ := isCyclicClassVector hMnn hρ hrad hH hM htops hC hT c hc
  obtain ⟨b, hb, hbc⟩ := (hT c hc).exists_powerLimit_eq hMnn hρ hrad hH hM htops hD (hsub hc)
    (hCj c hc) hC₁ ⟨c₁, hc₁, k, hk, hp⟩
  refine ⟨a⁻¹ * b, mul_pos (inv_pos.2 ha) hb, funext fun S => ?_⟩
  have h := sum_powerLimit_mul_pow hA hH (hM.hasPowerLimitsMod hA hrad' hH) j 0 r (hCj c hc).le S
  rw [zero_add, hbc S] at h
  simp only [hac, mul_assoc] at h
  rw [← Finset.mul_sum] at h
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← h, inv_mul_cancel_left₀ ha.ne']
  rfl

/-- **The limit vectors at consecutive residues.** For a probabilistic polynomial system, `ρ > 1`,
powers of `ρ⁻¹ M`, `M` the mean matrix, converging along residues modulo `H`, and a start with no
rule of critical height `j + 2` or more: almost surely the limit vector at residue `r + 1` is the
limit vector at residue `r` times `ρ⁻¹ M`. -/
theorem ae_growthLimit_succ_eq_vecMul {F : MonotonePolySystem V}
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {ρ : ℝ} (hρ : 1 < ρ) {H : ℕ} (hH : 0 < H)
    (hOL : HasPowerLimitsMod (ρ⁻¹ • F.meanMatrix) H) (j : ℕ) (z₀ : V → ℕ)
    (hz : ∀ R, j + 2 ≤ ruleHeight (ρ⁻¹ • F.meanMatrix) R → z₀ R = 0) (r : ℕ) :
    ∀ᵐ ω ∂offspringArrayLaw F.offspringMeasure,
      growthLimit F.meanMatrix ρ H j (r + 1) z₀ ω =
        growthLimit F.meanMatrix ρ H j r z₀ ω ᵥ* (ρ⁻¹ • F.meanMatrix) := by
  have hMnn := F.meanMatrix_nonneg
  have hA := inv_smul_apply_nonneg hMnn (one_pos.trans hρ)
  have hM := F.hasMeanMatrix_offspringMeasure
  have h2 := F.lintegral_sq_offspringMeasure_ne_top
  filter_upwards [tendsto_sum_shiftedPowerLimit hM h2 hMnn hρ hH hOL j z₀ hz r,
    tendsto_sum_shiftedPowerLimit hM h2 hMnn hρ hH hOL j z₀ hz (r + 1),
    (tendsto_div_powScale_growthLimit hM h2 hMnn hρ hH hOL j z₀ hz r).1] with ω h1 h3 h4
  funext S
  have h5 := tendsto_finsetSum Finset.univ fun T (_ : T ∈ Finset.univ) =>
    (h1 T).mul_const ((ρ⁻¹ • F.meanMatrix) T S)
  refine tendsto_nhds_unique (h3 S) (h5.congr fun n => ?_)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hR : generationVector z₀ n ω R = 0
  · simp [hR]
  · have hRj : ruleHeight (ρ⁻¹ • F.meanMatrix) R ≤ j + 1 := by
      by_contra hlt
      exact hR (h4.2.1 n R (by omega))
    have h6 := sum_powerLimit_mul_pow hA hH hOL j (r + (H - 1) * n) 1 hRj S
    rw [pow_one, show r + (H - 1) * n + 1 = r + 1 + (H - 1) * n by omega] at h6
    unfold shiftedPowerLimit
    rw [← h6, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun T _ => by ring

end MultitypeGaltonWatson
