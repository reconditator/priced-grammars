/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.MartinExitLaw

/-!
# Witness: what fails without the hypotheses of a Martin reference

Five small kernels, each showing a clause of the Martin theory failing when a hypothesis is
dropped (`NonnegKernel.IsMartinReference`, countability of the index, a reference of finite
support, a reference of finite total mass, finite rows).

## Main definitions

* `NonnegKernel.MartinReferenceWitness.infiniteEntryKernel` — on `Bool`, the single entry
  `K false true = ∞`.
* `NonnegKernel.MartinReferenceWitness.fanKernel A` — on `Option A`, mass one from `none` to every
  `some a`.
* `NonnegKernel.MartinReferenceWitness.rayKernel` — on `Option ℕ`, mass one from `some n` to
  `some (n + 1)`; `NonnegKernel.MartinReferenceWitness.rayIndicator` — the indicator of the ray.
* `NonnegKernel.MartinReferenceWitness.natRayKernel` — on `ℕ`, mass one from `n` to `n + 1`.

## Main results

* `NonnegKernel.MartinReferenceWitness.infiniteEntryKernel_not_isMartinReference` — every diagonal
  Green entry is one, `G(false, true) = ∞`, and the point mass at `false` is not a Martin reference:
  finiteness of the diagonal of the Green kernel does not make a point reference.
* `NonnegKernel.MartinReferenceWitness.fan_isMartinReference`,
  `NonnegKernel.MartinReferenceWitness.fan_not_exists_isExcessive_pos` — for uncountable `A` the
  point mass at the root of the fan is a Martin reference, and no excessive function of the fan
  is positive and finite at every state: `NonnegKernel.exists_isExcessive_pos` needs a countable
  index.
* `NonnegKernel.MartinReferenceWitness.ray_not_isMartinReference_and_isHarmonic` — the point mass
  at a state that does not reach the ray is not a Martin reference, and the indicator of the ray
  is harmonic, finite and not zero with reference mass zero.
* `NonnegKernel.MartinReferenceWitness.zero_exists_martinBoundary_tsum_eq_zero` — for the zero
  kernel on `ℕ` and `π ≡ 1`, a Martin reference, some boundary point has reference mass zero:
  the bound `NonnegKernel.tsum_mul_martinKernelAt_le_one` is strict there, so the normalisation
  `∑' o, π o * K_π(o, ξ) = 1` is not automatic at a reference of infinite support.
* `NonnegKernel.MartinReferenceWitness.fan_exists_martinBoundary_not_isHarmonic` — on the
  countable fan, whose root row has infinitely many entries one, with the point reference at the
  root, some boundary point has a kernel that is not harmonic: the finite rows of
  `NonnegKernel.isHarmonic_martinKernelAt_of_finite` cannot be dropped.
* `NonnegKernel.MartinReferenceWitness.natRay_martinExitLaw_ne_withDensity` — on the deterministic
  ray `natRayKernel` with the counting reference `π ≡ 1`, a Martin reference of infinite total mass,
  the exit law from every state is not `ν_π.withDensity K_π(x, ·)`: the hypothesis of finite total
  mass of `NonnegKernel.martinExitLaw_dirac_eq_withDensity` cannot be dropped.

## Modeling decisions

* The kernels are written as literals with values in `[0, ∞]`; each witness states the failing
  clause itself, together with the hypotheses that do hold.
* The point references are `Pi.single o 1`, as in `NonnegKernel.isMartinReference_single_iff`.

## Scope

* `NonnegKernel.exists_isMartinReference_pos` holds without a countable index
  (`PricedGrammars.Classical.NonnegKernel.MartinReferencePositive`); so the fan has a positive
  Martin reference.
* No witness for the finite-mass hypothesis of the representation is given here: that the
  hypothesis is necessary is the theorem
  `NonnegKernel.IsHarmonic.tsum_mul_ne_top_iff_exists_martinRepresentation`.

## Tags

witness, Martin kernel, Martin reference, Martin boundary, excessive function
-/

@[expose] public section

noncomputable section

open scoped ENNReal

open Filter MeasureTheory

namespace NonnegKernel.MartinReferenceWitness

/-! ## Two states with one infinite entry -/

/-- The kernel on `Bool` with the single entry `K false true = ∞`. -/
def infiniteEntryKernel : NonnegKernel Bool := fun i j => if i = false ∧ j = true then ⊤ else 0

theorem infiniteEntryKernel_mul_self : infiniteEntryKernel * infiniteEntryKernel = 0 := by
  ext i k
  rw [mul_apply, zero_apply]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  cases i <;> cases j <;> cases k <;> simp [infiniteEntryKernel]

/-- **A finite diagonal does not give a point reference**: every diagonal entry of the Green
kernel of `infiniteEntryKernel` is one, the entry `G(false, true)` is infinite, and the point mass
at `false` is not a Martin reference. -/
theorem infiniteEntryKernel_not_isMartinReference :
    (∀ i, green infiniteEntryKernel i i = 1) ∧ green infiniteEntryKernel false true = ⊤ ∧
      ¬ IsMartinReference infiniteEntryKernel (Pi.single false 1) := by
  have hG := green_eq_one_add_of_mul_self_eq_zero infiniteEntryKernel_mul_self
  have htop : green infiniteEntryKernel false true = ⊤ := by
    rw [hG, add_apply]
    simp [infiniteEntryKernel]
  refine ⟨fun i => ?_, htop, fun h => ?_⟩
  · rw [hG, add_apply, one_apply_self]
    cases i <;> simp [infiniteEntryKernel]
  · exact ((isMartinReference_single_iff _ false).1 h true).2 htop

/-! ## The uncountable fan -/

variable {A : Type*}

/-- The fan on `Option A`: one step of mass one from `none` to each `some a`, nothing else. -/
def fanKernel (A : Type*) : NonnegKernel (Option A) :=
  fun i j => if i = none ∧ j ≠ none then 1 else 0

theorem fanKernel_mul_self : fanKernel A * fanKernel A = 0 := by
  ext i k
  rw [mul_apply, zero_apply]
  refine ENNReal.tsum_eq_zero.2 fun j => ?_
  cases j <;> simp [fanKernel]

/-- **The point mass at the root of the fan is a Martin reference**: its Green measure is one at
every state. -/
theorem fan_isMartinReference [DecidableEq A] :
    IsMartinReference (fanKernel A) (Pi.single none 1) := by
  have hG := green_eq_one_add_of_mul_self_eq_zero (fanKernel_mul_self (A := A))
  refine (isMartinReference_single_iff _ none).2 fun y => ?_
  have : green (fanKernel A) none y = 1 := by
    rw [hG, add_apply]
    cases y <;> simp [fanKernel, one_apply_of_ne]
  rw [this]
  exact ⟨one_ne_zero, ENNReal.one_ne_top⟩

/-- **No positive finite excessive function on the uncountable fan**: for uncountable `A`, no
`h` excessive for `fanKernel A` is positive and finite at every state, although the fan has a
Martin reference (`fan_isMartinReference`); the countability hypothesis of
`NonnegKernel.exists_isExcessive_pos` cannot be dropped. -/
theorem fan_not_exists_isExcessive_pos [Uncountable A] :
    ¬ ∃ h : Option A → ℝ≥0∞, IsExcessive (fanKernel A) h ∧ (∀ i, h i ≠ 0) ∧ ∀ i, h i ≠ ⊤ := by
  rintro ⟨h, hex, hpos, htop⟩
  have hsum : ∑' j, fanKernel A none j * h j ≠ ⊤ :=
    ne_top_of_le_ne_top (htop none) (hex none)
  have hc := Summable.countable_support_ennreal hsum
  have hsub : Set.range (some : A → Option A) ⊆
      Function.support fun j => fanKernel A none j * h j := by
    rintro _ ⟨a, rfl⟩
    simp [fanKernel, hpos (some a)]
  have hu : (Set.univ : Set A).Countable := by
    simpa [Set.preimage_range] using (hc.mono hsub).preimage (Option.some_injective A)
  exact not_countable (Set.countable_univ_iff.1 hu)

/-! ## The unreached ray -/

/-- The ray on `Option ℕ`: one step of mass one from `some n` to `some (n + 1)`; the extra state
`none` has a zero row and is not entered. -/
def rayKernel : NonnegKernel (Option ℕ) := fun i j =>
  match i, j with
  | some n, some m => if m = n + 1 then 1 else 0
  | _, _ => 0

/-- The indicator of the ray: one at every `some n`, zero at `none`. -/
def rayIndicator : Option ℕ → ℝ≥0∞ := fun i => if i = none then 0 else 1

theorem rayKernel_pow_apply_none (n : ℕ) (y : Option ℕ) (hn : n ≠ 0) :
    (rayKernel ^ n) none y = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ', mul_apply]
  exact ENNReal.tsum_eq_zero.2 fun j => by simp [rayKernel]

/-- **A reference that does not reach every state**: the point mass at the extra state of the
ray is not a Martin reference, and the indicator of the ray is a harmonic function, finite,
not zero, with reference mass `∑' o, π o * h o` zero. -/
theorem ray_not_isMartinReference_and_isHarmonic :
    ¬ IsMartinReference rayKernel (Pi.single none 1) ∧ IsHarmonic rayKernel rayIndicator ∧
      rayIndicator ≠ 0 ∧ (∀ i, rayIndicator i ≠ ⊤) ∧
        ∑' o, (Pi.single none 1 : Option ℕ → ℝ≥0∞) o * rayIndicator o = 0 := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun i => ?_, ?_⟩
  · have h0 : green rayKernel none (some 0) = 0 := by
      rw [green_apply]
      refine ENNReal.tsum_eq_zero.2 fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [pow_zero, one_apply_of_ne (Option.some_ne_none 0).symm]
      · exact rayKernel_pow_apply_none n _ hn.ne'
    exact ((isMartinReference_single_iff _ none).1 h (some 0)).1 h0
  · funext i
    rw [smul_apply]
    cases i with
    | none => simp [rayKernel, rayIndicator]
    | some n =>
      rw [tsum_eq_single (some (n + 1)) fun j hj => ?_]
      · simp [rayKernel, rayIndicator]
      · cases j with
        | none => simp [rayKernel]
        | some m =>
          have : m ≠ n + 1 := fun h => hj (by rw [h])
          simp [rayKernel, this]
  · have := congrFun h (some 0)
    simp [rayIndicator] at this
  · unfold rayIndicator
    split_ifs <;> simp
  · rw [tsum_eq_single none fun j hj => by rw [Pi.single_eq_of_ne hj, zero_mul]]
    simp [rayIndicator]

/-! ## A boundary point of reference mass zero -/

/-- The zero kernel on `ℕ` has a boundary point of reference mass zero at the reference `π ≡ 1`:
`π` is a Martin reference, and some point of the Martin boundary has
`∑' o, π o * K_π(o, ξ) = 0`, so the bound `NonnegKernel.tsum_mul_martinKernelAt_le_one` can be
strict at a reference of infinite support. -/
theorem zero_exists_martinBoundary_tsum_eq_zero :
    IsMartinReference (0 : NonnegKernel ℕ) (fun _ => 1) ∧
      ∃ ξ ∈ martinBoundary (0 : NonnegKernel ℕ) (fun _ => 1),
        ∑' o, (fun _ => (1 : ℝ≥0∞)) o * martinKernelAt o ξ = 0 := by
  have hG : green (0 : NonnegKernel ℕ) = 1 := by
    rw [green_eq_one_add_of_mul_self_eq_zero (zero_mul 0), add_zero]
  have hR : refGreen (0 : NonnegKernel ℕ) (fun _ => 1) = fun _ => 1 := by
    funext y
    rw [refGreen_apply, hG]
    simp only [one_mul]
    exact tsum_mul_one y (fun _ => 1) ▸ by simp
  have hπ : IsMartinReference (0 : NonnegKernel ℕ) (fun _ => 1) := fun y => by
    rw [hR]
    exact ⟨one_ne_zero, ENNReal.one_ne_top⟩
  have hcol : ∀ x, Tendsto (fun n => martinKernel (0 : NonnegKernel ℕ) (fun _ => 1) x n)
      atTop (nhds 0) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop x] with n hn
    rw [martinKernel_apply, hG, hR, one_apply_of_ne hn.ne, ENNReal.zero_div]
  have hy : Tendsto (id : ℕ → ℕ) atTop cofinite := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_id
  obtain ⟨ξ, hξ, hlim⟩ := MartinCompactification.exists_tendsto_ofIndex hy fun x => ⟨0, hcol x⟩
  refine ⟨hπ, ξ, hξ, ENNReal.tsum_eq_zero.2 fun o => ?_⟩
  have h1 := (MartinCompactification.tendsto_ofIndex_iff hy hξ).1 hlim o
  rw [tendsto_nhds_unique h1 (hcol o), mul_zero]

/-! ## A boundary point with strictly excessive kernel -/

/-- **A boundary point whose kernel is not harmonic**: on the countable fan `fanKernel ℕ` (whose
root row has infinitely many entries one) with the point reference at the root, a Martin
reference, some point of the Martin boundary has a kernel `K_π(·, ξ)` that is not harmonic (it is
excessive, `NonnegKernel.isExcessive_martinKernelAt`): the finite rows of
`NonnegKernel.isHarmonic_martinKernelAt_of_finite` cannot be dropped. -/
theorem fan_exists_martinBoundary_not_isHarmonic :
    IsMartinReference (fanKernel ℕ) (Pi.single none 1) ∧
      ∃ ξ ∈ martinBoundary (fanKernel ℕ) (Pi.single none 1),
        ¬ IsHarmonic (fanKernel ℕ) fun x => martinKernelAt x ξ := by
  have hπ : IsMartinReference (fanKernel ℕ) (Pi.single none 1) := fan_isMartinReference
  have hG := green_eq_one_add_of_mul_self_eq_zero (fanKernel_mul_self (A := ℕ))
  have hcol : ∀ x n, martinKernel (fanKernel ℕ) (Pi.single none 1) x (some n) =
      if x = some n then 1 else if x = none then 1 else 0 := fun x n => by
    rw [martinKernel_apply, refGreen_single, hG, add_apply, add_apply]
    cases x with
    | none => simp [fanKernel, one_apply_of_ne]
    | some m =>
      by_cases hm : m = n
      · subst hm
        simp [fanKernel, one_apply_self, one_apply_of_ne (Option.some_ne_none m).symm]
      · simp [fanKernel, one_apply_of_ne (show some m ≠ some n by simpa using hm), hm]
  set c : Option ℕ → ℝ≥0∞ := fun x => if x = none then 1 else 0 with hc
  have hlim : ∀ x, Tendsto (fun n => martinKernel (fanKernel ℕ) (Pi.single none 1) x (some n))
      atTop (nhds (c x)) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    cases x with
    | none => exact Eventually.of_forall fun n => by simp [hcol, hc]
    | some m =>
      filter_upwards [eventually_gt_atTop m] with n hn
      simp [hcol, hc, hn.ne]
  have hy : Tendsto (some : ℕ → Option ℕ) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact (Option.some_injective ℕ).tendsto_cofinite
  obtain ⟨ξ, hξ, hξlim⟩ :=
    MartinCompactification.exists_tendsto_ofIndex hy fun x => ⟨c x, hlim x⟩
  have hval : ∀ x, martinKernelAt x ξ = c x := fun x =>
    tendsto_nhds_unique ((MartinCompactification.tendsto_ofIndex_iff hy hξ).1 hξlim x) (hlim x)
  refine ⟨hπ, ξ, hξ, fun hh => ?_⟩
  have := congrFun hh none
  rw [smul_apply, hval none] at this
  simp only [hval, hc, fanKernel] at this
  simp at this

/-! ## A reference of infinite mass where the density theorem fails -/

/-- The deterministic ray on `ℕ`: one step of mass one from `n` to `n + 1`. -/
def natRayKernel : NonnegKernel ℕ := fun i j => if j = i + 1 then 1 else 0

theorem natRayKernel_pow_apply (n x y : ℕ) :
    (natRayKernel ^ n) x y = if y = x + n then 1 else 0 := by
  induction n generalizing y with
  | zero => simp [one_apply, eq_comm]
  | succ n ih =>
    rw [pow_succ, mul_apply, tsum_eq_single (x + n) fun j hj => by simp [ih, hj]]
    simp [ih, natRayKernel, ← add_assoc]

theorem natRayKernel_green_apply (x y : ℕ) :
    green natRayKernel x y = if x ≤ y then 1 else 0 := by
  rw [green_apply]
  simp_rw [natRayKernel_pow_apply]
  split_ifs with h
  · rw [tsum_eq_single (y - x) fun n hn => by rw [if_neg (by omega)]]
    rw [if_pos (by omega)]
  · exact ENNReal.tsum_eq_zero.2 fun n => by rw [if_neg (by omega)]

theorem natRayKernel_refGreen_apply (y : ℕ) :
    refGreen natRayKernel (fun _ => 1) y = y + 1 := by
  rw [refGreen_apply]
  simp_rw [one_mul, natRayKernel_green_apply]
  rw [tsum_eq_sum (s := Finset.range (y + 1)) fun o ho =>
    if_neg (by rw [Finset.mem_range] at ho; omega)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun o ho =>
    if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ho))]
  simp

theorem natRayKernel_tsum_apply (i : ℕ) : ∑' j, natRayKernel i j = 1 := by
  rw [tsum_eq_single (i + 1) fun j hj => by simp [natRayKernel, hj]]
  simp [natRayKernel]

theorem natRayKernel_isSubstochastic : IsSubstochastic natRayKernel := fun i =>
  (natRayKernel_tsum_apply i).le

/-- **The density theorem needs a reference of finite mass**: on the deterministic ray with the
counting reference `π ≡ 1`, `π` is a Martin reference (of infinite total mass), and for every start
`x` the exit law is not `ν_π.withDensity K_π(x, ·)`: the extended kernel `K_π(x, ·)` vanishes on the
whole Martin boundary, which carries the whole exit law from `x`. So the hypothesis
`∑' i, π i ≠ ⊤` of `NonnegKernel.martinExitLaw_dirac_eq_withDensity` cannot be dropped. -/
theorem natRay_martinExitLaw_ne_withDensity :
    IsMartinReference natRayKernel (fun _ => 1) ∧ ∀ x,
      martinExitLaw natRayKernel (fun _ => 1) natRayKernel_isSubstochastic
          (Measure.dirac (some x)) ≠
        (martinExitLaw natRayKernel (fun _ => 1) natRayKernel_isSubstochastic
          (Measure.sum fun i => (1 : ℝ≥0∞) • Measure.dirac (some i))).withDensity
            fun ξ => martinKernelAt x ξ := by
  have hπ : IsMartinReference natRayKernel (fun _ => 1) := fun y => by
    rw [natRayKernel_refGreen_apply]
    exact ⟨by simp, by simp⟩
  refine ⟨hπ, fun x h => ?_⟩
  -- the extended kernel vanishes on the boundary
  have hzero : ∀ ξ ∈ martinBoundary natRayKernel (fun _ => 1), martinKernelAt x ξ = 0 := by
    intro ξ hξ
    have hle : ∀ N : ℕ, martinKernelAt x ξ ≤ (N : ℝ≥0∞)⁻¹ := by
      intro N
      have hC : IsClosed {p : (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞) | p.1 x ≤ (N : ℝ≥0∞)⁻¹ ∨
          ∃ y ∈ Finset.range N, p.2 y = 1} := by
        have : {p : (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞) | p.1 x ≤ (N : ℝ≥0∞)⁻¹ ∨
            ∃ y ∈ Finset.range N, p.2 y = 1} = {p | p.1 x ≤ (N : ℝ≥0∞)⁻¹} ∪
              ⋃ y ∈ (Finset.range N : Set ℕ), {p | p.2 y = 1} := by
          ext p; simp
        rw [this]
        exact (isClosed_le ((continuous_apply x).comp continuous_fst) continuous_const).union
          ((Finset.range N).finite_toSet.isClosed_biUnion fun y _ =>
            isClosed_eq ((continuous_apply y).comp continuous_snd) continuous_const)
      have hmem := MartinCompactification.coe_mem_of_isClosed hC (fun y => by
        by_cases hyN : N ≤ y
        · refine Or.inl ?_
          change martinKernel natRayKernel (fun _ => 1) x y ≤ _
          rw [martinKernel_apply, natRayKernel_refGreen_apply, natRayKernel_green_apply]
          calc (if x ≤ y then (1 : ℝ≥0∞) else 0) / (y + 1) ≤ 1 / (y + 1) := by
                gcongr; split_ifs <;> simp
            _ ≤ (N : ℝ≥0∞)⁻¹ := by
                rw [one_div]
                exact ENNReal.inv_le_inv.2 (by exact_mod_cast (show N ≤ y + 1 by omega))
        · exact Or.inr ⟨y, Finset.mem_range.2 (by omega),
            MartinCompactification.snd_ofIndex_apply_self (K := natRayKernel) y⟩) ξ
      rcases hmem with h1 | ⟨y, -, hy⟩
      · exact h1
      · rw [congrFun (MartinCompactification.mem_martinBoundary_iff.1 hξ) y] at hy
        exact absurd hy zero_ne_one
    exact le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero hle) zero_le
  -- the boundary carries the exit law from `x`
  have hharm : IsHarmonic natRayKernel 1 := by
    funext i
    rw [smul_apply]
    simp only [Pi.one_apply, mul_one]
    exact natRayKernel_tsum_apply i
  have hsurv : harmonicPart natRayKernel 1 x = 1 :=
    le_antisymm (harmonicPart_le _ 1 x) (le_harmonicPart hharm le_rfl x)
  have hL := martinExitLaw_dirac_martinBoundary natRayKernel_isSubstochastic hπ x
  rw [hsurv, h, withDensity_apply _
    MartinCompactification.isClosed_martinBoundary.measurableSet] at hL
  have hR : ∫⁻ ξ in martinBoundary natRayKernel (fun _ => 1), martinKernelAt x ξ
      ∂martinExitLaw natRayKernel (fun _ => 1) natRayKernel_isSubstochastic
        (Measure.sum fun i => (1 : ℝ≥0∞) • Measure.dirac (some i)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ ≤ ∫⁻ _ in martinBoundary natRayKernel (fun _ => 1), (0 : ℝ≥0∞)
          ∂martinExitLaw natRayKernel (fun _ => 1) natRayKernel_isSubstochastic
            (Measure.sum fun i => (1 : ℝ≥0∞) • Measure.dirac (some i)) :=
          setLIntegral_mono measurable_const fun ξ hξ => (hzero ξ hξ).le
      _ = 0 := by simp
  rw [hR] at hL
  exact zero_ne_one hL

end NonnegKernel.MartinReferenceWitness
