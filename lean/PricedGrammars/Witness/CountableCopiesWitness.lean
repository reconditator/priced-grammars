/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.DisjointUnionSkeleton
public import PricedGrammars.Countable.ReadOff
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ProfileProductTopology
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Copies of a two-rule loop: bounded-charge profiles are not closed under assembly

Copies `j ≥ 1` (indexed `j + 1` by `j ∈ ℕ`) of `A_j → ⟨B_j⟩⟨B_j⟩ | a`, `B_j → ⟨A_j⟩⟨A_j⟩ | b` at the
unit charge, disjoint. With `sm_j = (2j + 1)/(8j²)` (so `sm_j → 0`), profile 1 gives the terminal
productions shares `(sm_j, 1/2)` at `(A_j, B_j)` and profile 2 gives `(1/2, sm_j)`. Both are priced
at most `93/20 = 4.65` at every rule, uniformly in `j`. The assembly taking the row of `A_j` from
profile 1 and the row of `B_j` from profile 2 has stop share `sm_j` at both rules; its least fixed
point is exactly `2j` at both, which lies in `[1/(2sm_j), 1/(2sm_j) + 1)`, so it is unbounded over
the copies. The bounded-charge profiles are therefore not closed under per-rule assembly.

## Main definitions

* `CountableSkeleton.CopiesWitness.pair` — one copy; `CountableSkeleton.CopiesWitness.copies` —
  the copies, a disjoint union.
* `CountableSkeleton.CopiesWitness.row` — the row with a given stop share.
* `CountableSkeleton.CopiesWitness.stop` — `sm_{j+1} = (2(j + 1) + 1)/(8(j + 1)²)`.
* `CountableSkeleton.CopiesWitness.profiles` — profile 1 (`true`) and profile 2 (`false`).
* `CountableSkeleton.CopiesWitness.bound`, `CountableSkeleton.CopiesWitness.assembledCharge` —
  the uniform certificate and the assembly's solved charge.

## Main results

* `CountableSkeleton.CopiesWitness.chargedPhiAtShares_row` — the charged operator at row shares:
  `(s + (1 − s)/(1 + 2u))⁻¹`.
* `CountableSkeleton.CopiesWitness.chargedLfp_profiles_le`,
  `CountableSkeleton.CopiesWitness.profiles_mem_boundedChargeProfiles` — both profiles are priced at
  most `93/20` at every rule and are bounded-charge profiles.
* `CountableSkeleton.CopiesWitness.chargedLfp_assembly` — the assembly's least fixed point
  is `2(j + 1)` at both rules of copy `j`;
  `CountableSkeleton.CopiesWitness.chargedLfp_assembly_mem_Ico` — it lies in
  `[1/(2sm), 1/(2sm) + 1)`.
* `CountableSkeleton.CopiesWitness.boundedChargeProfiles_nonempty_and_interior_eq_empty` — the
  bounded-charge profiles are nonempty and have empty interior in the product topology (for each
  finite rule set some infinite production path avoids it: `exists_path_avoiding`).
* `CountableSkeleton.CopiesWitness.assembly_not_mem_boundedChargeProfiles`,
  `CountableSkeleton.CopiesWitness.not_forall_rowAssembly_mem_boundedChargeProfiles` — the
  assembly is not of bounded charge: the bounded-charge profiles are not closed under per-rule
  assembly.

## Modeling decisions

* **Rules and productions.** The rules are `Σ _ : ℕ, Bool` (`⟨j, true⟩ = A_{j+1}`,
  `⟨j, false⟩ = B_{j+1}`); at each rule the production `true` is the pair, `false` the terminal.
* **The stop shares** are the sequence `sm_j = (2j + 1)/(8j²)`, chosen so that the assembly's fixed
  point `x` with `2·sm·x² − x − 1 = 0` is the integer `2j`; any `sm_j → 0` would do, at the cost of
  a square root. Shares are real values read in `[0, ∞]` through `ENNReal.ofReal`.
* **The uniform bound** is the supersolution `(93/20, 73/40)` at the rules of stop shares
  `(sm_j, 1/2)`; its check uses only `0 < sm_j < 1`.

## Scope

This module is a witness: one hand-built family of copies; nothing here is a result about every
admissible grammar. The exact suprema of the two profiles' least fixed points are not computed.

## Tags

witness, countable skeleton, copies, disjoint union, bounded-charge profile, per-rule assembly
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace CopiesWitness

/-- **One copy** `A → ⟨B⟩⟨B⟩ | a`, `B → ⟨A⟩⟨A⟩ | b`: the rule `true` is `A`, `false` is `B`; at
each rule the production `true` references the other rule twice and `false` is terminal. -/
abbrev pair : CountableSkeleton Bool where
  Production _ := Bool
  countable _ := inferInstance
  nonempty _ := inferInstance
  mult R p := if p then Finsupp.single (!R) 2 else 0

/-- **The copies** `j ∈ ℕ` of `pair`, disjoint; copy `j` stands for the index `j + 1`. -/
abbrev copies : CountableSkeleton (Σ _ : ℕ, Bool) := sigma fun _ : ℕ => pair

/-- The row with stop share `s`: share `s` on the terminal production, `1 − s` on the pair, a
negative number being read as zero. -/
def row (s : ℝ) : Bool → ℝ≥0∞ := fun p => if p then ENNReal.ofReal (1 - s) else ENNReal.ofReal s

/-- The production charge of the pair production of `⟨j, R⟩` on the copies, at the unit charge and a
state. -/
theorem prodCharge_true (y : (Σ _ : ℕ, Bool) → ℝ≥0∞) (j : ℕ) (R : Bool) :
    copies.prodCharge copies.unitCharge y (R := ⟨j, R⟩) true = 1 + 2 * y ⟨j, !R⟩ := by
  rw [sigma_prodCharge]
  simp [prodCharge, unitCharge]

/-- The production charge of the terminal production of `⟨j, R⟩` on the copies, at the unit charge
and a state. -/
theorem prodCharge_false (y : (Σ _ : ℕ, Bool) → ℝ≥0∞) (j : ℕ) (R : Bool) :
    copies.prodCharge copies.unitCharge y (R := ⟨j, R⟩) false = 1 := by
  rw [sigma_prodCharge]
  simp [prodCharge, unitCharge]

/-- **The charged operator at row shares**: with stop share `s ∈ (0, 1)` at `⟨j, R⟩` and a state `y`
with the value `u ≥ 0` at the other rule of the copy, `Φ(y)⟨j, R⟩ = (s + (1 − s)/(1 + 2u))⁻¹`, on
the copies at the unit charge.
-/
theorem chargedPhiAtShares_row (s : (Σ _ : ℕ, Bool) → ℝ) (y : (Σ _ : ℕ, Bool) → ℝ≥0∞)
    (j : ℕ) (R : Bool) (hs0 : 0 < s ⟨j, R⟩) (hs1 : s ⟨j, R⟩ < 1) {u : ℝ} (hu : 0 ≤ u)
    (hy : y ⟨j, !R⟩ = ENNReal.ofReal u) :
    copies.chargedPhiAtShares copies.unitCharge (fun T => row (s T)) y ⟨j, R⟩ =
      ENNReal.ofReal ((s ⟨j, R⟩ + (1 - s ⟨j, R⟩) / (1 + 2 * u))⁻¹) := by
  rw [chargedPhiAtShares_apply]
  change (∑' p : Bool, row (s ⟨j, R⟩) p / copies.prodCharge copies.unitCharge y (R := ⟨j, R⟩) p)⁻¹
    = _
  rw [tsum_bool, prodCharge_true, prodCharge_false, hy]
  simp only [row, Bool.false_eq_true, ↓reduceIte, div_one]
  have h2u : (1 : ℝ≥0∞) + 2 * ENNReal.ofReal u = ENNReal.ofReal (1 + 2 * u) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [h2u, ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_add hs0.le (div_nonneg (by linarith) (by positivity)),
    ← ENNReal.ofReal_inv_of_pos (by positivity)]

/-- **Row shares are a share profile** on the copies when every stop share lies in `(0, 1)`. -/
theorem isShareProfile_row {s : (Σ _ : ℕ, Bool) → ℝ} (hs0 : ∀ R, 0 < s R)
    (hs1 : ∀ R, s R < 1) : copies.IsShareProfile fun T => row (s T) := by
  refine ⟨fun R p => ⟨?_, ?_⟩, fun R => ?_⟩
  · change 0 < row (s R) p
    cases p
    · exact ENNReal.ofReal_pos.mpr (hs0 R)
    · exact ENNReal.ofReal_pos.mpr (by linarith [hs1 R])
  · change row (s R) p ≠ ⊤
    cases p <;> exact ENNReal.ofReal_ne_top
  · change ∑' p : Bool, row (s R) p = 1
    rw [tsum_bool]
    simp only [row, Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (hs0 R).le (by linarith [hs1 R]), add_sub_cancel, ENNReal.ofReal_one]

/-- The stop share `sm_{j+1} = (2(j+1) + 1)/(8(j+1)²)` of copy `j`. -/
def stop (j : ℕ) : ℝ := (2 * ((j : ℝ) + 1) + 1) / (8 * ((j : ℝ) + 1) ^ 2)

theorem stop_pos (j : ℕ) : 0 < stop j := by
  unfold stop
  positivity

theorem stop_lt_one (j : ℕ) : stop j < 1 := by
  unfold stop
  rw [div_lt_one (by positivity)]
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- **Profile 1**: stop shares `(sm_j, 1/2)` at `(A_j, B_j)`. -/
def stopFirst : (Σ _ : ℕ, Bool) → ℝ := fun R => if R.2 then stop R.1 else 1 / 2

/-- **Profile 2**: stop shares `(1/2, sm_j)` at `(A_j, B_j)`. -/
def stopSecond : (Σ _ : ℕ, Bool) → ℝ := fun R => if R.2 then 1 / 2 else stop R.1

/-- The stop shares of the assembly: `sm_j` at both rules of copy `j`. -/
def stopAssembled : (Σ _ : ℕ, Bool) → ℝ := fun R => stop R.1

/-- **The two profiles**: `profiles true` is profile 1, `profiles false` is profile 2. -/
def profiles (i : Bool) : ∀ R, copies.Production R → ℝ≥0∞ :=
  fun T => row (if i then stopFirst T else stopSecond T)

/-- **The assembly** takes the row of `A_j` from profile 1 and the row of `B_j` from profile 2:
the rule `R` reads the profile `profiles R.2`. -/
theorem rowAssembly_profiles_eq :
    (fun R p => profiles R.2 R p) = fun T => row (stopAssembled T) := by
  funext R p
  rcases R with ⟨j, _ | _⟩ <;> rfl

theorem stopFirst_pos (R) : 0 < stopFirst R := by
  unfold stopFirst; split_ifs <;> first | exact stop_pos _ | norm_num

theorem stopFirst_lt_one (R) : stopFirst R < 1 := by
  unfold stopFirst; split_ifs <;> first | exact stop_lt_one _ | norm_num

theorem stopSecond_pos (R) : 0 < stopSecond R := by
  unfold stopSecond; split_ifs <;> first | exact stop_pos _ | norm_num

theorem stopSecond_lt_one (R) : stopSecond R < 1 := by
  unfold stopSecond; split_ifs <;> first | exact stop_lt_one _ | norm_num

/-- The two profiles are share profiles on the copies. -/
theorem isShareProfile_profiles (i : Bool) : copies.IsShareProfile (profiles i) := by
  cases i
  · exact isShareProfile_row stopSecond_pos stopSecond_lt_one
  · exact isShareProfile_row stopFirst_pos stopFirst_lt_one

/-- The uniform certificate: `93/20` at the rule of stop share `sm_j`, `73/40` at the other. -/
def bound (i : Bool) : (Σ _ : ℕ, Bool) → ℝ≥0∞ :=
  fun R => ENNReal.ofReal (if R.2 = i then 93 / 20 else 73 / 40)

/-- **Both profiles are priced at most `93/20`**, uniformly in `j`: on the copies at the unit charge
the least fixed point of each is at most the certificate `bound`, a supersolution. -/
theorem chargedLfp_profiles_le (i : Bool) :
    copies.chargedLfp copies.unitCharge (profiles i) ≤ bound i := by
  refine chargedLfp_le_of_isSupersolution fun R => ?_
  rcases R with ⟨j, R⟩
  have key1 : ∀ t : ℝ, 0 < t → t < 1 → (t + (1 - t) / (1 + 2 * (73 / 40)))⁻¹ ≤ 93 / 20 := by
    intro t ht0 ht1
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    nlinarith
  have key2 : ((1 / 2 : ℝ) + (1 - 1 / 2) / (1 + 2 * (93 / 20)))⁻¹ ≤ 73 / 40 := by norm_num
  have k1 := key1 _ (stop_pos j) (stop_lt_one j)
  have hpF : profiles false = fun T => row (stopSecond T) := rfl
  have hpT : profiles true = fun T => row (stopFirst T) := rfl
  cases i <;> cases R
  · rw [hpF, chargedPhiAtShares_row stopSecond (bound false) j false (stopSecond_pos _)
      (stopSecond_lt_one _) (u := 73 / 40) (by norm_num) (by simp [bound])]
    exact ENNReal.ofReal_le_ofReal (by simpa [stopSecond, bound] using k1)
  · rw [hpF, chargedPhiAtShares_row stopSecond (bound false) j true (stopSecond_pos _)
      (stopSecond_lt_one _) (u := 93 / 20) (by norm_num) (by simp [bound])]
    exact ENNReal.ofReal_le_ofReal (by simpa [stopSecond, bound] using key2)
  · rw [hpT, chargedPhiAtShares_row stopFirst (bound true) j false (stopFirst_pos _)
      (stopFirst_lt_one _) (u := 93 / 20) (by norm_num) (by simp [bound])]
    exact ENNReal.ofReal_le_ofReal (by simpa [stopFirst, bound] using key2)
  · rw [hpT, chargedPhiAtShares_row stopFirst (bound true) j true (stopFirst_pos _)
      (stopFirst_lt_one _) (u := 73 / 40) (by norm_num) (by simp [bound])]
    exact ENNReal.ofReal_le_ofReal (by simpa [stopFirst, bound] using k1)

/-- **Both profiles are bounded-charge profiles** on the copies at the unit charge. -/
theorem profiles_mem_boundedChargeProfiles (i : Bool) :
    profiles i ∈ copies.boundedChargeProfiles copies.unitCharge := by
  refine ⟨isShareProfile_profiles i, ?_⟩
  refine (iSup_le fun R => (chargedLfp_profiles_le i R).trans ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := 93 / 20))
  unfold bound
  split_ifs <;> exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- The solved charge of the assembly: `2(j + 1)` at both rules of copy `j`. -/
def assembledCharge : (Σ _ : ℕ, Bool) → ℝ≥0∞ := fun R => ENNReal.ofReal (2 * ((R.1 : ℝ) + 1))

/-- **The value `2(j + 1)` at both rules of copy `j` is a solved charge of the assembly**: with
`J = j + 1` and `sm = (2J + 1)/(8J²)`, `(sm + (1 − sm)/(1 + 4J))⁻¹ = 2J`. Here, on the copies, the
charge is the unit charge. -/
theorem isSolvedCharge_assembledCharge :
    copies.IsSolvedCharge copies.unitCharge (fun T => row (stopAssembled T)) assembledCharge where
  pos R := ENNReal.ofReal_pos.mpr (by positivity)
  ne_top _ := ENNReal.ofReal_ne_top
  fixed := by
    funext R
    rcases R with ⟨j, R⟩
    rw [chargedPhiAtShares_row stopAssembled assembledCharge j R (stop_pos j) (stop_lt_one j)
      (u := 2 * ((j : ℝ) + 1)) (by positivity) rfl]
    unfold assembledCharge stopAssembled stop
    congr 1
    have hJ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [inv_eq_iff_eq_inv]
    field_simp
    ring

/-- The unit charge of the copies has a charge floor. -/
theorem hasChargeFloor_unitCharge : copies.HasChargeFloor copies.unitCharge :=
  ⟨1, one_pos, fun _ _ => le_rfl⟩

/-- **The least fixed point of the assembly is `2(j + 1)` at both rules of copy `j`**, on the copies
at the unit charge. -/
theorem chargedLfp_assembly :
    copies.chargedLfp copies.unitCharge (fun R p => profiles R.2 R p) =
      assembledCharge := by
  rw [rowAssembly_profiles_eq]
  exact (eq_chargedLfp_of_hasChargeFloor hasChargeFloor_unitCharge
    (fun R => ((isShareProfile_row (fun _ => stop_pos _) (fun _ => stop_lt_one _)).2 R).le)
    isSolvedCharge_assembledCharge).symm

/-- **The assembly's least fixed point against `1/(2 sm_j)`**: at `A_j`, of stop share `sm_j`,
`1/(2 sm_j) ≤ Γ̄(A_j) < 1/(2 sm_j) + 1`, on the copies at the unit charge. -/
theorem chargedLfp_assembly_mem_Ico (j : ℕ) :
    copies.chargedLfp copies.unitCharge (fun R p => profiles R.2 R p) ⟨j, true⟩ ∈
      Set.Ico (ENNReal.ofReal (1 / (2 * stop j))) (ENNReal.ofReal (1 / (2 * stop j) + 1)) := by
  rw [chargedLfp_assembly]
  unfold assembledCharge stop
  have hJ : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have he : 1 / (2 * ((2 * ((j : ℝ) + 1) + 1) / (8 * ((j : ℝ) + 1) ^ 2))) =
      4 * ((j : ℝ) + 1) ^ 2 / (2 * ((j : ℝ) + 1) + 1) := by
    field_simp
    ring
  rw [he]
  refine ⟨ENNReal.ofReal_le_ofReal ?_, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_add_one (by positivity), lt_div_iff₀ (by positivity)]
    nlinarith

/-- **The assembly is not a bounded-charge profile**: on the copies at the unit charge its least
fixed point is unbounded over the rules. -/
theorem assembly_not_mem_boundedChargeProfiles :
    (fun R p => profiles R.2 R p) ∉ copies.boundedChargeProfiles copies.unitCharge := by
  rintro ⟨-, h⟩
  rw [chargedLfp_assembly] at h
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
  refine absurd hn (not_lt.mpr ((le_iSup assembledCharge ⟨n, true⟩).trans' ?_))
  unfold assembledCharge
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- **The bounded-charge profiles are not closed under per-rule assembly**: on the copies at the
unit charge, two bounded-charge profiles assemble rule by rule into a profile that is not of
bounded charge. -/
theorem not_forall_rowAssembly_mem_boundedChargeProfiles :
    ¬ ∀ (m : Bool → ∀ R, copies.Production R → ℝ≥0∞) (a : (Σ _ : ℕ, Bool) → Bool),
      (∀ i, m i ∈ copies.boundedChargeProfiles copies.unitCharge) →
        (fun R p => m (a R) R p) ∈ copies.boundedChargeProfiles copies.unitCharge :=
  fun h => assembly_not_mem_boundedChargeProfiles
    (h profiles (fun R => R.2) profiles_mem_boundedChargeProfiles)

/-- **Each finite rule set is avoided by some infinite production path** on the copies: a copy not
met by the finite set carries the alternating path `A_j → B_j → A_j → ⋯` through the pair
productions. -/
theorem exists_path_avoiding (F : Finset (Σ _ : ℕ, Bool)) :
    ∃ (P : ℕ → Σ _ : ℕ, Bool) (Q : ∀ k, copies.Production (P k)),
      (∀ k, copies.mult (P k) (Q k) (P (k + 1)) ≠ 0) ∧ ∀ k, P k ∉ F := by
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (F.image Sigma.fst)
  refine ⟨fun k => ⟨j, k.bodd⟩, fun _ => true, fun k => ?_, fun k hk => ?_⟩
  · change (sigma fun _ : ℕ => pair).mult ⟨j, k.bodd⟩ true ⟨j, (k + 1).bodd⟩ ≠ 0
    rw [sigma_mult_apply_mk, Nat.bodd_succ]
    simp
  · exact hj (Finset.mem_image.mpr ⟨_, hk, rfl⟩)

/-- **The bounded-charge profiles of the copies are nonempty and have empty interior** in the
product topology on the share profiles: the two profiles are of bounded charge, and every
neighbourhood of a profile contains one that is not. Here the charge is the unit charge. -/
theorem boundedChargeProfiles_nonempty_and_interior_eq_empty :
    (copies.boundedChargeProfiles copies.unitCharge).Nonempty ∧
      interior {m : {m : ∀ R, copies.Production R → ℝ≥0∞ // copies.IsShareProfile m} |
        m.1 ∈ copies.boundedChargeProfiles copies.unitCharge} = ∅ :=
  ⟨⟨profiles true, profiles_mem_boundedChargeProfiles true⟩,
    interior_boundedChargeProfiles_eq_empty hasChargeFloor_unitCharge fun F _ =>
      let ⟨P, Q, h, h'⟩ := exists_path_avoiding F
      ⟨P, Q, fun k _ => h k, fun k _ => h' k⟩⟩

end CopiesWitness

end CountableSkeleton

end PricedGrammars

end
