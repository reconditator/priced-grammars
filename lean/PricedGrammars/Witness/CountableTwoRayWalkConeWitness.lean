/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountableTwoRayWalkWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.Analysis.IntRecurrence
import PricedGrammars.Countable.EscapeEquation
import PricedGrammars.Countable.FamilyOfALaw
import PricedGrammars.Witness.CountableTwoRayWalkEscapeWitness

/-!
# The two-ray walk: the harmonic cone is the quadrant of its two rays

On the walk `R_n → a | ⟨R_{n+1}⟩ | ⟨R_{n−1}⟩` (`n ∈ ℤ`),
`CountableSkeleton.TwoRayWalkWitness.twoRayWalk`, the mean matrix of the law acts by
`(M h)(n) = up_n·h(n+1) + down_n·h(n−1)` with `up_n, down_n > 0`, so a harmonic function solves a
two-sided second-order recurrence and is fixed by its values at `R_0` and `R_1`. This module proves
that the two harmonic functions `𝔥⁺`, `𝔥⁻` span the whole cone: a harmonic function is infinite
everywhere or finite everywhere, the finite ones are exactly `cp·𝔥⁺ + cm·𝔥⁻` with `cp, cm ≥ 0` and a
unique pair, and each of `𝔥⁺`, `𝔥⁻` is an extreme ray (a harmonic function below it is a multiple of
it). With the fibre facts, at the unit charge, the fixed points of the profiles that price the
walk's law are exactly the fibre points `4 + cp·𝔥⁺ + cm·𝔥⁻`.

## Main results

* `CountableSkeleton.TwoRayWalkWitness.forall_eq_top_or_forall_ne_top_of_isHarmonic` — a harmonic
  function of the walk is infinite everywhere or finite everywhere.
* `CountableSkeleton.TwoRayWalkWitness.isHarmonic_iff_exists_eq_combination` — for `h` finite at
  every rule: harmonic iff `h = cp·𝔥⁺ + cm·𝔥⁻` with `cp, cm ≥ 0`;
  `CountableSkeleton.TwoRayWalkWitness.existsUnique_combination_of_isHarmonic` — for a harmonic
  `h` finite at one rule the pair is unique.
* `CountableSkeleton.TwoRayWalkWitness.eq_mul_risingHarmonic_of_le`,
  `CountableSkeleton.TwoRayWalkWitness.eq_mul_fallingHarmonic_of_le` — a harmonic function below
  `𝔥⁺` (below `𝔥⁻`) is `c·𝔥⁺` (`c·𝔥⁻`) with `0 ≤ c ≤ 1`.
* `CountableSkeleton.TwoRayWalkWitness.prices_walkLaw_iff_exists_fibreCharge` — at the unit charge,
  a share profile with a solved charge `x` at which the pricing output is the walk's law has
  `x = 4 + cp·𝔥⁺ + cm·𝔥⁻` for some `cp, cm ≥ 0` and is the family of the law at `x`; the converse is
  `CountableSkeleton.TwoRayWalkWitness.prices_fibreCharge`.
* `CountableSkeleton.TwoRayWalkWitness.isHarmonic_iff_combination_extreme` — the packaged
  statement.

## Modeling decisions

* Harmonic functions take values in `[0, ∞]`; a combination carries real coefficients
  `cp, cm ≥ 0` read by `ENNReal.ofReal`, as the fibre points `fibreCharge cp cm` do.
* "Extreme" is stated in the form a minimality argument reads: a harmonic function dominated by
  the ray's generator is a multiple of it.
* The infinite harmonic function (`⊤` everywhere) is harmonic, so finiteness is a hypothesis of
  the description; by the dichotomy, finiteness at one rule suffices.

## Scope

This module is a witness: one hand-built walk grammar with infinitely many rules; nothing here is a
result about every admissible grammar. It does not identify the two rays with points of a Martin
boundary. The uniqueness of a solution of the walk's recurrence from two values is the general
`eq_zero_of_two_sided_recurrence`.

## Tags

witness, countable skeleton, walk grammar, harmonic function, harmonic cone, extreme ray, fibre
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Filter Topology

namespace PricedGrammars

namespace CountableSkeleton

namespace TwoRayWalkWitness

/-! ### Finite or infinite everywhere -/

/-- The harmonic equation of the mean matrix of the two-ray walk's law at a rule `R_n`: a harmonic
function `h` has `up_n·h(n+1) + down_n·h(n−1) = h(n)`, with `up_n, down_n` the probabilities of
the step up and of the step down. -/
theorem isHarmonic_apply {h : ℤ → ℝ≥0∞}
    (hh : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h) (n : ℤ) :
    ENNReal.ofReal (upR n) * h (n + 1) + ENNReal.ofReal (downR n) * h (n - 1) = h n := by
  rw [← meanMatrix_walkLaw_smul_apply]
  exact congrFun hh n

/-- **A harmonic function of the two-ray walk's law is finite everywhere or infinite everywhere**.
-/
theorem forall_eq_top_or_forall_ne_top_of_isHarmonic {h : ℤ → ℝ≥0∞}
    (hh : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h) :
    (∀ n, h n = ⊤) ∨ ∀ n, h n ≠ ⊤ := by
  have hup : ∀ n, h n ≠ ⊤ → h (n + 1) ≠ ⊤ := fun n hn ht => hn <| by
    rw [← isHarmonic_apply hh n, ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (upR_pos n)).ne',
      top_add]
  have hdown : ∀ n, h n ≠ ⊤ → h (n - 1) ≠ ⊤ := fun n hn ht => hn <| by
    rw [← isHarmonic_apply hh n, ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (downR_pos n)).ne',
      add_top]
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := hcon
  have hplus : ∀ j : ℕ, h (m + j) ≠ ⊤ := by
    intro j
    induction j with
    | zero => simpa using hm
    | succ j ih => exact (by push_cast; ring : m + j + 1 = m + ((j + 1 : ℕ) : ℤ)) ▸ hup _ ih
  have hminus : ∀ j : ℕ, h (m - j) ≠ ⊤ := by
    intro j
    induction j with
    | zero => simpa using hm
    | succ j ih => exact (by push_cast; ring : m - j - 1 = m - ((j + 1 : ℕ) : ℤ)) ▸ hdown _ ih
  rcases le_or_gt m k with hmk | hmk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = m + j := ⟨(k - m).toNat, by omega⟩
    exact hplus j hk
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = m - j := ⟨(m - k).toNat, by omega⟩
    exact hminus j hk

/-! ### The harmonic cone -/

/-- The walk's vector `𝔥⁻` vanishes toward `+∞`. -/
theorem tendsto_hmR_atTop : Tendsto hmR atTop (𝓝 0) :=
  tendsto_hpR_atBot.comp tendsto_neg_atTop_atBot

/-- The walk's vector `𝔥⁻` grows without bound toward `−∞`. -/
theorem tendsto_hmR_atBot : Tendsto hmR atBot atTop :=
  tendsto_hpR_atTop.comp tendsto_neg_atBot_atTop

/-- A nonnegative combination of the walk's `𝔥⁺` and `𝔥⁻` read in `[0, ∞]`. -/
theorem combination_eq_ofReal {cp cm : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) (n : ℤ) :
    ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n =
      ENNReal.ofReal (cp * hpR n + cm * hmR n) := by
  rw [risingHarmonic, fallingHarmonic, ← ENNReal.ofReal_mul hcp, ← ENNReal.ofReal_mul hcm,
    ← ENNReal.ofReal_add (mul_nonneg hcp (hpR_pos n).le) (mul_nonneg hcm (hmR_pos n).le)]

/-- **Every finite harmonic function of the two-ray walk's law is a nonnegative combination of the
rising harmonic vector `𝔥⁺` and the falling one `𝔥⁻`**, and every such combination is harmonic: for
`h` finite at every rule, `h` is harmonic for the mean matrix of the two-ray walk's law iff
`h = cp·𝔥⁺ + cm·𝔥⁻` for some `cp, cm ≥ 0`. -/
theorem isHarmonic_iff_exists_eq_combination (h : ℤ → ℝ≥0∞) (hfin : ∀ n, h n ≠ ⊤) :
    (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h ↔
      ∃ cp cm : ℝ, 0 ≤ cp ∧ 0 ≤ cm ∧
        h = fun n =>
          ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n := by
  constructor
  · intro hh
    have hrec : ∀ n, upR n * (h (n + 1)).toReal + downR n * (h (n - 1)).toReal =
        (h n).toReal := fun n => by
      rw [← isHarmonic_apply hh n, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hfin _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (upR_nonneg n),
        ENNReal.toReal_ofReal (downR_nonneg n)]
    set x0 := (h 0).toReal
    set x1 := (h 1).toReal
    set α := (x1 - x0 / 6) * (3 / 7)
    set β := (5 / 2 * x0 - x1) * (3 / 7)
    have hcomb : ∀ n, (h n).toReal = α * hpR n + β * hmR n := by
      intro n
      have := eq_zero_of_two_sided_recurrence (f := fun n => (h n).toReal -
        (α * hpR n + β * hmR n)) upR_pos downR_pos
        (fun n => by linear_combination hrec n - α * upR_mul_hpR_add n - β * upR_mul_hmR_add n)
        (by simp only [hpR_zero, hmR_zero, α, β, x0]; ring)
        (by simp only [hpR_one, hmR_one, α, β, x1]; ring) n
      linarith
    have hnn : ∀ n, 0 ≤ α * hpR n + β * hmR n := fun n => (hcomb n) ▸ ENNReal.toReal_nonneg
    have hα : 0 ≤ α := by
      by_contra hneg
      have hlim : Tendsto (fun n => β * hmR n + α * hpR n) atTop atBot :=
        Tendsto.add_atBot (by simpa using tendsto_hmR_atTop.const_mul β)
          (tendsto_hpR_atTop.const_mul_atTop_of_neg (not_le.1 hneg))
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
      linarith [hnn n]
    have hβ : 0 ≤ β := by
      by_contra hneg
      have hlim : Tendsto (fun n => α * hpR n + β * hmR n) atBot atBot :=
        Tendsto.add_atBot (by simpa using tendsto_hpR_atBot.const_mul α)
          (tendsto_hmR_atBot.const_mul_atTop_of_neg (not_le.1 hneg))
      obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
      linarith [hnn n]
    refine ⟨α, β, hα, hβ, funext fun n => ?_⟩
    rw [combination_eq_ofReal hα hβ, ← hcomb n, ENNReal.ofReal_toReal (hfin n)]
  · rintro ⟨cp, cm, hcp, hcm, rfl⟩
    simp_rw [combination_eq_ofReal hcp hcm]
    exact isHarmonic_ofReal (fun n => add_nonneg (mul_nonneg hcp (hpR_pos n).le)
      (mul_nonneg hcm (hmR_pos n).le))
      fun n => by linear_combination cp * upR_mul_hpR_add n + cm * upR_mul_hmR_add n

/-- **The coefficients of a combination are unique**: equal nonnegative combinations of the walk's
`𝔥⁺` and `𝔥⁻` have equal coefficients. -/
theorem combination_injective {cp cm cp' cm' : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    (hcp' : 0 ≤ cp') (hcm' : 0 ≤ cm')
    (h : (fun n => ENNReal.ofReal cp * risingHarmonic n + ENNReal.ofReal cm * fallingHarmonic n) =
      fun n => ENNReal.ofReal cp' * risingHarmonic n + ENNReal.ofReal cm' * fallingHarmonic n) :
    cp = cp' ∧ cm = cm' := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp only [combination_eq_ofReal hcp hcm, combination_eq_ofReal hcp' hcm'] at e0 e1
  rw [ENNReal.ofReal_eq_ofReal_iff (by have := hpR_pos 0; have := hmR_pos 0; positivity)
    (by have := hpR_pos 0; have := hmR_pos 0; positivity), hpR_zero, hmR_zero] at e0
  rw [ENNReal.ofReal_eq_ofReal_iff (by have := hpR_pos 1; have := hmR_pos 1; positivity)
    (by have := hpR_pos 1; have := hmR_pos 1; positivity), hpR_one, hmR_one] at e1
  constructor <;> linarith

/-- **A harmonic function of the two-ray walk's law with a finite value at one rule** is a
nonnegative combination `cp·𝔥⁺ + cm·𝔥⁻`, with a unique pair `(cp, cm)`. Here `𝔥⁺` and `𝔥⁻` are the
rising and the falling harmonic vector. -/
theorem existsUnique_combination_of_isHarmonic {h : ℤ → ℝ≥0∞}
    (hh : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h) {s : ℤ} (hs : h s ≠ ⊤) :
    ∃! c : ℝ × ℝ, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧
      h = fun n =>
        ENNReal.ofReal c.1 * risingHarmonic n + ENNReal.ofReal c.2 * fallingHarmonic n := by
  have hfin : ∀ n, h n ≠ ⊤ :=
    (forall_eq_top_or_forall_ne_top_of_isHarmonic hh).resolve_left fun h' => hs (h' s)
  obtain ⟨cp, cm, hcp, hcm, rfl⟩ := (isHarmonic_iff_exists_eq_combination h hfin).1 hh
  refine ⟨(cp, cm), ⟨hcp, hcm, rfl⟩, fun c ⟨h1, h2, he⟩ => ?_⟩
  obtain ⟨e1, e2⟩ := combination_injective h1 h2 hcp hcm he.symm
  exact Prod.ext e1 e2

/-! ### The two rays are extreme -/

/-- **The rising harmonic vector `𝔥⁺` is an extreme ray**: a harmonic function of the two-ray walk's
law below `𝔥⁺` is `c·𝔥⁺` with `0 ≤ c ≤ 1`. -/
theorem eq_mul_risingHarmonic_of_le {g : ℤ → ℝ≥0∞}
    (hg : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic g) (hle : g ≤ risingHarmonic) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * risingHarmonic n := by
  have hfin : ∀ n, g n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n)
  obtain ⟨cp, cm, hcp, hcm, rfl⟩ := (isHarmonic_iff_exists_eq_combination g hfin).1 hg
  have hreal : ∀ n, cp * hpR n + cm * hmR n ≤ hpR n := fun n => by
    have : ENNReal.ofReal (cp * hpR n + cm * hmR n) ≤ ENNReal.ofReal (hpR n) := by
      rw [← combination_eq_ofReal hcp hcm]
      exact hle n
    exact (ENNReal.ofReal_le_ofReal_iff (hpR_pos n).le).1 this
  have hcm0 : cm = 0 := by
    by_contra hne
    have hpos : 0 < cm := lt_of_le_of_ne hcm (Ne.symm hne)
    have hlim : Tendsto (fun n => hpR n - cm * hmR n) atBot atBot :=
      Tendsto.add_atBot tendsto_hpR_atBot (by
        simpa [neg_mul] using tendsto_hmR_atBot.const_mul_atTop_of_neg (neg_lt_zero.2 hpos))
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
    have := hreal n
    have := hpR_pos n
    nlinarith
  subst hcm0
  refine ⟨cp, hcp, ?_, funext fun n => by simp⟩
  have := hreal 0
  rw [hpR_zero, hmR_zero] at this
  linarith

/-- **The falling harmonic vector `𝔥⁻` is an extreme ray**: a harmonic function of the two-ray
walk's law below `𝔥⁻` is `c·𝔥⁻` with `0 ≤ c ≤ 1`. -/
theorem eq_mul_fallingHarmonic_of_le {g : ℤ → ℝ≥0∞}
    (hg : (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic g) (hle : g ≤ fallingHarmonic) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * fallingHarmonic n := by
  have hfin : ∀ n, g n ≠ ⊤ := fun n => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle n)
  obtain ⟨cp, cm, hcp, hcm, rfl⟩ := (isHarmonic_iff_exists_eq_combination g hfin).1 hg
  have hreal : ∀ n, cp * hpR n + cm * hmR n ≤ hmR n := fun n => by
    have : ENNReal.ofReal (cp * hpR n + cm * hmR n) ≤ ENNReal.ofReal (hmR n) := by
      rw [← combination_eq_ofReal hcp hcm]
      exact hle n
    exact (ENNReal.ofReal_le_ofReal_iff (hmR_pos n).le).1 this
  have hcp0 : cp = 0 := by
    by_contra hne
    have hpos : 0 < cp := lt_of_le_of_ne hcp (Ne.symm hne)
    have hlim : Tendsto (fun n => hmR n - cp * hpR n) atTop atBot :=
      Tendsto.add_atBot tendsto_hmR_atTop (by
        simpa [neg_mul] using tendsto_hpR_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hpos))
    obtain ⟨n, hn⟩ := (hlim.eventually (eventually_lt_atBot 0)).exists
    have := hreal n
    have := hmR_pos n
    nlinarith
  subst hcp0
  refine ⟨cm, hcm, ?_, funext fun n => by simp⟩
  have := hreal 0
  rw [hpR_zero, hmR_zero] at this
  linarith


/-! ### The fibre of the walk's law -/

/-- **The fixed points of the profiles pricing the two-ray walk's law are exactly the fibre
points**: a share profile `m` with a solved charge `x` at which the pricing output is the walk's law
is the family of the law at `x = 4 + cp·𝔥⁺ + cm·𝔥⁻` for some `cp, cm ≥ 0`, and every such pair
prices the law (`prices_fibreCharge`). Here the charge is the unit charge, and `𝔥⁺` and `𝔥⁻` are the
rising and the falling harmonic vector. -/
theorem prices_walkLaw_iff_exists_fibreCharge (m : ∀ n, twoRayWalk.Production n → ℝ≥0∞)
    (x : ℤ → ℝ≥0∞) :
    (twoRayWalk.IsShareProfile m ∧ twoRayWalk.IsSolvedCharge twoRayWalk.unitCharge m x ∧
        twoRayWalk.pricingOutput twoRayWalk.unitCharge m x = walkLaw.rows) ↔
      ∃ cp cm : ℝ, 0 ≤ cp ∧ 0 ≤ cm ∧ x = fibreCharge cp cm ∧
        m = twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm) := by
  constructor
  · rintro ⟨hsp, hx, hout⟩
    have hm := hsp.isClosedShareProfile
    have hsplit := hx.expectedCharge_add_harmonicPart hm
    have hH := hx.isHarmonic_harmonicPart hm
    rw [hout] at hsplit hH
    obtain ⟨cp, cm, hcp, hcm, he⟩ :=
      (isHarmonic_iff_exists_eq_combination _ hx.harmonicPart_ne_top).1 hH
    have hxeq : x = fibreCharge cp cm := by
      funext n
      have hnn : 0 ≤ cp * hpR n + cm * hmR n :=
        add_nonneg (mul_nonneg hcp (hpR_pos n).le) (mul_nonneg hcm (hmR_pos n).le)
      rw [← hsplit, Pi.add_apply, expectedCharge_walkLaw, he]
      beta_reduce
      rw [combination_eq_ofReal hcp hcm, fibreCharge, fibreChargeR, add_assoc,
        ENNReal.ofReal_add (by norm_num) hnn, ENNReal.ofReal_ofNat]
    refine ⟨cp, cm, hcp, hcm, hxeq, ?_⟩
    rw [← hxeq, ← hx.lawFamily_pricedLaw twoRayWalk.isPositiveCharge_unitCharge]
    funext n p
    rw [lawFamily_apply, lawFamily_apply]
    congr 2
    exact congrFun (congrFun (hx.pricedLaw_rows.trans hout) n) p
  · rintro ⟨cp, cm, hcp, hcm, rfl, rfl⟩
    exact prices_fibreCharge hcp hcm

/-! ### Packaged statement -/

/-- **The harmonic cone of the two-ray walk is the quadrant of its two extreme rays**: a harmonic
function of the walk's mean matrix is infinite everywhere or finite everywhere; the finite ones are
exactly the nonnegative combinations `cp·𝔥⁺ + cm·𝔥⁻`, with a unique pair as soon as one value is
finite; a harmonic function below `𝔥⁺` (below `𝔥⁻`) is a multiple of it; and the fixed points of the
profiles pricing the walk's law are exactly the fibre points `4 + cp·𝔥⁺ + cm·𝔥⁻`. Here the charge is
the unit charge. -/
theorem isHarmonic_iff_combination_extreme :
    (∀ h : ℤ → ℝ≥0∞, (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h →
      (∀ n, h n = ⊤) ∨ ∀ n, h n ≠ ⊤) ∧
    (∀ h : ℤ → ℝ≥0∞, (∀ n, h n ≠ ⊤) →
      ((twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h ↔
        ∃ cp cm : ℝ, 0 ≤ cp ∧ 0 ≤ cm ∧
          h = fun n => ENNReal.ofReal cp * risingHarmonic n +
            ENNReal.ofReal cm * fallingHarmonic n)) ∧
    (∀ h : ℤ → ℝ≥0∞, (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic h → ∀ s, h s ≠ ⊤ →
      ∃! c : ℝ × ℝ, 0 ≤ c.1 ∧ 0 ≤ c.2 ∧
        h = fun n => ENNReal.ofReal c.1 * risingHarmonic n +
          ENNReal.ofReal c.2 * fallingHarmonic n) ∧
    (∀ g : ℤ → ℝ≥0∞, (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic g → g ≤ risingHarmonic →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * risingHarmonic n) ∧
    (∀ g : ℤ → ℝ≥0∞, (twoRayWalk.meanMatrix walkLaw.rows).IsHarmonic g → g ≤ fallingHarmonic →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ g = fun n => ENNReal.ofReal c * fallingHarmonic n) ∧
    (∀ (m : ∀ n, twoRayWalk.Production n → ℝ≥0∞) (x : ℤ → ℝ≥0∞),
      (twoRayWalk.IsShareProfile m ∧ twoRayWalk.IsSolvedCharge twoRayWalk.unitCharge m x ∧
          twoRayWalk.pricingOutput twoRayWalk.unitCharge m x = walkLaw.rows) ↔
        ∃ cp cm : ℝ, 0 ≤ cp ∧ 0 ≤ cm ∧ x = fibreCharge cp cm ∧
          m = twoRayWalk.lawFamily twoRayWalk.unitCharge walkLaw (fibreCharge cp cm)) :=
  ⟨fun _ hh => forall_eq_top_or_forall_ne_top_of_isHarmonic hh,
    isHarmonic_iff_exists_eq_combination,
    fun _ hh _ hs => existsUnique_combination_of_isHarmonic hh hs,
    fun _ hg hle => eq_mul_risingHarmonic_of_le hg hle,
    fun _ hg hle => eq_mul_fallingHarmonic_of_le hg hle,
    prices_walkLaw_iff_exists_fibreCharge⟩


end TwoRayWalkWitness

end CountableSkeleton

end PricedGrammars

end
