/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.HarmonicPart
public import PricedGrammars.Witness.CountableHiddenChargeWitness
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.NonnegKernel.SubharmonicPart
import PricedGrammars.Countable.ExpectedChargeReach
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.LeastFixedPoint
import PricedGrammars.Countable.ThresholdRate
import PricedGrammars.Witness.CountableHiddenChargeUniquenessWitness

/-!
# A start whose harmonic part is zero above a profile that is not exact

Where a start reaches every rule, exactness can be read at the start alone. Two hypotheses stand
behind that: every rule is productive, and the solved charge has a floor at each rule. Here are two
starts above one chain that is not exact, one for each hypothesis. A start that calls itself has no
finite derivation, its least solution is infinite and its pricing output is zero. A start with
infinitely many productions as cheap as their shares has least solution zero. Either way the
harmonic part at the start is zero and says nothing of the chain below.

## Main results

* `StartOverChainWitness.harmonicPart_chain_ne_zero`,
  `StartOverChainWitness.not_isExactProfile_startOver` — the chain is not exact, whatever the start.
* `StartOverChainWitness.exists_harmonicPart_eq_zero_not_productive` — a start that is not
  productive.
* `StartOverChainWitness.exists_harmonicPart_eq_zero_not_hasPositiveRuleFloor` — a productive
  skeleton whose start has no floor of the solved charge.

## Modeling decisions

* The productions of the start and their references are parameters, so that both witnesses share the
  chain `R_n → b | ⟨R_{n+1}⟩` with the stop share `2^{-(n+2)}` and the unit charge.

## Scope

* The positive statement is `CountableSkeleton.isExactProfile_iff_of_reach`.

## Tags

witness, countable skeleton, exactness, harmonic part, start
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace StartOverChainWitness

open HiddenChargeWitness

variable (P : Type) [Countable P] [Nonempty P] (r : P → (Option ℕ →₀ ℕ))

/-- **A start over a chain**: the chain `R_n → b | ⟨R_{n+1}⟩` with a start `S` above it whose
productions `P` have the references `r`. The start is `none` and `R_n` is `some n`; the pass is the
production `true`. -/
def startOver : CountableSkeleton (Option ℕ) where
  Production R := R.elim P fun _ ↦ Bool
  countable R := by cases R <;> simp only [Option.elim] <;> infer_instance
  nonempty R := by cases R <;> simp only [Option.elim] <;> infer_instance
  mult
    | none, p => r p
    | some n, p => bif p then Finsupp.single (some (n + 1)) 1 else 0

variable {P r}

/-- The shares of the start over the chain: `s` at the start, `2^{-(n+2)}` on the stop of `R_n` and
the rest, `1 − 2^{-(n+2)}`, on its pass. -/
def startShares (s : P → ℝ≥0∞) : ∀ R, (startOver P r).Production R → ℝ≥0∞
  | none, p => s p
  | some n, p => bif p then ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) else stopShare n

/-- The charges of the start over the chain: `c` at the start and `1` on the chain. -/
def startCharge (c : P → ℝ≥0) : ∀ R, (startOver P r).Production R → ℝ≥0
  | none, p => c p
  | some _, _ => 1

variable {s : P → ℝ≥0∞} {c : P → ℝ≥0}

theorem tsum_chain (n : ℕ) (f : (startOver P r).Production (some n) → ℝ≥0∞) :
    ∑' p, f p = f false + f true :=
  tsum_bool f

theorem tsum_start {r : Unit → (Option ℕ →₀ ℕ)}
    (f : (startOver Unit r).Production none → ℝ≥0∞) : ∑' p, f p = f () := by
  have h : ∀ g : Unit → ℝ≥0∞, ∑' p, g p = g () := fun g ↦ by simp
  exact h f

theorem isShareProfile_startShares (hs : ∀ p, 0 < s p) (hs1 : ∑' p, s p = 1) :
    (startOver P r).IsShareProfile (startShares s) := by
  refine ⟨fun R p ↦ ?_, fun R ↦ ?_⟩
  · rcases R with _ | n
    · exact ⟨hs p, ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans_eq hs1)⟩
    · rcases p with _ | _
      · exact ⟨ENNReal.coe_pos.2 (stopShare_pos n), ENNReal.coe_ne_top⟩
      · exact ⟨ENNReal.coe_pos.2 (tsub_pos_of_lt
          (tailShare_lt_one (Sum.inr (Sum.inl (0, n))))), ENNReal.coe_ne_top⟩
  · rcases R with _ | n
    · exact hs1
    · rw [shareScale, tsum_chain]
      change ((stopShare n : ℝ≥0) : ℝ≥0∞) + ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) = 1
      have h : stopShare n ≤ 1 := (tailShare_lt_one (Sum.inr (Sum.inl (0, n)))).le
      rw [← ENNReal.coe_add, add_tsub_cancel_of_le h, ENNReal.coe_one]

theorem isPositiveCharge_startCharge (hc : ∀ p, 0 < c p) :
    (startOver P r).IsPositiveCharge (startCharge c) := by
  rintro (_ | n) p
  · exact hc p
  · exact one_pos

theorem isProductive_chain (n : ℕ) : (startOver P r).IsProductive (some n) :=
  .step (false : Bool) fun _ h ↦ absurd rfl h

theorem reach_startOver (h : ∃ p, r p (some 0) ≠ 0) : ∀ R, (startOver P r).Reach none R := by
  rintro (_ | n)
  · exact Relation.ReflTransGen.refl
  · induction n with
    | zero => obtain ⟨p, hp⟩ := h; exact Relation.ReflTransGen.single ⟨p, hp⟩
    | succ n ih => exact ih.tail ⟨(true : Bool), by simp [startOver]⟩

theorem prodCharge_pass (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    (startOver P r).prodCharge (startCharge c) x (R := some n) (true : Bool) =
      1 + x (some (n + 1)) := by
  change ((1 : ℝ≥0) : ℝ≥0∞) + (Finsupp.single (some (n + 1)) 1).sum
    (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S) = _
  rw [Finsupp.sum_single_index (by simp)]
  simp

theorem chargedPhi_some (x : Option ℕ → ℝ≥0∞) (n : ℕ) :
    (startOver P r).chargedPhiAtShares (startCharge c) (startShares s) x (some n) =
      ((stopShare n : ℝ≥0∞) + ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) / (1 + x (some (n + 1))))⁻¹ := by
  rw [chargedPhiAtShares_apply, tsum_chain, prodCharge_pass]
  congr 2
  change ((stopShare n : ℝ≥0) : ℝ≥0∞) / (((1 : ℝ≥0) : ℝ≥0∞) + (0 : Option ℕ →₀ ℕ).sum
    (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S)) = _
  simp

/-- **The least solution** of the start over the chain, at the shares `startShares` and the charges
`startCharge`. -/
abbrev value (s : P → ℝ≥0∞) (c : P → ℝ≥0) : Option ℕ → ℝ≥0∞ :=
  (startOver P r).chargedLfp (startCharge c) (startShares s)

theorem value_eq (R : Option ℕ) : value (r := r) s c R =
    (startOver P r).chargedPhiAtShares (startCharge c) (startShares s) (value (r := r) s c) R :=
  (congrFun (chargedPhiAtShares_chargedLfp (G := startOver P r) _ _) R).symm

theorem value_some_ne_top (n : ℕ) : value (r := r) s c (some n) ≠ ⊤ := by
  rw [value_eq, chargedPhi_some, ENNReal.inv_ne_top]
  exact (lt_of_lt_of_le (ENNReal.coe_pos.2 (stopShare_pos n)) le_self_add).ne'

/-- The least solution of the start over the chain is at least `2^n / 2` at `R_n`, whatever the
start is. Here the chain has the unit charge and the stop share `2^{-(n+2)}`. -/
theorem two_pow_le_value (n : ℕ) : 2 ^ n / 2 ≤ value (r := r) s c (some n) := by
  have key : ∀ (k n : ℕ), ENNReal.ofReal (k / (1 + k * (1 / 2) ^ n)) ≤
      value (r := r) s c (some n) := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have hy := ih (n + 1)
      have hyt := value_some_ne_top (r := r) (s := s) (c := c) (n + 1)
      rw [value_eq, chargedPhi_some]
      set y := value (r := r) s c (some (n + 1))
      have hr0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
      have hr1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      have hY : (k : ℝ) / (1 + k * (1 / 2) ^ (n + 1)) ≤ y.toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hyt).1 hy
      have hs : ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - 1 / 4 * (1 / 2) ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub ((stopShare_le_half n).trans (by
          rw [← NNReal.coe_le_coe]; norm_num))]
        simp [stopShare]
      have hs' : (stopShare n : ℝ≥0∞) = ENNReal.ofReal (1 / 4 * (1 / 2) ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        simp [stopShare]
      have hY0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
      rw [hs, hs', ← ENNReal.ofReal_toReal hyt, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one hY0, ← ENNReal.ofReal_div_of_pos (by linarith),
        ← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) (by linarith)),
        ← ENNReal.ofReal_inv_of_pos (add_pos_of_pos_of_nonneg (by positivity)
          (div_nonneg (by linarith) (by linarith)))]
      refine ENNReal.ofReal_le_ofReal ?_
      set t := ((1 : ℝ) / 2) ^ n
      set Y := y.toReal
      have e1 : (1 / 4 * t + (1 - 1 / 4 * t) / (1 + Y))⁻¹ = (1 + Y) / (1 + 1 / 4 * t * Y) := by
        have h1 : (1 + Y) ≠ 0 := by linarith
        have h2 : 1 / 4 * t + (1 - 1 / 4 * t) / (1 + Y) = (1 + 1 / 4 * t * Y) / (1 + Y) := by
          field_simp
          ring
        rw [h2, inv_div]
      rw [e1]
      have e2 : ((1 : ℝ) / 2) ^ (n + 1) = t / 2 := by rw [pow_succ]; ring
      rw [e2, div_le_iff₀ (by positivity)] at hY
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hk hr0.le, mul_nonneg hY0 hr0.le, mul_nonneg hk hY0,
        mul_nonneg (mul_nonneg hk hr0.le) hY0]
  refine le_trans (le_of_eq ?_) (key (2 ^ n) n)
  have h1 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  push_cast
  rw [h1, one_add_one_eq_two, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow two_pos.le]
  simp

/-- **The chain below the start is not exact**, whatever the productions, shares and charges of the
start: the harmonic part of the start over the chain at its least solution is nonzero at `R_3`. Here
the chain has the unit charge and the stop share `2^{-(n+2)}` at `R_n`. -/
theorem harmonicPart_chain_ne_zero :
    (startOver P r).harmonicPart (startCharge c) (startShares s) (value (r := r) s c) (some 3) ≠
      0 := by
  let α : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 - 5 * (1 / 2) ^ n)
  let u : Option ℕ → ℝ≥0∞ := fun R ↦ R.elim 0 fun n ↦ α n * value (r := r) s c (some n)
  have hα : ∀ n, α n ≤ 1 := fun n ↦ ENNReal.ofReal_le_one.2 (by
    have : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith)
  have hux : u ≤ value (r := r) s c := by
    rintro (_ | n)
    · exact bot_le
    · exact mul_le_of_le_one_left' (hα n)
  have hstep : ∀ n, α n ≤ ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) *
      (value (r := r) s c (some (n + 1)) / (1 + value (r := r) s c (some (n + 1)))) *
        α (n + 1) := by
    intro n
    have hy := two_pow_le_value (r := r) (s := s) (c := c) (n + 1)
    have hyt := value_some_ne_top (r := r) (s := s) (c := c) (n + 1)
    set y := value (r := r) s c (some (n + 1))
    have hr0 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hr1 : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases le_or_gt (1 - 5 * ((1 : ℝ) / 2) ^ n) 0 with h0 | h0
    · simp only [α]
      rw [ENNReal.ofReal_of_nonpos h0]
      exact bot_le
    · have hY : (2 : ℝ) ^ n ≤ y.toReal := by
        have h := ENNReal.toReal_mono hyt hy
        rw [pow_succ, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top] at h
        simpa using h
      have hratio : ENNReal.ofReal (1 - (1 / 2) ^ n) ≤ y / (1 + y) := by
        have hDt : 1 + y ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hyt⟩
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl hDt),
          ← ENNReal.ofReal_toReal hDt, ← ENNReal.ofReal_mul (by linarith)]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.toReal_add ENNReal.one_ne_top hyt, ENNReal.toReal_one]
        have hprod : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        have h3 : 1 ≤ ((1 : ℝ) / 2) ^ n * y.toReal :=
          hprod.symm.le.trans (mul_le_mul_of_nonneg_left hY hr0.le)
        nlinarith
      have hs : ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - 1 / 4 * (1 / 2) ^ n) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub ((stopShare_le_half n).trans (by
          rw [← NNReal.coe_le_coe]; norm_num))]
        simp [stopShare]
      rw [hs]
      refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right hratio _) _)
      simp only [α]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith), pow_succ]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_nonneg hr0.le hr0.le, mul_nonneg (mul_nonneg hr0.le hr0.le) hr0.le]
  have hu : u ≤ (startOver P r).meanMatrix ((startOver P r).pricingOutput (startCharge c)
      (startShares s) (value (r := r) s c)) • u := by
    rintro (_ | n)
    · exact bot_le
    · rw [meanMatrix_smul_apply_eq_tsum_tsum, tsum_chain]
      refine le_trans ?_ le_add_self
      have e1 : ∀ S, ((startOver P r).mult (some n) (true : Bool) S : ℝ≥0∞) * u S =
          if S = some (n + 1) then u (some (n + 1)) else 0 := fun S ↦ by
        change ((Finsupp.single (some (n + 1)) 1 S : ℕ) : ℝ≥0∞) * u S = _
        split_ifs with h
        · subst h; simp
        · simp [Ne.symm h]
      simp_rw [mul_assoc, e1]
      have e2 : (startOver P r).pricingOutput (startCharge c) (startShares s)
          (value (r := r) s c) (some n) (true : Bool) = ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) *
            value (r := r) s c (some n) / (1 + value (r := r) s c (some (n + 1))) := by
        rw [← prodCharge_pass (r := r) (c := c)]
        rfl
      rw [ENNReal.tsum_mul_left, tsum_ite_eq, e2]
      change α n * value (r := r) s c (some n) ≤ ((1 - stopShare n : ℝ≥0) : ℝ≥0∞) *
        value (r := r) s c (some n) / _ * (α (n + 1) * value (r := r) s c (some (n + 1)))
      refine (mul_le_mul_left (hstep n) _).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
  have h3 : u (some 3) ≠ 0 := by
    refine mul_ne_zero (ENNReal.ofReal_pos.2 (by norm_num)).ne' ?_
    exact (lt_of_lt_of_le (ENNReal.div_pos (by simp) (by simp)) (two_pow_le_value 3)).ne'
  exact ne_bot_of_le_ne_bot h3 (NonnegKernel.le_harmonicPart_of_le_smul hux hu _)

/-- **The start over the chain does not make the profile exact**: whatever the productions, shares
and charges of the start, the shares of the start over the chain are not an exact profile at its
charges. Here the chain has the unit charge and the stop share `2^{-(n+2)}`. -/
theorem not_isExactProfile_startOver :
    ¬(startOver P r).IsExactProfile (startCharge c) (startShares s) := fun h ↦
  harmonicPart_chain_ne_zero (congrFun h (some 3))

/-- **Exactness is not read at a start that is not productive**: with `S → ⟨S⟩⟨R_0⟩` above the
chain, at the unit charge and a share profile, the start reaches every rule, the solved charge has a
floor at each rule, and the harmonic part is zero at the start; the skeleton is not productive, and
the share profile is not exact. -/
theorem exists_harmonicPart_eq_zero_not_productive :
    ∃ (r : Unit → (Option ℕ →₀ ℕ)) (γ : ∀ R, (startOver Unit r).Production R → ℝ≥0)
      (sp : ∀ R, (startOver Unit r).Production R → ℝ≥0∞),
      (∀ R, (startOver Unit r).Reach none R) ∧ (startOver Unit r).IsPositiveCharge γ ∧
      (startOver Unit r).IsShareProfile sp ∧ (startOver Unit r).HasPositiveRuleFloor γ sp ∧
      ¬(startOver Unit r).Productive ∧
      (startOver Unit r).harmonicPart γ sp ((startOver Unit r).chargedLfp γ sp) none = 0 ∧
      ¬(startOver Unit r).IsExactProfile γ sp := by
  suffices h : ∃ (r : Unit → (Option ℕ →₀ ℕ)) (γ : ∀ R, (startOver Unit r).Production R → ℝ≥0)
      (sp : ∀ R, (startOver Unit r).Production R → ℝ≥0∞),
      (∀ R, (startOver Unit r).Reach none R) ∧ (startOver Unit r).IsPositiveCharge γ ∧
      (startOver Unit r).IsShareProfile sp ∧ (startOver Unit r).HasPositiveRuleFloor γ sp ∧
      (startOver Unit r).harmonicPart γ sp ((startOver Unit r).chargedLfp γ sp) none = 0 ∧
      ¬(startOver Unit r).IsExactProfile γ sp by
    obtain ⟨r, γ, sp, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨r, γ, sp, h1, h2, h3, h4,
      fun hG ↦ h6 ((isExactProfile_iff_of_reach hG h3 h4 h1).2 h5), h5, h6⟩
  let r : Unit → (Option ℕ →₀ ℕ) := fun _ ↦ Finsupp.single none 1 + Finsupp.single (some 0) 1
  have hP : (startOver Unit r).IsPositiveCharge (startCharge fun _ ↦ 1) :=
    isPositiveCharge_startCharge fun _ ↦ one_pos
  have hS : (startOver Unit r).IsShareProfile (startShares fun _ ↦ 1) :=
    isShareProfile_startShares (fun _ ↦ one_pos) (by simp)
  refine ⟨r, startCharge fun _ ↦ 1, startShares fun _ ↦ 1, reach_startOver ⟨(), by simp [r]⟩, hP,
    hS, ?_, ?_, not_isExactProfile_startOver⟩
  · refine hasPositiveRuleFloor_of_hasFiniteProductions (fun R ↦ ?_) hP
      fun R p ↦ (hS.isUnnormalizedShares R p).2
    rcases R with _ | n
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Bool)
  · have hv := value_eq (r := r) (s := fun _ ↦ 1) (c := fun _ ↦ 1) none
    have hpc : ∀ (x : Option ℕ → ℝ≥0∞) (p : (startOver Unit r).Production none),
        (startOver Unit r).prodCharge (startCharge fun _ ↦ 1) x p = 1 + (x none + x (some 0)) :=
          fun x p ↦ by
      change ((1 : ℝ≥0) : ℝ≥0∞) + (Finsupp.single none 1 + Finsupp.single (some 0) 1).sum
        (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * x S) = _
      rw [Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), Finsupp.sum_single_index
        (by simp), Finsupp.sum_single_index (by simp)]
      simp
    have htop : value (r := r) (fun _ ↦ 1) (fun _ ↦ 1) none = ⊤ := by
      have h1 : ∑' p : (startOver Unit r).Production none, startShares (r := r) (fun _ ↦ 1) none p /
          (startOver Unit r).prodCharge (startCharge fun _ ↦ 1)
            (value (r := r) (fun _ ↦ 1) fun _ ↦ 1) p =
          (1 + (value (r := r) (fun _ ↦ 1) (fun _ ↦ 1) none +
            value (r := r) (fun _ ↦ 1) (fun _ ↦ 1) (some 0)))⁻¹ := by
        simp_rw [hpc]
        refine (tsum_start fun _ ↦ _).trans ?_
        exact one_div _
      have h2 := hv.trans ((chargedPhiAtShares_apply ..).trans (congrArg (·⁻¹) h1))
      simp only [inv_inv] at h2
      by_contra hne
      have h3 : value (r := r) (fun _ ↦ 1) (fun _ ↦ 1) none <
          value (r := r) (fun _ ↦ 1) (fun _ ↦ 1) none + 1 :=
        ENNReal.lt_add_right hne one_ne_zero
      refine absurd h2 (h3.trans_le ?_).ne
      rw [add_comm]
      exact add_le_add_right le_self_add _
    refine le_antisymm ((NonnegKernel.harmonicPart_le_pow_smul _ _ 1 none).trans ?_) bot_le
    rw [pow_one, meanMatrix_smul_apply]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun p ↦ ?_)
    have h0 : (startOver Unit r).pricingOutput (startCharge fun _ ↦ 1) (startShares fun _ ↦ 1)
        (value (r := r) (fun _ ↦ 1) fun _ ↦ 1) none p = 0 := by
      rw [pricingOutput, hpc, htop]
      simp
    rw [h0, zero_mul]

/-- **Exactness is not read at a start where the solved charge has no floor**: with infinitely many
productions at the start, `S → ⟨R_0⟩ | b_1 | b_2 | …` at the shares `2^{-(k+1)}` and the charges
`2^{-(k+1)}`, every rule is productive, the start reaches every rule, and the harmonic part is zero
at the start; the share profile is not exact. -/
theorem exists_harmonicPart_eq_zero_not_hasPositiveRuleFloor :
    ∃ (r : ℕ → (Option ℕ →₀ ℕ)) (γ : ∀ R, (startOver ℕ r).Production R → ℝ≥0)
      (sp : ∀ R, (startOver ℕ r).Production R → ℝ≥0∞),
      (∀ R, (startOver ℕ r).Reach none R) ∧ (startOver ℕ r).IsPositiveCharge γ ∧
      (startOver ℕ r).IsShareProfile sp ∧ (startOver ℕ r).Productive ∧
      ¬(startOver ℕ r).HasPositiveRuleFloor γ sp ∧
      (startOver ℕ r).harmonicPart γ sp ((startOver ℕ r).chargedLfp γ sp) none = 0 ∧
      ¬(startOver ℕ r).IsExactProfile γ sp := by
  suffices h : ∃ (r : ℕ → (Option ℕ →₀ ℕ)) (γ : ∀ R, (startOver ℕ r).Production R → ℝ≥0)
      (sp : ∀ R, (startOver ℕ r).Production R → ℝ≥0∞),
      (∀ R, (startOver ℕ r).Reach none R) ∧ (startOver ℕ r).IsPositiveCharge γ ∧
      (startOver ℕ r).IsShareProfile sp ∧ (startOver ℕ r).Productive ∧
      (startOver ℕ r).harmonicPart γ sp ((startOver ℕ r).chargedLfp γ sp) none = 0 ∧
      ¬(startOver ℕ r).IsExactProfile γ sp by
    obtain ⟨r, γ, sp, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨r, γ, sp, h1, h2, h3, h4,
      fun hf ↦ h6 ((isExactProfile_iff_of_reach h4 h3 hf h1).2 h5), h5, h6⟩
  let r : ℕ → (Option ℕ →₀ ℕ) := fun k ↦ if k = 0 then Finsupp.single (some 0) 1 else 0
  have hw : ∑' k : ℕ, ((2⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞) = 1 := by
    simp only [ENNReal.coe_pow, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hpos : ∀ k : ℕ, (0 : ℝ≥0) < 2⁻¹ ^ (k + 1) := fun k ↦ by positivity
  refine ⟨r, startCharge fun k ↦ 2⁻¹ ^ (k + 1), startShares fun k ↦ ((2⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞),
    reach_startOver ⟨0, by simp [r]⟩, isPositiveCharge_startCharge hpos,
    isShareProfile_startShares (fun k ↦ ENNReal.coe_pos.2 (hpos k)) hw, ?_, ?_,
    not_isExactProfile_startOver⟩
  · rintro (_ | n)
    · exact .step (1 : ℕ) fun _ h ↦ absurd rfl h
    · exact isProductive_chain n
  · refine le_antisymm ((NonnegKernel.harmonicPart_le _ _ none).trans ?_) bot_le
    refine le_of_eq ((value_eq (r := r) none).trans ?_)
    rw [chargedPhiAtShares_apply, ENNReal.inv_eq_zero]
    refine top_unique (le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (Nat.succ_injective)
      (g := fun p : ℕ ↦ startShares (r := r) (fun k ↦ ((2⁻¹ ^ (k + 1) : ℝ≥0) : ℝ≥0∞)) none p /
        (startOver ℕ r).prodCharge (startCharge fun k ↦ 2⁻¹ ^ (k + 1)) _ (R := none) p)))
    refine ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm.trans
      (tsum_congr fun k ↦ ?_)).le
    change (1 : ℝ≥0∞) = ((2⁻¹ ^ (k + 1 + 1) : ℝ≥0) : ℝ≥0∞) / (((2⁻¹ ^ (k + 1 + 1) : ℝ≥0) : ℝ≥0∞) +
      (0 : Option ℕ →₀ ℕ).sum (fun S k ↦ ((k : ℕ) : ℝ≥0∞) * _))
    rw [Finsupp.sum_zero_index, add_zero, ENNReal.div_self
      (ENNReal.coe_ne_zero.2 (hpos (k + 1)).ne') ENNReal.coe_ne_top]

end StartOverChainWitness

end CountableSkeleton

end PricedGrammars
