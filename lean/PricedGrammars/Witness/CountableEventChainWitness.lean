/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Witness.CountablePassStopChainsWitness
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.ChainFinishingCriterion
import PricedGrammars.Countable.PhaseCertificates
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# Pass/stop chains indexed by an event sequence: finishing and exactness

An *event sequence* `ev : ℕ → Bool` marks the stages `t` at which something happens. Two
families on the pass/stop chain `R_t → ⟨R_{t+1}⟩ | a` (the skeleton
`passStop`) turn the question "are there infinitely many events?" into a
question about one grammar.

*Finishing.* The law exiting with probability `1/2` at a stage carrying an event and `2^{−(t+2)}`
at any other stage finishes, from `R_0` or from every rule, exactly when there are infinitely many
events. Its rows are also a share profile, so the same family is a family of root-choice laws.

*Exactness.* The stretch sequence `s` starts at `2`, doubles from a power of two `2^j` whose stage
`j − 1` carries no event, and runs through every integer of `[2^j, 2^{j+1})` when it does. At the
unit charge the profile with share `(1 + s_{n+1} − s_n)/(s_n s_{n+1})` at `a` has `s` as its solved
charge (its least fixed point). The profile is exact exactly when `Σ_n 1/s_n = ∞`, that is exactly
when there are infinitely many events. Its terminal shares sum to at most one at every event
sequence, so its root-choice law survives from every rule: the test "the root-choice law finishes"
never certifies exactness on this family.

## Main definitions

* `CountableSkeleton.EventChainWitness.finishLaw` — the finishing family.
* `CountableSkeleton.EventChainWitness.stretch` — the stretch sequence of an event sequence.
* `CountableSkeleton.EventChainWitness.eventShares` — the hardness profile;
  `CountableSkeleton.EventChainWitness.eventCharge` — its solved charge.

## Main results

* `EventChainWitness.extinctionVector_finishLaw_zero_eq_one_iff`,
  `EventChainWitness.isFinishing_finishLaw_iff` — the finishing family finishes from `R_0`, resp.
  from every rule, iff there are infinitely many events; `isPositiveLaw_finishLaw`,
  `isShareProfile_finishLaw_rows` — it is strictly positive and its rows are a share profile.
* `EventChainWitness.tsum_inv_stretch_eq_top_iff` — `Σ_n 1/s_n = ∞` iff there are infinitely many
  events.
* `EventChainWitness.isShareProfile_eventShares`, `isSolvedCharge_eventCharge`,
  `chargedLfp_eventShares` — the hardness profile is a share profile whose least fixed
  point at the unit charge is the stretch sequence.
* `EventChainWitness.isExactProfile_eventShares_iff` — the hardness profile is exact (at the unit
  charge) iff there are infinitely many events.
* `EventChainWitness.tsum_terminalShare_eventShares_le_one`,
  `EventChainWitness.extinctionVector_eventShares_lt_one`,
  `EventChainWitness.not_isFinishing_eventShares` — at every event sequence the terminal shares
  sum to at most one and the root-choice law survives from every rule.

## Modeling decisions

* **Events as a sequence.** The event sequence is any `ev : ℕ → Bool`; "infinitely many events"
  is `{t | ev t = true}.Infinite`. A computable enumeration (the stages at which a recursively
  enumerable set gains an element) is one such sequence; the families are built from `ev` stage by
  stage, each row reading finitely many values of `ev`.
* **Probabilities and shares as reals.** Rows and shares are `ENNReal.ofReal` of real expressions;
  the exits, the stretch sequence and the shares are rational at every stage.
* **Stage `j − 1` for the block `[2^j, 2^{j+1})`.** The stretch sequence starts at `2 = 2^1`, so
  the stage of the block of `2^j` is `j − 1`; every stage is read.

## Scope

Both families live on the one pass/stop chain at the unit charge; the event sequence is
arbitrary. Nothing here formalises computability or the arithmetical hierarchy: no degree, no
completeness and no undecidability is claimed, only the equivalences above. The sum of the
terminal shares of the hardness profile is bounded by one at every event sequence; its value is
not computed.

## Tags

witness, countable skeleton, chain grammar, event sequence, finishing probabilities, exact profile,
root-choice law, solved charge
-/

@[expose] public section

noncomputable section

open Filter Topology Finset

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

namespace EventChainWitness


open PassStopChainsWitness (passLaw passLaw_rows terminalShare_passStop)

/-! ### Finishing: the exit probabilities -/

/-- **The exit probability of the finishing family** at stage `t`: `1/2` at an event,
`2^{−(t+2)}` otherwise. -/
def finishExit (ev : ℕ → Bool) (t : ℕ) : ℝ := if ev t then 1 / 2 else ((2 : ℝ) ^ (t + 2))⁻¹

theorem finishExit_nonneg (ev : ℕ → Bool) (t : ℕ) : 0 ≤ finishExit ev t := by
  unfold finishExit; split_ifs <;> positivity

theorem finishExit_le_half (ev : ℕ → Bool) (t : ℕ) : finishExit ev t ≤ 1 / 2 := by
  unfold finishExit
  split_ifs
  · exact le_rfl
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 2 : ℝ)⁻¹ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (t + 2) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- **The finishing family**: the law on `R_t → ⟨R_{t+1}⟩ | a` that exits with probability `1/2`
at a stage carrying an event and `2^{−(t+2)}` at any other stage. -/
def finishLaw (ev : ℕ → Bool) : passStop.ProperLaw :=
  passLaw (fun t => 1 - finishExit ev t)
    (fun t => by linarith [finishExit_le_half ev t])
    (fun t => by linarith [finishExit_nonneg ev t])

theorem terminalShare_finishLaw (ev : ℕ → Bool) (t : ℕ) :
    passStop.terminalShare (finishLaw ev).rows t = ENNReal.ofReal (finishExit ev t) := by
  rw [terminalShare_passStop, finishLaw, passLaw_rows]
  simp

/-- The finishing family is strictly positive. -/
theorem isPositiveLaw_finishLaw (ev : ℕ → Bool) : IsPositiveLaw (finishLaw ev) :=
  PassStopChainsWitness.isPositiveLaw_passLaw _ _ _
    (fun t => by linarith [finishExit_le_half ev t])
    (fun t => by
      have : 0 < finishExit ev t := by unfold finishExit; split_ifs <;> positivity
      linarith)

/-- **The finishing family is a share profile**: its rows, read as shares, make each law of the
family the root-choice law of a profile. -/
theorem isShareProfile_finishLaw_rows (ev : ℕ → Bool) :
    passStop.IsShareProfile (finishLaw ev).rows :=
  ⟨fun n b => ⟨isPositiveLaw_finishLaw ev n b, PMF.apply_ne_top _ _⟩,
    fun n => (finishLaw ev).tsum_rows n⟩

/-- **The exits sum to infinity iff there are infinitely many events.** -/
theorem tsum_ofReal_finishExit_eq_top_iff (ev : ℕ → Bool) :
    ∑' t, ENNReal.ofReal (finishExit ev t) = ⊤ ↔ {t | ev t = true}.Infinite := by
  set E := {t | ev t = true}
  have hsplit : ∀ t, ENNReal.ofReal (finishExit ev t) = E.indicator (fun _ => 2⁻¹) t +
      ENNReal.ofReal (if ev t then 0 else ((2 : ℝ) ^ (t + 2))⁻¹) := by
    intro t
    by_cases h : ev t = true
    · simp [finishExit, h, E]
    · have h' : ev t = false := by simpa using h
      simp [finishExit, h', E]
  have hsmall : ∑' t, ENNReal.ofReal (if ev t then 0 else ((2 : ℝ) ^ (t + 2))⁻¹) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' t : ℕ, (2⁻¹ : ℝ≥0∞) ^ t) ?_ ?_
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · refine ENNReal.tsum_le_tsum fun t => ?_
      have h2 : (2⁻¹ : ℝ≥0∞) ^ t = ENNReal.ofReal ((1 / 2) ^ t) := by
        rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        simp
      rw [h2]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs
      · positivity
      · rw [one_div, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hind : ∑' t, E.indicator (fun _ => (2⁻¹ : ℝ≥0∞)) t = E.encard * 2⁻¹ := by
    rw [← _root_.tsum_subtype, ENNReal.tsum_set_const]
  simp_rw [hsplit]
  rw [ENNReal.tsum_add, hind, ENNReal.add_eq_top, ENNReal.mul_eq_top]
  simp [hsmall, Set.encard_eq_top_iff]

/-- **The finishing family finishes from `R_0` iff there are infinitely many events.** -/
theorem extinctionVector_finishLaw_zero_eq_one_iff (ev : ℕ → Bool) :
    passStop.extinctionVector (finishLaw ev).rows 0 = 1 ↔ {t | ev t = true}.Infinite := by
  rw [chain_extinctionVector_eq_one_iff (fun _ b => Bool.toNat_le b)
    (isShareProfile_finishLaw_rows ev).isClosedShareProfile (fun j => ?_)]
  · simp_rw [zero_add, terminalShare_finishLaw]
    exact tsum_ofReal_finishExit_eq_top_iff ev
  · rw [terminalShare_finishLaw]
    calc ENNReal.ofReal (finishExit ev (0 + j)) ≤ ENNReal.ofReal (1 / 2) :=
          ENNReal.ofReal_le_ofReal (finishExit_le_half ev _)
      _ < 1 := by rw [ENNReal.ofReal_lt_one]; norm_num

/-- **The finishing family finishes from every rule iff there are infinitely many events.** -/
theorem isFinishing_finishLaw_iff (ev : ℕ → Bool) :
    passStop.IsFinishing (finishLaw ev).rows ↔ {t | ev t = true}.Infinite := by
  rw [chain_isFinishing_iff_tsum_terminalShare_eq_top (fun _ b => Bool.toNat_le b)
    (isShareProfile_finishLaw_rows ev).isClosedShareProfile]
  simp_rw [terminalShare_finishLaw]
  exact tsum_ofReal_finishExit_eq_top_iff ev

/-! ### The stretch sequence -/

/-- **One step of the stretch sequence**: a power of two `2^m` whose stage `m − 1` carries no event
doubles; every other value moves up by one. At `m = 0` the stage read is `0`. -/
def stretchStep (ev : ℕ → Bool) (v : ℕ) : ℕ :=
  if v = 2 ^ Nat.log 2 v ∧ ev (Nat.log 2 v - 1) = false then 2 * v else v + 1

/-- **The stretch sequence** of an event sequence: it starts at `2`, doubles from `2^m` when stage
`m − 1` carries no event, and runs through every integer of `[2^m, 2^{m+1})` when it does. -/
def stretch (ev : ℕ → Bool) : ℕ → ℕ
  | 0 => 2
  | n + 1 => stretchStep ev (stretch ev n)

theorem stretch_zero (ev : ℕ → Bool) : stretch ev 0 = 2 := rfl

theorem stretch_succ (ev : ℕ → Bool) (n : ℕ) :
    stretch ev (n + 1) = stretchStep ev (stretch ev n) := rfl

theorem lt_stretchStep (ev : ℕ → Bool) (v : ℕ) (hv : 1 ≤ v) : v < stretchStep ev v := by
  unfold stretchStep; split_ifs <;> omega

theorem two_le_stretch (ev : ℕ → Bool) (n : ℕ) : 2 ≤ stretch ev n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (lt_stretchStep ev _ (by omega)).le

theorem stretch_lt_stretch_succ (ev : ℕ → Bool) (n : ℕ) : stretch ev n < stretch ev (n + 1) :=
  lt_stretchStep ev _ (by linarith [two_le_stretch ev n])

theorem strictMono_stretch (ev : ℕ → Bool) : StrictMono (stretch ev) :=
  strictMono_nat_of_lt_succ (stretch_lt_stretch_succ ev)

theorem le_stretch (ev : ℕ → Bool) (n : ℕ) : n + 2 ≤ stretch ev n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => linarith [stretch_lt_stretch_succ ev n]

/-- A value of the stretch sequence is a power of two or lies in a block whose stage carries an
event. -/
theorem stretch_pow_or_event (ev : ℕ → Bool) (n : ℕ) :
    stretch ev n = 2 ^ Nat.log 2 (stretch ev n) ∨ ev (Nat.log 2 (stretch ev n) - 1) = true := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [stretch_succ]
    set v := stretch ev n
    unfold stretchStep
    split_ifs with h
    · left
      rw [h.1, ← pow_succ', Nat.log_pow (by norm_num)]
    · by_cases hp : v + 1 = 2 ^ Nat.log 2 (v + 1)
      · exact Or.inl hp
      · right
        have hlog : Nat.log 2 (v + 1) = Nat.log 2 v := by
          refine le_antisymm ?_ (Nat.log_mono_right (by omega))
          refine Nat.le_log_of_pow_le (by norm_num) ?_
          have h1 := Nat.pow_log_le_self 2 (show v + 1 ≠ 0 by omega)
          omega
        rw [hlog]
        rcases ih with ih | ih
        · exact Bool.not_eq_false _ ▸ fun hf => h ⟨ih, hf⟩
        · exact ih

theorem log_two_pow_add (j i : ℕ) (hi : i < 2 ^ j) : Nat.log 2 (2 ^ j + i) = j :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

/-- **A stage with an event is a linear run**: from `2^j` the stretch sequence runs through
`2^j + i`, `i ≤ 2^j`, when stage `j − 1` carries an event. -/
theorem stretch_add_of_event (ev : ℕ → Bool) {n j : ℕ} (hn : stretch ev n = 2 ^ j)
    (hev : ev (j - 1) = true) : ∀ i ≤ 2 ^ j, stretch ev (n + i) = 2 ^ j + i := by
  intro i
  induction i with
  | zero => simp [hn]
  | succ i ih =>
    intro hi
    rw [← add_assoc, stretch_succ, ih (by omega), stretchStep,
      log_two_pow_add j i (by omega), if_neg (by simp [hev])]
    ring

/-- **The stretch sequence passes through every power `2^j`, `j ≥ 1`.** -/
theorem exists_stretch_eq_pow (ev : ℕ → Bool) : ∀ j, 1 ≤ j → ∃ n, stretch ev n = 2 ^ j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨0, rfl⟩
  | succ j hj ih =>
    obtain ⟨n, hn⟩ := ih
    cases hev : ev (j - 1)
    · refine ⟨n + 1, ?_⟩
      rw [stretch_succ, hn, stretchStep, Nat.log_pow (by norm_num), if_pos ⟨rfl, hev⟩]
      ring
    · refine ⟨n + 2 ^ j, ?_⟩
      rw [stretch_add_of_event ev hn hev _ le_rfl]
      ring

/-- Above the last event the stretch sequence doubles. -/
theorem stretch_succ_eq_two_mul (ev : ℕ → Bool) {M n : ℕ} (hM : ∀ t, ev t = true → t < M)
    (hn : 2 ^ (M + 1) ≤ stretch ev n) : stretch ev (n + 1) = 2 * stretch ev n := by
  have hlog : M + 1 ≤ Nat.log 2 (stretch ev n) := Nat.le_log_of_pow_le (by norm_num) hn
  have hno : ev (Nat.log 2 (stretch ev n) - 1) = false := by
    by_contra h
    have := hM _ (by simpa using h)
    omega
  have hpow : stretch ev n = 2 ^ Nat.log 2 (stretch ev n) := by
    rcases stretch_pow_or_event ev n with h | h
    · exact h
    · rw [hno] at h; exact absurd h (by simp)
  rw [stretch_succ, stretchStep, if_pos ⟨hpow, hno⟩]

/-- **The harmonic sum of the stretch sequence diverges iff there are infinitely many
events.** -/
theorem tsum_inv_stretch_eq_top_iff (ev : ℕ → Bool) :
    ∑' n, ((stretch ev n : ℝ≥0∞))⁻¹ = ⊤ ↔ {t | ev t = true}.Infinite := by
  constructor
  · intro htop hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    have hM' : ∀ t, ev t = true → t < M + 1 := fun t ht => Nat.lt_succ_of_le (hM ht)
    set N := 2 ^ (M + 2)
    have hN : 2 ^ (M + 2) ≤ stretch ev N := (Nat.le_add_right _ _).trans (le_stretch ev N)
    have hdouble : ∀ i, stretch ev (i + N) = 2 ^ i * stretch ev N := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [add_right_comm, stretch_succ_eq_two_mul ev hM', ih, pow_succ]
        · ring
        · rw [ih]
          exact hN.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hs0 : (stretch ev N : ℝ≥0∞) ≠ 0 := by
      have := two_le_stretch ev N
      exact_mod_cast (show stretch ev N ≠ 0 by omega)
    have htail : ∑' i, ((stretch ev (i + N) : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      simp_rw [hdouble, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h : ∀ i : ℕ, ((2 : ℝ≥0∞) ^ i * stretch ev N)⁻¹ = (stretch ev N : ℝ≥0∞)⁻¹ * 2⁻¹ ^ i :=
        fun i => by
          rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ENNReal.inv_pow, mul_comm]
      simp_rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
        inv_inv]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hs0) ENNReal.ofNat_ne_top
    have hhead : ∑ i ∈ range N, ((stretch ev i : ℝ≥0∞))⁻¹ ≠ ⊤ := by
      refine ENNReal.sum_ne_top.mpr fun i _ => ENNReal.inv_ne_top.mpr ?_
      have := two_le_stretch ev i
      exact_mod_cast (show stretch ev i ≠ 0 by omega)
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := N)] at htop
    exact ENNReal.add_ne_top.mpr ⟨hhead, htail⟩ htop
  · intro hinf
    have hex : ∀ t, ∃ n, stretch ev n = 2 ^ (t + 1) := fun t =>
      exists_stretch_eq_pow ev (t + 1) (by omega)
    choose st hst using hex
    set f : ℕ → ℝ≥0∞ := fun n => ((stretch ev n : ℝ≥0∞))⁻¹
    have hrun : ∀ t ∈ {t | ev t = true}, ∀ i < 2 ^ (t + 1),
        stretch ev (st t + i) = 2 ^ (t + 1) + i := fun t ht i hi =>
      stretch_add_of_event ev (hst t) (by simpa using ht) i hi.le
    have hlog : ∀ t ∈ {t | ev t = true}, ∀ n ∈ Ico (st t) (st t + 2 ^ (t + 1)),
        Nat.log 2 (stretch ev n) = t + 1 := by
      intro t ht n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [hrun t ht i (by omega), log_two_pow_add _ _ (by omega)]
    have hhalf : ∀ t ∈ {t | ev t = true},
        2⁻¹ ≤ ∑ n ∈ Ico (st t) (st t + 2 ^ (t + 1)), f n := by
      intro t ht
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      have hle : ∀ i ∈ range (2 ^ (t + 1)), ((2 : ℝ≥0∞) ^ (t + 2))⁻¹ ≤ f (st t + i) := by
        intro i hi
        rw [Finset.mem_range] at hi
        refine ENNReal.inv_le_inv.mpr ?_
        rw [hrun t ht i hi]
        have : 2 ^ (t + 1) + i ≤ 2 ^ (t + 2) := by rw [pow_succ 2 (t + 1)]; omega
        exact_mod_cast this
      refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ hle)
      rw [Finset.card_range, nsmul_eq_mul, pow_succ 2 (t + 1), ENNReal.mul_inv (by simp)
        (by simp), Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨F, hFE, hcard⟩ := hinf.exists_subset_card_eq (⌈2 * (r : ℝ)⌉₊)
    have hdisj : (F : Set ℕ).PairwiseDisjoint fun t => Ico (st t) (st t + 2 ^ (t + 1)) := by
      intro t ht s hs hts
      refine Finset.disjoint_left.mpr fun n hnt hns => hts ?_
      have := (hlog t (hFE ht) n hnt).symm.trans (hlog s (hFE hs) n hns)
      omega
    calc (r : ℝ≥0∞) ≤ F.card * 2⁻¹ := by
          rw [hcard]
          have h2r : ((2 * r : ℝ≥0) : ℝ≥0∞) ≤ (⌈2 * (r : ℝ)⌉₊ : ℝ≥0∞) := by
            have := Nat.le_ceil (2 * (r : ℝ))
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by push_cast; exact this)
          calc (r : ℝ≥0∞) = ((2 * r : ℝ≥0) : ℝ≥0∞) * 2⁻¹ := by
                rw [ENNReal.coe_mul, mul_comm, ← mul_assoc]
                simp [ENNReal.inv_mul_cancel]
            _ ≤ _ := mul_le_mul_left h2r _
      _ = ∑ t ∈ F, 2⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ F, ∑ n ∈ Ico (st t) (st t + 2 ^ (t + 1)), f n :=
          Finset.sum_le_sum fun t ht => hhalf t (hFE ht)
      _ = ∑ n ∈ F.biUnion fun t => Ico (st t) (st t + 2 ^ (t + 1)), f n :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' n, f n := ENNReal.sum_le_tsum _

/-! ### The hardness profile -/

/-- **The hardness profile** of an event sequence on `R_n → a | ⟨R_{n+1}⟩`: with `s_n` the
stretch sequence, the share of `a` at `R_n` is `(1 + s_{n+1} − s_n)/(s_n s_{n+1})` and the share
of the pass is `(s_n − 1)(s_{n+1} + 1)/(s_n s_{n+1})`. -/
def eventShares (ev : ℕ → Bool) : ∀ n, passStop.Production n → ℝ≥0∞ := fun n b =>
  if b then ENNReal.ofReal (((stretch ev n : ℝ) - 1) * ((stretch ev (n + 1) : ℝ) + 1) /
      ((stretch ev n : ℝ) * stretch ev (n + 1)))
  else ENNReal.ofReal ((1 + (stretch ev (n + 1) : ℝ) - stretch ev n) /
      ((stretch ev n : ℝ) * stretch ev (n + 1)))

/-- **The solved charge of the hardness profile** on the pass/stop chain: the stretch sequence. -/
def eventCharge (ev : ℕ → Bool) : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (stretch ev n)

theorem eventShares_true (ev : ℕ → Bool) (n : ℕ) :
    eventShares ev n true = ENNReal.ofReal (((stretch ev n : ℝ) - 1) *
      ((stretch ev (n + 1) : ℝ) + 1) / ((stretch ev n : ℝ) * stretch ev (n + 1))) := rfl

theorem eventShares_false (ev : ℕ → Bool) (n : ℕ) :
    eventShares ev n false = ENNReal.ofReal ((1 + (stretch ev (n + 1) : ℝ) - stretch ev n) /
      ((stretch ev n : ℝ) * stretch ev (n + 1))) := rfl

theorem two_le_stretch_real (ev : ℕ → Bool) (n : ℕ) : (2 : ℝ) ≤ stretch ev n := by
  exact_mod_cast two_le_stretch ev n

theorem stretch_add_one_le_real (ev : ℕ → Bool) (n : ℕ) :
    (stretch ev n : ℝ) + 1 ≤ stretch ev (n + 1) := by
  exact_mod_cast stretch_lt_stretch_succ ev n

/-- **The hardness profile is a share profile** of the pass/stop chain, at every event sequence. -/
theorem isShareProfile_eventShares (ev : ℕ → Bool) : passStop.IsShareProfile (eventShares ev) := by
  have h0 := two_le_stretch_real ev
  have h1 := stretch_add_one_le_real ev
  refine ⟨fun n b => ?_, fun n => ?_⟩
  · have := h0 n; have := h0 (n + 1); have := h1 n
    cases b
    · exact ⟨ENNReal.ofReal_pos.mpr (div_pos (by linarith) (by positivity)), ENNReal.ofReal_ne_top⟩
    · exact ⟨ENNReal.ofReal_pos.mpr (div_pos (mul_pos (by linarith) (by linarith))
        (by positivity)), ENNReal.ofReal_ne_top⟩
  · have := h0 n; have := h0 (n + 1)
    change ∑' b : Bool, eventShares ev n b = 1
    rw [tsum_bool, eventShares_true, eventShares_false,
      ← ENNReal.ofReal_add (div_nonneg (by linarith [h1 n]) (by positivity))
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))]
    rw [← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring

/-- **The stretch sequence solves the pricing recurrence** of the hardness profile of an event
sequence on the pass/stop chain, at the unit charge. -/
theorem chainPricingStep_eventCharge (ev : ℕ → Bool) (n : ℕ) :
    chainPricingStep (fun _ b => b.toNat) passStop.unitCharge (eventShares ev) n
      (eventCharge ev (n + 1)) = eventCharge ev n := by
  have h0 := two_le_stretch_real ev n
  have h0' := two_le_stretch_real ev (n + 1)
  have h1 := stretch_add_one_le_real ev n
  rw [chainPricingStep, tsum_bool, eventShares_true, eventShares_false, eventCharge, eventCharge]
  simp only [unitCharge, ENNReal.coe_one, Bool.toNat_true, Bool.toNat_false, Nat.cast_one,
    Nat.cast_zero, one_mul, zero_mul, add_zero, div_one]
  rw [show (1 : ℝ≥0∞) + ENNReal.ofReal (stretch ev (n + 1) : ℝ) =
        ENNReal.ofReal ((stretch ev (n + 1) : ℝ) + 1) by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), add_comm],
    ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_add (div_nonneg (by linarith) (by positivity))
      (div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
        (by positivity)),
    ← ENNReal.ofReal_inv_of_pos ?_]
  · have : (stretch ev n : ℝ) ≠ 0 := by linarith
    have : (stretch ev (n + 1) : ℝ) ≠ 0 := by linarith
    have : (stretch ev (n + 1) : ℝ) + 1 ≠ 0 := by linarith
    congr 1
    generalize (stretch ev n : ℝ) = a at *
    generalize (stretch ev (n + 1) : ℝ) = b at *
    rw [show (1 + b - a) / (a * b) + (a - 1) * (b + 1) / (a * b) / (b + 1) = a⁻¹ by
      field_simp
      ring, inv_inv]
  · refine add_pos_of_pos_of_nonneg (div_pos (by linarith) (by positivity)) ?_
    exact div_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
      (by positivity)

/-- **The stretch sequence is a solved charge** of the hardness profile of an event sequence on the
pass/stop chain, at the unit charge. -/
theorem isSolvedCharge_eventCharge (ev : ℕ → Bool) :
    passStop.IsSolvedCharge passStop.unitCharge (eventShares ev) (eventCharge ev) :=
  (chain_isSolvedCharge_iff _ _ _).mpr
    ⟨fun n => ENNReal.ofReal_pos.mpr (by linarith [two_le_stretch_real ev n]),
      fun _ => ENNReal.ofReal_ne_top, chainPricingStep_eventCharge ev⟩

/-- **The solved charge of the hardness profile is the stretch sequence**: `Γ̄_sp(R_n) = s_n`, the
least fixed point on the pass/stop chain at the unit charge. -/
theorem chargedLfp_eventShares (ev : ℕ → Bool) :
    passStop.chargedLfp passStop.unitCharge (eventShares ev) = eventCharge ev :=
  (eq_chargedLfp_of_hasChargeFloor passStop.hasChargeFloor_unitCharge
    (fun n => ((isShareProfile_eventShares ev).2 n).le) (isSolvedCharge_eventCharge ev)).symm

/-- **The hardness profile of an event sequence on the pass/stop chain is exact at the unit charge
iff there are infinitely many events.** -/
theorem isExactProfile_eventShares_iff (ev : ℕ → Bool) :
    passStop.IsExactProfile passStop.unitCharge (eventShares ev) ↔
      {t | ev t = true}.Infinite := by
  rw [IsExactProfile, chargedLfp_eventShares,
    (isSolvedCharge_eventCharge ev).chain_isExactAt_iff_tsum_inv_eq_top
      (isShareProfile_eventShares ev) passStop.hasChargeFloor_unitCharge
      (isBoundedCharge_unitCharge (G := passStop)) (fun _ => ⟨true, by simp⟩)]
  simp_rw [eventCharge, ENNReal.ofReal_natCast]
  exact tsum_inv_stretch_eq_top_iff ev

/-! ### The root-choice law of the hardness profile survives -/

theorem terminalShare_eventShares (ev : ℕ → Bool) (n : ℕ) :
    passStop.terminalShare (eventShares ev) n = ENNReal.ofReal ((1 + (stretch ev (n + 1) : ℝ) -
      stretch ev n) / ((stretch ev n : ℝ) * stretch ev (n + 1))) :=
  (terminalShare_passStop _ n).trans (eventShares_false ev n)

/-- The share of `a` in the hardness profile telescopes: at `R_n` it is at most `2/s_n − 2/s_{n+1}`,
with `s_n` the stretch sequence. -/
theorem eventShares_false_le (ev : ℕ → Bool) (n : ℕ) :
    (1 + (stretch ev (n + 1) : ℝ) - stretch ev n) / ((stretch ev n : ℝ) * stretch ev (n + 1)) ≤
      2 / (stretch ev n : ℝ) - 2 / (stretch ev (n + 1) : ℝ) := by
  have h0 := two_le_stretch_real ev n
  have h0' := two_le_stretch_real ev (n + 1)
  have h1 := stretch_add_one_le_real ev n
  generalize (stretch ev n : ℝ) = a at *
  generalize (stretch ev (n + 1) : ℝ) = b at *
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff_of_pos_right
    (by positivity)]
  linarith

/-- **The terminal shares of the hardness profile on the pass/stop chain sum to at most one**, at
every event sequence. -/
theorem tsum_terminalShare_eventShares_le_one (ev : ℕ → Bool) :
    ∑' n, passStop.terminalShare (eventShares ev) n ≤ 1 := by
  have h0 := two_le_stretch_real ev
  have h1 := stretch_add_one_le_real ev
  have hnn : ∀ n, 0 ≤ (1 + (stretch ev (n + 1) : ℝ) - stretch ev n) /
      ((stretch ev n : ℝ) * stretch ev (n + 1)) := fun n =>
    div_nonneg (by linarith [h1 n]) (by nlinarith [h0 n, h0 (n + 1)])
  have hpart : ∀ N, ∑ n ∈ range N, (1 + (stretch ev (n + 1) : ℝ) - stretch ev n) /
      ((stretch ev n : ℝ) * stretch ev (n + 1)) ≤ 1 - 2 / (stretch ev N : ℝ) := by
    intro N
    induction N with
    | zero => simp [stretch_zero]
    | succ N ih =>
      rw [sum_range_succ]
      linarith [eventShares_false_le ev N]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  simp_rw [terminalShare_eventShares]
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => hnn n, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ((hpart N).trans ?_)
  have := h0 N
  have : 0 ≤ 2 / (stretch ev N : ℝ) := by positivity
  linarith

/-- **Every root-choice law of the family survives**: from every rule the root-choice law of the
hardness profile on the pass/stop chain finishes with probability below one, at every event
sequence. -/
theorem extinctionVector_eventShares_lt_one (ev : ℕ → Bool) (n : ℕ) :
    passStop.extinctionVector (eventShares ev) n < 1 := by
  have hsp := isShareProfile_eventShares ev
  have hlt : ∀ j, passStop.terminalShare (eventShares ev) (n + j) < 1 := by
    intro j
    rw [terminalShare_eventShares, ENNReal.ofReal_lt_one]
    have h0 := two_le_stretch_real ev (n + j)
    have h0' := two_le_stretch_real ev (n + j + 1)
    rw [div_lt_one (by positivity)]
    nlinarith
  refine lt_of_le_of_ne (extinctionVector_le_one hsp.rootChoiceLaw n) fun h1 => ?_
  have htop := (chain_extinctionVector_eq_one_iff (fun _ b => Bool.toNat_le b)
    hsp.isClosedShareProfile hlt).mp h1
  refine ENNReal.one_ne_top (top_le_iff.mp ?_)
  rw [← htop]
  exact (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective n) _).trans
    (tsum_terminalShare_eventShares_le_one ev)

/-- **The root-choice law of the hardness profile on the pass/stop chain does not finish**, at every
event sequence. -/
theorem not_isFinishing_eventShares (ev : ℕ → Bool) :
    ¬ passStop.IsFinishing (eventShares ev) := fun h =>
  (extinctionVector_eventShares_lt_one ev 0).ne (congrFun h 0)

end EventChainWitness

end CountableSkeleton

end PricedGrammars
