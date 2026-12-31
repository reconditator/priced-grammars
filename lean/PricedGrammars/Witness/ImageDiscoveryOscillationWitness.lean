/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.KarlinOccupancy
public import PricedGrammars.Classical.Probability.LawExponent
public import PricedGrammars.Sweep.StageClock
public import PricedGrammars.Witness.DiscoveryRatioJumpWitness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Set.Finite.List
import PricedGrammars.Classical.Probability.DiscoveryCeiling
import PricedGrammars.Classical.Probability.DiscoveryDraws
import PricedGrammars.Classical.Probability.DiscoveryEndpoint
import PricedGrammars.Classical.Probability.DiscoveryLowerExponent
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.StructureChange.ImageDiscovery

/-!
# Witness: at unbounded fibres the image of a priced law need not have a discovery limit

On the one-rule skeleton `A → a⟨A⟩ | b⟨A⟩ | e` (`SlopeGapWitness.skeleton`) at the unit charge and
shares `(9/8, 9/8, 3/4)` the pricing outputs `(1/4, 1/4, 1/2)`: the `2^n` derivations with `n`
stays have probability `4^{−n}/2` each and the discovery exponent is `1/2`. The map
`sparseImage` keeps a derivation whose number of stays is a factorial and sends every other
derivation to the one without stays. Between two factorials no image is added, so the number of
distinct images among independent draws stalls there and catches up at the next factorial: almost
surely `liminf_N ln U^φ(N)/ln N = 0` and `limsup_N ln U^φ(N)/ln N = 1/2`.

## Main definitions

* `PricedGrammars.ImageOscillation.sparseImage` — the map: a derivation with a factorial number of
  stays is kept, every other one is sent to the derivation without stays.

## Main results

* `PricedGrammars.ImageOscillation.lintegral_distinctCount_sparseImage_le` — between the
  factorials `k!` and `(k+1)!`: at `2^{(k+1)!}` draws at most `2^{k!+1} + 1` distinct images are
  expected.
* `PricedGrammars.ImageOscillation.ae_liminf_limsup_sparseImage` — almost surely
  `liminf_N ln U^φ(N)/ln N = 0` and `limsup_N ln U^φ(N)/ln N = 1/2`.
* `PricedGrammars.ImageOscillation.image_oscillation_witness` — at every such pricing the
  image exponent is `1/2`, the discovery exponent; the almost-sure lower and upper exponents are
  `0` and `1/2`; and `ln ν^φ(x)/ln x` has lower limit `0` and upper limit `1/2`.

## Modeling decisions

* **The skeleton and the pricing** are those of `PricedGrammars.DiscoveryRatioJump`; the derivations
  are enumerated by its words over the two stays.
* **The number of stays** is read through the number of nodes, which is one more
  (`nodeCount_word`).
* **The image type is the type of derivations**, so the image law is a law on a countable set with
  measurable points; the derivation without stays collects the mass of what is not kept.

## Scope

One skeleton at one charge and one share vector, and one map. It shows that the limits of
`PricedGrammars.ImageDiscovery.discovery_limits_map`, proved there at bounded fibres, can fail at
unbounded fibres; which maps with unbounded fibres have a limit is not described.

## Tags

witness, image law, discovery exponent, distinct count, unbounded fibres
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace ImageOscillation

open Skeleton SlopeGapWitness DiscoveryRatioJump DerivationLaw ProbabilityTheory

/-- **The number of nodes of the derivation spelled by a word** is one more than its number of
stays. -/
theorem nodeCount_word (l : List (Fin 2)) : nodeCount (word l) = l.length + 1 := by
  induction l with
  | nil =>
    rw [word]
    exact skeleton.nodeCount_node_of_forall_mult_eq_zero _ _ fun T => exit_mem (by simp) T
  | cons a l ih =>
    have ha : (a.castSucc : Fin 3).val ≤ 1 := by simp; omega
    rw [word, nodeCount_node_sum, List.length_cons]
    simp only [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, if_pos ha,
      Fintype.card_unit, one_smul]
    ring

/-- **The sparse image**: a derivation whose number of stays is a factorial (its number of nodes
one more than a factorial) is kept, and every other derivation is sent to the one without
stays. -/
def sparseImage (τ : skeleton.Derivation ()) : skeleton.Derivation () := by
  classical exact if ∃ k : ℕ, nodeCount τ = k.factorial + 1 then τ else word []

/-- A derivation with a factorial number of stays is kept. -/
theorem sparseImage_of_factorial {τ : skeleton.Derivation ()}
    (h : ∃ k : ℕ, nodeCount τ = k.factorial + 1) : sparseImage τ = τ := if_pos h

/-- Every other derivation is sent to the one without stays. -/
theorem sparseImage_of_not_factorial {τ : skeleton.Derivation ()}
    (h : ¬ ∃ k : ℕ, nodeCount τ = k.factorial + 1) : sparseImage τ = word [] := if_neg h

/-- A word with a factorial number of stays spells an image whose only preimage is that word. -/
theorem preimage_sparseImage_of_factorial {l : List (Fin 2)} {k : ℕ} (hl : l.length = k.factorial) :
    sparseImage ⁻¹' {word l} = {word l} := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases hτ : ∃ k : ℕ, nodeCount τ = k.factorial + 1
    · rwa [sparseImage_of_factorial hτ] at h
    · rw [sparseImage_of_not_factorial hτ] at h
      have := word_injective h
      rw [← this, List.length_nil] at hl
      exact absurd hl.symm k.factorial_ne_zero
  · rintro rfl
    exact sparseImage_of_factorial ⟨k, by rw [nodeCount_word, hl]⟩

/-- A nonempty word whose number of stays is not a factorial spells no image. -/
theorem preimage_sparseImage_of_not_factorial {l : List (Fin 2)} (h0 : l ≠ [])
    (hl : ¬ ∃ k : ℕ, l.length = k.factorial) : sparseImage ⁻¹' {word l} = ∅ := by
  ext τ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  by_cases hτ : ∃ k : ℕ, nodeCount τ = k.factorial + 1
  · rw [sparseImage_of_factorial hτ] at h
    subst h
    obtain ⟨k, hk⟩ := hτ
    rw [nodeCount_word] at hk
    exact hl ⟨k, by omega⟩
  · rw [sparseImage_of_not_factorial hτ] at h
    exact h0 (word_injective h).symm

/-- A series over the words of a function of their length counts each length `n` `2^n` times. -/
theorem tsum_word_length (h : ℕ → ℝ≥0∞) :
    ∑' l : List (Fin 2), h l.length = ∑' n, (2 : ℝ≥0∞) ^ n * h n := by
  rw [← (List.equivSigmaTuple (α := Fin 2)).symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  simp [List.equivSigmaTuple, tsum_fintype]

section Law

variable {Q : skeleton.ProdFun} (hQ : ∀ p : Fin 3, Q () p = if p.val ≤ 1 then 1 / 4 else 1 / 2)
  (hQp : skeleton.IsProperLaw Q)

include hQ in
/-- The derivation spelled by a word of `n` stays has probability `4^{−n}/2`. Here the law has the
drawn rows `(1/4, 1/4, 1/2)`. -/
theorem derivationMeasure_word (l : List (Fin 2)) :
    skeleton.derivationMeasure Q hQp () {word l} =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ l.length * (1 / 2)) := by
  rw [RootConditioning.derivationMeasure_singleton skeleton hQp
    (Skeleton.isSubcriticalLaw_of_isDrawnRows (isDrawnRows_of_rows hQ)), prob_word hQ]

include hQ in
/-- An image with a factorial number of stays keeps its mass. Here the law has the drawn rows
`(1/4, 1/4, 1/2)`. -/
theorem map_sparseImage_of_factorial {l : List (Fin 2)} {k : ℕ} (hl : l.length = k.factorial) :
    (skeleton.derivationMeasure Q hQp ()).map sparseImage {word l} =
      ENNReal.ofReal ((1 / 4 : ℝ) ^ l.length * (1 / 2)) := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    preimage_sparseImage_of_factorial hl, derivationMeasure_word hQ]

/-- A nonempty word whose number of stays is not a factorial has image mass zero. Here the rows are
proper. -/
theorem map_sparseImage_of_not_factorial {l : List (Fin 2)} (h0 : l ≠ [])
    (hl : ¬ ∃ k : ℕ, l.length = k.factorial) :
    (skeleton.derivationMeasure Q hQp ()).map sparseImage {word l} = 0 := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    preimage_sparseImage_of_not_factorial h0 hl, measure_empty]

include hQ in
/-- **The mean distinct count between two factorials**: at `2^{(k+1)!}` draws from the image law at
most `2^{k!+1} + 1` distinct images are expected. Here the law has the drawn rows `(1/4, 1/4, 1/2)`.
-/
theorem lintegral_distinctCount_sparseImage_le (k : ℕ) :
    ∫⁻ ω, (Occupancy.distinctCount ω : ℝ≥0∞) ∂(Measure.pi fun _ : Fin (2 ^ (k + 1).factorial) =>
        (skeleton.derivationMeasure Q hQp ()).map sparseImage) ≤
      (2 ^ (k.factorial + 1) + 1 : ℝ≥0∞) := by
  have hD := isDrawnRows_of_rows hQ
  have := ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hD hQp () sparseImage
  set P := (skeleton.derivationMeasure Q hQp ()).map sparseImage
  set M := (k + 1).factorial
  have h0 := lintegral_ncard_range_le_tsum_min (fun _ : Fin (2 ^ M) => P)
  change ∫⁻ ω, ((Set.range ω).ncard : ℝ≥0∞) ∂_ ≤ _
  refine h0.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [← (Equiv.ofBijective word ⟨word_injective, word_surjective⟩).tsum_eq]
  change ∑' l, min 1 ((2 : ℝ≥0∞) ^ M * P {word l}) ≤ _
  classical
  set a : ℕ → ℝ≥0∞ := fun n => if n ≤ k.factorial then 1 else 0
  set b : ℕ → ℝ≥0∞ := fun n => if M ≤ n then 2 ^ M * ENNReal.ofReal ((1 / 4 : ℝ) ^ n * (1 / 2))
    else 0
  have hterm : ∀ l : List (Fin 2), min 1 ((2 : ℝ≥0∞) ^ M * P {word l}) ≤
      a l.length + b l.length := by
    intro l
    by_cases hle : l.length ≤ k.factorial
    · refine (min_le_left _ _).trans ?_
      simp only [a, if_pos hle]
      exact le_self_add
    · have hne : l ≠ [] := fun h => hle (by simp [h])
      by_cases hl : ∃ j : ℕ, l.length = j.factorial
      · obtain ⟨j, hj⟩ := hl
        have hkj : k + 1 ≤ j := by
          by_contra hlt
          exact hle (hj ▸ Nat.factorial_le (by omega))
        have hM : M ≤ l.length := hj ▸ Nat.factorial_le hkj
        rw [map_sparseImage_of_factorial hQ hQp hj]
        refine (min_le_right _ _).trans ?_
        simp only [b, if_pos hM]
        exact le_add_self
      · rw [map_sparseImage_of_not_factorial hQp hne hl]
        simp
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_add, tsum_word_length a, tsum_word_length b]
  refine add_le_add ?_ ?_
  · rw [tsum_eq_sum (s := Finset.range (k.factorial + 1)) (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      simp only [a, if_neg (show ¬ n ≤ k.factorial by omega), mul_zero])]
    calc ∑ n ∈ Finset.range (k.factorial + 1), (2 : ℝ≥0∞) ^ n * a n
        ≤ ∑ n ∈ Finset.range (k.factorial + 1), (2 : ℝ≥0∞) ^ n :=
          Finset.sum_le_sum fun n _ => by
            simp only [a]; split_ifs <;> simp
      _ = ((∑ n ∈ Finset.range (k.factorial + 1), 2 ^ n : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ ((2 ^ (k.factorial + 1) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (Nat.geomSum_lt le_rfl fun n hn => Finset.mem_range.1 hn).le
      _ = _ := by push_cast; rfl
  · have hsplit : ∑' n, (2 : ℝ≥0∞) ^ n * b n =
        ∑ n ∈ Finset.range M, (2 : ℝ≥0∞) ^ n * b n + ∑' i, (2 : ℝ≥0∞) ^ (i + M) * b (i + M) :=
      (ENNReal.summable.sum_add_tsum_nat_add' (f := fun n => (2 : ℝ≥0∞) ^ n * b n)).symm
    rw [hsplit, Finset.sum_eq_zero (fun n hn => by
      simp only [b, if_neg (not_le.2 (Finset.mem_range.1 hn)), mul_zero]), zero_add]
    have he : ∀ i, (2 : ℝ≥0∞) ^ (i + M) * b (i + M) = ENNReal.ofReal (1 / 2 / 2 ^ i) := by
      intro i
      simp only [b, if_pos (Nat.le_add_left M i)]
      rw [← mul_assoc, ← pow_add, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_pow, pow_add, pow_add, pow_add, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow,
        mul_pow]
      field_simp
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (summable_geometric_two' 1),
      tsum_geometric_two']
    simp

include hQ in
/-- **At a factorial level the whole level is counted**: at the horizon `2·4^{k!}` the image
counting function is at least `2^{k!}`. Here the law has the drawn rows `(1/4, 1/4, 1/2)`. -/
theorem two_pow_le_nu_sparseImage {k : ℕ} {x : ℝ} (hx : 2 * (4 : ℝ) ^ k.factorial ≤ x) :
    2 ^ k.factorial ≤ Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x := by
  have hD := isDrawnRows_of_rows hQ
  have := ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hD hQp () sparseImage
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hfin := Occupancy.finite_heavySet (Occupancy.summable_atomMass
    ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) hx0
  rw [← ncard_length_eq, ← Set.ncard_image_of_injective _ word_injective, Occupancy.nu]
  refine Set.ncard_le_ncard ?_ hfin
  rintro _ ⟨l, hl, rfl⟩
  rw [Occupancy.mem_heavySet_iff, Occupancy.atomMass, map_sparseImage_of_factorial hQ hQp hl,
    ENNReal.toReal_ofReal (by positivity), (hl : l.length = _), one_div_pow]
  rw [show 1 / (4 : ℝ) ^ k.factorial * (1 / 2) = 1 / (2 * 4 ^ k.factorial) by field_simp]
  exact one_div_le_one_div_of_le (by positivity) hx

include hQ in
/-- **The images counted at a horizon** are spelled by words of at most `m` stays, when every
factorial `n` with `2·4^n ≤ x` is at most `m`: the count is at most `2^{m+1}`. Here the law has the
drawn rows `(1/4, 1/4, 1/2)` and `x > 0`. -/
theorem nu_sparseImage_le {m : ℕ} {x : ℝ} (hx : 0 < x)
    (hm : ∀ j : ℕ, 2 * (4 : ℝ) ^ j.factorial ≤ x → j.factorial ≤ m) :
    Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x ≤ 2 ^ (m + 1) := by
  have hsub : Occupancy.heavySet (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x ⊆
      word '' {l : List (Fin 2) | l.length ≤ m} := by
    intro τ hτ
    obtain ⟨l, rfl⟩ := word_surjective τ
    refine ⟨l, ?_, rfl⟩
    rw [Occupancy.mem_heavySet_iff, Occupancy.atomMass] at hτ
    rcases eq_or_ne l [] with rfl | h0
    · simp
    by_cases hl : ∃ j : ℕ, l.length = j.factorial
    · obtain ⟨j, hj⟩ := hl
      rw [map_sparseImage_of_factorial hQ hQp hj, ENNReal.toReal_ofReal (by positivity),
        one_div_pow, show 1 / (4 : ℝ) ^ l.length * (1 / 2) = 1 / (2 * 4 ^ l.length) by field_simp]
        at hτ
      have := (one_div_le_one_div hx (by positivity)).1 hτ
      change l.length ≤ m
      rw [hj] at this ⊢
      exact hm j this
    · rw [map_sparseImage_of_not_factorial hQp h0 hl, ENNReal.toReal_zero] at hτ
      exact absurd hτ (not_le.2 (by positivity))
  refine (Set.ncard_le_ncard hsub ((List.finite_length_le _ _).image _)).trans ?_
  rw [Set.ncard_image_of_injective _ word_injective]
  have := ncard_length_le m
  omega

include hQ in
/-- **The upper counting bound**: at every horizon `x ≥ 2` the image counting function is at most
`2√x`. Here the law has the drawn rows `(1/4, 1/4, 1/2)`. -/
theorem nu_sparseImage_le_sqrt {x : ℝ} (hx : 2 ≤ x) :
    (Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x : ℝ) ≤ 2 * √x := by
  obtain ⟨m, hlo, hhi⟩ := exists_nat_pow_near (show 1 ≤ x / 2 by linarith)
    (show (1 : ℝ) < 4 by norm_num)
  have h := nu_sparseImage_le hQ hQp (m := m) (show 0 < x by linarith) fun j hj => by
    by_contra hlt
    have : (4 : ℝ) ^ (m + 1) ≤ 4 ^ j.factorial := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h2 : (2 : ℝ) ^ m ≤ √x := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    linarith
  calc _ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast h
    _ = 2 * 2 ^ m := by push_cast; ring
    _ ≤ 2 * √x := by linarith

/-- The horizons `2^{(k+1)!}` between two factorial levels tend to infinity. -/
theorem tendsto_two_pow_factorial_succ :
    Tendsto (fun k : ℕ => 2 ^ (k + 1).factorial) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h1 : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  have h2 := Nat.lt_two_pow_self (n := (k + 1).factorial)
  simp only [id]
  omega

/-- The factorial levels `2·4^{k!}` tend to infinity. -/
theorem tendsto_two_mul_four_pow_factorial :
    Tendsto (fun k : ℕ => 2 * 4 ^ k.factorial) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h1 : k ≤ k.factorial := Nat.self_le_factorial _
  have h2 := Nat.lt_pow_self (show 1 < 4 by norm_num) (n := k.factorial)
  simp only [id]
  omega

include hQ in
/-- **Discovery of images oscillates**: drawing independently from the image law, almost surely
`liminf_N ln U^φ(N)/ln N = 0` and `limsup_N ln U^φ(N)/ln N = 1/2`. Here the law has the drawn rows
`(1/4, 1/4, 1/2)`. -/
theorem ae_liminf_limsup_sparseImage :
    ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (skeleton.derivationMeasure Q hQp ()).map sparseImage),
      liminf (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop = 0 ∧
      limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop =
        1 / 2 := by
  have hD := isDrawnRows_of_rows hQ
  have := ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hD hQp () sparseImage
  have hle := ImageDiscovery.lawExponent_map_le_discoveryExponent hD hQp () sparseImage
  rw [discoveryExponent_eq hQ] at hle
  have hup := ImageDiscovery.ae_limsup_log_distinctCountUpto_map_le hD hQp () sparseImage
  set P := (skeleton.derivationMeasure Q hQp ()).map sparseImage with hP
  have hexp := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
  have hc : (0 : ℝ) < (1 - Real.exp (-1)) / 2 := by linarith
  have hfreq : ∃ᶠ N : ℕ in atTop, (1 - Real.exp (-1)) / 2 * (N : ℝ) ^ (1 / 2 : ℝ) ≤
      ∫ ω, Occupancy.distinctCountUpto N ω ∂(Measure.infinitePi fun _ => P) := by
    refine tendsto_two_mul_four_pow_factorial.frequently
      (Eventually.frequently (Eventually.of_forall fun k => ?_))
    set N := 2 * 4 ^ k.factorial
    rw [Occupancy.integral_distinctCountUpto]
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hcast : (N : ℝ) = 2 * 4 ^ k.factorial := by simp only [N]; push_cast; rfl
    have hmean : (1 - Real.exp (-1)) * (Occupancy.nu (Occupancy.atomMass P) (N : ℝ) : ℝ) ≤
        ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ) ∂(Measure.pi fun _ : Fin N => P) := by
      have h := Occupancy.mul_nu_le_lintegral_distinctCount P hN1
      rw [Occupancy.lintegral_distinctCount_eq_ofReal, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by linarith)] at h
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => Nat.cast_nonneg _)).1 h
    have hcount : (2 : ℝ) ^ k.factorial ≤ Occupancy.nu (Occupancy.atomMass P) (N : ℝ) := by
      exact_mod_cast two_pow_le_nu_sparseImage hQ hQp (k := k) (x := N) hcast.ge
    have hsq : (N : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * 2 ^ k.factorial := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity), hcast, mul_pow, ← pow_mul,
        mul_comm k.factorial 2, pow_mul]
      norm_num
    calc (1 - Real.exp (-1)) / 2 * (N : ℝ) ^ (1 / 2 : ℝ)
        ≤ (1 - Real.exp (-1)) / 2 * (2 * 2 ^ k.factorial) :=
          mul_le_mul_of_nonneg_left hsq hc.le
      _ = (1 - Real.exp (-1)) * 2 ^ k.factorial := by ring
      _ ≤ (1 - Real.exp (-1)) * (Occupancy.nu (Occupancy.atomMass P) (N : ℝ) : ℝ) :=
          mul_le_mul_of_nonneg_left hcount (by linarith)
      _ ≤ _ := hmean
  have hlow := Occupancy.ae_le_limsup_log_div_log
    (X := fun N => Occupancy.distinctCountUpto (T := skeleton.Derivation ()) N)
    (fun N => Occupancy.memLp_distinctCountUpto (fun _ => P) N)
    (fun N => Occupancy.variance_distinctCountUpto_le (fun _ => P) N)
    Occupancy.distinctCountUpto_nonneg
    Occupancy.distinctCountUpto_le hc (by norm_num : (0 : ℝ) < 1 / 2) hfreq
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin N => P) ≤ (N : ℝ) ^ (0 + ε) := by
    intro ε hε
    refine tendsto_two_pow_factorial_succ.frequently
      ((eventually_ge_atTop (max 1 ⌈3 / ε⌉₊)).mono fun k hk => ?_).frequently
    have hk1 : 1 ≤ k := le_of_max_le_left hk
    have hm1 : 1 ≤ k.factorial := Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
    have hbound := lintegral_distinctCount_sparseImage_le hQ hQp k
    rw [Occupancy.lintegral_distinctCount_eq_ofReal] at hbound
    have hreal : ∫ x, ((Occupancy.distinctCount x : ℕ) : ℝ)
        ∂(Measure.pi fun _ : Fin (2 ^ (k + 1).factorial) => P) ≤ 2 ^ (k.factorial + 1) + 1 := by
      have : (2 ^ (k.factorial + 1) + 1 : ℝ≥0∞) =
          ENNReal.ofReal (2 ^ (k.factorial + 1) + 1) := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_pow zero_le_two]
        norm_num
      rw [this] at hbound
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
    refine hreal.trans ?_
    have hpow : (2 : ℝ) ^ (k.factorial + 1) + 1 ≤ 2 ^ (3 * k.factorial) := by
      have h1 : (1 : ℝ) ≤ 2 ^ (k.factorial + 1) := one_le_pow₀ one_le_two
      calc (2 : ℝ) ^ (k.factorial + 1) + 1 ≤ 2 ^ (k.factorial + 2) := by
            rw [pow_succ 2 (k.factorial + 1)]; linarith
        _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)
    refine hpow.trans ?_
    have hk3 : 3 ≤ ε * ((k : ℝ) + 1) := by
      have h1 : 3 / ε ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hk)
      rw [div_le_iff₀ hε] at h1; nlinarith
    rw [zero_add, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (k + 1).factorial,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [Nat.factorial_succ]
    push_cast
    have : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
    nlinarith
  have hlim := Occupancy.ae_liminf_log_distinctCountUpto_le P le_rfl hsmall
  filter_upwards [hup, hlow, hlim] with ω h1 h2 h3
  exact ⟨le_antisymm h3 (Occupancy.zero_le_liminf_log_distinctCountUpto ω),
    le_antisymm (h1.trans hle) h2⟩

include hQ in
/-- **The image exponent is `1/2`**, the value of the discovery exponent
(`image_oscillation_witness`), under the drawn rows `(1/4, 1/4, 1/2)`. -/
theorem lawExponent_sparseImage :
    Occupancy.lawExponent ((skeleton.derivationMeasure Q hQp ()).map sparseImage) = 1 / 2 := by
  have hD := isDrawnRows_of_rows hQ
  have := ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hD hQp () sparseImage
  refine le_antisymm ?_ ?_
  · rw [← discoveryExponent_eq hQ]
    exact ImageDiscovery.lawExponent_map_le_discoveryExponent hD hQp () sparseImage
  · obtain ⟨ω, h1, h2⟩ := ((ImageDiscovery.ae_limsup_log_distinctCountUpto_map_le hD hQp ()
      sparseImage).and (ae_liminf_limsup_sparseImage hQ hQp)).exists
    exact h2.2.symm.le.trans h1

include hQ in
/-- **The counting function of the images has no exponent**: the lower limit of `ln ν^φ(x)/ln x` is
`0`, below the image exponent, and its upper limit is `1/2`. Here the law has the drawn rows
`(1/4, 1/4, 1/2)`. -/
theorem liminf_limsup_log_nu_sparseImage :
    liminf (fun x : ℝ => Real.log (Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x) / Real.log x) atTop = 0 ∧
    limsup (fun x : ℝ => Real.log (Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x) / Real.log x) atTop = 1 / 2 := by
  set ν : ℝ → ℕ := fun x => Occupancy.nu (Occupancy.atomMass
      ((skeleton.derivationMeasure Q hQp ()).map sparseImage)) x
  change liminf (fun x : ℝ => Real.log (ν x) / Real.log x) atTop = 0 ∧
    limsup (fun x : ℝ => Real.log (ν x) / Real.log x) atTop = 1 / 2
  have hl2 := Real.log_pos one_lt_two
  have hge : ∀ᶠ x : ℝ in atTop, 0 ≤ Real.log (ν x) / Real.log x := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    refine div_nonneg ?_ (Real.log_pos hx).le
    rcases Nat.eq_zero_or_pos (ν x) with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  have hle : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, Real.log (ν x) / Real.log x ≤ 1 / 2 + ε := by
    intro ε hε
    have ht : Tendsto (fun x : ℝ => Real.log 2 / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    filter_upwards [ht.eventually (ge_mem_nhds hε), eventually_ge_atTop 2] with x hs hx
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    rw [div_le_iff₀ hlog] at hs ⊢
    rcases Nat.eq_zero_or_pos (ν x) with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 := Real.log_le_log (by exact_mod_cast h) (nu_sparseImage_le_sqrt hQ hQp hx)
      rw [Real.log_mul two_ne_zero (Real.sqrt_pos.2 (by linarith)).ne',
        Real.log_sqrt (by linarith)] at h1
      change Real.log (ν x) ≤ _ at h1
      linarith
  have hbge : IsBoundedUnder (· ≥ ·) atTop (fun x : ℝ => Real.log (ν x) / Real.log x) :=
    isBoundedUnder_of_eventually_ge hge
  have hble : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => Real.log (ν x) / Real.log x) :=
    isBoundedUnder_of_eventually_le (hle 1 one_pos)
  constructor
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => liminf_le_of_frequently_le ?_ hbge)
      (le_liminf_of_le hble.isCoboundedUnder_ge hge)
    have htend : Tendsto (fun k : ℕ => ((2 ^ (k + 1).factorial : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_two_pow_factorial_succ
    refine htend.frequently ((eventually_ge_atTop (max 1 ⌈2 / ε⌉₊)).mono fun k hk =>
      ?_).frequently
    have hk1 : 1 ≤ k := le_of_max_le_left hk
    have hm1 : (1 : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero
    set x : ℝ := ((2 ^ (k + 1).factorial : ℕ) : ℝ)
    have hxe : x = 2 ^ (k + 1).factorial := by simp only [x]; push_cast; rfl
    have hx0 : 0 < x := by rw [hxe]; positivity
    have hN : ν x ≤ 2 ^ (k.factorial + 1) := by
      refine nu_sparseImage_le hQ hQp hx0 fun j hj => Nat.factorial_le ?_
      by_contra hlt
      have h1 : (k + 1).factorial ≤ j.factorial := Nat.factorial_le (by omega)
      have h2 : (2 : ℝ) ^ (k + 1).factorial ≤ 4 ^ j.factorial :=
        (pow_le_pow_right₀ one_le_two h1).trans (pow_le_pow_left₀ zero_le_two (by norm_num) _)
      rw [hxe] at hj
      have : (0 : ℝ) < 2 ^ (k + 1).factorial := by positivity
      linarith
    have hlogx : Real.log x = (((k : ℝ) + 1) * k.factorial) * Real.log 2 := by
      rw [hxe, Real.log_pow, Nat.factorial_succ]; push_cast; ring
    have hlogN : Real.log (ν x) ≤ (2 * (k.factorial : ℝ)) * Real.log 2 := by
      rcases Nat.eq_zero_or_pos (ν x) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; positivity
      · calc Real.log (ν x) ≤ Real.log ((2 : ℝ) ^ (k.factorial + 1)) :=
              Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hN)
          _ = ((k.factorial : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl2.le
    have hkε : 2 ≤ ε * ((k : ℝ) + 1) := by
      have h1 : 2 / ε ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hk)
      rw [div_le_iff₀ hε] at h1; nlinarith
    rw [zero_add, hlogx, div_le_iff₀ (by positivity)]
    refine hlogN.trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkε (by linarith)) hl2.le
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε =>
      limsup_le_of_le hbge.isCoboundedUnder_le (hle ε hε)) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    refine le_limsup_of_frequently_le ?_ hble
    have htend : Tendsto (fun k : ℕ => ((2 * 4 ^ k.factorial : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_two_mul_four_pow_factorial
    refine htend.frequently ((eventually_ge_atTop ⌈1 / ε⌉₊).mono fun k hk => ?_).frequently
    set x : ℝ := ((2 * 4 ^ k.factorial : ℕ) : ℝ)
    have hxe : x = 2 * 4 ^ k.factorial := by simp only [x]; push_cast; rfl
    have hN : (2 : ℝ) ^ k.factorial ≤ ν x := by
      exact_mod_cast two_pow_le_nu_sparseImage hQ hQp (k := k) hxe.ge
    have hlogN : (k.factorial : ℝ) * Real.log 2 ≤ Real.log (ν x) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hN
    have hlogx : Real.log x = (1 + 2 * (k.factorial : ℝ)) * Real.log 2 := by
      rw [hxe, Real.log_mul two_ne_zero (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have hkε : 1 ≤ ε * (k.factorial : ℝ) := by
      have h1 : 1 / ε ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
      have h2 : (k : ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
      rw [div_le_iff₀ hε] at h1; nlinarith
    have hm0 : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
    rw [hlogx, le_div_iff₀ (by positivity)]
    refine le_trans ?_ hlogN
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hl2.le

end Law

/-- **At unbounded fibres the discovery limit of the images can fail.** On
`A → a⟨A⟩ | b⟨A⟩ | e` at the unit charge and shares `(9/8, 9/8, 3/4)` (outputs `(1/4, 1/4, 1/2)`)
such a priced grammar exists, and at every such priced grammar, for the map `sparseImage`: the
image exponent and the discovery exponent are `1/2`; `ln ν^φ(x)/ln x` has lower limit `0` and
upper limit `1/2`; and almost surely along independent draws from the image law
`liminf_N ln U^φ(N)/ln N = 0` and `limsup_N ln U^φ(N)/ln N = 1/2`. -/
theorem image_oscillation_witness :
    (∃ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge ∧ P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) ∧
    ∀ P : skeleton.PricedGrammar,
      P.charge = skeleton.unitCharge →
      (P.shares = fun _ p => if p.val ≤ 1 then 9 / 8 else 3 / 4) →
      P.discoveryExponent () = 1 / 2 ∧
      Occupancy.lawExponent ((P.derivationMeasure ()).map sparseImage) = 1 / 2 ∧
      liminf (fun x : ℝ => Real.log (StageClock.lawCountingFunction
        ((P.derivationMeasure ()).map sparseImage) x) / Real.log x) atTop = 0 ∧
      limsup (fun x : ℝ => Real.log (StageClock.lawCountingFunction
        ((P.derivationMeasure ()).map sparseImage) x) / Real.log x) atTop = 1 / 2 ∧
      IsProbabilityMeasure ((P.derivationMeasure ()).map sparseImage) ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => (P.derivationMeasure ()).map sparseImage),
        liminf (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop = 0 ∧
        limsup (fun N : ℕ => Real.log (Occupancy.distinctCountUpto N ω) / Real.log N) atTop =
          1 / 2 := by
  refine ⟨exists_pricedGrammar, fun P hc hs => ?_⟩
  have hQ : ∀ p : Fin 3, P.output () p = if p.val ≤ 1 then 1 / 4 else 1 / 2 := output_eq P hc hs
  have hD : Skeleton.IsDrawnRows skeleton P.output := Or.inl ⟨P, rfl⟩
  have hν := liminf_limsup_log_nu_sparseImage hQ P.output_isProperLaw
  rw [P.derivationMeasure_eq]
  exact ⟨discoveryExponent_eq hQ, lawExponent_sparseImage hQ P.output_isProperLaw, hν.1,
    hν.2, ImageDiscovery.isProbabilityMeasure_map_derivationMeasure hD _ () _,
    ae_liminf_limsup_sparseImage hQ P.output_isProperLaw⟩

end ImageOscillation

end PricedGrammars
