/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.OneCounterRates
public import PricedGrammars.Countable.TreeSystem
import PricedGrammars.Classical.NonnegKernel.FirstEntranceRadius
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov
import PricedGrammars.Classical.NonnegKernel.GlobalRateIrreducible
import PricedGrammars.Classical.NonnegKernel.KilledKernelPotential
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Countable.ExpectedSizeCoreRuleSet
import PricedGrammars.Countable.HubFloorRates
import PricedGrammars.Countable.LocalSurvival
import PricedGrammars.Countable.OneCounterFinishing
import PricedGrammars.Countable.OneCounterLinear

/-!
# Linear one-counter laws at one rule per level: finite expected size

On a linear one-counter pattern (every production has at most one reference) with one rule per
level, at a law-homogeneous law, a derivation is a single line: the walk of the interior step
measure above the boundary, with finitely many productions of its own at every rule below. This
module reads finite expected size in the pattern's own numbers: on a productive pattern at a
strictly positive law with an irreducible mean matrix the expected size is finite at every rule iff
an interior production is terminal or the interior drift `mp′(1)` is negative. Together with the
finishing criterion `OneCounterPattern.isFinishing_oneCounter_of_linear`, both finishing and finite
expected size are read off the interior row at one rule per level.

## Main results

* `OneCounterPattern.expectedSize_eq_top_of_linear` — linear, law-homogeneous, no interior
  terminal production and `mp′(1) ≥ 0`: the expected size is infinite at every interior rule (no
  productivity, positivity or irreducibility needed).
* `OneCounterPattern.hasFiniteExpectedSize_oneCounter_of_linear` — on a productive linear pattern
  with one rule per level, at a strictly positive law-homogeneous law with an irreducible mean
  matrix: an interior terminal production or `mp′(1) < 0` gives finite expected size at every rule.
* `OneCounterPattern.hasFiniteExpectedSize_oneCounter_iff_of_linear` — the criterion: under those
  hypotheses, finite expected size iff an interior terminal production or `mp′(1) < 0`.
* `OneCounterPattern.finishing_and_expectedSize_oneCounter_of_linear` — the two criteria together
  (under the same hypotheses, with `ρ_loc ≤ 1`): finishing iff an interior terminal production or
  `mp′(1) ≤ 0`; finite expected size iff an interior terminal production or `mp′(1) < 0`.

## Modeling decisions

* **Linear** is `CountableSkeleton.RefsBoundedBy 1` on the whole skeleton, boundary included.
* The expected size is `CountableSkeleton.expectedSize`, the potential of the constant one under
  the mean matrix; for a linear law it is the expected length of the line.
* The proof reads the expected size at the boundary rules through the first-entrance kernel of the
  boundary
  (`CountableSkeleton.expectedSize_ne_top_iff_potential_firstEntranceKernel_of_isIrreducible`):
  the excursions above the boundary are the half-line walk of the interior step measure, finite in
  expected length by `NonnegKernel.potential_halfLineKernel_one_ne_top`, and the boundary system is
  a finite substochastic kernel that leaks, by productivity, at a rule reached from every boundary
  rule (`NonnegKernel.potential_one_ne_top_of_reach_leak`).

## Scope

* One rule per level only; several rules per level are not treated.
* No decision procedure and no value of the expected size are given: the criterion is stated, not
  computed (no closed form of the expected size is proved).
* Productivity and strict positivity cannot be dropped from the finite-size direction:
  `OneCounterPattern.OneCounterSizeWitness.productive_needed_size_witness` and
  `OneCounterPattern.OneCounterSizeWitness.positive_needed_size_witness`. Irreducibility of the mean
  matrix is used by the proof and is not shown to be needed.

## Tags

one-counter pattern, linear, probabilistic one-counter automaton, expected size, drift
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

open NonnegKernel

namespace PricedGrammars

universe u

namespace OneCounterPattern

open CountableSkeleton

variable {O : OneCounterPattern.{u} Unit} {Q : (oneCounter O).ProperLaw}

/-- On a linear pattern with one rule per level every interior production has at most one reference.
-/
theorem degree_interiorMult_le_one (hlin : (oneCounter O).RefsBoundedBy 1)
    (p : O.InteriorProduction ()) : (O.interiorMult () p).degree ≤ 1 := by
  have h1 := hlin (O.nBd, ()) (O.interiorProd le_rfl p)
  have h2 := O.sum_interiorMultAt le_rfl p (fun _ => 1)
  simp only [mul_one] at h2
  rw [refCount, mult_interiorProd, Finsupp.degree_apply] at h1
  rw [Finsupp.degree_apply]
  have h3 : ((∑ y ∈ (O.interiorMult () p).support, O.interiorMult () p y : ℕ) : ℝ≥0∞) ≤ 1 := by
    push_cast
    rw [← h2]
    exact_mod_cast h1
  exact_mod_cast h3

/-- **The interior mass of a linear law at one rule per level**: without an interior terminal
production the interior is degenerate, so `mp(1) = 1`. -/
theorem stepGenFun_interiorStep_one_eq_one (hlin : (oneCounter O).RefsBoundedBy 1)
    (hnt : ¬ ∃ p : O.InteriorProduction (), O.interiorMult () p = 0) :
    stepGenFun (O.interiorStep Q.rows) 1 = 1 := by
  have hdeg : O.IsDegenerateInterior := fun _ p => by
    refine le_antisymm (degree_interiorMult_le_one hlin p) ?_
    by_contra h0
    exact hnt ⟨p, (Finsupp.degree_eq_zero_iff _).1 (Nat.lt_one_iff.1 (not_le.1 h0))⟩
  rw [stepGenFun_interiorStep]
  exact (interiorMean_degenerate hdeg Q).1

/-- **The interior mass `mp(1)` of a linear law at one rule per level is at most one.** -/
theorem stepGenFun_interiorStep_one_le_one (hlin : (oneCounter O).RefsBoundedBy 1) :
    stepGenFun (O.interiorStep Q.rows) 1 ≤ 1 := by
  rw [stepGenFun_interiorStep, interiorMean]
  refine le_of_le_of_eq (Finset.sum_le_sum fun p _ => ?_) (sum_toReal_interiorRow Q)
  have hd : ((O.interiorMult () p).degree : ℝ) ≤ 1 := by
    exact_mod_cast degree_interiorMult_le_one hlin p
  rw [shiftPolynomial_one]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg hd

/-- **An interior terminal production at one rule per level and a strictly positive law makes the
interior mass `mp(1)` less than one** on a linear pattern. -/
theorem stepGenFun_interiorStep_one_lt_one (hlin : (oneCounter O).RefsBoundedBy 1)
    (hpos : IsPositiveLaw Q) {p₀ : O.InteriorProduction ()} (hp₀ : O.interiorMult () p₀ = 0) :
    stepGenFun (O.interiorStep Q.rows) 1 < 1 := by
  rw [stepGenFun_interiorStep, interiorMean]
  refine lt_of_lt_of_eq (Finset.sum_lt_sum (fun p _ => ?_) ⟨p₀, Finset.mem_univ _, ?_⟩)
    (sum_toReal_interiorRow Q)
  · have hd : ((O.interiorMult () p).degree : ℝ) ≤ 1 := by
      exact_mod_cast degree_interiorMult_le_one hlin p
    rw [shiftPolynomial_one]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg hd
  · rw [shiftPolynomial_one, hp₀]
    simp only [Finsupp.degree_apply, Finsupp.support_zero, Finset.sum_empty, Nat.cast_zero,
      mul_zero]
    exact ENNReal.toReal_pos (hpos _ _).ne' (PMF.apply_ne_top _ _)

/-! ### Infinite expected size -/

/-- **No terminal production and a nonnegative drift: infinite expected size**. On a linear
pattern with one rule per level, at a law-homogeneous law whose interior has no terminal production
and drift `mp′(1) ≥ 0`, the expected size is infinite at every interior rule. -/
theorem expectedSize_eq_top_of_linear (hlin : (oneCounter O).RefsBoundedBy 1)
    (hQ : O.IsLawHomogeneous Q) (hnt : ¬ ∃ p : O.InteriorProduction (), O.interiorMult () p = 0)
    (hdr : 0 ≤ O.interiorDrift Q.rows ()) (i : ℕ) :
    (oneCounter O).expectedSize Q.rows (O.interiorRule i) = ⊤ := by
  have htop := potential_halfLineKernel_one_eq_top
    (stepGenFun_interiorStep_one_eq_one hlin hnt).ge
    (by rwa [stepDrift_interiorStep_one]) i
  rw [potential_apply] at htop
  refine top_unique (htop.symm.le.trans ?_)
  rw [expectedSize, potential_apply]
  exact ENNReal.tsum_le_tsum fun n => pow_halfLineKernel_smul_one_le hQ n i

/-! ### Finite expected size -/

/-- The expected length of an excursion above the boundary from an interior rule is the expected
lifetime of the half-line walk. Here there is one rule per level and the law is law-homogeneous. -/
theorem potential_taboo_interiorRule (hQ : O.IsLawHomogeneous Q) (i : ℕ) :
    (taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules).potential 1 (O.interiorRule i) =
      (halfLineKernel (O.interiorStep Q.rows)).potential 1 i := by
  rw [potential_apply, potential_apply]
  exact tsum_congr fun n => taboo_pow_smul_interiorRule hQ n (fun _ => 1) i

/-- **Finite excursions above the boundary**: if the half-line walk of the interior has a finite
expected lifetime, the expected length of the line before it enters the boundary is finite from
every rule. Here there is one rule per level and the law is law-homogeneous. -/
theorem potential_taboo_ne_top (hQ : O.IsLawHomogeneous Q)
    (hH : ∀ i, (halfLineKernel (O.interiorStep Q.rows)).potential 1 i ≠ ⊤) (R : ℕ × Unit) :
    (taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules).potential 1 R ≠ ⊤ := by
  set T := taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules
  have hint : ∀ S, S ∉ (O.boundaryRules : Set (ℕ × Unit)) → T.potential 1 S ≠ ⊤ := fun S hS => by
    obtain ⟨i, rfl⟩ := exists_interiorRule_eq (not_lt.1 fun h => hS (mem_boundaryRules.2 h))
    rw [potential_taboo_interiorRule hQ]
    exact hH i
  rw [potential_eq, Pi.add_apply, taboo_smul_eq_smul_indicator_compl]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, meanMatrix_smul_ne_top (fun S => ?_) R⟩
  by_cases hS : S ∈ (O.boundaryRules : Set (ℕ × Unit))
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hS)]
    exact ENNReal.zero_ne_top
  · rw [Set.indicator_of_mem (Set.mem_compl hS)]
    exact hint S hS

/-- **Productivity makes the boundary system leak**: on a productive linear pattern with one rule
per level, at a strictly positive law with an irreducible mean matrix, some boundary rule reaches,
before returning to the boundary, a rule that leaks. -/
theorem exists_potential_taboo_leak_ne_zero (hG : (oneCounter O).Productive)
    (hlin : (oneCounter O).RefsBoundedBy 1) (hpos : IsPositiveLaw Q)
    (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    ∃ h ∈ (O.boundaryRules : Set (ℕ × Unit)),
      (taboo ((oneCounter O).meanMatrix Q.rows) O.boundaryRules).potential
        (fun j => 1 - ((oneCounter O).meanMatrix Q.rows • (1 : ℕ × Unit → ℝ≥0∞)) j) h ≠ 0 := by
  set M := (oneCounter O).meanMatrix Q.rows
  set T := taboo M O.boundaryRules
  set d : ℕ × Unit → ℝ≥0∞ := fun j => 1 - (M • (1 : ℕ × Unit → ℝ≥0∞)) j
  obtain ⟨S, p, hp⟩ := exists_mult_eq_zero_of_isProductive (hG ((0 : ℕ), ()))
  have hdS : d S ≠ 0 := (tsub_pos_of_lt (meanMatrix_smul_one_lt_one_of_mult_eq_zero hlin Q hp
    (hpos S p).ne')).ne'
  have h0 : ((0 : ℕ), ()) ∈ (O.boundaryRules : Set (ℕ × Unit)) :=
    mem_boundaryRules.2 O.one_le_nBd
  obtain ⟨h, hh, n, hn⟩ : ∃ h ∈ (O.boundaryRules : Set (ℕ × Unit)), ∃ n, (T ^ n) h S ≠ 0 := by
    by_cases hS : S ∈ (O.boundaryRules : Set (ℕ × Unit))
    · exact ⟨S, hS, 0, by rw [pow_zero, one_apply_self]; exact one_ne_zero⟩
    · exact exists_taboo_pow_ne_zero_of_notMem M _ h0 (hirr _ S) hS
  refine ⟨h, hh, ?_⟩
  have hle : (T ^ n) h S * d S ≤ T.potential d h := by
    have := pow_apply_mul_le_pow_add_smul T d n 0 h S
    rw [pow_zero, one_smul, zero_add] at this
    exact this.trans (by rw [potential_apply]; exact ENNReal.le_tsum n)
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hn hdS)) hle)

/-- **Finite expected size of a linear one-counter law**: on a productive linear pattern with one
rule per level, at a strictly positive law-homogeneous law whose mean matrix is irreducible, an
interior terminal production or a negative interior drift `mp′(1) < 0` gives a finite expected size
at every rule. -/
theorem hasFiniteExpectedSize_oneCounter_of_linear (hG : (oneCounter O).Productive)
    (hlin : (oneCounter O).RefsBoundedBy 1) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible)
    (h : (∃ p : O.InteriorProduction (), O.interiorMult () p = 0) ∨
      O.interiorDrift Q.rows () < 0) :
    (oneCounter O).HasFiniteExpectedSize Q.rows := by
  set M := (oneCounter O).meanMatrix Q.rows
  set B : Set (ℕ × Unit) := (O.boundaryRules : Set (ℕ × Unit))
  set E := M.firstEntranceKernel B
  have hH : ∀ i, (halfLineKernel (O.interiorStep Q.rows)).potential 1 i ≠ ⊤ :=
    potential_halfLineKernel_one_ne_top (stepGenFun_interiorStep_one_le_one hlin) (by
      rcases h with ⟨p₀, hp₀⟩ | hd
      · exact Or.inl (stepGenFun_interiorStep_one_lt_one hlin hpos hp₀)
      · exact Or.inr (by rwa [stepDrift_interiorStep_one]))
  have hM1 := meanMatrix_smul_one_le_of_refsBoundedBy_one hlin Q
  have hB : B.Nonempty := ⟨((0 : ℕ), ()), mem_boundaryRules.2 O.one_le_nBd⟩
  intro R
  revert R
  rw [expectedSize_ne_top_iff_potential_firstEntranceKernel_of_isIrreducible Q hirr hB]
  -- the boundary system has a finite expected lifetime
  obtain ⟨h₀, hh₀, hleak⟩ := exists_potential_taboo_leak_ne_zero hG hlin hpos hirr
  have hE1 : ∀ R : B, E.potential 1 R ≠ ⊤ :=
    potential_one_ne_top_of_reach_leak (firstEntranceKernel_smul_one_le hM1 B) fun i => by
      obtain ⟨n, hn⟩ := (hirr.firstEntranceKernel B).exists_pow_apply_ne_zero i ⟨h₀, hh₀⟩
      exact ⟨n, ⟨h₀, hh₀⟩, hn, firstEntranceKernel_smul_one_lt_one hM1 (i := ⟨h₀, hh₀⟩) hleak⟩
  -- the expected charges of the excursion pieces are bounded
  set c : ℝ≥0∞ := ∑ R : B, (oneCounter O).pieceExpectedCharge (oneCounter O).unitCharge Q.rows B R
  have hcharge : ∀ R : B, (oneCounter O).pieceExpectedCharge (oneCounter O).unitCharge Q.rows B R ≠
      ⊤ :=
    fun R => by
      rw [pieceExpectedCharge, chargePerNode_unitCharge]
      exact potential_taboo_ne_top hQ hH R
  have hc : c ≠ ⊤ := ENNReal.sum_ne_top.2 fun R _ => hcharge R
  intro R
  have hle : (oneCounter O).pieceExpectedCharge (oneCounter O).unitCharge Q.rows B ≤ fun _ => c * 1
      :=
    fun S => by
      rw [mul_one]
      exact Finset.single_le_sum (f := fun S =>
        (oneCounter O).pieceExpectedCharge (oneCounter O).unitCharge Q.rows B S) (fun _ _
            => zero_le)
        (Finset.mem_univ S)
  refine ne_top_of_le_ne_top ?_ (potential_mono E hle R)
  rw [potential_const_mul]
  exact ENNReal.mul_ne_top hc (hE1 R)

/-- **The expected-size criterion of a linear one-counter law**: on a productive linear pattern
with one rule per level, at a strictly positive law-homogeneous law whose mean matrix is
irreducible, the expected size is finite at every rule iff some interior production is terminal or
the interior drift `mp′(1)` is negative. -/
theorem hasFiniteExpectedSize_oneCounter_iff_of_linear (hG : (oneCounter O).Productive)
    (hlin : (oneCounter O).RefsBoundedBy 1) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    (oneCounter O).HasFiniteExpectedSize Q.rows ↔
      (∃ p : O.InteriorProduction (), O.interiorMult () p = 0) ∨
        O.interiorDrift Q.rows () < 0 := by
  refine ⟨fun hfin => ?_, hasFiniteExpectedSize_oneCounter_of_linear hG hlin hpos hQ hirr⟩
  by_contra hcon
  push Not at hcon
  exact hfin _ (expectedSize_eq_top_of_linear hlin hQ (fun ⟨p, hp⟩ => hcon.1 p hp) hcon.2 0)

/-- **Finishing and finite expected size of a linear one-counter law**: on a productive linear
pattern with one rule per level, at a strictly positive law-homogeneous law whose mean matrix is
irreducible, the local rate is at most one at every rule; the law finishes iff some interior
production is terminal or `mp′(1) ≤ 0`; and its expected size is finite at every rule iff some
interior production is terminal or `mp′(1) < 0`. -/
theorem finishing_and_expectedSize_oneCounter_of_linear (hG : (oneCounter O).Productive)
    (hlin : (oneCounter O).RefsBoundedBy 1) (hpos : IsPositiveLaw Q)
    (hQ : O.IsLawHomogeneous Q) (hirr : ((oneCounter O).meanMatrix Q.rows).IsIrreducible) :
    (∀ o, (oneCounter O).localRate Q.rows o ≤ 1) ∧
      ((oneCounter O).IsFinishing Q.rows ↔
        (∃ p : O.InteriorProduction (), O.interiorMult () p = 0) ∨
          O.interiorDrift Q.rows () ≤ 0) ∧
      ((oneCounter O).HasFiniteExpectedSize Q.rows ↔
        (∃ p : O.InteriorProduction (), O.interiorMult () p = 0) ∨
          O.interiorDrift Q.rows () < 0) :=
  ⟨(isFinishing_oneCounter_of_linear hG hlin hpos hQ hirr).1,
    (isFinishing_oneCounter_of_linear hG hlin hpos hQ hirr).2,
    hasFiniteExpectedSize_oneCounter_iff_of_linear hG hlin hpos hQ hirr⟩

end OneCounterPattern

end PricedGrammars

end
