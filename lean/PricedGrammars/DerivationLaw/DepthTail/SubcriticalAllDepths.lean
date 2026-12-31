/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalDistinguishedLine
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalGeneration
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalOwnRate

/-!
# Critical height zero: the line at an own rate below one, and all limits along all depths

Let `Q` be a proper law and `R` a rule of critical height zero whose own rate `σ` given finishing is
positive. When every class of radius `σ` that `R` reaches is aperiodic, the limits of the start of
the derivation and of a deep generation, given a node at depth `n`, hold along all depths, read with
one vector `κ` and one law `ν`. At a rule with own rate strictly between zero and one under `Q`
itself the same holds with `Q` and `M_Q`, and the distinguished line is drawn with the rows of `Q`.

## Main results

* `PricedGrammars.Skeleton.exists_limits_along_all_depths` — aperiodic classes, at critical height
  zero: the depth tail, the derivation cut at every height with its distinguished line, every
  generation near the root, the production of the root, and generation `n`.
* `PricedGrammars.Skeleton.exists_limits_along_all_depths_of_ownRate_lt_one` — the same at a rule
  with own rate strictly between zero and one.
* `PricedGrammars.Skeleton.sum_lineProbAlong_of_ownRate_lt_one` — at such a rule, the limit near the
  root is the sum over the distinguished lines, with the rows of `Q`.
* `PricedGrammars.Skeleton.limitVector_lineEnd_pos` and
  `PricedGrammars.Skeleton.limitVector_lineEnd_pos_of_ownRate_lt_one` — a line of nonzero
  probability ends where the limit vectors of all residues are positive.
* `PricedGrammars.Skeleton.extinctionVector_eq_one_and_ownRate_eq_of_ownRate_lt_one` — at such a
  rule every rule it reaches finishes with probability one, and conditioning on finishing changes
  neither the own rate nor the own height.
* `Matrix.ownRate_le_realRadius` — the own rate of a rule of a nonnegative matrix is at most the
  radius of the matrix.

## Modeling decisions

* Aperiodic classes are `IsLeadingPeriodMultiple` at `1`: every period divides one.
* The limits along all depths are those along the residue classes modulo `1`.
* The line is `CutDerivation.lineProbAlong` with the vector `σ ^ k κ^{r + k}` at `k` generations
  left before the cut.
* Convergence in total variation is that the sum of the absolute differences tends to zero; that
  this sum converges at every `n` is stated with it.

## Scope

* Finite skeletons and proper laws, one rule with a positive own rate. No rate of convergence.

## Tags

subcritical branching, aperiodic, conditioned derivation, distinguished line, limit law
-/

@[expose] public section

open Filter MonotonePolySystem Matrix PricedGrammars.DepthTail
open scoped Topology Matrix ENNReal

namespace Matrix

/-- The own rate of a rule is at most the radius of the matrix, for a nonnegative matrix. -/
theorem ownRate_le_realRadius {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (R : V) : ownRate M R ≤ M.realRadius := by
  have : Nonempty V := ⟨R⟩
  refine realRadius_mono (rowsOn_nonneg hM _) fun i j => ?_
  change (if _ then _ else _) ≤ _
  split_ifs
  exacts [le_rfl, hM i j]

end Matrix

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V] {R : V} {H : ℕ}

/-- **Conditioning on finishing changes nothing at a rule of own rate below one.** The rule has
critical height zero, it and every rule it reaches finish with probability one, and its own rate and
own height given finishing are those under `Q`. Here `Q` is a proper law. -/
theorem extinctionVector_eq_one_and_ownRate_eq_of_ownRate_lt_one (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    G.criticalHeight Q R = 0 ∧
    (∀ S ∈ (G.meanMatrix Q).reachFinset R, G.extinctionVector Q S = 1) ∧
    ownRate (G.meanMatrix (G.extinctionDualRows Q)) R = ownRate (G.meanMatrix Q) R ∧
    ownHeight (G.meanMatrix (G.extinctionDualRows Q)) R = ownHeight (G.meanMatrix Q) R :=
  ⟨criticalHeight_eq_zero_of_ownRate_lt_one hQ hR, fun _ hS =>
    extinctionVector_eq_one_of_ownRate_lt_one hQ (ownRate_lt_one_of_mem_reachFinset hQ hR hS),
    ownRate_meanMatrix_extinctionDualRows hQ hR, ownHeight_meanMatrix_extinctionDualRows hQ hR⟩

/-- **The distinguished line stays where the limit vectors are positive**: a line of nonzero
probability ends at a rule where the limit vector of every residue is positive. Here `Q` is a proper
law, `R` has critical height zero and positive own rate `σ` given finishing, `H ≥ 1` is a common
multiple of the periods of the classes of radius `σ` that `R` reaches, and `κ^r` are the limit
vectors at the start `0` of the system of the finite derivations. The line is drawn with the rows
conditioned on finishing and the vectors `σ ^ k κ^{r + k}`. -/
theorem limitVector_lineEnd_pos {κ : ℕ → V → ℝ} (hQ : G.IsProperLaw Q)
    (hR : G.criticalHeight Q R = 0) (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)
    (hH : 0 < H) (hP : IsPeriodMultiple ((ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)⁻¹ •
      reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R) H)
    (hκ : IsResidueTailFamily (G.finishingSystem Q hQ) R H 0 κ) (r : ℕ) {m : ℕ}
    (c : G.CutDerivation m R) (ℓ : CutDerivation.Line c)
    (h : CutDerivation.lineProbAlong (G.extinctionDualRows Q) (fun k S =>
      ownRate (G.meanMatrix (G.extinctionDualRows Q)) R ^ k * κ (r + k) S) c ℓ ≠ 0) (i : ℕ) :
    0 < κ i (CutDerivation.lineEnd c ℓ) := by
  have hσ1 := (ownRate_extinctionDualRows_lt_one_iff hQ R).2 hR
  have hF := isProbabilistic_offspringSystem (isProperLaw_finishingLaw hQ)
  have hM := meanMatrix_finishingSystem hQ
  rw [lineProbAlong_extinctionDualRows hQ hR hσ hH hP hκ] at h
  have h1 : 0 < κ r (CutDerivation.lineEnd c ℓ) :=
    (hκ.nonneg hF (fun _ => le_rfl) (fun _ => zero_le_one) r _).lt_of_ne fun h0 => h (by
      rw [← h0, zero_mul, zero_div])
  have h2 := fun r => hκ.pos_iff hF (by rwa [hM]) (by rwa [hM]) hH (by rwa [hM]) r
    (CutDerivation.lineEnd c ℓ)
  exact (h2 i).2 ((h2 r).1 h1)

section

variable {κ : ℕ → V → ℝ} (hQ : G.IsProperLaw Q) (hR : ownRate (G.meanMatrix Q) R < 1)
  (hσ : 0 < ownRate (G.meanMatrix Q) R) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate (G.meanMatrix Q) R)⁻¹ • reachedMatrix (G.meanMatrix Q) R) H)
  (hκ : IsResidueTailFamily (G.offspringSystem Q hQ.1) R H 0 κ)

include hQ hR hσ hH hP hκ

/-- The probability of a cut derivation with its line, at the rows of `Q` and the vectors
`σ ^ k κ^{r + k}`, `k` the number of generations left, at a rule `R` of own rate `σ` under `Q`
strictly between zero and one, is the value of `κ^r` at the end of the line times the probability of
the cut derivation under `Q`, over `σ ^ m κ^{r + m}_R`, `m` the height of the cut. Here `Q` is a
proper law, `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R`
reaches, and `κ^r` is the family of limit vectors of the system of `Q` at the start `0`. -/
theorem lineProbAlong_of_ownRate_lt_one (r : ℕ) {m : ℕ} (c : G.CutDerivation m R)
    (ℓ : CutDerivation.Line c) :
    CutDerivation.lineProbAlong Q (fun k S =>
        ownRate (G.meanMatrix Q) R ^ k * κ (r + k) S) c ℓ =
      κ r (CutDerivation.lineEnd c ℓ) * c.prob Q /
        (ownRate (G.meanMatrix Q) R ^ m * κ (r + m) R) := by
  have hF := isProbabilistic_offspringSystem hQ
  have hM0 : ∀ R S, 0 ≤ G.meanMatrix Q R S := (G.offspringSystem Q hQ.1).meanMatrix_nonneg
  have hmul := fun r S => hκ.mulVec_apply hF hσ hR hH r (S := S)
  have h := CutDerivation.lineProbAlong_eq (v := fun k S =>
      ownRate (G.meanMatrix Q) R ^ k * κ (r + k) S)
    (L := {S | S ∈ (G.meanMatrix Q).reachFinset R})
    hQ.1 (fun k S => mul_nonneg (pow_nonneg hσ.le k)
      (hκ.nonneg hF (fun _ => le_rfl) (fun _ => zero_le_one) _ S))
    (fun S hS T hT => mem_reachFinset_of_pow_pos hM0 hS (n := 1) (by
      rw [pow_one]; exact (hM0 S T).lt_of_ne' hT)) (fun k S hS => ?_) c ℓ
    (Matrix.self_mem_reachFinset _ R)
    (mul_pos (pow_pos hσ m) (hκ.pos_self hF hσ hR hH hP _))
  · simpa only [pow_zero, one_mul, Nat.add_zero] using h
  · have e : (fun S => ownRate (G.meanMatrix Q) R ^ k * κ (r + k) S) =
        ownRate (G.meanMatrix Q) R ^ k • κ (r + k) := rfl
    rw [e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (congrArg _ (hmul _ S hS)).trans (by rw [pow_succ, mul_assoc, Nat.add_assoc]; rfl)

/-- **The limit near the root is a tree with a distinguished line, the line forgotten**, at a rule
`R` of own rate `σ` under `Q` strictly between zero and one, with the rows of `Q`: the line goes
from `R'` with `k + 1` generations left through `p` to a reference to `S` with probability
`Q(p|R') κ^{r + k}_S / (σ κ^{r + k + 1}_{R'})`. Summed over its lines, the probability of a cut
derivation `c` of height `m` with its line is `c.prob Q · ⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`, `j` the
number of labels of `c` at the cut by rule: the limit in
`tendsto_cond_cutAtHeight_of_ownRate_lt_one`. Here `Q` is a proper law, `H ≥ 1` is a common multiple
of the periods of the classes of radius `σ` that `R` reaches, and `κ^r` is the family of limit
vectors of the system of `Q` at the start `0`. -/
theorem sum_lineProbAlong_of_ownRate_lt_one (r : ℕ) {m : ℕ} (c : G.CutDerivation m R) :
    ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProbAlong Q (fun k S =>
        ownRate (G.meanMatrix Q) R ^ k * κ (r + k) S) c ℓ =
      c.prob Q * (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ r) /
        (ownRate (G.meanMatrix Q) R ^ m * κ (r + m) R)) := by
  rw [Finset.sum_congr rfl fun ℓ _ => lineProbAlong_of_ownRate_lt_one hQ hR hσ hH hP hκ r c ℓ,
    ← Finset.sum_div, ← Finset.sum_mul, CutDerivation.sum_lineEnd]
  ring

/-- At a rule `R` of own rate `σ` under `Q` strictly between zero and one, a line of nonzero
probability ends where the limit vector of every residue is positive. Here `Q` is a proper law,
`H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R` reaches, and `κ^r`
are the limit vectors of the system of `Q` at the start `0`. The line is drawn with the rows of `Q`
and the vectors `σ ^ k κ^{r + k}`, `k` the number of generations left. -/
theorem limitVector_lineEnd_pos_of_ownRate_lt_one (r : ℕ) {m : ℕ} (c : G.CutDerivation m R)
    (ℓ : CutDerivation.Line c)
    (h : CutDerivation.lineProbAlong Q (fun k S =>
      ownRate (G.meanMatrix Q) R ^ k * κ (r + k) S) c ℓ ≠ 0) (i : ℕ) :
    0 < κ i (CutDerivation.lineEnd c ℓ) := by
  have hF := isProbabilistic_offspringSystem hQ
  rw [lineProbAlong_of_ownRate_lt_one hQ hR hσ hH hP hκ] at h
  have h1 : 0 < κ r (CutDerivation.lineEnd c ℓ) :=
    (hκ.nonneg hF (fun _ => le_rfl) (fun _ => zero_le_one) r _).lt_of_ne fun h0 => h (by
      rw [← h0, zero_mul, zero_div])
  have h2 := fun r => hκ.pos_iff hF hσ hR hH hP r (CutDerivation.lineEnd c ℓ)
  exact (h2 i).2 ((h2 r).1 h1)

end

open scoped Classical in
/-- **Aperiodic classes: all limits hold along all depths.** `R` has critical height zero under the
proper law `Q`, its own rate `σ` in the mean matrix `M_{Q_fin}` given finishing is positive, and
every class of radius `σ` that `R` reaches is aperiodic. There are one vector `κ` and one law `ν`
such that, as `n → ∞`: at every rule `S` that `R` reaches, the mass of the finite derivations from
`S` with a node at depth `n`, over `n ^ (d - 1) σ ^ n`, tends to `q_S κ_S`, `d` the own height of
`R` and `q` the finishing probabilities; `M_{Q_fin} κ = σ κ` at the rules reached; and, given that
the derivation from `R` finishes and has a node at depth `n`, the derivation cut at every height,
every generation near the root and the production of the root converge to the laws that `κ` gives,
the first being the sum over the distinguished lines, and generation `n` converges, at every vector
of counts and in total variation, to `ν`, with `ν(0) = 0`, a finite mean, and at a point `s` of the
unit cube the generating function `1 - g / κ_R`, `g` the limit of
`(1 - 𝔉_{Q_fin}^n(s)_R) / (n ^ (d - 1) σ ^ n)`, `𝔉_{Q_fin}` the system of the finite derivations. -/
theorem exists_limits_along_all_depths (hQ : G.IsProperLaw Q) (hR : G.criticalHeight Q R = 0)
    (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)
    (hap : IsLeadingPeriodMultiple (G.meanMatrix (G.extinctionDualRows Q)) R 1) :
    let M := G.meanMatrix (G.extinctionDualRows Q)
    let mass : V → ℕ → ℝ := fun S n => (∑' τ : G.Derivation S,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ (κ : V → ℝ) (ν : (V → ℕ) → ℝ),
      (∀ S, 0 ≤ κ S) ∧
      (∀ S ∈ M.reachFinset R, Tendsto (fun n : ℕ =>
        mass S n / ((n : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ n)) atTop
          (𝓝 (G.extinctionVector Q S * κ S))) ∧
      (∀ S, 0 < κ S ↔ S ∈ M.reachFinset R ∧ ownRate M S = ownRate M R ∧
        ownHeight M S = ownHeight M R) ∧
      (∀ S ∈ M.reachFinset R, (M *ᵥ κ) S = ownRate M R * κ S) ∧
      (∀ m : ℕ,
        let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
            DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
        let lim : G.CutDerivation m R → ℝ := fun c =>
          c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
            (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) / (ownRate M R ^ m * κ R))
        HasSum lim 1 ∧ (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
        (∀ n, Summable fun c => |condMass n c - lim c|) ∧
        Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0) ∧
        ∀ c, ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProbAlong (G.extinctionDualRows Q)
          (fun k S => ownRate M R ^ k * κ S) c ℓ = lim c) ∧
      (∀ m : ℕ,
        let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ m = j
            then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
        let lim : (V → ℕ) → ℝ := fun j =>
          (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
              DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
                G.extinctionVector Q R *
            (((fun S => (j S : ℝ)) ⬝ᵥ κ) / (ownRate M R ^ m * κ R))
        HasSum lim 1 ∧ (∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (lim j))) ∧
        (∀ n, Summable fun j => |condMass n j - lim j|) ∧
        Tendsto (fun n => ∑' j, |condMass n j - lim j|) atTop (𝓝 0)) ∧
      (∀ p : G.Production R, Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n) atTop
        (𝓝 (Q R p * (∏ S, G.extinctionVector Q S ^ G.mult R p S) / G.extinctionVector Q R *
          ((∑ S, (G.mult R p S : ℝ) * κ S) / (ownRate M R * κ R))))) ∧
      (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧ ν 0 = 0 ∧ (Summable fun j => ν j * ∑ S, (j S : ℝ)) ∧
      (let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
      (∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (ν j))) ∧
      (∀ n, Summable fun j => |condMass n j - ν j|) ∧
      Tendsto (fun n => ∑' j, |condMass n j - ν j|) atTop (𝓝 0)) ∧
      ∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) → ∃ g : ℝ,
        Tendsto (fun n : ℕ => (1 - (G.finishingSystem Q hQ).evalReal^[n] s R) /
          ((n : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ n)) atTop (𝓝 g) ∧
        HasSum (fun j => ν j * ∏ S, s S ^ j S) (1 - g / κ R) := by
  intro M mass
  have hP := (isLeadingPeriodMultiple_iff
    (meanMatrix_extinctionDualRows_nonneg hQ) hσ one_pos).1 hap
  obtain ⟨κ, hκ, hκ0, -, htail, hpos, hmul⟩ :=
    exists_isResidueTailFamily_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP
  have hall := hκ.eq_zero_index
  obtain ⟨ν, hν0, hν1, hνz, hν, hsm, htv, hgen, hmean⟩ :=
    exists_tendsto_cond_generation_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP hκ 0
  simp only [one_mul, Nat.add_zero] at hν htv
  refine ⟨κ 0, ν, hκ0 0, fun S hS => ?_, hpos 0, fun S hS => by rw [hmul 0 S hS, hall],
    fun m => ?_, fun m => ?_, fun p => ?_, hν0, hν1, hνz, hmean, ?_, fun s hs => ?_⟩
  · simpa only [one_mul, Nat.add_zero] using htail 0 S hS
  · obtain ⟨h0, h1, h4, h2⟩ := tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP hκ m 0
    have h3 := fun c => sum_lineProbAlong_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP hκ 0 (m := m) c
    simp only [one_mul, Nat.zero_add, hall] at h0 h1 h2 h3 h4
    exact ⟨h0, fun c => (tendsto_add_atTop_iff_nat m).1 (h1 c), h4,
      (tendsto_add_atTop_iff_nat m).1 h2, h3⟩
  · obtain ⟨h0, h1, h4, h2⟩ := tendsto_cond_derivCensus_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP hκ m 0
    simp only [one_mul, Nat.zero_add, hall m] at h0 h1 h2 h4
    refine ⟨by convert h0, fun j => (tendsto_add_atTop_iff_nat m).1 ?_,
      fun n => by convert h4 n,
      (tendsto_add_atTop_iff_nat m).1 ?_⟩
    · convert h1 j
    · convert h2
  · have h1 := tendsto_root_cond_of_criticalHeight_eq_zero
      hQ hR hσ one_pos hP hκ 0 p
    simp only [one_mul, Nat.zero_add, hall 1] at h1
    exact (tendsto_add_atTop_iff_nat 1).1 h1
  · exact ⟨fun j => by convert hν j, fun n => by convert hsm n, by convert htv⟩
  · obtain ⟨g, hg, hs⟩ := hgen s hs
    have h1 := hg.tendsto 0 R (Matrix.self_mem_reachFinset _ R)
    rw [meanMatrix_finishingSystem hQ] at h1
    simp only [one_mul, Nat.add_zero, ownScale] at h1
    exact ⟨g 0 R, h1, hs⟩

open scoped Classical in
/-- **Aperiodic classes at a rule of own rate `σ` strictly between zero and one** under the proper
law `Q`: the limits of the depth tail, of the derivation near its root and of generation `n` hold
along all depths, read with `Q`, `M_Q` and the system of `Q`. Here every class of radius `σ` that
`R` reaches is aperiodic: `1` is a common multiple of the periods of these classes. -/
theorem exists_limits_along_all_depths_of_ownRate_lt_one (hQ : G.IsProperLaw Q)
    (hσ : 0 < ownRate (G.meanMatrix Q) R) (hR : ownRate (G.meanMatrix Q) R < 1)
    (hap : IsLeadingPeriodMultiple (G.meanMatrix Q) R 1) :
    let M := G.meanMatrix Q
    let mass : V → ℕ → ℝ := fun S n => (∑' τ : G.Derivation S,
      if n < DerivationLaw.height τ then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ (κ : V → ℝ) (ν : (V → ℕ) → ℝ),
      (∀ S, 0 ≤ κ S) ∧
      (∀ S ∈ M.reachFinset R, Tendsto (fun n : ℕ =>
        mass S n / ((n : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ n)) atTop
          (𝓝 (κ S))) ∧
      (∀ S, 0 < κ S ↔ S ∈ M.reachFinset R ∧ ownRate M S = ownRate M R ∧
        ownHeight M S = ownHeight M R) ∧
      (∀ S ∈ M.reachFinset R, (M *ᵥ κ) S = ownRate M R * κ S) ∧
      (∀ m : ℕ,
        let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
            DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
        let lim : G.CutDerivation m R → ℝ := fun c =>
          c.prob Q * (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) / (ownRate M R ^ m * κ R))
        HasSum lim 1 ∧ (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
        (∀ n, Summable fun c => |condMass n c - lim c|) ∧
        Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0) ∧
        ∀ c, ∑ ℓ : CutDerivation.Line c, CutDerivation.lineProbAlong Q
          (fun k S => ownRate M R ^ k * κ S) c ℓ = lim c) ∧
      (∀ m : ℕ,
        let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ m = j
            then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
        let lim : (V → ℕ) → ℝ := fun j =>
          (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
              DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal *
            (((fun S => (j S : ℝ)) ⬝ᵥ κ) / (ownRate M R ^ m * κ R))
        HasSum lim 1 ∧ (∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (lim j))) ∧
        (∀ n, Summable fun j => |condMass n j - lim j|) ∧
        Tendsto (fun n => ∑' j, |condMass n j - lim j|) atTop (𝓝 0)) ∧
      (∀ p : G.Production R, Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n) atTop
        (𝓝 (Q R p * ((∑ S, (G.mult R p S : ℝ) * κ S) / (ownRate M R * κ R))))) ∧
      (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧ ν 0 = 0 ∧ (Summable fun j => ν j * ∑ S, (j S : ℝ)) ∧
      (let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / mass R n
      (∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (ν j))) ∧
      (∀ n, Summable fun j => |condMass n j - ν j|) ∧
      Tendsto (fun n => ∑' j, |condMass n j - ν j|) atTop (𝓝 0)) ∧
      ∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) → ∃ g : ℝ,
        Tendsto (fun n : ℕ => (1 - (G.offspringSystem Q hQ.1).evalReal^[n] s R) /
          ((n : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ n)) atTop (𝓝 g) ∧
        HasSum (fun j => ν j * ∏ S, s S ^ j S) (1 - g / κ R) := by
  intro M mass
  have hP := (isLeadingPeriodMultiple_iff
    (fun R S => (G.offspringSystem Q hQ.1).meanMatrix_nonneg R S) hσ one_pos).1 hap
  obtain ⟨κ, hκ, hκ0, -, htail, hpos, hmul⟩ :=
    exists_isResidueTailFamily_of_ownRate_lt_one
      hQ hR hσ one_pos hP
  have hall := hκ.eq_zero_index
  obtain ⟨ν, hν0, hν1, hνz, hν, hsm, htv, hgen, hmean⟩ :=
    exists_tendsto_cond_generation_of_ownRate_lt_one
      hQ hR hσ one_pos hP hκ 0
  simp only [one_mul, Nat.add_zero] at hν htv
  refine ⟨κ 0, ν, hκ0 0, fun S hS => ?_, hpos 0, fun S hS => by rw [hmul 0 S hS, hall],
    fun m => ?_, fun m => ?_, fun p => ?_, hν0, hν1, hνz, hmean, ?_, fun s hs => ?_⟩
  · simpa only [one_mul, Nat.add_zero] using htail 0 S hS
  · obtain ⟨h0, h1, h4, h2⟩ := tendsto_cond_cutAtHeight_of_ownRate_lt_one
      hQ hR hσ one_pos hP hκ m 0
    have h3 := fun c => sum_lineProbAlong_of_ownRate_lt_one
      hQ hR hσ one_pos hP hκ 0 (m := m) c
    simp only [one_mul, Nat.zero_add, hall] at h0 h1 h2 h3 h4
    exact ⟨h0, fun c => (tendsto_add_atTop_iff_nat m).1 (h1 c), h4,
      (tendsto_add_atTop_iff_nat m).1 h2, h3⟩
  · obtain ⟨h0, h1, h4, h2⟩ := tendsto_cond_derivCensus_of_ownRate_lt_one
      hQ hR hσ one_pos hP hκ m 0
    simp only [one_mul, Nat.zero_add, hall m] at h0 h1 h2 h4
    refine ⟨by convert h0, fun j => (tendsto_add_atTop_iff_nat m).1 ?_,
      fun n => by convert h4 n,
      (tendsto_add_atTop_iff_nat m).1 ?_⟩
    · convert h1 j
    · convert h2
  · have h1 := tendsto_root_cond_of_ownRate_lt_one
      hQ hR hσ one_pos hP hκ 0 p
    simp only [one_mul, Nat.zero_add, hall 1] at h1
    exact (tendsto_add_atTop_iff_nat 1).1 h1
  · exact ⟨fun j => by convert hν j, fun n => by convert hsm n, by convert htv⟩
  · obtain ⟨g, hg, hs⟩ := hgen s hs
    have h1 := hg.tendsto 0 R (Matrix.self_mem_reachFinset _ R)
    rw [show (G.offspringSystem Q hQ.1).meanMatrix = G.meanMatrix Q from rfl] at h1
    simp only [one_mul, Nat.add_zero, ownScale] at h1
    exact ⟨g 0 R, h1, hs⟩

end PricedGrammars.Skeleton
