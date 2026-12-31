/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.Process
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.Pricing.SizeBiasedShares
import PricedGrammars.Classical.NonnegMatrix.CirculationCriticality
import PricedGrammars.Classical.NonnegMatrix.PerronSimplicity
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.KestenTreeSizes
import PricedGrammars.DerivationLaw.BranchingProcess.CensusGenFun
import PricedGrammars.DerivationLaw.BranchingProcess.GenerationLawTransfer

/-!
# Kesten's tree on the grammar, at the level of generations

Let `G` be a skeleton and `Q` a proper law on it. Its mean matrix `M_Q` (`Skeleton.meanMatrix`) is
irreducible and critical: strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1`; and some
production of positive probability has at least two references (counted with multiplicity). Then
every rule finishes with probability one, the derivations from `R` carry a probability law, and a
derivation has a node at depth `n` with probability of order `1 / n` (Kolmogorov's estimate,
`Skeleton.tendsto_mul_tsum_lt_height_rowsLaw`). This module reads Kesten's theorem on the
size-biased tree at the level of generations on the grammar: given a node at depth `n`, the law of
the depth-`k` census converges, as `n → ∞`, to its `v`-size-biased law, and the root's production
converges to the size-biased production law.

## Main results

* `Skeleton.hasSum_dotProduct_mul_tsum_ite_derivCensus` — at every proper law whose derivations
  from every rule carry total mass one, on every skeleton, for `v ≥ 0` with `M_Q v = v`:
  `Σ_j ⟨j, v⟩ Q_R(Z_k = j) = v_R`, so `j ↦ ⟨j, v⟩ Q_R(Z_k = j) / v_R` is a law.
* `Skeleton.tendsto_cond_derivCensus_eq_critical` — **Kesten's limit on the grammar**: under the
  irreducible critical hypotheses above, `Q_R(Z_k = j | a node at depth n) →
  ⟨j, v⟩ Q_R(Z_k = j) / v_R` for every `j`, and in total variation.
* `Skeleton.tendsto_root_cond_lt_height` — **the root's production**: under the same hypotheses,
  `Q_R(the root's production is p | a node at depth n) → Q(p|R) · Σ_S c_p(S) v_S / v_R`, `c_p(S)`
  the number of references of `p` to `S`, per production (productions with the same reference
  multiset are not merged).
* `Skeleton.sizeBiasedLaw_univ_eq_of_isIrreducible` — at an irreducible `M_Q` with `v > 0`,
  `M_Q v = v`, the size-biased production law `Skeleton.sizeBiasedLaw Q Finset.univ` is
  `p ↦ Q(p|R) · Σ_S c_p(S) v_S / v_R` (no strict positivity of `Q` is needed).
* `Skeleton.toReal_tsum_lt_height_and_derivCensus_eq`,
  `Skeleton.toReal_div_toReal_tsum_lt_height_eq_cond` — for `k ≤ n` at total mass one, the mass
  of `{n < height, Z_k = j}` is `ℙ(Z_n ≠ 0, Z_k = j)` for the branching process of the law, and
  its ratio to the mass of `{n < height}` is `ℙ(Z_k = j | Z_n ≠ 0)`.

## Modeling decisions

* **The law is read, not formed.** Every probability is a mass of the caller's rows law
  `Skeleton.rowsLaw Q hQ`, read in `ℝ` through `ENNReal.toReal`; conditional probabilities are
  ratios of masses. Nothing forms, edits or installs a law.
* **Events.** "A node at depth `n`" is `n < DerivationLaw.height τ`; "the root's production is
  `p`" is `∃ ch, τ = .node p ch`, decided classically; the depth-`k` census is
  `DerivationLaw.derivCensus τ k`.
* **From the process.** The limits are those of the multitype process of the law
  (`MultitypeGaltonWatson.tendsto_cond_generationVector_eq_critical` and its total-variation
  form), carried to the grammar by the law transfer of one generation
  (`Skeleton.tsum_ite_derivCensus_eq_measure`) and the identical closed forms of the branching
  property on both sides; the root's limit is proved directly from the root-split identity
  (`Skeleton.tsum_root_lt_height_rowsLaw`) and Kolmogorov's orbit
  (`MultitypeGaltonWatson.exists_pos_tendsto_smul_one_sub_iterate_genFun`).
* **Criticality** is carried by `u`, `v` at eigenvalue one; with irreducibility it forces
  `ρ(M_Q) = 1`, and total mass one follows
  (`Skeleton.forall_mass_rowsLaw_eq_one_of_vecMul_eq`). Only `u ⬝ᵥ v = 1` normalises them.

## Scope

* Irreducible critical laws with a branching production only. Reducible critical laws,
  subcritical and supercritical laws are not covered by the limit theorems here. At a reducible
  critical law the positive right fixed vector need not be unique, and the root formula of
  `Skeleton.tendsto_root_cond_lt_height` depends on which is taken
  (`PricedGrammars.ReducibleDeepRootWitness.rootFormula_depends_on_rightVector`; the limit there
  is `PricedGrammars.ReducibleDeepRootWitness.tendsto_root_cond_lt_height_twoCriticalLaw`).
* Only generation sizes are read: the law of the census at a fixed depth `k` and of the root's
  production. The size-biased tree itself, cut at a finite depth and with its distinguished line, is
  in `PricedGrammars.DerivationLaw.BranchingProcess.KestenTreeCutAtDepth`.
* No rate of convergence is stated.
* No concrete grammar is treated here; the witness grammars of these statements are in
  `PricedGrammars.Witness.KestenTreeWitness`.
* The objects are derivations; nothing is said about strings or ambiguity.

## References

* H. Kesten, *Subdiffusive behavior of random walk on a random cluster*, Ann. Inst. H. Poincaré
  Probab. Statist. 22 (1986), 425–487.
* R. Lyons, R. Pemantle and Y. Peres, *Conceptual proofs of L log L criteria for mean behavior
  of branching processes*, Ann. Probab. 23 (1995), 1125–1138.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter V.

## Tags

Kesten's tree, size-biased law, multitype branching process, critical, conditioned on survival
-/
@[expose] public section

open scoped ENNReal Matrix
open MeasureTheory Filter Topology ProbabilityTheory MultitypeGaltonWatson

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- **The mean census against a fixed vector, regrouped by the census.** For proper rows whose
derivations from every rule carry total mass one and a nonnegative `v` with `M_Q v = v`, `M_Q` the
mean matrix, the law of the depth-`k` census `j` weighted by `⟨j, v⟩` sums to `v R`. -/
theorem hasSum_dotProduct_mul_tsum_ite_derivCensus {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) (v : V → ℝ) (hv : ∀ S, 0 ≤ v S)
    (hvm : G.meanMatrix Q *ᵥ v = v) (R : V) (k : ℕ) :
    HasSum (fun j : V → ℕ => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
        (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) (v R) := by
  set m := DerivationLaw.derivMass (G.rowsLaw Q hQ) (R := R)
  set x : (V → ℕ) → ℝ := fun j => (fun S => (j S : ℝ)) ⬝ᵥ v with hx
  have hx0 : ∀ j, 0 ≤ x j := fun j =>
    dotProduct_nonneg_of_nonneg (fun S => Nat.cast_nonneg _) hv
  set b : (V → ℕ) → ℝ≥0∞ := fun j => ENNReal.ofReal (x j) *
    ∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then m τ else 0 with hb
  have hsum : ∑' j, b j = ENNReal.ofReal (v R) := by
    have h := tsum_derivMass_rowsLaw_mul_derivCensus_dotProduct_of_mulVec_eq hQ (hcons R) k hv hvm
    rw [← h]
    simp only [hb, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun τ => ?_
    rw [tsum_eq_single (DerivationLaw.derivCensus τ k) fun j hj => if_neg (Ne.symm hj),
      if_pos rfl, mul_comm]
  have hne : ∑' j, b j ≠ ⊤ := hsum ▸ ENNReal.ofReal_ne_top
  have hterm : ∀ j, x j * (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
      m τ else 0).toReal = (b j).toReal := fun j => by
    rw [hb, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hx0 j)]
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun j => ENNReal.ne_top_of_tsum_ne_top hne j), hsum,
    ENNReal.toReal_ofReal (hv R)] at h
  exact h.congr_fun fun j => hterm j

omit [DecidableEq V] in
/-- At a proper law with irreducible `M_Q`, a strictly positive left fixed vector and a production
of positive probability with two references, every rule finishes with probability one. -/
theorem forall_mass_rowsLaw_eq_one_of_vecMul_eq {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible) {u : V → ℝ}
    (hu : ∀ R, 0 < u R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S) (T : V) :
    DerivationLaw.mass (G.rowsLaw Q hQ) T = 1 := by
  classical
  have : Nonempty V := ⟨T⟩
  refine forall_mass_rowsLaw_eq_one_of_isIrreducible hQ hM ?_ hnl T
  rw [Matrix.realRadius_le_one_iff,
    Matrix.spectralRadius_eq_one_of_isIrreducible_vecMul_eq hM hu hum]

/-- **A node at depth `n` together with a census at depth `k ≤ n`, read on the process.** At a
proper law with total mass one at every rule, the mass of the derivations from `R` with a node at
depth `n` and depth-`k` census `j` is the probability that the branching process of the law from one
type-`R` individual has `Z_n ≠ 0` and `Z_k = j`. -/
theorem toReal_tsum_lt_height_and_derivCensus_eq {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k n : ℕ}
    (hkn : k ≤ n) (R : V) (j : V → ℕ) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
        else 0).toReal =
      (offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure).real
        {ω | generationVector (Pi.single R 1) n ω ≠ 0 ∧
          generationVector (Pi.single R 1) k ω = j} := by
  set F := G.offspringSystem Q hQ.1
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  rw [tsum_lt_height_derivCensus_rowsLaw hQ hcons hkn R j,
    tsum_ite_derivCensus_eq_measure hQ hcons R k j,
    measureReal_generationVector_ne_zero_and_eq _ _ hkn j,
    show genFun F.offspringMeasure = F.evalReal from funext fun y => F.genFun_offspringMeasure y,
    ENNReal.toReal_mul, ← measureReal_def]
  congr 1
  have h0 : ∀ S, 0 ≤ F.evalReal^[n - k] 0 S := fun S => F.iterate_evalReal_nonneg _ S
  have h1 : ∀ S, F.evalReal^[n - k] 0 S ≤ 1 := fun S => F.iterate_evalReal_le_one hF _ S
  have hprod : ∏ S, ENNReal.ofReal (F.evalReal^[n - k] 0 S) ^ j S =
      ENNReal.ofReal (∏ S, F.evalReal^[n - k] 0 S ^ j S) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (h0 S) _]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (h0 S) _).symm
  have hle : ∏ S, F.evalReal^[n - k] 0 S ^ j S ≤ 1 :=
    Finset.prod_le_one (fun S _ => pow_nonneg (h0 S) _) fun S _ => pow_le_one₀ (h0 S) (h1 S)
  rw [hprod, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hle) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Finset.prod_nonneg fun S _ => pow_nonneg (h0 S) _)]

/-- **The conditional law of an earlier generation given survival, read on the process.** For
`k ≤ n`, the ratio of the mass of `{n < height, Z_k = j}` to the mass of `{n < height}` is the
probability of `Z_k = j` given `Z_n ≠ 0` for the branching process of the law. Here `Q` is proper
and the derivations from every rule carry total mass one. -/
theorem toReal_div_toReal_tsum_lt_height_eq_cond {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hcons : ∀ T, DerivationLaw.mass (G.rowsLaw Q hQ) T = 1) {k n : ℕ}
    (hkn : k ≤ n) (R : V) (j : V → ℕ) :
    (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
        DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ
        else 0).toReal /
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
        DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
      ((offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure)[|
        {ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} := by
  have hB : MeasurableSet {ω | generationVector (V := V) (Pi.single R 1) n ω ≠ 0} :=
    (measurable_generationVector _ n (measurableSet_singleton 0)).compl
  rw [toReal_tsum_lt_height_and_derivCensus_eq hQ hcons hkn R j,
    tsum_lt_height_eq_measure hQ hcons R n]
  set W := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
  have hc : (W[|{ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
      {ω | generationVector (Pi.single R 1) k ω = j} =
      (W.real {ω | generationVector (Pi.single R 1) n ω ≠ 0})⁻¹ *
        W.real {ω | generationVector (Pi.single R 1) n ω ≠ 0 ∧
          generationVector (Pi.single R 1) k ω = j} := by
    rw [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [hc, div_eq_inv_mul]
  rfl

/-- **Kesten's limit on the grammar.** At a proper law on a skeleton with irreducible critical mean
matrix `M_Q` (strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1`) and a production of
positive probability with at least two references: given a node at depth `n`, the law of the
depth-`k` census converges, as `n → ∞`, pointwise and in total variation, to the `v`-size-biased law
`j ↦ ⟨j, v⟩ Q_R(Z_k = j) / v_R`. -/
theorem tendsto_cond_derivCensus_eq_critical {Q : G.ProdFun}
    (hQ : G.IsProperLaw Q) (hM : (G.meanMatrix Q).IsIrreducible)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) (R : V) (k : ℕ) :
    let L := G.rowsLaw Q hQ
    let condMass : (V → ℕ) → ℕ → ℝ := fun j n =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧
          DerivationLaw.derivCensus τ k = j then DerivationLaw.derivMass L τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass L τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j => ((fun S => (j S : ℝ)) ⬝ᵥ v) *
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ k = j then
        DerivationLaw.derivMass L τ else 0).toReal / v R
    (∀ j : V → ℕ, Tendsto (condMass j) atTop (𝓝 (lim j))) ∧
    Tendsto (fun n => ∑' j : V → ℕ, |condMass j n - lim j|) atTop (𝓝 0) := by
  intro L condMass lim
  have hcons := forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure (isProbabilistic_offspringSystem hQ)
  have hlim : ∀ j, lim j = ((fun S => (j S : ℝ)) ⬝ᵥ v) *
      (offspringArrayLaw F.offspringMeasure).real
        {ω | generationVector (Pi.single R 1) k ω = j} / v R := fun j => by
    simp only [lim, L]
    rw [tsum_ite_derivCensus_eq_measure hQ hcons R k j]
    rfl
  have hcond : ∀ n, k ≤ n → ∀ j, ((offspringArrayLaw F.offspringMeasure)[|
      {ω | generationVector (Pi.single R 1) n ω ≠ 0}]).real
        {ω | generationVector (Pi.single R 1) k ω = j} = condMass j n := fun n hn j =>
    (toReal_div_toReal_tsum_lt_height_eq_cond hQ hcons hn R j).symm
  refine ⟨fun j => ?_, ?_⟩
  · rw [hlim j]
    exact (tendsto_cond_generationVector_eq_critical (F := F) hM hu hv hum hvm huv hnl R k
      j).congr' ((eventually_ge_atTop k).mono fun n hn => hcond n hn j)
  · refine (tendsto_tsum_abs_cond_generationVector_eq_sub_critical (F := F) hM hu hv hum hvm
      huv hnl R k).congr' ((eventually_ge_atTop k).mono fun n hn => ?_)
    exact tsum_congr fun j => by rw [hlim j, hcond n hn j]

omit [DecidableEq V] in
open scoped Classical in
/-- **The root's production given a node at depth `n`.** At a proper law with irreducible critical
mean matrix `M_Q` (strictly positive `u ᵥ* M_Q = u`, `M_Q *ᵥ v = v`, `u ⬝ᵥ v = 1`) and a production
of positive probability with at least two references, the probability that the root's production is
`p` given a node at depth `n` tends to `Q(p|R) · Σ_S c_p(S) v_S / v_R`, `c_p(S)` the number of
references of `p` to `S`. -/
theorem tendsto_root_cond_lt_height {Q : G.ProdFun} (hQ : G.IsProperLaw Q)
    (hM : (G.meanMatrix Q).IsIrreducible)
    (hnl : ∃ R, ∃ p : G.Production R, 0 < Q R p ∧ 2 ≤ ∑ S, G.mult R p S)
    {u v : V → ℝ} (hu : ∀ R, 0 < u R) (hv : ∀ R, 0 < v R) (hum : u ᵥ* G.meanMatrix Q = u)
    (hvm : G.meanMatrix Q *ᵥ v = v) (huv : u ⬝ᵥ v = 1) {R : V} (p : G.Production R) :
    Tendsto (fun n : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧ n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * (∑ S, (G.mult R p S : ℝ) * v S) / v R)) := by
  have hcons := forall_mass_rowsLaw_eq_one_of_vecMul_eq hQ hM hu hum hnl
  set F := G.offspringSystem Q hQ.1 with hFdef
  have hF : F.IsProbabilistic := isProbabilistic_offspringSystem hQ
  have : ∀ R, IsProbabilityMeasure (F.offspringMeasure R) :=
    F.isProbabilityMeasure_offspringMeasure hF
  obtain ⟨c, hc, hK⟩ := exists_pos_tendsto_smul_one_sub_iterate_genFun (F := F) hM hu hv hum
    hvm huv hnl
  have hg : genFun F.offspringMeasure = F.evalReal := funext fun y => F.genFun_offspringMeasure y
  rw [hg] at hK
  have h0 : ∀ m S, 0 ≤ F.evalReal^[m] 0 S := fun m S => F.iterate_evalReal_nonneg m S
  have h1 : ∀ m S, F.evalReal^[m] 0 S ≤ 1 := fun m S => F.iterate_evalReal_le_one hF m S
  have hnum := tendsto_natCast_mul_one_sub_prod_pow (y := fun m => 1 - F.evalReal^[m] 0) hK
    (fun S => G.mult R p S)
  simp only [Pi.sub_apply, Pi.one_apply, sub_sub_cancel] at hnum
  have hKR : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * (1 - F.evalReal^[m + 1] 0 R)) atTop
      (𝓝 (c * v R)) := by
    have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_pi_nhds.1 hK R)
    simpa using h
  have hden : Tendsto (fun m : ℕ => (m : ℝ) * (1 - F.evalReal^[m + 1] 0 R)) atTop
      (𝓝 (c * v R)) := by
    have h := hKR.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have hcv : c * v R ≠ 0 := (mul_pos hc (hv R)).ne'
  have h := ((tendsto_const_nhds (x := Q R p)).mul hnum).div hden hcv
  have hlim : Q R p * (∑ S, (G.mult R p S : ℝ) * (c • v) S) / (c * v R) =
      Q R p * (∑ S, (G.mult R p S : ℝ) * v S) / v R := by
    have hsum : ∑ S, (G.mult R p S : ℝ) * (c • v) S = c * ∑ S, (G.mult R p S : ℝ) * v S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hvR := (hv R).ne'
    have hc' := hc.ne'
    rw [hsum]
    field_simp
  rw [← hlim, ← tendsto_add_atTop_iff_nat 1]
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [tsum_root_lt_height_rowsLaw hQ hcons p m,
    toReal_tsum_lt_height_rowsLaw_of_mass_eq_one hQ hcons, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hQ.1 R p)]
  have hprod : ∏ S, ENNReal.ofReal (F.evalReal^[m] 0 S) ^ G.mult R p S =
      ENNReal.ofReal (∏ S, F.evalReal^[m] 0 S ^ G.mult R p S) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun S _ => pow_nonneg (h0 m S) _]
    exact Finset.prod_congr rfl fun S _ => (ENNReal.ofReal_pow (h0 m S) _).symm
  have hle : ∏ S, F.evalReal^[m] 0 S ^ G.mult R p S ≤ 1 :=
    Finset.prod_le_one (fun S _ => pow_nonneg (h0 m S) _) fun S _ => pow_le_one₀ (h0 m S) (h1 m S)
  rw [hprod, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.2 hle) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_ofReal (Finset.prod_nonneg fun S _ => pow_nonneg (h0 m S) _)]
  simp only [Pi.div_apply]
  rw [mul_left_comm, mul_div_mul_left _ _ hm']

/-- **The size-biased production law at an irreducible mean matrix.** When `M_Q` is irreducible and
`v > 0` satisfies `M_Q v = v`, the size-biased production law of `Q` on the one component `V` is
`p ↦ Q(p|R) · Σ_S c_p(S) v_S / v_R`, `c_p(S)` the number of references of `p` to `S`. -/
theorem sizeBiasedLaw_univ_eq_of_isIrreducible {Q : G.ProdFun}
    (hM : (G.meanMatrix Q).IsIrreducible) {v : V → ℝ} (hv : ∀ R, 0 < v R)
    (hvm : G.meanMatrix Q *ᵥ v = v) {R : V} (p : G.Production R) :
    G.sizeBiasedLaw Q Finset.univ R p = Q R p * (∑ S, (G.mult R p S : ℝ) * v S) / v R := by
  classical
  have : Nonempty V := ⟨R⟩
  have heig : ∀ i, (G.meanMatrix Q *ᵥ v) i = 1 * v i := fun i => by rw [hvm, one_mul]
  have hρ : (G.meanMatrix Q).componentRadius Finset.univ = 1 := by
    rw [Matrix.componentRadius, Finset.coe_univ, Matrix.blockOn_univ]
    exact Matrix.realRadius_eq_of_mulVec_eq hM.nonneg hv zero_le_one heig
  have hrow : ∀ (w : V → ℝ) (i : V),
      ∑ S ∈ Finset.univ, G.meanMatrix Q i S * w S = (G.meanMatrix Q *ᵥ w) i := fun w i => rfl
  have hex : ∃ w, G.IsRightPerronVectorOn Q Finset.univ w :=
    ⟨v, fun i _ => hv i, fun i _ => by rw [hrow, hρ, heig]⟩
  have hw : G.IsRightPerronVectorOn Q Finset.univ (G.rightPerronVector Q Finset.univ) := by
    rw [rightPerronVector, dif_pos hex]
    exact hex.choose_spec
  set w := G.rightPerronVector Q Finset.univ with hwdef
  have hmem : w ∈ Module.End.eigenspace (Matrix.toLin' (G.meanMatrix Q)) 1 := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
    funext i
    have := hw.2 i (Finset.mem_univ i)
    rw [hrow, hρ, one_mul] at this
    exact this
  rw [Matrix.eigenspace_eq_span hM hv heig, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hwR : 0 < w R := hw.1 R (Finset.mem_univ R)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    rw [← ht] at hwR
    exact lt_irrefl _ hwR
  rw [sizeBiasedLaw, ← hwdef, hρ, ← ht]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hvR := (hv R).ne'
  have hsum : ∑ S ∈ Finset.univ, (G.mult R p S : ℝ) * (t * v S) =
      t * ∑ S, (G.mult R p S : ℝ) * v S := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by ring
  rw [hsum]
  field_simp

end PricedGrammars.Skeleton
