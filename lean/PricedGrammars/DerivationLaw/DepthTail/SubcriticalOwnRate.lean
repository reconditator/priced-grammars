/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.DepthTail.FinishingLaw
public import PricedGrammars.DerivationLaw.DepthTail.SubcriticalLimitVectors
public import PricedGrammars.DerivationLaw.Growth.LeadingClasses
import PricedGrammars.ChargedOperator.AssignMatrixPattern
import PricedGrammars.DerivationLaw.Census.SizeLawReducible
import PricedGrammars.DerivationLaw.DepthTail.DepthTailOrderAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.NearRootAnyLaw
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalGeneration
import PricedGrammars.DerivationLaw.DepthTail.SubcriticalNearRoot
import PricedGrammars.Estimation.ConditionedLawSafe

/-!
# The start and a deep generation at a rule of own rate below one, and aperiodic classes

Let `Q` be a proper law and `R` a rule whose own rate `σ` under `Q` itself, the radius of `M_Q` cut
down to `R` and the rules it reaches, satisfies `0 < σ < 1`. Then `R` and the rules it reaches
finish with probability one, and conditioning on finishing changes nothing there. The limits of the
start of the derivation and of a deep generation, given a node at depth `n`, take the form without
finishing probabilities: they are read with `M_Q` and the vectors `κ^r` of the system of `Q`.

Where the classes of radius `σ` below the rule are aperiodic the limits hold along all depths, and
the vectors `κ^r` are one vector `κ`, with `M_{Q_fin} κ = σ κ` at the rules reached.

## Main results

* `PricedGrammars.Skeleton.exists_isResidueTailFamily_of_ownRate_lt_one` — the vectors `κ^r`.
* `PricedGrammars.Skeleton.tendsto_cond_cutAtHeight_of_ownRate_lt_one`,
  `PricedGrammars.Skeleton.tendsto_cond_derivCensus_of_ownRate_lt_one`,
  `PricedGrammars.Skeleton.tendsto_root_cond_of_ownRate_lt_one` — the derivation cut at height `m`,
  generation `m` and the production of the root.
* `PricedGrammars.Skeleton.exists_tendsto_cond_generation_of_ownRate_lt_one` — generation `n`.
* `PricedGrammars.Skeleton.exists_tendsto_cond_of_aperiodic` — aperiodic classes, along all depths.

## Modeling decisions

* The vectors `κ^r` are the hypothesis `IsResidueTailFamily` on `offspringSystem`, the system of
  `Q`. At every start they are those of the system of the finite derivations
  (`isResidueTailFamily_finishingSystem_iff`).
* The aperiodic case is stated at every proper law and every rule of critical height zero, with the
  mean matrix given finishing. Aperiodic classes are those with a power of the matrix positive on
  every pair of their rules.
* Convergence in total variation is that the sum of the absolute differences tends to zero; that
  this sum converges at every `n` is stated with it.

## Scope

* Finite skeletons and proper laws. The rules that `R` does not reach are not restricted; they may
  fail to finish.
* The convergence is without a rate.

## Tags

subcritical law, conditioned derivation, conditioned generation, own rate, aperiodic
-/

@[expose] public section

open Filter MonotonePolySystem PricedGrammars.DepthTail Matrix
open scoped Topology Matrix ENNReal

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V} {R : V} {s : V → ℝ}
  {κ : ℕ → V → ℝ}

/-- For `H = 1` the limit vectors at all residues are one vector. -/
theorem IsResidueTailFamily.eq_zero_index (h : IsResidueTailFamily F R 1 s κ) (r : ℕ) :
    κ r = κ 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [h.add_period r, ih]

end PricedGrammars.DepthTail

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun} [DecidableEq V] {R : V} {H : ℕ}

/-! ### Conditioning on finishing changes nothing at an own rate below one -/

/-- A rule reached from a rule of own rate below one has own rate below one. Here `Q` is a proper
law. -/
theorem ownRate_lt_one_of_mem_reachFinset (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) {S : V} (hS : S ∈ (G.meanMatrix Q).reachFinset R) :
    ownRate (G.meanMatrix Q) S < 1 := by
  rcases Matrix.mem_reachFinset.1 hS with rfl | h
  exacts [hR, (ownRate_le_of_reachable (meanMatrix_nonneg_of_isProperLaw hQ) h).trans_lt hR]

/-- The powers of the mean matrix given finishing are those of `M_Q`, at a rule of own rate below
one. Here `Q` is a proper law. -/
theorem pow_meanMatrix_extinctionDualRows_apply (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) (n : ℕ) (T : V) :
    (G.meanMatrix (G.extinctionDualRows Q) ^ n) R T = (G.meanMatrix Q ^ n) R T := by
  induction n generalizing R with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    have hM0 := meanMatrix_nonneg_of_isProperLaw hQ
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [meanMatrix_extinctionDualRows_of_eq_one hQ
      (extinctionVector_eq_one_of_ownRate_lt_one hQ hR)]
    rcases (hM0 R S).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · rw [ih ((ownRate_le_of_reachable hM0 (Matrix.reachable_of_apply_pos h0)).trans_lt hR)]

/-- A rule of own rate below one reaches the same rules given finishing. Here `Q` is a proper law.
-/
theorem reachFinset_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    (G.meanMatrix (G.extinctionDualRows Q)).reachFinset R = (G.meanMatrix Q).reachFinset R := by
  ext T
  simp only [Matrix.mem_reachFinset, Matrix.Reachable,
    pow_meanMatrix_extinctionDualRows_apply hQ hR]

/-- The mean matrix given finishing and `M_Q` agree on the rules reached from a rule of own rate
below one. Here `Q` is a proper law. -/
theorem reachedMatrix_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    reachedMatrix (G.meanMatrix (G.extinctionDualRows Q)) R = reachedMatrix (G.meanMatrix Q) R := by
  ext S T
  rw [reachedMatrix, reachedMatrix, reachFinset_meanMatrix_extinctionDualRows hQ hR]
  by_cases hS : S ∈ (G.meanMatrix Q).reachFinset R
  · rw [rowsOn_apply_of_mem hS, rowsOn_apply_of_mem hS, meanMatrix_extinctionDualRows_of_eq_one hQ
      (extinctionVector_eq_one_of_ownRate_lt_one hQ (ownRate_lt_one_of_mem_reachFinset hQ hR hS))]
  · rw [rowsOn_apply_of_notMem hS, rowsOn_apply_of_notMem hS]

/-- The own rate given finishing is the own rate, where the latter is below one. Here `Q` is a
proper law. -/
theorem ownRate_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    ownRate (G.meanMatrix (G.extinctionDualRows Q)) R = ownRate (G.meanMatrix Q) R := by
  rw [ownRate, ownRate, reachedMatrix_meanMatrix_extinctionDualRows hQ hR]

/-- The own height given finishing is the own height, at a rule of own rate below one. Here `Q` is a
proper law. -/
theorem ownHeight_meanMatrix_extinctionDualRows (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) :
    ownHeight (G.meanMatrix (G.extinctionDualRows Q)) R = ownHeight (G.meanMatrix Q) R := by
  rw [← ruleHeight_smul_reachedMatrix_self (meanMatrix_extinctionDualRows_nonneg hQ),
    ← ruleHeight_smul_reachedMatrix_self (meanMatrix_nonneg_of_isProperLaw hQ),
    reachedMatrix_meanMatrix_extinctionDualRows hQ hR, ownRate_meanMatrix_extinctionDualRows hQ hR]

/-- A rule of own rate below one has critical height zero. Here `Q` is a proper law. -/
theorem criticalHeight_eq_zero_of_ownRate_lt_one (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) : G.criticalHeight Q R = 0 :=
  (ownRate_extinctionDualRows_lt_one_iff hQ R).1
    (by rwa [ownRate_meanMatrix_extinctionDualRows hQ hR])

/-- The iterates of the system of the finite derivations are those of the system of `Q`, at a rule
of own rate below one. Here `Q` is a proper law. -/
theorem iterate_evalReal_finishingSystem (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) (s : V → ℝ) (n : ℕ) :
    (G.finishingSystem Q hQ).evalReal^[n] s R = (G.offspringSystem Q hQ.1).evalReal^[n] s R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih =>
    have hq := extinctionVector_eq_one_of_ownRate_lt_one hQ hR
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (Fintype.sum_option (α := G.Production R) _).trans ?_
    have h0 : (G.finishingLaw Q R none : ℝ) = 0 := by
      simp only [finishingLaw, hq, one_ne_zero, if_false]
    refine (congrArg₂ (· + ·) (mul_eq_zero_of_left h0 _) (Finset.sum_congr rfl fun p _ =>
      ?_)).trans (zero_add _)
    change G.extinctionDualRows Q R p * ∏ S, _ ^ G.mult R p S = Q R p * ∏ S, _ ^ G.mult R p S
    rw [extinctionDualRows_eq_of_extinctionVector_eq_one hQ hq]
    rcases (hQ.1 R p).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, zero_mul]
    · refine congrArg _ (Finset.prod_congr rfl fun S _ => ?_)
      by_cases hS : G.mult R p S = 0
      · rw [hS, pow_zero, pow_zero]
      · rw [ih ((ownRate_le_of_reachable (meanMatrix_nonneg_of_isProperLaw hQ)
          (Matrix.reachable_of_apply_pos (meanMatrix_pos_of_pos_of_mult_ne_zero (hQ.1 _) hp
              hS))).trans_lt hR)]

/-- **The limit vectors of the system of `Q` are those of the system of its finite derivations**, at
a rule of own rate below one. Here `Q` is a proper law. -/
theorem isResidueTailFamily_finishingSystem_iff (hQ : G.IsProperLaw Q)
    (hR : ownRate (G.meanMatrix Q) R < 1) {s : V → ℝ} {κ : ℕ → V → ℝ} :
    IsResidueTailFamily (G.finishingSystem Q hQ) R H s κ ↔
      IsResidueTailFamily (G.offspringSystem Q hQ.1) R H s κ := by
  have hM := meanMatrix_finishingSystem hQ
  have hreach := reachFinset_meanMatrix_extinctionDualRows hQ hR
  have hsc : ownScale (G.meanMatrix (G.extinctionDualRows Q)) R = ownScale (G.meanMatrix Q) R := by
    funext n
    rw [ownScale, ownScale, ownRate_meanMatrix_extinctionDualRows hQ hR,
      ownHeight_meanMatrix_extinctionDualRows hQ hR]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hM, hreach] at h1 h2
    refine ⟨fun r S hS => (h1 r S hS).congr fun m => ?_, h2⟩
    rw [iterate_evalReal_finishingSystem hQ (ownRate_lt_one_of_mem_reachFinset hQ hR hS), hsc]
    rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun r S hS => ?_, fun r S hS => ?_⟩
    · rw [hM, hreach] at hS
      refine (h1 r S hS).congr fun m => ?_
      rw [iterate_evalReal_finishingSystem hQ (ownRate_lt_one_of_mem_reachFinset hQ hR hS), hM, hsc]
      rfl
    · rw [hM, hreach] at hS
      exact h2 r S hS

/-- The probability of a cut derivation is unchanged by conditioning on finishing, at a rule of own
rate below one. Here `Q` is a proper law. -/
theorem CutDerivation.prob_extinctionDualRows_of_ownRate_lt_one (hQ : G.IsProperLaw Q) {m : ℕ}
    {R : V} (c : G.CutDerivation m R) (hR : ownRate (G.meanMatrix Q) R < 1) :
    c.prob (G.extinctionDualRows Q) = c.prob Q := by
  induction c with
  | pending => rfl
  | @node m R p ch ih =>
    change G.extinctionDualRows Q R p * ∏ c : Σ S : V, Fin (G.mult R p S), _ =
      Q R p * ∏ c : Σ S : V, Fin (G.mult R p S), _
    rw [extinctionDualRows_eq_of_extinctionVector_eq_one hQ
      (extinctionVector_eq_one_of_ownRate_lt_one hQ hR)]
    rcases (hQ.1 R p).eq_or_lt with hp | hp
    · rw [← hp, zero_mul, zero_mul]
    · exact congrArg _ (Finset.prod_congr rfl fun c _ => ih c.1 c.2
        ((ownRate_le_of_reachable (meanMatrix_nonneg_of_isProperLaw hQ)
          (Matrix.reachable_of_apply_pos (meanMatrix_pos_of_pos_of_mult_ne_zero (hQ.1 _) hp
            (Fin.pos c.2).ne'))).trans_lt hR))

/-! ### The limits at an own rate below one -/

section

variable (hQ : G.IsProperLaw Q) (hR : ownRate (G.meanMatrix Q) R < 1)
  (hσ : 0 < ownRate (G.meanMatrix Q) R) (hH : 0 < H)
  (hP : IsPeriodMultiple ((ownRate (G.meanMatrix Q) R)⁻¹ • reachedMatrix (G.meanMatrix Q) R) H)

include hR hσ hH hP

/-- **The limit vectors at a rule of own rate below one.** Let `0 < σ < 1` be the own rate of `R`
under the proper law `Q`, `d` its own height and `H ≥ 1` a common multiple of the periods of the
classes of radius `σ` that `R` reaches. There are vectors `κ^r ≥ 0`, one for each residue modulo
`H`: at `R` and every rule `S` it reaches, the probability of a node at depth `n` over
`n ^ (d - 1) σ ^ n` tends to `κ^r_S` along `n = H t + r`; `κ^r` is positive exactly at those of
these rules with the own rate and the own height of `R`; and `M_Q κ^r = σ κ^{r + 1}` there, `M_Q`
the mean matrix of `Q`. -/
theorem exists_isResidueTailFamily_of_ownRate_lt_one :
    let M := G.meanMatrix Q
    ∃ κ : ℕ → V → ℝ, IsResidueTailFamily (G.offspringSystem Q hQ.1) R H 0 κ ∧
      (∀ r S, 0 ≤ κ r S) ∧ (∀ r, κ (r + H) = κ r) ∧
      (∀ r, ∀ S ∈ M.reachFinset R, Tendsto (fun t : ℕ =>
        (∑' τ : G.Derivation S, if H * t + r < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (((H * t + r : ℕ) : ℝ) ^ (ownHeight M R - 1) * ownRate M R ^ (H * t + r))) atTop
          (𝓝 (κ r S))) ∧
      (∀ r S, 0 < κ r S ↔ S ∈ M.reachFinset R ∧ ownRate M S = ownRate M R ∧
        ownHeight M S = ownHeight M R) ∧
      ∀ r, ∀ S ∈ M.reachFinset R, (M *ᵥ κ r) S = ownRate M R * κ (r + 1) S := by
  intro M
  have hF := isProbabilistic_offspringSystem hQ
  have hM : (G.offspringSystem Q hQ.1).meanMatrix = G.meanMatrix Q := rfl
  have hσ' := hσ
  have hR' := hR
  rw [← hM] at hσ' hR' hP
  obtain ⟨κ, hκ⟩ := exists_isResidueTailFamily (s := 0) hF hσ' hR' hH hP (fun _ => le_rfl)
    fun _ => zero_le_one
  have h0 : ∀ r S, 0 ≤ κ r S := hκ.nonneg hF (fun _ => le_rfl) fun _ => zero_le_one
  have h1 := hκ.pos_iff hF hσ' hR' hH hP
  have h2 := fun r S hS => hκ.mulVec_apply hF hσ' hR' hH r (S := S) hS
  have h3 := hκ.tendsto
  simp only [hM, ownScale] at h1 h2 h3
  refine ⟨κ, hκ, h0, hκ.add_period, fun r S hS => ?_, h1, h2⟩
  have hdeep : ∀ n, (∑' τ : G.Derivation S, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal =
        1 - (G.offspringSystem Q hQ.1).evalReal^[n] 0 S := fun n => by
    rw [toReal_tsum_lt_height_eq_sub hQ, extinctionVector_eq_one_of_ownRate_lt_one hQ
      (ownRate_lt_one_of_mem_reachFinset hQ hR hS)]
  simp only [hdeep]
  exact h3 r S hS

variable {κ : ℕ → V → ℝ} (hκ : IsResidueTailFamily (G.offspringSystem Q hQ.1) R H 0 κ)

include hκ

open scoped Classical in
/-- **The derivation near its root, given a node at depth `n`**, at a rule `R` of own rate `σ` with
`0 < σ < 1` under the proper law `Q`: along `n = H t + (r + m)` the law of the derivation cut at
height `m` converges, at every cut derivation and in total variation, to
`c ↦ c.prob Q · ⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`, `j` the number of labels of `c` at the cut by rule;
the limit sums to one. Here `H ≥ 1` is a common multiple of the periods of the classes of radius `σ`
that `R` reaches, and `κ^r` is the family of limit vectors of the system of `Q` at the start `0`. -/
theorem tendsto_cond_cutAtHeight_of_ownRate_lt_one (m r : ℕ) :
    let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : G.CutDerivation m R → ℝ := fun c =>
      c.prob Q * (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ r) /
        (ownRate (G.meanMatrix Q) R ^ m * κ (r + m) R))
    HasSum lim 1 ∧
    (∀ c, Tendsto (fun t => condMass (H * t + (r + m)) c) atTop (𝓝 (lim c))) ∧
    (∀ n, Summable fun c => |condMass n c - lim c|) ∧
    Tendsto (fun t => ∑' c, |condMass (H * t + (r + m)) c - lim c|) atTop (𝓝 0) := by
  have hq := extinctionVector_eq_one_of_ownRate_lt_one hQ hR
  have e := ownRate_meanMatrix_extinctionDualRows hQ hR
  have h := tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero hQ
    (criticalHeight_eq_zero_of_ownRate_lt_one hQ hR) (by rwa [e]) hH
    (by rwa [e, reachedMatrix_meanMatrix_extinctionDualRows hQ hR])
    ((isResidueTailFamily_finishingSystem_iff hQ hR).2 hκ) m r
  have hprob : ∀ c : G.CutDerivation m R,
      c.prob Q * ∏ S, G.extinctionVector Q S ^ c.bottomCensus S = c.prob Q := fun c => by
    rw [← CutDerivation.prob_extinctionDualRows_mul hQ, hq, mul_one,
      CutDerivation.prob_extinctionDualRows_of_ownRate_lt_one hQ c hR]
  simp only [hprob, hq, div_one, e] at h
  exact h

/-- **Generation `m`, given a node at depth `n`**, at a rule `R` of own rate `σ` with `0 < σ < 1`
under the proper law `Q`: along `n = H t + (r + m)` its law converges, at every vector of counts and
in total variation, to `j ↦ Q_R(gen_m = j) ⟨j, κ^r⟩ / (σ ^ m κ^{r + m}_R)`; the limit sums to one.
Here `H ≥ 1` is a common multiple of the periods of the classes of radius `σ` that `R` reaches, and
`κ^r` is the family of limit vectors of the system of `Q` at the start `0`. -/
theorem tendsto_cond_derivCensus_of_ownRate_lt_one (m r : ℕ) :
    let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ m = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    let lim : (V → ℕ) → ℝ := fun j =>
      (∑' τ : G.Derivation R, if DerivationLaw.derivCensus τ m = j then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal *
        (((fun S => (j S : ℝ)) ⬝ᵥ κ r) / (ownRate (G.meanMatrix Q) R ^ m * κ (r + m) R))
    HasSum lim 1 ∧
    (∀ j, Tendsto (fun t => condMass (H * t + (r + m)) j) atTop (𝓝 (lim j))) ∧
    (∀ n, Summable fun j => |condMass n j - lim j|) ∧
    Tendsto (fun t => ∑' j, |condMass (H * t + (r + m)) j - lim j|) atTop (𝓝 0) := by
  have e := ownRate_meanMatrix_extinctionDualRows hQ hR
  have h := tendsto_cond_derivCensus_of_criticalHeight_eq_zero hQ
    (criticalHeight_eq_zero_of_ownRate_lt_one hQ hR) (by rwa [e]) hH
    (by rwa [e, reachedMatrix_meanMatrix_extinctionDualRows hQ hR])
    ((isResidueTailFamily_finishingSystem_iff hQ hR).2 hκ) m r
  simp only [extinctionVector_eq_one_of_ownRate_lt_one hQ hR, div_one, e] at h
  exact h

open scoped Classical in
/-- **The production of the root, given a node at depth `n`**, at a rule `R` of own rate `σ` with
`0 < σ < 1` under the proper law `Q`: along `n = H t + (r + 1)` the probability that the root
applies the production `p` tends to `Q(p|R) Σ_S c_p(S) κ^r_S / (σ κ^{r + 1}_R)`. Here `c_p(S)` is
the number of references of `p` to `S`, `H ≥ 1` is a common multiple of the periods of the classes
of radius `σ` that `R` reaches, and `κ^r` is the family of limit vectors of the system of `Q` at the
start `0`. -/
theorem tendsto_root_cond_of_ownRate_lt_one (r : ℕ) (p : G.Production R) :
    Tendsto (fun t : ℕ =>
        (∑' τ : G.Derivation R, if (∃ ch, τ = .node p ch) ∧
            H * t + (r + 1) < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if H * t + (r + 1) < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal) atTop
      (𝓝 (Q R p * ((∑ S, (G.mult R p S : ℝ) * κ r S) /
          (ownRate (G.meanMatrix Q) R * κ (r + 1) R)))) := by
  have e := ownRate_meanMatrix_extinctionDualRows hQ hR
  have h := tendsto_root_cond_of_criticalHeight_eq_zero hQ
    (criticalHeight_eq_zero_of_ownRate_lt_one hQ hR) (by rwa [e]) hH
    (by rwa [e, reachedMatrix_meanMatrix_extinctionDualRows hQ hR])
    ((isResidueTailFamily_finishingSystem_iff hQ hR).2 hκ) r p
  rwa [← extinctionDualRows_apply, extinctionDualRows_eq_of_extinctionVector_eq_one hQ
    (extinctionVector_eq_one_of_ownRate_lt_one hQ hR), e] at h

/-- **The limit law of a deep generation, given a node at depth `n`**, at a rule `R` of own rate `σ`
with `0 < σ < 1` under the proper law `Q`. Along `n = H t + r` the law of generation `n` itself
converges, at every vector of counts and in total variation, to a probability law `ν` with
`ν(0) = 0` and a finite mean, whose generating function at a point `s` of the unit cube is
`1 - g^r_R / κ^r_R`, `g^r` the limit vectors of the system of `Q` at the start `s`. Here `H ≥ 1` is
a common multiple of the periods of the classes of radius `σ` that `R` reaches, and `κ^r` is the
family of limit vectors of the system of `Q` at the start `0`. -/
theorem exists_tendsto_cond_generation_of_ownRate_lt_one (r : ℕ) :
    let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
      (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal /
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
          DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ ν : (V → ℕ) → ℝ, (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧ ν 0 = 0 ∧
      (∀ j, Tendsto (fun t => condMass (H * t + r) j) atTop (𝓝 (ν j))) ∧
      (∀ n, Summable fun j => |condMass n j - ν j|) ∧
      Tendsto (fun t => ∑' j, |condMass (H * t + r) j - ν j|) atTop (𝓝 0) ∧
      (∀ s : V → ℝ, (∀ S, s S ∈ Set.Icc (0 : ℝ) 1) →
        ∃ g, IsResidueTailFamily (G.offspringSystem Q hQ.1) R H s g ∧
          HasSum (fun j => ν j * ∏ S, s S ^ j S) (1 - g r R / κ r R)) ∧
      Summable fun j => ν j * ∑ S, (j S : ℝ) := by
  have e := ownRate_meanMatrix_extinctionDualRows hQ hR
  have h := exists_tendsto_cond_generation_of_criticalHeight_eq_zero hQ
    (criticalHeight_eq_zero_of_ownRate_lt_one hQ hR) (by rwa [e]) hH
    (by rwa [e, reachedMatrix_meanMatrix_extinctionDualRows hQ hR])
    ((isResidueTailFamily_finishingSystem_iff hQ hR).2 hκ) r
  simp only [isResidueTailFamily_finishingSystem_iff hQ hR] at h
  exact h

end

/-! ### Aperiodic classes: the limits along all depths -/

open scoped Classical in
/-- **Aperiodic classes: the limits hold along all depths.** `Q` is a proper law and `R` a rule of
critical height zero; its own rate `σ` in the mean matrix `M_{Q_fin}` given finishing is positive,
and every class of radius `σ` that `R` reaches is aperiodic. There are one vector `κ ≥ 0`, positive
at `R`, with `M_{Q_fin} κ = σ κ` at `R` and the rules it reaches, and one probability law `ν` on the
vectors of counts, with `ν(0) = 0`, such that as `n → ∞`, given that the derivation finishes and has
a node at depth `n`: the law of the derivation cut at height `m` converges, for every `m`, at every
cut derivation and in total variation, to
`c ↦ (c.prob Q · Π_S q_S ^ j_S / q_R) ⟨j, κ⟩ / (σ ^ m κ_R)`, `j` the number of labels of `c` at the
cut by rule and `q` the finishing probabilities; and the law of generation `n` converges to `ν`, in
the same two senses. -/
theorem exists_tendsto_cond_of_aperiodic (hQ : G.IsProperLaw Q) (hR : G.criticalHeight Q R = 0)
    (hσ : 0 < ownRate (G.meanMatrix (G.extinctionDualRows Q)) R)
    (hap : ∀ C, IsLeadingClass (G.meanMatrix (G.extinctionDualRows Q)) R C → ∃ k, 0 < k ∧
      ∀ a ∈ C, ∀ b ∈ C, 0 < (G.meanMatrix (G.extinctionDualRows Q) ^ k) a b) :
    let M := G.meanMatrix (G.extinctionDualRows Q)
    let deep : ℕ → ℝ := fun n => (∑' τ : G.Derivation R, if n < DerivationLaw.height τ then
      DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal
    ∃ (κ : V → ℝ) (ν : (V → ℕ) → ℝ), (∀ S, 0 ≤ κ S) ∧ 0 < κ R ∧
      (∀ S ∈ M.reachFinset R, (M *ᵥ κ) S = ownRate M R * κ S) ∧
      (∀ m : ℕ,
        let condMass : ℕ → G.CutDerivation m R → ℝ := fun n c =>
          (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ τ.cutAtHeight m = c then
            DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / deep n
        let lim : G.CutDerivation m R → ℝ := fun c =>
          c.prob Q * (∏ S, G.extinctionVector Q S ^ c.bottomCensus S) / G.extinctionVector Q R *
            (((fun S => (c.bottomCensus S : ℝ)) ⬝ᵥ κ) / (ownRate M R ^ m * κ R))
        (∀ c, Tendsto (fun n => condMass n c) atTop (𝓝 (lim c))) ∧
        (∀ n, Summable fun c => |condMass n c - lim c|) ∧
        Tendsto (fun n => ∑' c, |condMass n c - lim c|) atTop (𝓝 0)) ∧
      (∀ j, 0 ≤ ν j) ∧ HasSum ν 1 ∧ ν 0 = 0 ∧
      let condMass : ℕ → (V → ℕ) → ℝ := fun n j =>
        (∑' τ : G.Derivation R, if n < DerivationLaw.height τ ∧ DerivationLaw.derivCensus τ n = j
          then DerivationLaw.derivMass (G.rowsLaw Q hQ) τ else 0).toReal / deep n
      (∀ j, Tendsto (fun n => condMass n j) atTop (𝓝 (ν j))) ∧
      (∀ n, Summable fun j => |condMass n j - ν j|) ∧
      Tendsto (fun n => ∑' j, |condMass n j - ν j|) atTop (𝓝 0) := by
  intro M deep
  have hM0 := meanMatrix_extinctionDualRows_nonneg hQ
  have hP := (isLeadingPeriodMultiple_iff hM0 hσ one_pos).1
    ((isLeadingPeriodMultiple_one_iff hM0 hσ).2 hap)
  obtain ⟨κ, hκ, hκ0, -, -, hpos, hmul⟩ :=
    exists_isResidueTailFamily_of_criticalHeight_eq_zero hQ hR hσ one_pos hP
  have hall := hκ.eq_zero_index
  obtain ⟨ν, hν0, hν1, hνz, hν, hsm, htv, -, -⟩ :=
    exists_tendsto_cond_generation_of_criticalHeight_eq_zero hQ hR hσ one_pos hP hκ 0
  simp only [one_mul, Nat.add_zero] at hν htv
  refine ⟨κ 0, ν, hκ0 0, (hpos 0 R).2 ⟨Matrix.self_mem_reachFinset _ R, rfl, rfl⟩, fun S hS => by
    rw [hmul 0 S hS, hall], fun m => ?_, hν0, hν1, hνz, ?_⟩
  · obtain ⟨-, h1, h3, h2⟩ :=
      tendsto_cond_cutAtHeight_of_criticalHeight_eq_zero hQ hR hσ one_pos hP hκ m 0
    simp only [one_mul, Nat.zero_add, hall m] at h1 h2 h3
    exact ⟨fun c => (tendsto_add_atTop_iff_nat m).1 (h1 c), h3,
      (tendsto_add_atTop_iff_nat m).1 h2⟩
  · exact ⟨fun j => by convert hν j, fun n => by convert hsm n, by convert htv⟩

end PricedGrammars.Skeleton
