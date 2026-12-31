/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.CensusPressure
public import PricedGrammars.Estimation.CorpusCounts
public import PricedGrammars.StructureChange.BlockLift
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Charge.DerivationChargeLinearity
import PricedGrammars.Classical.Probability.GaltonWatson.WeightedProgeny
import PricedGrammars.DerivationLaw.BranchingProcess.FinishingProbability
import PricedGrammars.DerivationLaw.Census.BranchingPressureGap
import PricedGrammars.StructureChange.ConstrainedForget

/-!
# The accumulated charge entering a critical rule has a tail of index one half

Take a rule `R` whose productions refer only to `R`, with a mean of exactly one reference and a
production of positive probability with at least two, and a production `p` of positive probability
whose one reference is to `R`. The size of a derivation from `R` then has a tail of order
`n ^ (-1/2)`. At a positive charge the accumulated charge lies between two multiples of the size, so
the charge that a derivation accumulates when its first production is `p` has a tail between two
positive multiples of `T ^ (-1/2)`. The module also reads the accumulated charge of a corpus off its
counts.

## Main definitions

* `Skeleton.Derivation.rootProduction` — the production applied at the root of a derivation.
* `Skeleton.chargeIfRoot` — the accumulated charge of a derivation whose root applies `p`, and `0`
  for the others.

## Main results

* `Skeleton.exists_tendsto_sqrt_mul_tail_nodeCount` — at a proper law, for a rule whose productions
  refer to no other rule, with mean number of references one and a production of positive
  probability with at least two, `√n` times the probability of more than `n` nodes tends to a
  positive number; `Skeleton.tsum_ite_lt_nodeCount_eq` — that tail as a sum over the sizes.
* `Skeleton.exists_tail_chargeIfRoot` — at a proper law and a positive charge, the probability that
  a derivation begins with `p` and accumulates at least `T` is between two positive multiples of
  `T ^ (-1/2)` for large `T`, for a production `p` of positive probability with one reference, to
  such a rule.
* `Skeleton.sum_chargeIfRoot`, `Skeleton.chargeIfRoot_nonneg`,
  `Skeleton.tsum_ite_le_chargeIfRoot` — the accumulated charge is the sum of these charges over the
  productions of the root's rule; each is nonnegative at a nonnegative charge; and at a production
  with one reference its law is read on the derivations from the referenced rule.
* `Skeleton.derivCharge_congr`, `Skeleton.derivCharge_eq_zero_of_forall_mem`,
  `Skeleton.derivCharge_sub_sum_mult_mul` — on a set of rules closed under reference the
  accumulated charge reads the charge only there; it is zero when the charge vanishes there; and at
  the charge `h(R) − Σ_S c_p(S) h(S)` a derivation from `R` accumulates `h(R)`.
* `Skeleton.sum_weight_derivCharge` — the weighted accumulated charge of a corpus is
  `Σ_R Σ_p n(R, p) φ(R, p)`, `n` its counts.

## Modeling decisions

* The accumulated charge is `BlockLift.derivCharge`, the size `DerivationLaw.nodeCount`.
* The law on the derivations is any measure that gives each derivation its probability at the proper
  law `Q`; its total mass is not assumed to be one.

## Scope

* The rule entered refers to no other rule; a critical component of several rules, or one from which
  other rules are reached, is not covered here. The size tail of a law with one critical component
  under global hypotheses is in `PricedGrammars.DerivationLaw.Census.SizeTailReducible`.
* The two constants of the charge tail are not computed.

## Tags

accumulated charge, critical rule, size tail, heavy tail, corpus counts
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace PricedGrammars.Skeleton

open BlockLift

section General

variable {V : Type*} [Fintype V] {G : Skeleton V} {Q : G.ProdFun}

/-- The tail of the size of a derivation is the sum of the masses of the larger sizes. -/
theorem tsum_ite_lt_nodeCount_eq (R : V) (n : ℕ) :
    ∑' τ : G.Derivation R, (if n < DerivationLaw.nodeCount τ then ENNReal.ofReal (τ.prob Q)
      else 0) = ∑' k, G.strataSum Q R (k + (n + 1)) 1 := by
  simp_rw [G.strataSum_eq, ENNReal.rpow_one]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun τ => ?_
  by_cases h : n < DerivationLaw.nodeCount τ
  · rw [if_pos h, tsum_eq_single (DerivationLaw.nodeCount τ - (n + 1)) fun k hk =>
      if_neg (by omega), if_pos (by omega)]
  · rw [if_neg h]
    symm
    rw [ENNReal.tsum_eq_zero]
    exact fun k => if_neg (by omega)

/-- **The tail of the size of a derivation from a critical rule of its own**: at a proper law `Q`,
let the productions of `R` refer to no other rule, let the mean number of references to `R` be one,
and let a production of positive probability have at least two. Then `√n` times the probability that
a derivation from `R` has more than `n` nodes tends to a positive number. -/
theorem exists_tendsto_sqrt_mul_tail_nodeCount (hQ : G.IsProperLaw Q) {R : V}
    (hcl : ∀ (p : G.Production R) (S : V), S ≠ R → G.mult R p S = 0)
    (hmean : ∑ p : G.Production R, (G.mult R p R : ℝ) * Q R p = 1) {p₀ : G.Production R}
    (hp₀ : 0 < Q R p₀) (h2 : 2 ≤ G.mult R p₀ R) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => √(n : ℝ) *
      (∑' τ : G.Derivation R, if n < DerivationLaw.nodeCount τ then
        ENNReal.ofReal (τ.prob Q) else 0).toReal) atTop (𝓝 c) := by
  classical
  set t : ℕ → ℝ := fun n => (G.strataSum Q R n 1).toReal
  have hone : ∑' n, G.strataSum Q R n 1 ≤ 1 := by
    have h := BranchingGap.sizeTransform_eq_tsum_strataSum Q 1 R
    simp only [ENNReal.ofReal_one, one_pow, one_mul] at h
    rw [← h, BranchingGap.sizeTransform_one, tsum_ofReal_prob_eq_ofReal_extinctionVector hQ,
      extinctionVector_eq_toReal_mass hQ, ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        ENNReal.one_ne_top (DerivationLaw.mass_le_one _ R))]
    exact DerivationLaw.mass_le_one _ R
  have hfin : ∑' n, G.strataSum Q R n 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hone
  have hfin' : ∀ n, G.strataSum Q R n 1 ≠ ⊤ := fun n => ENNReal.ne_top_of_tsum_ne_top hfin n
  have hts : Summable t := ENNReal.summable_toReal hfin
  have ht1 : ∑' n, t n ≤ 1 := by
    rw [← ENNReal.tsum_toReal_eq hfin']
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hS : ∀ s : ℝ, 0 ≤ s → s < 1 → BranchingGap.sizeTransform G Q s R =
      ENNReal.ofReal (∑' n, t n * s ^ n) := fun s h0 h1 => by
    rw [BranchingGap.sizeTransform_eq_tsum_strataSum, ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 n))
      (Summable.of_nonneg_of_le (fun n => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 n))
        (fun n => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ h0 h1.le)) hts)]
    refine tsum_congr fun n => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin' n),
      ENNReal.ofReal_pow h0, mul_comm]
  have hterm : ∀ p : G.Production R, 0 ≤ (G.mult R p R : ℝ) * (G.mult R p R - 1) * Q R p :=
    fun p => by
      rcases Nat.eq_zero_or_pos (G.mult R p R) with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ G.mult R p R := by exact_mod_cast h
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hQ.1 R p)
  set v : ℝ := ∑ p : G.Production R, (G.mult R p R : ℝ) * (G.mult R p R - 1) * Q R p
  have hv : 0 < v := by
    refine Finset.sum_pos' (fun p _ => hterm p) ⟨p₀, Finset.mem_univ _, ?_⟩
    have : (2 : ℝ) ≤ G.mult R p₀ R := by exact_mod_cast h2
    exact mul_pos (mul_pos (by linarith) (by linarith)) hp₀
  have key := GaltonWatson.tendsto_sqrt_mul_tail_of_genFun_eq (p := fun p => Q R p)
    (N := fun p : G.Production R => G.mult R p R) (w := fun _ => 1) (hQ.1 R)
    (by rw [← hQ.2 R]; exact hasSum_fintype _) (by rw [← hmean]; exact hasSum_fintype _)
    (σ := √v) (by rw [Real.sq_sqrt hv.le]; exact hasSum_fintype _) (Real.sqrt_pos.2 hv).ne'
    (m := 1) (by simpa [hQ.2 R] using hasSum_fintype fun p : G.Production R => Q R p)
    (t := t) (fun n => ENNReal.toReal_nonneg) hts ht1 (fun s h0 h1 => by
      have hx0 : 0 ≤ ∑' n, t n * s ^ n :=
        tsum_nonneg fun n => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg h0 n)
      have h := BranchingGap.sizeTransform_node hQ.1 s R
      rw [hS s h0 h1] at h
      have hp : ∀ p : G.Production R, ∏ S : V, BranchingGap.sizeTransform G Q s S ^ G.mult R p S =
          ENNReal.ofReal ((∑' n, t n * s ^ n) ^ G.mult R p R) := fun p => by
        rw [Finset.prod_eq_single R (fun S _ hS' => by rw [hcl p S hS', pow_zero]) (by simp),
          hS s h0 h1, ENNReal.ofReal_pow hx0]
      simp_rw [hp] at h
      have h' : ENNReal.ofReal (∑' n, t n * s ^ n) = ENNReal.ofReal
          (∑ p : G.Production R, Q R p * (s ^ 1 * (∑' n, t n * s ^ n) ^ G.mult R p R)) := by
        rw [h, ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (hQ.1 R p)
          (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hx0 _))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 (hQ.1 R p))]
        ring_nf
      rw [tsum_fintype (L := .unconditional (G.Production R))]
      exact (ENNReal.ofReal_eq_ofReal_iff hx0 (Finset.sum_nonneg fun p _ => mul_nonneg (hQ.1 R p)
        (mul_nonneg (pow_nonneg h0 _) (pow_nonneg hx0 _)))).1 h')
  refine ⟨_, ?_, key.2.congr fun n => ?_⟩
  · have := Real.pi_pos
    have := Real.sqrt_pos.2 hv
    positivity
  · rw [tsum_ite_lt_nodeCount_eq, ENNReal.tsum_toReal_eq fun k => hfin' _]

/-- On a set of rules closed under reference, the accumulated charge of a derivation from one of
them reads the charge only there. -/
theorem derivCharge_congr {C : Set V} (hC : ∀ R ∈ C, ∀ (p : G.Production R) (S : V),
    G.mult R p S ≠ 0 → S ∈ C) {φ ψ : G.ProdFun} (h : ∀ R ∈ C, ∀ p, φ R p = ψ R p) {R : V}
    (hR : R ∈ C) (τ : G.Derivation R) : derivCharge φ τ = derivCharge ψ τ := by
  induction τ with
  | @node R p ch ih =>
    rw [derivCharge_node, derivCharge_node, h R hR p]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i _ => ih S i ?_)
    exact hC R hR p S (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))

/-- On a set of rules closed under reference, a charge that vanishes there accumulates to zero along
a derivation from one of them. -/
theorem derivCharge_eq_zero_of_forall_mem {C : Set V} (hC : ∀ R ∈ C, ∀ (p : G.Production R)
    (S : V), G.mult R p S ≠ 0 → S ∈ C) {φ : G.ProdFun} (h : ∀ R ∈ C, ∀ p, φ R p = 0) {R : V}
    (hR : R ∈ C) (τ : G.Derivation R) : derivCharge φ τ = 0 := by
  rw [derivCharge_congr hC (ψ := fun _ _ => 0) h hR τ, derivCharge_eq_pathStat,
    Derivation.pathStat_eq]
  simp

/-- **The accumulated charge of a balance**: for any function `h` on the rules, at the charge
`h(R) - Σ_S c_p(S) h(S)` a derivation from `R` accumulates `h(R)`. -/
theorem derivCharge_sub_sum_mult_mul (h : V → ℝ) {R : V} (τ : G.Derivation R) :
    derivCharge (fun R p => h R - ∑ S, (G.mult R p S : ℝ) * h S) τ = h R := by
  induction τ with
  | @node R p ch ih =>
    rw [derivCharge_node]
    simp_rw [ih]
    simp

/-- The production applied at the root of a derivation. -/
def Derivation.rootProduction {R : V} : G.Derivation R → G.Production R
  | .node p _ => p

open Classical in
/-- **The charge of the derivations that begin with `p`**: the accumulated charge of a derivation
whose root applies `p`, and `0` for the others. -/
noncomputable def chargeIfRoot (γ : G.ProdFun) {R : V} (p : G.Production R)
    (τ : G.Derivation R) : ℝ :=
  if τ.rootProduction = p then derivCharge γ τ else 0

/-- At a nonnegative charge, the charge of the derivations that begin with `p` is nonnegative. -/
theorem chargeIfRoot_nonneg {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 ≤ γ R p) {R : V}
    (p : G.Production R) (τ : G.Derivation R) : 0 ≤ chargeIfRoot γ p τ := by
  unfold chargeIfRoot
  split_ifs
  exacts [derivCharge_eq_pathStat γ τ ▸ ChargeStatistic.pathStat_nonneg hγ τ, le_rfl]

/-- The accumulated charge is the sum of the charges by production at the root. -/
theorem sum_chargeIfRoot (γ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    ∑ p, chargeIfRoot γ p τ = derivCharge γ τ := by
  classical
  simp [chargeIfRoot]

/-- **The charge that begins with `p`, read from the referenced rule.** Let the rows `Q` be
nonnegative, let `p` be a production of a rule `s` with one reference, to a rule `R`, and let
`T > 0`. The mass of the derivations from `s` that begin with `p` and accumulate at least `T` at a
charge `γ` is `Q(p|s)` times the mass of the derivations from `R` whose accumulated charge plus
`γ(p)` is at least `T`. -/
theorem tsum_ite_le_chargeIfRoot {s R : V} {p : G.Production s} (hQ : ∀ R p, 0 ≤ Q R p)
    (hp1 : G.mult s p R = 1)
    (hp2 : ∀ T, T ≠ R → G.mult s p T = 0) (γ : G.ProdFun) {T : ℝ} (hT : 0 < T) :
    ∑' τ : G.Derivation s, (if T ≤ chargeIfRoot γ p τ then ENNReal.ofReal (τ.prob Q) else 0) =
      ENNReal.ofReal (Q s p) * ∑' σ : G.Derivation R,
        if T ≤ γ s p + derivCharge γ σ then ENNReal.ofReal (σ.prob Q) else 0 := by
  classical
  let x₀ : Σ U : V, Fin (G.mult s p U) := ⟨R, ⟨0, by rw [hp1]; exact one_pos⟩⟩
  let _ : Unique (Σ U : V, Fin (G.mult s p U)) :=
    { default := x₀
      uniq := by
        rintro ⟨U, i⟩
        have hU : U = R := by
          by_contra h
          exact absurd (hp2 U h) (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2))
        subst hU
        have hi := i.2
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        change (i : ℕ) = 0
        omega }
  rw [DerivationLaw.tsum_derivation_offspring _ (fun q c =>
    if q = p ∧ T ≤ γ s q + ∑ z, derivCharge γ (c z) then
      ENNReal.ofReal (Q s q * ∏ z, (c z).prob Q) else 0) (fun q ch => by
        have hb : chargeIfRoot γ p (.node q ch) = if q = p then
            γ s q + ∑ z : (Σ U : V, Fin (G.mult s q U)), derivCharge γ (ch z.1 z.2) else 0 := by
          rw [chargeIfRoot, derivCharge_node, Fintype.sum_sigma]
          rfl
        rw [hb, Derivation.prob_node]
        by_cases hq : q = p
        · simp only [hq, if_true, true_and]
        · simp only [hq, if_false, false_and, if_neg (not_le.2 hT)])]
  rw [Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp), ← ENNReal.tsum_mul_left,
    ← (Equiv.piUnique fun x : (Σ U : V, Fin (G.mult s p U)) => G.Derivation x.1).symm.tsum_eq]
  refine tsum_congr fun σ => ?_
  simp only [true_and, Fintype.sum_unique, Fintype.prod_unique]
  change (if T ≤ γ s p + derivCharge γ σ then ENNReal.ofReal (Q s p * σ.prob Q) else 0) =
    ENNReal.ofReal (Q s p) * if T ≤ γ s p + derivCharge γ σ then ENNReal.ofReal (σ.prob Q) else 0
  split_ifs
  · rw [ENNReal.ofReal_mul (hQ s p)]
  · rw [mul_zero]

/-- **The charge entering a critical rule has a tail of index one half.** Let `ν` be a measure
on the derivations from `s` giving each its probability at the proper law `Q`; let `p` be a
production of `s` of positive probability with one reference, to a rule `R` whose productions refer
only to `R`, with mean number of references one and a production of positive probability with at
least two. At a positive charge, the probability that a derivation begins with `p` and accumulates
at least `T` is between two positive multiples of `T ^ (-1/2)`, for all large `T`. -/
theorem exists_tail_chargeIfRoot (hQ : G.IsProperLaw Q) {s R : V} {ν : Measure (G.Derivation s)}
    (hν : ∀ τ, ν {τ} = ENNReal.ofReal (τ.prob Q)) {p : G.Production s}
    (hp0 : 0 < Q s p) (hp1 : G.mult s p R = 1) (hp2 : ∀ T, T ≠ R → G.mult s p T = 0)
    (hcl : ∀ (p : G.Production R) (S : V), S ≠ R → G.mult R p S = 0)
    (hmean : ∑ p : G.Production R, (G.mult R p R : ℝ) * Q R p = 1) {p₀ : G.Production R}
    (hp₀ : 0 < Q R p₀) (h2 : 2 ≤ G.mult R p₀ R) {γ : G.ProdFun} (hγ : G.IsPositiveCharge γ) :
    ∃ c C T₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ T, T₀ ≤ T →
      c * T ^ (-(1 / 2) : ℝ) ≤ ν.real {τ | T ≤ chargeIfRoot γ p τ} ∧
      ν.real {τ | T ≤ chargeIfRoot γ p τ} ≤ C * T ^ (-(1 / 2) : ℝ) := by
  classical
  obtain ⟨a, ha, hγa⟩ := hγ.exists_floor
  obtain ⟨b, hb, hγb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ R (p : G.Production R), γ R p ≤ b :=
    ⟨max 1 (G.maxCharge γ), lt_max_of_lt_left one_pos, fun R p =>
      (G.le_maxCharge γ R p).trans (le_max_right _ _)⟩
  obtain ⟨c₀, hc₀, hlim⟩ := exists_tendsto_sqrt_mul_tail_nodeCount hQ hcl hmean hp₀ h2
  set tl : ℕ → ℝ := fun n => (∑' τ : G.Derivation R, if n < DerivationLaw.nodeCount τ then
        ENNReal.ofReal (τ.prob Q) else 0).toReal
  have hfin : ∀ (A : G.Derivation R → Prop) [DecidablePred A],
      ∑' σ : G.Derivation R, (if A σ then ENNReal.ofReal (σ.prob Q) else 0) ≠ ⊤ := fun A _ => by
    refine ne_top_of_le_ne_top (b := ∑' σ : G.Derivation R, ENNReal.ofReal (σ.prob Q)) ?_
      (ENNReal.tsum_le_tsum fun σ => by split_ifs <;> simp)
    rw [tsum_ofReal_prob_eq_ofReal_extinctionVector hQ]
    exact ENNReal.ofReal_ne_top
  have hmeas : ∀ T : ℝ, 0 < T → ν.real {τ | T ≤ chargeIfRoot γ p τ} = Q s p *
      (∑' σ : G.Derivation R, if T ≤ γ s p + derivCharge γ σ then
        ENNReal.ofReal (σ.prob Q) else 0).toReal := fun T hT => by
    have h : ν {τ | T ≤ chargeIfRoot γ p τ} = ∑' τ : G.Derivation s,
        (if T ≤ chargeIfRoot γ p τ then ENNReal.ofReal (τ.prob Q) else 0) := by
      rw [← Measure.tsum_indicator_apply_singleton ν _ MeasurableSet.of_discrete]
      refine tsum_congr fun τ => ?_
      rw [Set.indicator_apply]
      exact if_congr Iff.rfl (hν τ) rfl
    rw [measureReal_def, h, tsum_ite_le_chargeIfRoot hQ.1 hp1 hp2 γ hT, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hp0.le]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (((tendsto_order.1 hlim).1 _ (half_lt_self hc₀)).and
    ((tendsto_order.1 hlim).2 _ (show c₀ < 2 * c₀ by linarith)))
  have hsq : ∀ T : ℝ, 0 < T → T ^ (-(1 / 2) : ℝ) = 1 / √T := fun T hT => by
    rw [Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow, one_div]
  refine ⟨Q s p * (c₀ / 2) / √(2 / a), Q s p * (2 * c₀) * √(4 * b),
    max 1 (max (a * (n₀ + 1)) (4 * b * (n₀ + 1))), by positivity, by positivity, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTa : a * (n₀ + 1) ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTb : 4 * b * (n₀ + 1) ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  rw [hmeas T hT0, hsq T hT0]
  constructor
  · -- sizes above `T / a` accumulate at least `T`
    set n : ℕ := ⌈T / a⌉₊
    have hn1 : T / a ≤ n := Nat.le_ceil _
    have hn0 : (n₀ : ℝ) + 1 ≤ T / a := by rw [le_div_iff₀ ha]; linarith
    have hn2 : (n : ℝ) ≤ 2 * (T / a) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ T / a by positivity)).le
      have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
      linarith
    have hnn : n₀ ≤ n := by
      have : (n₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := by
      have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
      linarith
    have h1 := (hn₀ n hnn).1
    have hle : tl n ≤ (∑' σ : G.Derivation R, if T ≤ γ s p + derivCharge γ σ then
        ENNReal.ofReal (σ.prob Q) else 0).toReal := by
      refine ENNReal.toReal_mono (hfin _) (ENNReal.tsum_le_tsum fun σ => ?_)
      by_cases h : n < DerivationLaw.nodeCount σ
      · have hσ := σ.mul_nodeCount_le_pathStat fun u _ => hγa u.1 u.2
        rw [← derivCharge_eq_pathStat] at hσ
        have : (n : ℝ) ≤ DerivationLaw.nodeCount σ := by exact_mod_cast h.le
        have h3 : T ≤ a * DerivationLaw.nodeCount σ := by
          rw [div_le_iff₀ ha] at hn1
          nlinarith
        rw [if_pos h, if_pos (by have := hγ s p; linarith)]
      · rw [if_neg h]
        exact bot_le
    have h4 : √(n : ℝ) ≤ √(2 / a) * √T := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (hn2.trans_eq (by ring))
    have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnpos
    have h5 : c₀ / 2 / (√(2 / a) * √T) ≤ tl n := by
      have htl : 0 ≤ tl n := ENNReal.toReal_nonneg
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc Q s p * (c₀ / 2) / √(2 / a) * (1 / √T) = Q s p * (c₀ / 2 / (√(2 / a) * √T)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans hle) hp0.le
  · -- a charge of at least `T` needs a size above `T / (4 b)`
    set n : ℕ := ⌊T / (2 * b)⌋₊
    have hq : 2 * ((n₀ : ℝ) + 1) ≤ T / (2 * b) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hn00 : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
    have hn1 : (n : ℝ) ≤ T / (2 * b) := Nat.floor_le (by positivity)
    have hn2 : T / (4 * b) ≤ n := by
      have h := (Nat.lt_floor_add_one (T / (2 * b))).le
      have e : T / (4 * b) = T / (2 * b) / 2 := by field_simp; ring
      rw [e]
      linarith
    have hnn : n₀ ≤ n := by
      have e : T / (4 * b) = T / (2 * b) / 2 := by field_simp; ring
      have : (n₀ : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn2
    have h1 := (hn₀ n hnn).2
    have hle : (∑' σ : G.Derivation R, if T ≤ γ s p + derivCharge γ σ then
        ENNReal.ofReal (σ.prob Q) else 0).toReal ≤ tl n := by
      refine ENNReal.toReal_mono (hfin _) (ENNReal.tsum_le_tsum fun σ => ?_)
      by_cases h : T ≤ γ s p + derivCharge γ σ
      · have hσ := σ.pathStat_le_mul_nodeCount fun u _ => hγb u.1 u.2
        rw [← derivCharge_eq_pathStat] at hσ
        have hbp := hγb s p
        have h3 : (n : ℝ) < DerivationLaw.nodeCount σ := by
          have h4 : T / b ≤ DerivationLaw.nodeCount σ + 1 := by
            rw [div_le_iff₀ hb]
            linarith
          have e : T / b = 2 * (T / (2 * b)) := by field_simp
          linarith
        rw [if_pos h, if_pos (by exact_mod_cast h3)]
      · rw [if_neg h]
        exact bot_le
    have h4 : √T / √(4 * b) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_div hT0.le]
      exact Real.sqrt_le_sqrt hn2
    have hsb : 0 < √(4 * b) := Real.sqrt_pos.2 (by positivity)
    have h5 : tl n ≤ 2 * c₀ * √(4 * b) / √T := by
      have htl : 0 ≤ tl n := ENNReal.toReal_nonneg
      rw [le_div_iff₀ hsT]
      rw [div_le_iff₀ hsb] at h4
      calc tl n * √T ≤ tl n * (√(n : ℝ) * √(4 * b)) := mul_le_mul_of_nonneg_left h4 htl
        _ = (√(n : ℝ) * tl n) * √(4 * b) := by ring
        _ ≤ 2 * c₀ * √(4 * b) := mul_le_mul_of_nonneg_right h1.le hsb.le
    calc _ ≤ Q s p * (2 * c₀ * √(4 * b) / √T) :=
          mul_le_mul_of_nonneg_left (hle.trans h5) hp0.le
      _ = Q s p * (2 * c₀) * √(4 * b) * (1 / √T) := by ring

end General

section Corpus

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V} {s : V}

/-- **The weighted accumulated charge of a corpus is read off its counts.** -/
theorem sum_weight_derivCharge (c : G.Corpus s) (φ : G.ProdFun) :
    ∑ i, c.weight i * derivCharge φ (c.tree i) = ∑ R, ∑ p, c.count R p * φ R p := by
  classical
  have h : ∀ i, derivCharge φ (c.tree i) = ∑ R, ∑ p : G.Production R,
      (DerivationLaw.derivProductionCount G p (c.tree i)).toReal * φ R p := fun i => by
    rw [derivCharge_eq_sum_prodCount, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun p _ => ?_
    rw [← ResidualLedger.prodCount_cast, ENNReal.toReal_natCast]
  simp_rw [h, Finset.mul_sum, Corpus.count_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

end Corpus

end PricedGrammars.Skeleton
