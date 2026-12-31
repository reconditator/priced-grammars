/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Visitation.ChargePointedMeasure
public import PricedGrammars.DerivationLaw.Visitation.ChargePointedSpine
import PricedGrammars.Classical.Probability.CoveringTimeLaw
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.DerivationLaw.Moments.PricedAccumulatedCharge
import PricedGrammars.DerivationLaw.Moments.PricedStatisticMean
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment

/-!
# The spinal decomposition of the charge-pointed law

At every priced grammar (every positive charge and every share vector) on a skeleton, this module
reads the charge-pointed law on the marked derivations from a rule `s`
(`Skeleton.PricedGrammar.chargePointedLaw`) through the split of a marked derivation along the path
from the root to the mark (`Skeleton.markedSplitMeasurableEquiv`). The path, read production by
production, is the spine: a killed chain on rules which at a node of rule `R` applies the production
`p` with probability `m_p/n_R`, then stops with probability `γ(p)/Γ̄(p)` or moves to a reference
of `p` to a rule `S` with probability `Γ̄(S)/Γ̄(p)` per reference. Given the path, the
derivations at the references off the path and at the references of the production at the mark
are independent, each with the derivation law of the pricing output from the referenced rule.
The marked node is the chain's stopping node, its depth is the chain's lifetime, and the rules
along the path are the chain's trajectory under the spine kernel `𝔎` with its killing.

## Main results

All results below hold on a skeleton, at
every charge and every share vector of the priced grammar; productivity is not assumed. The law
of the split from `R` is the pushforward of the charge-pointed law from `R` under
`Skeleton.markedSplitMeasurableEquiv R`.

* `Skeleton.PricedGrammar.map_chargePointedLaw_stop`,
  `Skeleton.PricedGrammar.map_chargePointedLaw_step` — **one step of the spine**: the split that
  marks the root of `node p ch` has probability `(m_p/n_R)·(γ(p)/Γ̄(p))·Π_c P(ch c)`; the split
  that leaves `R` through `p` and its reference `c` to the rule `S`, with derivations `off` at the
  other references and split data `rest` from `S`, has probability
  `(m_p/n_R)·(Γ̄(S)/Γ̄(p))·Π_{c' ≠ c} P(off c')` times the probability of `rest` under the law of
  the split from `S`.
* `Skeleton.PricedGrammar.map_chargePointedLaw_apply` — the mass of a set of split data whose
  membership reads, at a mark at the root, only the production applied there, and, at a first
  step, only the production, the reference and the split data that follow: the off-path derivations
  integrate out.
* `Skeleton.PricedGrammar.map_chargePointedLaw_path` — **the path law**: the path to the mark is
  a given path and the mark applies a given production with the probability of that run of the
  spine.
* `Skeleton.PricedGrammar.chargePointedLaw_markStopping` — **the stopping law**: the mark
  applies `p ∈ R` with probability `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p)) = t_s(p)·γ(p)/Γ̄(s)` and
  is labelled `R` with probability `Σ_k 𝔎^k(s, R)·kill(R) = v_s(R)·d(R)/Γ̄(s)`.
* `Skeleton.PricedGrammar.manyToOne_chargePointedLaw` — **many-to-one**: for every statistic
  `F ≥ 0` of a marked derivation, `𝔼[Σ_{u ∈ τ} γ(p_u)·F(τ, u)] = Γ̄(s)·𝔼[F]`, the right mean
  under the charge-pointed law.
* `Skeleton.PricedGrammar.chargePointedLaw_depth`,
  `Skeleton.PricedGrammar.lintegral_depth_chargePointedLaw` — **the depth of the mark**: it is at
  least `k` with probability `Σ_R 𝔎^k(s, R)`, and its mean is `Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`.
* `Skeleton.PricedGrammar.chargePointedLaw_trajectory` — **the rules along the path**: they are
  `s, R₁, …, R_k` with probability `𝔎(s, R₁)⋯𝔎(R_{k−1}, R_k)·kill(R_k)`.

## Modeling decisions

* **The law of the split is a pushforward.** The split of a marked derivation
  (`DerivationNodes.Node.spineSplit`) is a bijection onto the split data
  (`Skeleton.markedSplit`), so the law of the split is the image of the charge-pointed law. Both
  types are countable with the discrete σ-algebra, so a law on the split data is its point masses,
  and the factorisation of the point masses is the independence of the pieces of the split and
  their laws.
* **The spine's probabilities are read off the pricing.** The production choice `m_p/n_R`, the
  stopping probability `γ(p)/Γ̄(p)` and the move probability `Γ̄(S)/Γ̄(p)` are quotients of the
  share vector, the charge and the solved charges; they arise from the identity
  `P(p | R)·Γ̄(p) = m_p·Γ̄(R)/n_R` of the pricing output
  (`Skeleton.PricedGrammar.output_eq_shares_mul`).
  Nothing is drawn from the charge-pointed law or installed: it is a reading of the pricing
  output and the charge.
* **Real numbers inside `[0, ∞]`.** Probabilities are stated as `ENNReal.ofReal` of real
  expressions; the series over `k` are real `tsum`s, summable since the Green function of the
  spine kernel converges (`Skeleton.PricedGrammar.hasSum_spineKernel_pow`). The mark production
  `none` is given `0`.
* **Paths, depths and trajectories as lists.** The path is a list of steps (rule, production,
  reference); the depth is `DerivationNodes.Node.depth`, the length of the path
  (`DerivationNodes.Node.length_path`); the rules along the path are the parents' rules of its
  steps followed by the rule of the mark.

## Scope

* Independence is stated as the factorisation of point masses on the countable split type, not
  through `ProbabilityTheory.iIndepFun`.
* The mean depth is a lower integral in `[0, ∞]`; it is finite because the right side is a real
  number, but no higher moment of the depth is computed.

## Tags

charge-pointed law, spine, spinal decomposition, many-to-one, killed Markov chain, depth,
trajectory, size-biased law
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PricedGrammars

namespace DerivationNodes

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **The path to a node has as many steps as the node's depth.** -/
theorem Node.length_path {R : V} {t : G.Derivation R} (u : Node t) : u.path.length = u.depth := by
  induction u with
  | root _ => rfl
  | child _ _ _ ih => exact congrArg (· + 1) ih

end DerivationNodes

namespace Skeleton

open DerivationNodes

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Skeleton V}

/-- The charge at the mark of a reconstructed marked derivation is the charge of the production
at the mark of the split. -/
theorem SpineSplit.markCharge_glue (γ : G.ProdFun) {R : V} (y : G.SpineSplit R) :
    MarkedDerivation.markCharge γ y.glue =
      y.markProd.elim 0 fun e => ENNReal.ofReal (γ e.1 e.2) := by
  rw [MarkedDerivation.markCharge, ← Node.markProd_spineSplit, spineSplit_glue]

namespace PricedGrammar

omit [DecidableEq V] in
/-- **The output read through the spine**: `P(p | R) = (m_p/n_R)·(Γ̄(R)/Γ̄(p))` at every priced
grammar. -/
theorem output_eq_shares_mul (P : G.PricedGrammar) (R : V) (p : G.Production R) :
    P.output R p =
      P.shares R p / (G.n R : ℝ) * (P.solvedCharge R / P.prodSolvedCharge R p) := by
  have h := P.output_mul_prodSolvedCharge R p
  have hp : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  field_simp
  linear_combination h

omit [DecidableEq V] in
/-- The families of derivations at the references of a production, independent at the references
under the pricing output, have total mass one. -/
theorem tsum_ofReal_prod_prob (P : G.PricedGrammar) {R : V} (p : G.Production R) :
    ∑' ch : (∀ S : V, Fin (G.mult R p S) → G.Derivation S),
      ENNReal.ofReal (∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P.output) = 1 := by
  classical
  rw [← (Equiv.piCurry fun (S : V) (_ : Fin (G.mult R p S)) => G.Derivation S).tsum_eq]
  calc _ = ∑' f : (∀ c : Σ S : V, Fin (G.mult R p S), G.Derivation c.1),
        ∏ c, ENNReal.ofReal ((f c).prob P.output) := by
        refine tsum_congr fun f => ?_
        rw [ENNReal.ofReal_prod_of_nonneg fun c _ =>
          Derivation.prob_nonneg P.output_isProperLaw.1 _]
        exact Finset.prod_congr rfl fun c _ => by cases c; rfl
    _ = ∏ c : Σ S : V, Fin (G.mult R p S), ∑' τ : G.Derivation c.1,
        ENNReal.ofReal (τ.prob P.output) :=
        ENNReal.tsum_pi_prod (β := fun c : Σ S : V, Fin (G.mult R p S) => G.Derivation c.1)
          (fun _ τ => ENNReal.ofReal (τ.prob P.output))
    _ = 1 := Finset.prod_eq_one fun c _ =>
        tsum_ofReal_prob_eq_one P.output_isProperLaw P.isSubcriticalLaw_output c.1

/-- The families of derivations at the references of a production other than one, independent at
the references under the pricing output, have total mass one. -/
theorem tsum_ofReal_prod_prob_ne (P : G.PricedGrammar) {R : V} (p : G.Production R)
    (c : Σ S : V, Fin (G.mult R p S)) :
    ∑' off : (∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1),
      ENNReal.ofReal (∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c},
        (off c'.1 c'.2).prob P.output) = 1 := by
  let e : (∀ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c}, G.Derivation c'.1.1) ≃
      (∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1) :=
    { toFun := fun f c' h => f ⟨c', h⟩
      invFun := fun g c' => g c'.1 c'.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq]
  calc _ = ∑' f : (∀ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c}, G.Derivation c'.1.1),
        ∏ c', ENNReal.ofReal ((f c').prob P.output) := by
        refine tsum_congr fun f => ?_
        exact ENNReal.ofReal_prod_of_nonneg fun c _ =>
          Derivation.prob_nonneg P.output_isProperLaw.1 _
    _ = ∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c}, ∑' τ : G.Derivation c'.1.1,
        ENNReal.ofReal (τ.prob P.output) :=
        ENNReal.tsum_pi_prod
          (β := fun c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c} => G.Derivation c'.1.1)
          (fun _ τ => ENNReal.ofReal (τ.prob P.output))
    _ = 1 := Finset.prod_eq_one fun c' _ =>
        tsum_ofReal_prob_eq_one P.output_isProperLaw P.isSubcriticalLaw_output c'.1.1

/-- **One step of the spine: the mark.** The split that marks the root of `node p ch` has
probability `(m_p/n_R)·(γ(p)/Γ̄(p))` (the spine applies `p` and stops) times `Π_c P(ch c)` (the
references of `p` hold independent derivations under the pricing output). -/
theorem map_chargePointedLaw_stop (P : G.PricedGrammar) (R : V)
    (p : G.Production R) (ch : ∀ S : V, Fin (G.mult R p S) → G.Derivation S) :
    Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R)
        {SpineSplit.stop (Derivation.node p ch)} =
      ENNReal.ofReal (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p) *
        ∏ c : Σ S : V, Fin (G.mult R p S), (ch c.1 c.2).prob P.output) := by
  have hΓ := P.solvedCharge_pos R
  have hp : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  rw [map_markedSplitMeasurableEquiv_singleton, chargePointedLaw_singleton,
    SpineSplit.markCharge_glue]
  change ENNReal.ofReal ((Derivation.node p ch).prob P.output) *
    ENNReal.ofReal (P.charge R p) / ENNReal.ofReal (P.solvedCharge R) = _
  rw [← ENNReal.ofReal_mul (Derivation.prob_nonneg P.output_isProperLaw.1 _),
    ← ENNReal.ofReal_div_of_pos hΓ, Derivation.prob_node, output_eq_shares_mul]
  congr 1
  field_simp

/-- **One step of the spine: a move.** The split that leaves `R` through `p` and its reference `c`
to the rule `S`, with the derivations `off` at the other references and the split data `rest` from
`S`, has probability `(m_p/n_R)·(Γ̄(S)/Γ̄(p))` (the spine applies `p` and moves to `c`) times
`Π_{c' ≠ c} P(off c')` (independent derivations at the other references) times the probability of
`rest` under the law of the split from `S`. -/
theorem map_chargePointedLaw_step (P : G.PricedGrammar) (R : V)
    (p : G.Production R) (c : Σ S : V, Fin (G.mult R p S))
    (off : ∀ c' : Σ S : V, Fin (G.mult R p S), c' ≠ c → G.Derivation c'.1)
    (rest : G.SpineSplit c.1) :
    Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R)
        {SpineSplit.step p c off rest} =
      ENNReal.ofReal (P.shares R p / (G.n R : ℝ) *
          (P.solvedCharge c.1 / P.prodSolvedCharge R p) *
          ∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c}, (off c'.1 c'.2).prob P.output) *
        Measure.map (markedSplitMeasurableEquiv c.1) (P.chargePointedLaw c.1) {rest} := by
  have hΓ := P.solvedCharge_pos R
  have hΓS := P.solvedCharge_pos c.1
  have hp : 0 < P.prodSolvedCharge R p := P.prodCharge_charge_solvedCharge_pos p
  have hn : (0 : ℝ) < G.n R := Nat.cast_pos.2 (G.n_pos R)
  have h0 : ∀ {T : V} (τ : G.Derivation T), 0 ≤ τ.prob P.output :=
    fun τ => Derivation.prob_nonneg P.output_isProperLaw.1 τ
  have hπ : 0 ≤ ∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c},
      (off c'.1 c'.2).prob P.output := Finset.prod_nonneg fun _ _ => h0 _
  have hm : 0 ≤ P.shares R p := (P.isShareVector.1 R p).le
  rw [map_markedSplitMeasurableEquiv_singleton, map_markedSplitMeasurableEquiv_singleton,
    chargePointedLaw_singleton, chargePointedLaw_singleton, SpineSplit.markCharge_glue,
    SpineSplit.markCharge_glue]
  change ENNReal.ofReal ((Derivation.node p (refInsert c rest.glue.tree off)).prob P.output) *
    rest.markProd.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) /
      ENNReal.ofReal (P.solvedCharge R) = _
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧
      rest.markProd.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) = ENNReal.ofReal r := by
    rcases rest.markProd with _ | e
    · exact ⟨0, le_rfl, ENNReal.ofReal_zero.symm⟩
    · exact ⟨P.charge e.1 e.2, (P.charge_pos _ _).le, rfl⟩
  rw [hr, ← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_div_of_pos hΓ,
    ← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_div_of_pos hΓS,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (div_nonneg hm hn.le)
      (div_nonneg hΓS.le hp.le)) hπ), prob_node_refInsert, output_eq_shares_mul]
  congr 1
  field_simp

/-- **The mass of a set of split data read through the first step.** When membership of a mark
at the root reads only the production applied there (`D`), and membership of a first step reads
only its production, its reference and the split data that follow (`A`), the derivations off the
path integrate out: the mass is the stopping mass of the productions in `D` plus, over the first
steps, the move probability times the mass of `A` under the law of the split from the referenced
rule. -/
theorem map_chargePointedLaw_apply (P : G.PricedGrammar) (R : V)
    (B : Set (G.SpineSplit R)) (D : Set (G.Production R))
    (A : ∀ pc : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)), Set (G.SpineSplit pc.2.1))
    (hD : ∀ p ch, SpineSplit.stop (Derivation.node p ch) ∈ B ↔ p ∈ D)
    (hA : ∀ p c off rest, SpineSplit.step p c off rest ∈ B ↔ rest ∈ A ⟨p, c⟩) :
    Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R) B =
      ∑ p, D.indicator (fun p => ENNReal.ofReal (P.shares R p / (G.n R : ℝ) *
        (P.charge R p / P.prodSolvedCharge R p))) p +
      ∑ pc : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)),
        ENNReal.ofReal (P.shares R pc.1 / (G.n R : ℝ) *
          (P.solvedCharge pc.2.1 / P.prodSolvedCharge R pc.1)) *
        Measure.map (markedSplitMeasurableEquiv pc.2.1) (P.chargePointedLaw pc.2.1) (A pc) := by
  have hn : (0 : ℝ) ≤ G.n R := Nat.cast_nonneg _
  have hm : ∀ p : G.Production R, 0 ≤ P.shares R p / (G.n R : ℝ) :=
    fun p => div_nonneg (P.isShareVector.1 R p).le hn
  have hp : ∀ p : G.Production R, 0 < P.prodSolvedCharge R p :=
    fun p => P.prodCharge_charge_solvedCharge_pos p
  rw [← Measure.tsum_indicator_apply_singleton _ B MeasurableSet.of_discrete, SpineSplit.tsum_eq]
  congr 1
  · rw [← (DerivationLaw.derivationEquiv R).symm.tsum_eq, ENNReal.tsum_sigma',
      tsum_fintype]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ∑' ch, B.indicator _ (SpineSplit.stop (Derivation.node p ch)) = _
    by_cases hpD : p ∈ D
    · rw [Set.indicator_of_mem hpD]
      have hc : 0 ≤ P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p) :=
        mul_nonneg (hm p) (div_nonneg (P.charge_pos R p).le (hp p).le)
      simp_rw [Set.indicator_of_mem ((hD p _).2 hpD), map_chargePointedLaw_stop,
        ENNReal.ofReal_mul hc]
      rw [ENNReal.tsum_mul_left, tsum_ofReal_prod_prob, mul_one]
    · rw [Set.indicator_of_notMem hpD]
      exact ENNReal.tsum_eq_zero.2 fun ch =>
        Set.indicator_of_notMem (fun h => hpD ((hD p ch).1 h)) _
  · refine Finset.sum_congr rfl fun pc _ => ?_
    obtain ⟨p, c⟩ := pc
    have hc : 0 ≤ P.shares R p / (G.n R : ℝ) * (P.solvedCharge c.1 / P.prodSolvedCharge R p) :=
      mul_nonneg (hm p) (div_nonneg (P.solvedCharge_nonneg _) (hp p).le)
    have key : ∀ off rest, B.indicator
        (fun y => Measure.map (markedSplitMeasurableEquiv R) (P.chargePointedLaw R) {y})
        (SpineSplit.step p c off rest) =
        ENNReal.ofReal (P.shares R p / (G.n R : ℝ) *
          (P.solvedCharge c.1 / P.prodSolvedCharge R p)) *
        (ENNReal.ofReal (∏ c' : {c' : Σ S : V, Fin (G.mult R p S) // c' ≠ c},
          (off c'.1 c'.2).prob P.output) *
        (A ⟨p, c⟩).indicator (fun r =>
          Measure.map (markedSplitMeasurableEquiv c.1) (P.chargePointedLaw c.1) {r}) rest) := by
      intro off rest
      by_cases h : rest ∈ A ⟨p, c⟩
      · rw [Set.indicator_of_mem ((hA p c off rest).2 h), Set.indicator_of_mem h,
          map_chargePointedLaw_step, ENNReal.ofReal_mul hc, mul_assoc]
      · rw [Set.indicator_of_notMem (fun h' => h ((hA p c off rest).1 h')),
          Set.indicator_of_notMem h, mul_zero, mul_zero]
    simp_rw [key, ENNReal.tsum_mul_left,
      Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
    rw [ENNReal.tsum_mul_right, tsum_ofReal_prod_prob_ne, one_mul]

/-- **The path law.** Under the charge-pointed law from `s`, the path to the mark is the path of the
split datum `y` and the mark applies `q`, the production at the mark of `y`, of the rule `T`, with
the probability of that run of the spine: the product over the steps of `(m_p/n_R)·(Γ̄(S)/Γ̄(p))`,
times `(m_q/n_T)·(γ(q)/Γ̄(q))` for applying `q` and stopping. -/
theorem map_chargePointedLaw_path (P : G.PricedGrammar) (s : V)
    (y : G.SpineSplit s) :
    Measure.map (markedSplitMeasurableEquiv s) (P.chargePointedLaw s)
        {y' | y'.path = y.path ∧ y'.markProd = y.markProd} =
      ENNReal.ofReal ((y.path.map fun z => P.shares z.1.1 z.1.2 / (G.n z.1.1 : ℝ) *
          (P.solvedCharge z.2.1 / P.prodSolvedCharge z.1.1 z.1.2)).prod *
        y.markProd.elim 0 fun e => P.shares e.1 e.2 / (G.n e.1 : ℝ) *
          (P.charge e.1 e.2 / P.prodSolvedCharge e.1 e.2)) := by
  induction y with
  | @stop R σ =>
    cases σ with
    | node q ch =>
      rw [map_chargePointedLaw_apply P R _ {q} (fun _ => ∅) ?_ ?_]
      · simp only [measure_empty, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Fintype.sum_eq_single q fun p hp =>
          Set.indicator_of_notMem (Set.notMem_singleton_iff.2 hp) _,
          Set.indicator_of_mem (Set.mem_singleton q)]
        simp [SpineSplit.path, SpineSplit.markProd, SpineSplit.mark]
      · intro p ch'
        simp [SpineSplit.path, SpineSplit.markProd, SpineSplit.mark]
      · intro p c off rest
        simp [SpineSplit.path]
  | @step R p c off rest ih =>
    have hc : 0 ≤ P.shares R p / (G.n R : ℝ) * (P.solvedCharge c.1 / P.prodSolvedCharge R p) :=
      mul_nonneg (div_nonneg (P.isShareVector.1 R p).le (Nat.cast_nonneg _))
        (div_nonneg (P.solvedCharge_nonneg _) (P.prodCharge_charge_solvedCharge_pos p).le)
    rw [map_chargePointedLaw_apply P R _ ∅ (fun pc =>
      {rest' | (⟨⟨R, pc.1⟩, pc.2⟩ : Stepdata G) = ⟨⟨R, p⟩, c⟩ ∧ rest'.path = rest.path ∧
        rest'.markProd = rest.markProd}) ?_ ?_]
    · simp only [Set.indicator_empty, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_eq_single ⟨p, c⟩ ?_]
      · simp only [true_and]
        rw [ih, ← ENNReal.ofReal_mul hc]
        congr 1
        simp only [SpineSplit.path, List.map_cons, List.prod_cons]
        rw [show (SpineSplit.step p c off rest).markProd = rest.markProd from rfl]
        ring
      · rintro ⟨p', c'⟩ hne
        convert mul_zero _
        convert measure_empty (μ := Measure.map (markedSplitMeasurableEquiv c'.1)
          (P.chargePointedLaw c'.1))
        refine Set.eq_empty_of_forall_notMem fun r hr => hne ?_
        obtain ⟨h, -⟩ := hr
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
        obtain ⟨-, h1⟩ := Sigma.mk.inj_iff.mp h1
        cases eq_of_heq h1
        cases eq_of_heq h2
        rfl
    · intro p' ch'
      simp [SpineSplit.path]
    · intro p' c' off' rest'
      simp only [Set.mem_ofPred_eq, SpineSplit.path, List.cons.injEq]
      exact and_assoc

omit [DecidableEq V] in
/-- **The first step of the spine, marginalised to rules**: summing over the productions of `R`
and their references the probability `(m_p/n_R)·(Γ̄(S)/Γ̄(p))` of moving there, against a
function of the referenced rule, gives the spine kernel against that function. -/
theorem sum_step_mul_eq_sum_spineKernel_mul (P : G.PricedGrammar) (R : V)
    (g : V → ℝ) :
    ∑ pc : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S)),
        P.shares R pc.1 / (G.n R : ℝ) * (P.solvedCharge pc.2.1 / P.prodSolvedCharge R pc.1) *
          g pc.2.1 =
      ∑ S, P.spineKernel R S * g S := by
  classical
  have := CensusPressure.nonempty_sigma_production (G := G) R
  obtain ⟨-, -, hK, -⟩ := P.spineKernel_spec
  simp_rw [hK, Finset.sum_mul]
  rw [Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The marks of the charge-pointed law at depth at least `k`, read on the split. -/
theorem chargePointedLaw_depth_eq_map (P : G.PricedGrammar) (s : V) (k : ℕ) :
    P.chargePointedLaw s {x | k ≤ x.mark.depth} =
      Measure.map (markedSplitMeasurableEquiv s) (P.chargePointedLaw s)
        {y | k ≤ y.path.length} := by
  rw [MeasurableEquiv.map_apply]
  congr 1
  ext x
  change k ≤ x.mark.depth ↔ k ≤ x.mark.spineSplit.path.length
  rw [Node.path_spineSplit, Node.length_path]

/-- **The depth of a unit of charge.** Under the charge-pointed law the mark lies at depth at
least `k` with probability `Σ_R 𝔎^k(s, R)`, the probability that the spine survives `k` steps. -/
theorem chargePointedLaw_depth (P : G.PricedGrammar) (s : V) (k : ℕ) :
    P.chargePointedLaw s {x | k ≤ x.mark.depth} =
      ENNReal.ofReal (∑ R, (P.spineKernel ^ k) s R) := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  obtain ⟨-, -, hK, -, hK0, -⟩ := P.spineKernel_spec
  have hg0 : ∀ (k : ℕ) (S : V), 0 ≤ ∑ T, (P.spineKernel ^ k) S T :=
    fun k S => Finset.sum_nonneg fun T _ => Matrix.pow_apply_nonneg hK0 k S T
  rw [chargePointedLaw_depth_eq_map]
  induction k generalizing s with
  | zero =>
    have := P.isProbabilityMeasure_chargePointedLaw s
    simp only [zero_le, Set.ofPred_true, pow_zero, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, ENNReal.ofReal_one]
    rw [MeasurableEquiv.map_apply, Set.preimage_univ, measure_univ]
  | succ k ih =>
    rw [map_chargePointedLaw_apply P s _ ∅ (fun pc => {rest | k ≤ rest.path.length})
      (fun p ch => by simp [SpineSplit.path])
      (fun p c off rest => by simp [SpineSplit.path])]
    simp only [Set.indicator_empty, Finset.sum_const_zero, zero_add, ih]
    have hc : ∀ pc : (Σ p : G.Production s, Σ S : V, Fin (G.mult s p S)),
        0 ≤ P.shares s pc.1 / (G.n s : ℝ) *
          (P.solvedCharge pc.2.1 / P.prodSolvedCharge s pc.1) := fun pc =>
      mul_nonneg (div_nonneg (P.isShareVector.1 s pc.1).le (Nat.cast_nonneg _))
        (div_nonneg (P.solvedCharge_nonneg _) (P.prodCharge_charge_solvedCharge_pos _).le)
    rw [Finset.sum_congr rfl fun pc _ => (ENNReal.ofReal_mul (hc pc)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun pc _ => mul_nonneg (hc pc) (hg0 k _),
      sum_step_mul_eq_sum_spineKernel_mul P s fun S => ∑ T, (P.spineKernel ^ k) S T]
    congr 1
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm

/-- **The mean depth of a unit of charge** under the charge-pointed law is
`Σ_R v_s(R)·Γ̄(R)/Γ̄(s) − 1`, the total occupation of the spine less the root. -/
theorem lintegral_depth_chargePointedLaw (P : G.PricedGrammar) (s : V) :
    ∫⁻ x, (x.mark.depth : ℝ≥0∞) ∂P.chargePointedLaw s =
      ENNReal.ofReal
        (∑ R, P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s - 1) := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  obtain ⟨-, -, -, -, hK0, -⟩ := P.spineKernel_spec
  have ha0 : ∀ k : ℕ, 0 ≤ ∑ R, (P.spineKernel ^ k) s R :=
    fun k => Finset.sum_nonneg fun R _ => Matrix.pow_apply_nonneg hK0 k s R
  have ha : HasSum (fun k : ℕ => ∑ R, (P.spineKernel ^ k) s R)
      (∑ R, P.expectedVisits s R * P.solvedCharge R / P.solvedCharge s) :=
    hasSum_sum fun R _ => P.hasSum_spineKernel_pow s R
  have h1 := (hasSum_nat_add_iff' 1).2 ha
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.one_apply,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  have hX := lintegral_enat_eq_tsum_measure_lt (P.chargePointedLaw s)
    (X := fun x => (x.mark.depth : ℕ∞)) Measurable.of_discrete
  simp only [ENat.toENNReal_coe, Nat.cast_lt] at hX
  rw [hX, ← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => ha0 (k + 1)) h1.summable]
  refine tsum_congr fun k => ?_
  rw [← chargePointedLaw_depth]
  congr 1

/-- **The rules along the path to the mark.** Under the charge-pointed law the rules along the
path, the mark's rule last, are `s, R₁, …, R_k` with probability
`𝔎(s, R₁)·𝔎(R₁, R₂)⋯𝔎(R_{k−1}, R_k)·kill(R_k)`: the killed spine on rules runs through
`R₁, …, R_k` and is killed at `R_k`. -/
theorem chargePointedLaw_trajectory (P : G.PricedGrammar) (s : V)
    (rs : List V) :
    P.chargePointedLaw s {x | x.mark.path.map (fun z => z.1.1) ++ [x.mark.rule] = s :: rs} =
      ENNReal.ofReal ((List.zipWith (fun a b => P.spineKernel a b) (s :: rs) rs).prod *
        P.spineKilling ((s :: rs).getLast (List.cons_ne_nil s rs))) := by
  have := CensusPressure.nonempty_sigma_production (G := G) s
  obtain ⟨-, -, -, hkill, hK0, -, hpos, hkill0, -⟩ := P.spineKernel_spec
  have hc : ∀ {R : V} (pc : (Σ p : G.Production R, Σ S : V, Fin (G.mult R p S))),
      0 ≤ P.shares R pc.1 / (G.n R : ℝ) *
        (P.solvedCharge pc.2.1 / P.prodSolvedCharge R pc.1) := fun pc =>
    mul_nonneg (div_nonneg (P.isShareVector.1 _ pc.1).le (Nat.cast_nonneg _))
      (div_nonneg (P.solvedCharge_nonneg _) (P.prodCharge_charge_solvedCharge_pos _).le)
  have hhead : ∀ {S : V} (y : G.SpineSplit S),
      ∃ l, y.path.map (fun z => z.1.1) ++ [y.mark.1] = S :: l := by
    intro S y
    cases y with
    | stop σ => exact ⟨[], rfl⟩
    | step p c off rest => exact ⟨_, rfl⟩
  have hf0 : ∀ (s : V) (rs : List V),
      0 ≤ (List.zipWith (fun a b => P.spineKernel a b) (s :: rs) rs).prod *
        P.spineKilling ((s :: rs).getLast (List.cons_ne_nil s rs)) := fun s rs =>
    mul_nonneg (List.prod_nonneg fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rw [List.getElem_zipWith]
        exact hK0 _ _)
      (hpos.le.trans (hkill0 _))
  have key : ∀ (rs : List V) (s : V),
      Measure.map (markedSplitMeasurableEquiv s) (P.chargePointedLaw s)
          {y | y.path.map (fun z => z.1.1) ++ [y.mark.1] = s :: rs} =
        ENNReal.ofReal ((List.zipWith (fun a b => P.spineKernel a b) (s :: rs) rs).prod *
          P.spineKilling ((s :: rs).getLast (List.cons_ne_nil s rs))) := by
    intro rs
    induction rs with
    | nil =>
      intro s
      rw [map_chargePointedLaw_apply P s _ Set.univ (fun _ => ∅)
        (fun p ch => by simp [SpineSplit.path, SpineSplit.mark])
        (fun p c off rest => by
          obtain ⟨l, hl⟩ := hhead rest
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          change ¬ s :: (rest.path.map (fun z => z.1.1) ++ [rest.mark.1]) = [s]
          rw [hl]
          simp)]
      simp only [measure_empty, mul_zero, Finset.sum_const_zero, add_zero,
        Set.indicator_univ, List.zipWith_nil_right, List.prod_nil, one_mul,
        List.getLast_singleton, hkill]
      exact (ENNReal.ofReal_sum_of_nonneg fun p _ =>
        mul_nonneg (div_nonneg (P.isShareVector.1 s p).le (Nat.cast_nonneg _))
          (div_nonneg (P.charge_pos s p).le (P.prodCharge_charge_solvedCharge_pos _).le)).symm
    | cons r rs ih =>
      intro s
      have hA : ∀ pc : (Σ p : G.Production s, Σ S : V, Fin (G.mult s p S)),
          Measure.map (markedSplitMeasurableEquiv pc.2.1) (P.chargePointedLaw pc.2.1)
            {rest | rest.path.map (fun z => z.1.1) ++ [rest.mark.1] = r :: rs} =
          ENNReal.ofReal (if pc.2.1 = r then
            (List.zipWith (fun a b => P.spineKernel a b) (r :: rs) rs).prod *
              P.spineKilling ((r :: rs).getLast (List.cons_ne_nil r rs)) else 0) := by
        rintro ⟨p, S, i⟩
        by_cases hS : S = r
        · subst hS
          rw [if_pos rfl, ih]
        · rw [if_neg hS, ENNReal.ofReal_zero]
          convert measure_empty (μ := Measure.map (markedSplitMeasurableEquiv S)
            (P.chargePointedLaw S))
          refine Set.eq_empty_of_forall_notMem fun rest hrest => hS ?_
          obtain ⟨l, hl⟩ := hhead rest
          rw [Set.mem_ofPred_eq, hl] at hrest
          exact (List.cons.inj hrest).1
      rw [map_chargePointedLaw_apply P s _ ∅ (fun _ =>
          {rest | rest.path.map (fun z => z.1.1) ++ [rest.mark.1] = r :: rs})
        (fun p ch => by simp [SpineSplit.path, SpineSplit.mark])
        (fun p c off rest => by
          change s :: (rest.path.map (fun z => z.1.1) ++ [rest.mark.1]) = s :: r :: rs ↔ _
          simp only [List.cons.injEq, true_and]
          exact Iff.rfl)]
      simp only [Set.indicator_empty, Finset.sum_const_zero, zero_add, hA]
      rw [Finset.sum_congr rfl fun pc _ => (ENNReal.ofReal_mul (hc pc)).symm,
        ← ENNReal.ofReal_sum_of_nonneg fun pc _ => mul_nonneg (hc pc) (by
          split_ifs
          · exact hf0 r rs
          · exact le_rfl),
        sum_step_mul_eq_sum_spineKernel_mul P s fun S => if S = r then
          (List.zipWith (fun a b => P.spineKernel a b) (r :: rs) rs).prod *
            P.spineKilling ((r :: rs).getLast (List.cons_ne_nil r rs)) else 0]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        List.zipWith_cons_cons, List.prod_cons, List.getLast_cons_cons, mul_assoc]
  rw [← key rs s, MeasurableEquiv.map_apply]
  congr 1
  ext x
  change _ ↔ x.mark.spineSplit.path.map (fun z => z.1.1) ++ [x.mark.spineSplit.mark.1] = s :: rs
  rw [Node.path_spineSplit, Node.mark_spineSplit]
  exact Iff.rfl

/-- **The stopping law of the mark.** Under the charge-pointed law the mark applies `p ∈ R` with
probability `Σ_k 𝔎^k(s, R)·(m_p/n_R)·(γ(p)/Γ̄(p)) = t_s(p)·γ(p)/Γ̄(s)`, and is labelled `R` with
probability `Σ_k 𝔎^k(s, R)·kill(R) = v_s(R)·d(R)/Γ̄(s)`. Here the charge-pointed law is that of a
priced grammar, `t_s(p)` is the expected number of uses of `p`, `v_s(R)` the expected number of
visits to `R`, both from `s`, `d(R)` the charge per node at `R`, `𝔎` the spine kernel and `kill(R)`
its killing at `R`. -/
theorem chargePointedLaw_markStopping (P : G.PricedGrammar) (s : V) :
    (∀ (R : V) (p : G.Production R),
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R *
          (P.shares R p / (G.n R : ℝ) * (P.charge R p / P.prodSolvedCharge R p))) ∧
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (P.expectedUses s p * P.charge R p / P.solvedCharge s)) ∧
    ∀ R : V,
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (∑' k : ℕ, (P.spineKernel ^ k) s R * P.spineKilling R) ∧
      P.chargePointedLaw s {x | x.mark.rule = R} =
        ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s) := by
  have hΓ := P.solvedCharge_pos s
  obtain ⟨hR, hp, -⟩ := P.spine_stopping s
  have hlaw : ∀ A : Set (G.MarkedDerivation s), P.chargePointedLaw s A =
      (∫⁻ τ, ∑' u : Node τ, A.indicator (MarkedDerivation.markCharge P.charge) ⟨τ, u⟩
        ∂P.derivationMeasure s) / ENNReal.ofReal (P.solvedCharge s) := fun A => by
    rw [chargePointedLaw, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm,
      chargePointedMeasure, chargePointedMeasure_apply]
  have hprod : ∀ (R : V) (p : G.Production R),
      P.chargePointedLaw s {x | x.mark.prod = some ⟨R, p⟩} =
        ENNReal.ofReal (P.expectedUses s p * P.charge R p / P.solvedCharge s) := by
    intro R p
    classical
    rw [hlaw, ENNReal.ofReal_div_of_pos hΓ, ← P.lintegral_tsum_node_ite_prod s R p]
    congr 1
    refine lintegral_congr fun τ => tsum_congr fun u => ?_
    by_cases hu : u.prod = some ⟨R, p⟩
    · rw [Set.indicator_of_mem (show (⟨τ, u⟩ : G.MarkedDerivation s) ∈
        {x : G.MarkedDerivation s | x.mark.prod = some ⟨R, p⟩} from hu), if_pos hu,
        MarkedDerivation.markCharge]
      change u.prod.elim _ _ = _
      rw [hu]
      rfl
    · rw [Set.indicator_of_notMem (show (⟨τ, u⟩ : G.MarkedDerivation s) ∉
        {x : G.MarkedDerivation s | x.mark.prod = some ⟨R, p⟩} from hu), if_neg hu]
  have hrule : ∀ R : V, P.chargePointedLaw s {x | x.mark.rule = R} =
      ENNReal.ofReal (P.expectedVisits s R * P.chargePerNode R / P.solvedCharge s) := by
    intro R
    rw [hlaw, ENNReal.ofReal_div_of_pos hΓ, ← P.lintegral_tsum_node_ite_rule_charge s R]
    congr 1
    refine lintegral_congr fun τ => tsum_congr fun u => ?_
    by_cases hu : u.rule = R
    · rw [Set.indicator_of_mem (show (⟨τ, u⟩ : G.MarkedDerivation s) ∈
        {x : G.MarkedDerivation s | x.mark.rule = R} from hu), if_pos hu]
      rfl
    · rw [Set.indicator_of_notMem (show (⟨τ, u⟩ : G.MarkedDerivation s) ∉
        {x : G.MarkedDerivation s | x.mark.rule = R} from hu), if_neg hu]
  refine ⟨fun R p => ⟨?_, hprod R p⟩, fun R => ⟨?_, hrule R⟩⟩
  · rw [hprod, (hp R p).tsum_eq]
  · rw [hrule, (hR R).tsum_eq]

/-- **Many-to-one.** For every statistic `F ≥ 0` of a marked derivation from `s`, the mean over
the derivation law of `Σ_{u ∈ τ} γ(p_u)·F(τ, u)` is `Γ̄(s)` times the mean of `F` under the
charge-pointed law. -/
theorem manyToOne_chargePointedLaw (P : G.PricedGrammar) (s : V)
    (F : G.MarkedDerivation s → ℝ≥0∞) :
    ∫⁻ τ : G.Derivation s, ∑' u : Node τ,
        u.prod.elim 0 (fun e => ENNReal.ofReal (P.charge e.1 e.2)) * F ⟨τ, u⟩
        ∂P.derivationMeasure s =
      ENNReal.ofReal (P.solvedCharge s) * ∫⁻ x, F x ∂P.chargePointedLaw s := by
  have hΓ := P.solvedCharge_pos s
  rw [chargePointedLaw, lintegral_smul_measure, smul_eq_mul,
    ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.2 hΓ).ne' ENNReal.ofReal_ne_top,
    chargePointedMeasure, Skeleton.chargePointedMeasure,
    Measure.lintegral_bind Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
  refine lintegral_congr fun τ => ?_
  rw [lintegral_sum_measure]
  refine tsum_congr fun u => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

end PricedGrammar

end Skeleton

end PricedGrammars
