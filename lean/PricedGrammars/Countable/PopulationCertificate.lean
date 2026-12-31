/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.NonnegKernel.Riesz
public import PricedGrammars.Classical.NonnegKernel.TabooSeries
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.ClassCountStep
public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
public import PricedGrammars.Countable.CountVectorLaw
public import PricedGrammars.Countable.Moments
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.NonnegKernel.FosterLyapunov
import PricedGrammars.Classical.NonnegKernel.LyapunovConverse
import PricedGrammars.Classical.NonnegKernel.TabooAction
import PricedGrammars.Classical.Topology.PiTsum
import PricedGrammars.Countable.DerivationLaw

/-!
# Populations and their Lyapunov certificates for finishing

A *population* of a countable skeleton is a finite multiset of rules, a vector `pop : V →₀ ℕ`. For
a row function `Q` the *population step* sends a population to the next one: every member, of rule
`R`, draws a production of `R` independently with the row `Q(·|R)`, and the next population is the
sum of the reference multisets drawn. For a law it is read as the one-step law of the generations;
it is computed from the rows, and nothing is installed. Its generating function is a product of tree
systems, `E_pop[Π_S t(S)^{next(S)}] = Π_R T_Q(t)(R)^{pop(R)}`, so the probability that the
population process from `pop` never reaches the empty population is `1 − Π_R q(R)^{pop(R)}`.

A *population Lyapunov certificate* is a function on populations, finite, with finite sublevel
sets, and nonincreasing in expectation under the step off the empty population. Where every rule
can finish (`q > 0` at every rule) a certificate proves that the law finishes (Foster's criterion
on the population process); on countably many rules every finishing law has one (its converse).
The certificate reads all populations, not one rule at a time.

## Main definitions

* `CountableSkeleton.populationStep Q` — the population step, a kernel on `V →₀ ℕ`: the class
  step `MarkedGaltonWatson.classStep` of the count-vector laws.
* `CountableSkeleton.IsPopulationLyapunov Q f` — `f` is a population Lyapunov certificate.
* `CountableSkeleton.IsAdditiveCertificate Q y` — the additive function `pop ↦ ⟨pop, y⟩` is one.
* `CountableSkeleton.IsProductCertificate Q s` — the product form `pop ↦ Π_R s(R)^{pop(R)}` is one.

## Main results

* `CountableSkeleton.populationStep_apply` — the entry of the step as a sum over the draws of one
  production per slot (`CountableSkeleton.populationStep_eq_classStep`: the definition).
* `CountableSkeleton.tsum_populationStep_mul_prod_pow` — the generating function of the step from
  `pop` at `t` is `Π_R T_Q(t)(R)^{pop(R)}`; any row function, any `t`.
* `CountableSkeleton.tsum_populationStep_mul_tsum` — for a law, the step's mean of `⟨·, y⟩` is
  `⟨pop, M_Q y⟩`.
* `CountableSkeleton.harmonicPart_populationStep_taboo_one` — for a law, the probability that the
  population process from `pop` never reaches the empty population is `1 − Π_R q(R)^{pop(R)}`.
* `CountableSkeleton.isFinishing_of_isPopulationLyapunov` — soundness: a law at which every rule can
  finish (`q > 0` at every rule) and which has a certificate finishes.
* `CountableSkeleton.exists_isPopulationLyapunov_of_isFinishing` — completeness: on countably many
  rules a finishing law has a certificate.
* `CountableSkeleton.isFinishing_iff_exists_isPopulationLyapunov` — countably many rules and every
  rule can finish: finishing iff a certificate exists.
* `CountableSkeleton.IsAdditiveCertificate.isExcessive` — for a law, the vector of an additive
  certificate is finite and excessive for the mean matrix, `M_Q y ≤ y`.

## Modeling decisions

* **The step is the class step at the identity class map.** One kernel serves the class counts
  and the populations: the step is `MarkedGaltonWatson.classStep` of the count-vector laws. Its
  entry is read on slots: the members of `pop` are its child slots `MarkedGaltonWatson.slots pop`
  (`(R, i)` with `i < pop(R)`); a draw gives every slot a production of its rule, of mass the
  product of the row entries, and the step's entry at `pop'` sums the draws whose reference
  multisets add up to `pop'`. The step is a `NonnegKernel` on populations, so its powers, action and
  harmonic part are that type's; at the empty population it is the point mass at the empty
  population.
* **Never reaching the empty population** is the harmonic part `inf_n P^n 𝟙` of the step with the
  transitions into the empty population removed (`NonnegKernel.taboo` at `{0}`).
* **A certificate is finite**: a function into `[0, ∞]` finite at every population, with finite
  sublevel sets at every finite level; "nonincreasing in expectation off `∅`" is
  `(P • f)(pop) ≤ f(pop)` at every nonempty population `pop`.
* **"Every rule can finish"** is `q(R) > 0` at every rule, a property of the law.

## Scope

* Soundness is false without "every rule can finish": on the one-rule law `R → ⟨R⟩ | a` at
  `(1, 0)` the population size is a certificate, yet the law never finishes
  (`CountableSkeleton.PopulationLoopWitness.isAdditiveCertificate_loopLaw`,
  `CountableSkeleton.PopulationLoopWitness.not_isFinishing_loopLaw`).
* Completeness is proved on countably many rules only; on uncountably many rules no statement is
  made. The certificate it gives is not explicit.
* The identification of the step with the transition of the generations of the derivation
  tree on its path space is not used here: the step is the law read off the rows, and finishing
  is read through the finishing probabilities `q` (the identification is
  `CountableSkeleton.productionArrayLaw_generationVector_eq_pow_populationStep`, in a module that
  imports this one).
* Additive certificates are incomplete
  (`CountableSkeleton.BlockClimbWitness.not_isAdditiveCertificate_blockLaw`), and product forms
  exist at no finite law with spectral radius one where every rule can finish
  (`CountableSkeleton.not_isProductCertificate_of_realRadius_eq_one`); those statements live with
  their witness and their spectral argument.

## References

* F. G. Foster, *On the stochastic matrices associated with certain queuing processes*,
  Ann. Math. Statist. 24 (1953), 355–360.
* J.-F. Mertens, E. Samuel-Cahn and S. Zamir, *Necessary and sufficient conditions for recurrence
  and transience of Markov chains, in terms of inequalities*, J. Appl. Probab. 15 (1978),
  848–851.

## Tags

countable skeleton, population, generation, Lyapunov function, finishing, certificate
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} (G : CountableSkeleton V)

/-- **The population step** of a row function `Q`: the class step `MarkedGaltonWatson.classStep`
of the count-vector laws `G.countVectorLaw Q R`, at the identity class map. From a population
`pop`, every member of rule `R` draws a production of `R` with the row `Q(·|R)`, independently;
the entry at `pop'` is the mass of the draws whose reference multisets add up to `pop'`
(`CountableSkeleton.populationStep_apply`). For a law it is read as the one-step law of the
generations. -/
def populationStep (Q : ∀ R, G.Production R → ℝ≥0∞) : NonnegKernel (V →₀ ℕ) :=
  MarkedGaltonWatson.classStep fun R => G.countVectorLaw Q R

/-- A **population Lyapunov certificate** of a row function `Q`: a function `f` on populations,
finite at every population, with finite sublevel sets at every finite level, and nonincreasing in
expectation under the population step at every nonempty population. -/
structure IsPopulationLyapunov (Q : ∀ R, G.Production R → ℝ≥0∞) (f : (V →₀ ℕ) → ℝ≥0∞) :
    Prop where
  /-- The certificate is finite at every population. -/
  ne_top : ∀ x, f x ≠ ⊤
  /-- The sublevel sets at finite levels are finite. -/
  finite_sublevel : ∀ c, c ≠ ⊤ → {x | f x ≤ c}.Finite
  /-- The certificate does not increase in expectation off the empty population. -/
  step_le : ∀ x, x ≠ 0 → (G.populationStep Q • f) x ≤ f x

/-- An **additive certificate**: the vector `y` on rules whose additive function
`pop ↦ ⟨pop, y⟩ = Σ_R pop(R)·y(R)` is a population Lyapunov certificate. -/
def IsAdditiveCertificate (Q : ∀ R, G.Production R → ℝ≥0∞) (y : V → ℝ≥0∞) : Prop :=
  G.IsPopulationLyapunov Q fun x => ∑' R, (x R : ℝ≥0∞) * y R

/-- A **product certificate**: the vector `s` on rules whose product form
`pop ↦ Π_R s(R)^{pop(R)}` is a population Lyapunov certificate. -/
def IsProductCertificate (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V → ℝ≥0∞) : Prop :=
  G.IsPopulationLyapunov Q fun x => x.prod fun R k => s R ^ k

variable {G}

/-- **The population step is the class step of the count-vector laws.** -/
theorem populationStep_eq_classStep (Q : ∀ R, G.Production R → ℝ≥0∞) :
    G.populationStep Q = MarkedGaltonWatson.classStep fun R => G.countVectorLaw Q R := rfl

open scoped Classical in
open MarkedGaltonWatson in
/-- **The entry of the population step** as a sum over draws of productions: every slot `(R, i)`
of `pop` draws a production of `R`, of mass the product of the row entries, and the entry at
`pop'` sums the draws whose reference multisets add up to `pop'`. -/
theorem populationStep_apply (Q : ∀ R, G.Production R → ℝ≥0∞) (x y : V →₀ ℕ) :
    G.populationStep Q x y =
      ∑' b : (∀ s : MarkedGaltonWatson.slots x, G.Production s.1.1),
        if ∑ s, G.mult s.1.1 (b s) = y then ∏ s, Q s.1.1 (b s) else 0 := by
  rw [populationStep_eq_classStep, classStep_apply]
  have hcv : ∀ (v : slots x → V →₀ ℕ), ∏ s, G.countVectorLaw Q s.1.1 (v s) =
      ∑' b : (∀ s : slots x, G.Production s.1.1),
        ∏ s, (if G.mult s.1.1 (b s) = v s then Q s.1.1 (b s) else 0) := fun v => by
    rw [ENNReal.tsum_pi_prod (β := fun s : slots x => G.Production s.1.1)
      (fun s p => if G.mult s.1.1 p = v s then Q s.1.1 p else 0)]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [countVectorLaw]
    exact tsum_congr fun p => by simp [Set.indicator]
  have hv : ∀ v : slots x → V →₀ ℕ, (if ∑ s, v s = y then ∏ s, G.countVectorLaw Q s.1.1 (v s)
      else 0) = ∑' b : (∀ s : slots x, G.Production s.1.1),
        (if ∑ s, v s = y then ∏ s, (if G.mult s.1.1 (b s) = v s then Q s.1.1 (b s) else 0)
          else 0) := fun v => by
    split_ifs
    · exact hcv v
    · simp
  rw [tsum_congr hv, ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single (fun s => G.mult s.1.1 (b s)) fun v hv => ?_]
  · simp only [if_true]
  · obtain ⟨s, hs⟩ : ∃ s, G.mult s.1.1 (b s) ≠ v s :=
      not_forall.1 fun h => hv (funext fun s => (h s).symm)
    split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
    · rfl

/-! ## The generating function of the step -/

/-- **The generating function of the population step** is a product of tree systems:
`Σ_{pop'} P(pop, pop')·Π_S t(S)^{pop'(S)} = Π_R T_Q(t)(R)^{pop(R)}`, for any row function and any
`t`. -/
theorem tsum_populationStep_mul_prod_pow (Q : ∀ R, G.Production R → ℝ≥0∞) (x : V →₀ ℕ)
    (t : V → ℝ≥0∞) :
    ∑' y, G.populationStep Q x y * (y.prod fun S k => t S ^ k) =
      x.prod fun R k => G.generatingMap Q t R ^ k := by
  classical
  simp only [populationStep_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  have hb : ∀ b : (∀ s : MarkedGaltonWatson.slots x, G.Production s.1.1),
      ∑' y, (if ∑ s, G.mult s.1.1 (b s) = y then ∏ s, Q s.1.1 (b s) else 0) *
          (y.prod fun S k => t S ^ k) =
        ∏ s, (Q s.1.1 (b s) * (G.mult s.1.1 (b s)).prod fun S k => t S ^ k) := by
    intro b
    rw [tsum_eq_single (∑ s, G.mult s.1.1 (b s)) fun y hy => by
      rw [if_neg (Ne.symm hy), zero_mul]]
    rw [if_pos rfl, ← Finsupp.prod_finsetSum_index (h := fun S k => t S ^ k) (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), Finset.prod_mul_distrib]
  rw [tsum_congr hb, ENNReal.tsum_pi_prod (fun (s : MarkedGaltonWatson.slots x) p =>
    Q s.1.1 p * (G.mult s.1.1 p).prod fun S k => t S ^ k)]
  simp_rw [← generatingMap_apply]
  rw [Finset.prod_coe_sort (MarkedGaltonWatson.slots x) fun s => G.generatingMap Q t s.1]
  exact MarkedGaltonWatson.prod_slots x _

/-- For a law, the population step has mass one from every population. -/
theorem tsum_populationStep (Q : G.ProperLaw) (x : V →₀ ℕ) :
    ∑' y, G.populationStep Q.rows x y = 1 := by
  have h := tsum_populationStep_mul_prod_pow Q.rows x 1
  simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one,
    generatingMap_one Q] at h
  exact h

/-- For a law, the population step does not raise the constant `𝟙`. -/
theorem populationStep_smul_one (Q : G.ProperLaw) :
    G.populationStep Q.rows • (1 : (V →₀ ℕ) → ℝ≥0∞) = 1 := by
  funext x
  simp only [NonnegKernel.smul_apply, Pi.one_apply, mul_one]
  exact tsum_populationStep Q x

/-- A product of powers of zero vanishes off the empty population. -/
theorem prod_pow_zero_of_ne_zero {y : V →₀ ℕ} (hy : y ≠ 0) :
    (y.prod fun S k => (0 : V → ℝ≥0∞) S ^ k) = 0 := by
  obtain ⟨S, hS⟩ := Finsupp.support_nonempty_iff.2 hy
  exact Finset.prod_eq_zero hS (by simpa using Finsupp.mem_support_iff.1 hS)

/-- A product of powers of values at most one is at most one. -/
theorem prod_pow_le_one {a : V → ℝ≥0∞} (ha : a ≤ 1) (y : V →₀ ℕ) :
    (y.prod fun S k => a S ^ k) ≤ 1 :=
  Finset.prod_le_one' fun S _ => pow_le_one₀ zero_le (ha S)

/-- **The step on a complement of a product**: for a law and `a ≤ 𝟙`,
`P(1 − Π a^{·}) = 1 − Π T_Q(a)^{·}`. -/
theorem populationStep_smul_one_sub_prod (Q : G.ProperLaw) {a : V → ℝ≥0∞} (ha : a ≤ 1) :
    G.populationStep Q.rows • (fun y : V →₀ ℕ => 1 - y.prod fun S k => a S ^ k) =
      fun x : V →₀ ℕ => 1 - x.prod fun R k => G.generatingMap Q.rows a R ^ k := by
  funext x
  rw [NonnegKernel.smul_apply]
  set w := G.populationStep Q.rows x
  set p : (V →₀ ℕ) → ℝ≥0∞ := fun y => y.prod fun S k => a S ^ k
  have hmass : ∑' y, w y = 1 := tsum_populationStep Q x
  have hwp : ∑' y, w y * p y = x.prod fun R k => G.generatingMap Q.rows a R ^ k :=
    tsum_populationStep_mul_prod_pow Q.rows x a
  have hfin : ∑' y, w y * p y ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← hmass]
    exact ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right zero_le (prod_pow_le_one ha y)
  rw [← hwp]
  refine ENNReal.eq_sub_of_add_eq hfin ?_
  rw [← ENNReal.tsum_add]
  conv_rhs => rw [← hmass]
  refine tsum_congr fun y => ?_
  rw [← mul_add, tsub_add_cancel_of_le (prod_pow_le_one ha y), mul_one]

/-! ## Never reaching the empty population -/

/-- At a function vanishing at the empty population, removing the transitions into it changes
nothing. -/
theorem populationStep_taboo_smul_of_apply_zero (Q : ∀ R, G.Production R → ℝ≥0∞)
    {g : (V →₀ ℕ) → ℝ≥0∞} (hg : g 0 = 0) :
    (G.populationStep Q).taboo {0} • g = G.populationStep Q • g := by
  rw [NonnegKernel.taboo_smul_eq_smul_indicator_compl]
  congr 1
  funext y
  by_cases hy : y = 0
  · subst hy
    simp [hg]
  · exact Set.indicator_of_mem (by simpa using hy) g

/-- **The mass of the populations not yet empty**: for a law, after `n + 1` steps the mass of the
population process from `pop` that has not reached the empty population is
`1 − Π_R (T_Q^{n+1}(0))(R)^{pop(R)}`. -/
theorem populationStep_taboo_pow_succ_smul_one (Q : G.ProperLaw) (n : ℕ) :
    (G.populationStep Q.rows).taboo {0} ^ (n + 1) • (1 : (V →₀ ℕ) → ℝ≥0∞) =
      fun x : V →₀ ℕ => 1 - x.prod fun R k => (⇑(G.generatingMap Q.rows))^[n + 1] 0 R ^ k := by
  set P := (G.populationStep Q.rows).taboo {0}
  have hu0 : ∀ a : V → ℝ≥0∞, (fun y : V →₀ ℕ => 1 - y.prod fun S k => a S ^ k) 0 = 0 := by
    intro a
    simp
  induction n with
  | zero =>
    have h1 : P • (1 : (V →₀ ℕ) → ℝ≥0∞) =
        P • fun y : V →₀ ℕ => 1 - y.prod fun S k => (0 : V → ℝ≥0∞) S ^ k := by
      rw [NonnegKernel.taboo_smul_eq_smul_indicator_compl,
        NonnegKernel.taboo_smul_eq_smul_indicator_compl]
      congr 1
      funext y
      by_cases hy : y = 0
      · subst hy
        simp
      · rw [Set.indicator_of_mem (by simpa using hy), Set.indicator_of_mem (by simpa using hy),
          prod_pow_zero_of_ne_zero hy]
        simp
    rw [zero_add, pow_one, h1, populationStep_taboo_smul_of_apply_zero _ (hu0 0),
      populationStep_smul_one_sub_prod Q (a := 0) fun _ => zero_le]
    rfl
  | succ n ih =>
    rw [(NonnegKernel.pow_succ_smul P (n + 1) 1).2, ih,
      populationStep_taboo_smul_of_apply_zero _ (hu0 _),
      populationStep_smul_one_sub_prod Q (((iterate_generatingMap_zero_le Q.rows (n + 1)).trans
        (extinctionVector_le_one Q))),
      ← Function.iterate_succ_apply' (G.generatingMap Q.rows)]

/-- With the transitions into the empty population removed, the step of a law has row masses at
most one. -/
theorem populationStep_taboo_smul_one_le (Q : G.ProperLaw) :
    (G.populationStep Q.rows).taboo {0} • (1 : (V →₀ ℕ) → ℝ≥0∞) ≤ 1 :=
  (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) 1).trans
    (populationStep_smul_one Q).le

/-- **Never reaching the empty population**: for a law, the probability that the population
process from `pop` never reaches the empty population is `1 − Π_R q(R)^{pop(R)}`. -/
theorem harmonicPart_populationStep_taboo_one (Q : G.ProperLaw) (x : V →₀ ℕ) :
    NonnegKernel.harmonicPart ((G.populationStep Q.rows).taboo {0}) 1 x =
      1 - x.prod fun R k => G.extinctionVector Q.rows R ^ k := by
  set P := (G.populationStep Q.rows).taboo {0}
  set a : ℕ → V → ℝ≥0∞ := fun n => (⇑(G.generatingMap Q.rows))^[n] 0
  have hexc : P.IsExcessive 1 := populationStep_taboo_smul_one_le Q
  have hlim1 : Filter.Tendsto (fun n => (P ^ (n + 1) • (1 : (V →₀ ℕ) → ℝ≥0∞)) x)
      Filter.atTop (nhds (NonnegKernel.harmonicPart P 1 x)) := by
    rw [NonnegKernel.harmonicPart_apply]
    have hanti : Antitone fun n => (P ^ (n + 1) • (1 : (V →₀ ℕ) → ℝ≥0∞)) x :=
      fun m n hmn => hexc.antitone_pow_smul (Nat.succ_le_succ hmn) x
    have h := tendsto_atTop_iInf hanti
    have hEq : ⨅ n, (P ^ (n + 1) • (1 : (V →₀ ℕ) → ℝ≥0∞)) x =
        ⨅ n, (P ^ n • (1 : (V →₀ ℕ) → ℝ≥0∞)) x := by
      have := congrFun (hexc.antitone_pow_smul.iInf_nat_add 1) x
      simpa only [iInf_apply] using this
    rwa [hEq] at h
  have hmono : Monotone a :=
    Monotone.monotone_iterate_of_le_map (G.generatingMap Q.rows).monotone fun _ => zero_le
  have hcoord : ∀ R, Filter.Tendsto (fun n => a (n + 1) R) Filter.atTop
      (nhds (G.extinctionVector Q.rows R)) := by
    intro R
    rw [extinctionVector_apply_eq_iSup]
    exact (tendsto_atTop_iSup fun m n (hmn : m ≤ n) => hmono hmn R).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hprod : Filter.Tendsto (fun n => x.prod fun R k => a (n + 1) R ^ k) Filter.atTop
      (nhds (x.prod fun R k => G.extinctionVector Q.rows R ^ k)) := by
    refine ENNReal.tendsto_finsetProd_of_ne_top x.support (fun R _ => ?_) fun R _ =>
      ENNReal.pow_ne_top (extinctionVector_ne_top Q R)
    exact ENNReal.Tendsto.pow (hcoord R)
  have hlim2 : Filter.Tendsto (fun n => (P ^ (n + 1) • (1 : (V →₀ ℕ) → ℝ≥0∞)) x)
      Filter.atTop (nhds (1 - x.prod fun R k => G.extinctionVector Q.rows R ^ k)) := by
    refine (ENNReal.Tendsto.sub tendsto_const_nhds hprod (Or.inl ENNReal.one_ne_top)).congr
      fun n => ?_
    exact (congrFun (populationStep_taboo_pow_succ_smul_one Q n) x).symm
  exact tendsto_nhds_unique hlim1 hlim2

/-! ## Soundness and completeness -/

/-- **Soundness of population certificates** (Foster's criterion on populations): a law at which
every rule can finish (`q > 0` at every rule) and which has a population Lyapunov certificate
finishes. -/
theorem isFinishing_of_isPopulationLyapunov (Q : G.ProperLaw)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) {f : (V →₀ ℕ) → ℝ≥0∞}
    (hf : G.IsPopulationLyapunov Q.rows f) : G.IsFinishing Q.rows := by
  classical
  set P := (G.populationStep Q.rows).taboo {0}
  have hdrift : ∀ x ∉ ({0} : Set (V →₀ ℕ)), (P • f) x ≤ f x := fun x hx =>
    (NonnegKernel.smul_mono_left (NonnegKernel.taboo_le _ _) f x).trans
      (hf.step_le x (by simpa using hx))
  have hkill : ∀ x, ∃ n, (P ^ n • (1 : (V →₀ ℕ) → ℝ≥0∞)) x < 1 := by
    intro x
    have hex : ∀ R, ∃ n, 0 < (⇑(G.generatingMap Q.rows))^[n] 0 R := fun R => by
      have h := hq R
      rw [extinctionVector_apply_eq_iSup] at h
      exact lt_iSup_iff.1 h
    choose m hm using hex
    set N := x.support.sup m
    have hmono : Monotone fun n => (⇑(G.generatingMap Q.rows))^[n] 0 :=
      Monotone.monotone_iterate_of_le_map (G.generatingMap Q.rows).monotone fun _ => zero_le
    refine ⟨N + 1, ?_⟩
    rw [populationStep_taboo_pow_succ_smul_one Q N]
    refine ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero ?_
    refine Finset.prod_ne_zero_iff.2 fun R hR => pow_ne_zero _ (ne_of_gt ?_)
    exact (hm R).trans_le (hmono ((Finset.le_sup hR).trans (Nat.le_succ N)) R)
  have h0 := NonnegKernel.harmonicPart_one_eq_zero_of_lyapunov
    (populationStep_taboo_smul_one_le Q) hf.ne_top hf.finite_sublevel (Set.finite_singleton 0)
    hdrift hkill
  funext R
  have hR := congrFun h0 (Finsupp.single R 1)
  rw [harmonicPart_populationStep_taboo_one Q, Finsupp.prod_single_index (by simp), pow_one,
    Pi.zero_apply, tsub_eq_zero_iff_le] at hR
  exact le_antisymm (extinctionVector_le_one Q R) hR

/-- **Completeness of population certificates**: on countably many rules every finishing law has a
population Lyapunov certificate. -/
theorem exists_isPopulationLyapunov_of_isFinishing [Countable V] (Q : G.ProperLaw)
    (hQ : G.IsFinishing Q.rows) : ∃ f, G.IsPopulationLyapunov Q.rows f := by
  classical
  set P := (G.populationStep Q.rows).taboo {0}
  have h0 : NonnegKernel.harmonicPart P 1 = 0 := by
    funext x
    rw [harmonicPart_populationStep_taboo_one Q, hQ]
    simp [Finsupp.prod]
  obtain ⟨W, hWfin, hWsub, hWexc⟩ :=
    NonnegKernel.exists_lyapunov_of_harmonicPart_one_eq_zero
      (populationStep_taboo_smul_one_le Q) h0
  refine ⟨({0}ᶜ : Set (V →₀ ℕ)).indicator W, ⟨fun x => ?_, fun c hc => ?_, fun x hx => ?_⟩⟩
  · by_cases hx : x = 0
    · simp [hx]
    · rw [Set.indicator_of_mem (by simpa using hx)]
      exact hWfin x
  · refine ((hWsub c hc).union (Set.finite_singleton 0)).subset fun x hx => ?_
    by_cases h : x = 0
    · exact Or.inr h
    · left
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rwa [Set.indicator_of_mem (by simpa using h)] at hx
  · rw [← NonnegKernel.taboo_smul_eq_smul_indicator_compl, Set.indicator_of_mem (by simpa using hx)]
    exact hWexc x

/-- **Population certificates for finishing**: on countably many rules, at a law where every rule
can finish, the law finishes exactly when it has a population Lyapunov certificate. -/
theorem isFinishing_iff_exists_isPopulationLyapunov [Countable V] (Q : G.ProperLaw)
    (hq : ∀ R, 0 < G.extinctionVector Q.rows R) :
    G.IsFinishing Q.rows ↔ ∃ f, G.IsPopulationLyapunov Q.rows f :=
  ⟨exists_isPopulationLyapunov_of_isFinishing Q, fun ⟨_, hf⟩ =>
    isFinishing_of_isPopulationLyapunov Q hq hf⟩

/-! ## Additive certificates -/

/-- **The mean of an additive function under the step**: for a law,
`Σ_{pop'} P(pop, pop')·⟨pop', y⟩ = ⟨pop, M_Q y⟩`. -/
theorem tsum_populationStep_mul_tsum (Q : G.ProperLaw) (x : V →₀ ℕ) (y : V → ℝ≥0∞) :
    ∑' z, G.populationStep Q.rows x z * ∑' S, (z S : ℝ≥0∞) * y S =
      ∑' R, (x R : ℝ≥0∞) * (G.meanMatrix Q.rows • y) R := by
  classical
  simp only [populationStep_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  have hb : ∀ b : (∀ s : MarkedGaltonWatson.slots x, G.Production s.1.1),
      ∑' z, (if ∑ s, G.mult s.1.1 (b s) = z then ∏ s, Q.rows s.1.1 (b s) else 0) *
          ∑' S, (z S : ℝ≥0∞) * y S =
        (∏ s, Q.rows s.1.1 (b s)) * ∑ s, ∑' S, (G.mult s.1.1 (b s) S : ℝ≥0∞) * y S := by
    intro b
    rw [tsum_eq_single (∑ s, G.mult s.1.1 (b s)) fun z hz => by
      rw [if_neg (Ne.symm hz), zero_mul]]
    rw [if_pos rfl]
    congr 1
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Nat.cast_sum, Finset.sum_mul]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  rw [tsum_congr hb, ENNReal.tsum_pi_prod_mul_sum
    (fun (s : MarkedGaltonWatson.slots x) p => Q.rows s.1.1 p)
    (fun (s : MarkedGaltonWatson.slots x) p => ∑' S, (G.mult s.1.1 p S : ℝ≥0∞) * y S)
    fun s => Q.tsum_rows s.1.1]
  have hM : ∀ R, ∑' p, Q.rows R p * ∑' S, (G.mult R p S : ℝ≥0∞) * y S =
      (G.meanMatrix Q.rows • y) R := fun R => by
    rw [NonnegKernel.smul_apply]
    simp only [meanMatrix_apply]
    exact (ENNReal.tsum_tsum_mul_assoc _ _ _).symm
  simp_rw [hM]
  rw [Finset.sum_coe_sort (MarkedGaltonWatson.slots x) fun s => (G.meanMatrix Q.rows • y) s.1,
    MarkedGaltonWatson.sum_slots]
  rw [tsum_eq_sum (s := x.support) fun R hR => by simp [Finsupp.notMem_support_iff.1 hR]]
  simp [Finsupp.sum, nsmul_eq_mul]

/-- **The vector of an additive certificate is excessive**: for a law, an additive certificate `y`
is finite at every rule and `M_Q y ≤ y`. -/
theorem IsAdditiveCertificate.isExcessive {Q : G.ProperLaw} {y : V → ℝ≥0∞}
    (hy : G.IsAdditiveCertificate Q.rows y) :
    (∀ R, y R ≠ ⊤) ∧ (G.meanMatrix Q.rows).IsExcessive y := by
  classical
  have hsingle : ∀ (R : V) (g : V → ℝ≥0∞),
      (∑' S, ((Finsupp.single R 1 : V →₀ ℕ) S : ℝ≥0∞) * g S) = g R := by
    intro R g
    rw [tsum_eq_single R fun S hS => by simp [Ne.symm hS]]
    simp
  refine ⟨fun R => by simpa [hsingle] using hy.ne_top (Finsupp.single R 1), fun R => ?_⟩
  have h := hy.step_le (Finsupp.single R 1) (Finsupp.single_ne_zero.2 one_ne_zero)
  rw [NonnegKernel.smul_apply, tsum_populationStep_mul_tsum Q, hsingle, hsingle] at h
  exact h

end CountableSkeleton

end PricedGrammars
