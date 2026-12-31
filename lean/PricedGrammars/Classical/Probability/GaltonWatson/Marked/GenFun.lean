/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.Probability.GaltonWatson.Marked.Process
import Mathlib.Data.Finsupp.Encodable
import PricedGrammars.Classical.Order.CountableProductFixedPoint
import PricedGrammars.Classical.PolynomialSystem.LeastSolution
import PricedGrammars.Classical.Probability.GaltonWatson.RandomFinsetSum

/-!
# The generating identities of the marked branching process

For the marked branching process of `MarkedGaltonWatson.markArrayLaw` (types `V`, marks `P R`
with laws `μ R`, children `c R x : V →₀ ℕ`), this module proves the master generating identity —
the expectation of a product of weights over the generations below `n` times a product over
generation `n` is the `n`-th iterate of a weighted tree system — and reads from it, as events of
the process, the probabilities of an empty generation, of extinction, of never meeting a set of
types, of meeting it at finitely many generations, and the generating function and finiteness of
a count summed over the tree.

## Main definitions

* `MarkedGaltonWatson.weightedGenFun` — the weighted tree system
  `s ↦ (R ↦ ∫⁻ x, w R x · ∏_S s S ^ c R x S ∂μ R)`; the tree system is
  `weightedGenFun c μ 1`.

## Main results

Throughout: the laws `μ R` are probability measures, the type set is countable and the children
counts are measurable in the mark (`MarkedGaltonWatson.MeasurableChildren`); weights and counts
are measurable.

* `MarkedGaltonWatson.lintegral_prod_weight_mul_prod_generation` — **the master identity**
  `𝔼[∏_{m < n} ∏_{u ∈ gen m} w(type u, mark u) · ∏_{u ∈ gen n} s(type u)] = T_w^n(s)(R₀)`, for
  every `s : V → [0, ∞]`.
* `MarkedGaltonWatson.weightedGenFun_iSup` — the weighted tree system is continuous along
  increasing sequences.
* `MarkedGaltonWatson.measure_generation_eq_empty` — generation `n` is empty with probability
  `T^n(0)(R₀)`.
* `MarkedGaltonWatson.measure_extinct_eq_iSup`, `MarkedGaltonWatson.measure_extinct` — the tree
  is finite with probability `⨆ n, T^n(0)(R₀)`, the least fixed point of the tree system.
* `MarkedGaltonWatson.measure_avoidsFrom_zero` — the tree never meets a set `A` of types with
  probability `⨅ n, T_A^n(1)(R₀)`, `T_A` the tree system with weight `0` on `A`
  (`MarkedGaltonWatson.weightedGenFun_ite_apply`: `0` on `A`, the tree system elsewhere).
* `MarkedGaltonWatson.measure_avoidsFrom`, `MarkedGaltonWatson.measure_locallyExtinct` — no node
  of `A` at the generations from `n` on has probability `T^n(a)(R₀)`, `a` the avoidance
  probabilities; `A` is met at finitely many generations with probability `⨆ n, T^n(a)(R₀)`.
* `MarkedGaltonWatson.iInf_iterate_weightedGenFun_pow` — for a count `a` on the marks and
  `t ≤ 1`, `⨅ n, T_{t^a}^n(1)(R₀)` is the expectation of `t` to the total count over the tree.
* `MarkedGaltonWatson.iSup_iInf_iterate_weightedGenFun_pow` — its supremum over `t < 1` is the
  probability that finitely many nodes carry a nonzero count
  (`MarkedGaltonWatson.finite_setOf_isNode_ne_zero_iff`: equivalently, the count is finite).

## Modeling decisions

* Every value lies in `[0, ∞]` and every expectation is a `lintegral`: no moment hypothesis, and
  the iterates of the weighted tree system may take the value `∞`.
* A weight is a function of the mark of a node; the type of a node is read from its address.
  The tree killed at a set of types is the instance whose children map drops the children of
  those types: no separate killed process is built.
* The least fixed point is `OrderHom.lfp` of the tree system, identified with the supremum of
  the iterates from `0` by `OrderHom.lfp_apply_eq_iSup_iterate`; no fixed-point theory is proved
  here.
* The total count over the tree is read as `⨅ n, t ^ L_n`, `L_n` the count over the generations
  `< n`; for `t < 1` it is `t ^ L` when `L` is finite and `0` otherwise.

## Scope

* Only probabilities and expectations of events of the process are read; uniqueness of fixed
  points, comparison of solutions and survival criteria are not proved here.
* Countably many types and measurable children counts are assumed in every reading
  (measurability of the generations needs them); the master identity is not stated for
  uncountable type sets.
* The generating function of a count is read only at `t ≤ 1`, and its value at `t > 1` is not
  identified.
* Real-valued and conditional-expectation forms are not stated.

## References

* T. E. Harris, *The Theory of Branching Processes*, Springer, 1963.
* J. Neveu, *Arbres et processus de Galton–Watson*, Ann. Inst. H. Poincaré Probab. Statist. 22
  (1986).

## Tags

branching process, Galton–Watson tree, generating function, extinction probability, local
extinction, marked tree, countably many types
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace MarkedGaltonWatson

universe u v

variable {V : Type u} {P : V → Type v}

variable [∀ R, MeasurableSpace (P R)] {c : ∀ R, P R → V →₀ ℕ}

/-! ### The weighted tree system -/

variable (c) in
/-- **The weighted tree system** of the process at a weight `w`:
`s ↦ (R ↦ ∫⁻ x, w R x · ∏_S s S ^ c R x S ∂μ R)`, a monotone map of `[0, ∞]^V`. At `w = 1` it is
the tree system of the process, whose coordinate `R` is the generating function of the offspring
vector of a type-`R` node. -/
def weightedGenFun (μ : ∀ R, Measure (P R)) (w : ∀ R, P R → ℝ≥0∞) :
    (V → ℝ≥0∞) →o (V → ℝ≥0∞) where
  toFun s R := ∫⁻ x, w R x * (c R x).prod fun S k => s S ^ k ∂μ R
  monotone' := fun _ _ hst R => lintegral_mono fun _ => by
    simp only [Finsupp.prod]
    gcongr
    exact hst _

theorem weightedGenFun_apply (μ : ∀ R, Measure (P R)) (w : ∀ R, P R → ℝ≥0∞) (s : V → ℝ≥0∞)
    (R : V) :
    weightedGenFun c μ w s R = ∫⁻ x, w R x * (c R x).prod (fun S k => s S ^ k) ∂μ R := rfl

/-- The weighted tree system with weight `0` on the types of `A` and `1` elsewhere is `0` on `A`
and the tree system elsewhere. -/
theorem weightedGenFun_ite_apply (μ : ∀ R, Measure (P R)) (A : Set V) [DecidablePred (· ∈ A)]
    (s : V → ℝ≥0∞) (R : V) :
    weightedGenFun c μ (fun R _ => if R ∈ A then 0 else 1) s R =
      if R ∈ A then 0 else weightedGenFun c μ 1 s R := by
  by_cases h : R ∈ A <;> simp [weightedGenFun_apply, h]

/-- **The weighted tree system is continuous along increasing sequences** (monotone
convergence). -/
theorem weightedGenFun_iSup [Countable V] (hc : MeasurableChildren c) (μ : ∀ R, Measure (P R))
    {w : ∀ R, P R → ℝ≥0∞} (hw : ∀ R, Measurable (w R)) {s : ℕ → V → ℝ≥0∞} (hs : Monotone s)
    (R : V) : weightedGenFun c μ w (⨆ n, s n) R = ⨆ n, weightedGenFun c μ w (s n) R := by
  simp only [weightedGenFun_apply]
  rw [← lintegral_iSup]
  · refine lintegral_congr fun x => ?_
    simp only [Finsupp.prod, iSup_apply, ENNReal.iSup_pow, ← ENNReal.mul_iSup]
    rw [ENNReal.prod_iSup_of_monotone]
    exact fun S _ _ hnm => pow_le_pow_left' (hs hnm S) _
  · exact fun n => (hw R).mul (measurable_apply_of_measurableSet_eq measurable_id
      (hc.measurableSet_eq R id) (F := fun f _ => f.prod fun S k => s n S ^ k)
      fun _ => measurable_const)
  · intro n m hnm x
    simp only [Finsupp.prod]
    gcongr
    exact hs hnm _

/-! ### The master identity -/

variable (μ : ∀ R, Measure (P R)) [∀ R, IsProbabilityMeasure (μ R)]

/-- **The master generating identity.** For a measurable weight `w ≥ 0` on the marks and any
`s : V → [0, ∞]`, the expectation of the product of the weights of the nodes of generations `< n`
times the product of `s` over the types of generation `n` is the `n`-th iterate of the weighted tree
system at `s`. Here every `μ R` is a probability law. -/
theorem lintegral_prod_weight_mul_prod_generation [Countable V] (hc : MeasurableChildren c)
    {w : ∀ R, P R → ℝ≥0∞} (hw : ∀ R, Measurable (w R)) (s : V → ℝ≥0∞) (n : ℕ) (R₀ : V) :
    ∫⁻ ω, (∏ m ∈ range n, ∏ u ∈ generation c m R₀ ω, w (typeAt R₀ u) (markAt R₀ ω u)) *
        ∏ u ∈ generation c n R₀ ω, s (typeAt R₀ u) ∂markArrayLaw μ =
      (weightedGenFun c μ w)^[n] s R₀ := by
  induction n generalizing R₀ with
  | zero => simp
  | succ n ih =>
    set G : V → Sample P → ℝ≥0∞ := fun S ω =>
      (∏ m ∈ range n, ∏ u ∈ generation c m S ω, w (typeAt S u) (markAt S ω u)) *
        ∏ u ∈ generation c n S ω, s (typeAt S u) with hG
    have hGm : ∀ S, Measurable (G S) := fun S =>
      (Finset.measurable_prod _ fun m _ => measurable_prod_generation hc m S fun u =>
        (hw _).comp ((measurable_markAt S u).mono (filtration.le _) le_rfl)).mul
        (measurable_prod_generation hc n S fun _ => measurable_const)
    have hpt : ∀ ω : Sample P,
        (∏ m ∈ range (n + 1), ∏ u ∈ generation c m R₀ ω, w (typeAt R₀ u) (markAt R₀ ω u)) *
          ∏ u ∈ generation c (n + 1) R₀ ω, s (typeAt R₀ u) =
        w R₀ (ω [] R₀) * ∏ σ ∈ slots (c R₀ (ω [] R₀)), G σ.1 (shift [σ] ω) := by
      intro ω
      simp only [hG, Finset.prod_range_succ', generation_zero, prod_singleton, prod_generation_succ,
        Finset.prod_mul_distrib]
      rw [Finset.prod_comm (s := range n)]
      rw [mul_comm _ (w (typeAt R₀ []) _), mul_assoc]
      rfl
    simp_rw [hpt]
    rw [lintegral_mul_prod_slots μ hc R₀ (hw R₀) (f := fun σ => G σ.1) fun σ => hGm σ.1,
      Function.iterate_succ_apply']
    simp_rw [hG, ih]
    rw [weightedGenFun_apply]
    refine lintegral_congr fun x => ?_
    rw [prod_slots (c R₀ x) fun S => (weightedGenFun c μ w)^[n] s S]

/-! ### Readings: height and extinction -/

/-- **The height reading**: generation `n` is empty with probability `T^n(0)(R₀)`, `T` the tree
system. Here every `μ R` is a probability law. -/
theorem measure_generation_eq_empty [Countable V] (hc : MeasurableChildren c) (n : ℕ) (R₀ : V) :
    markArrayLaw μ {ω | generation c n R₀ ω = ∅} = (weightedGenFun c μ 1)^[n] 0 R₀ := by
  classical
  rw [← lintegral_prod_weight_mul_prod_generation μ hc (w := 1) (fun R => measurable_const) 0 n R₀,
    ← lintegral_indicator_one (filtration.le n _ (measurableSet_generation_eq hc n R₀ ∅))]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.one_apply, prod_const_one, one_mul, Pi.zero_apply, Set.indicator_apply,
    Set.mem_ofPred_eq]
  by_cases h : generation c n R₀ ω = ∅
  · simp [h]
  · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h
    rw [if_neg h, Finset.prod_eq_zero hu rfl]

/-- **The extinction reading**: the tree is finite with probability `⨆ n, T^n(0)(R₀)`. Here `T` is
the tree system and every `μ R` is a probability law. -/
theorem measure_extinct_eq_iSup [Countable V] (hc : MeasurableChildren c) (R₀ : V) :
    markArrayLaw μ (Extinct c R₀) = ⨆ n, (weightedGenFun c μ 1)^[n] 0 R₀ := by
  have h : (Extinct c R₀ : Set (Sample P)) = ⋃ n, {ω | generation c n R₀ ω = ∅} := by
    ext ω; simp [Extinct]
  rw [h, Monotone.measure_iUnion (s := fun n => {ω : Sample P | generation c n R₀ ω = ∅})
    fun m n hmn ω (hω : generation c m R₀ ω = ∅) => generation_eq_empty_of_le hmn hω]
  simp_rw [measure_generation_eq_empty μ hc]

/-- **The extinction probability is the least fixed point of the tree system.** Here every `μ R` is
a probability law. -/
theorem measure_extinct [Countable V] (hc : MeasurableChildren c) (R₀ : V) :
    markArrayLaw μ (Extinct c R₀) = OrderHom.lfp (weightedGenFun c μ 1) R₀ := by
  rw [measure_extinct_eq_iSup μ hc, OrderHom.lfp_apply_eq_iSup_iterate (weightedGenFun c μ 1)
    (fun R _ hx => weightedGenFun_iSup hc μ (w := 1) (fun _ => measurable_const) hx R)]
  rfl

/-! ### Readings: avoidance and local extinction -/

open Classical in
/-- **The avoidance reading**: the tree never meets `A` with probability `⨅ n, T_A^n(1)(R₀)`, `T_A`
the tree system with weight `0` on the types of `A` (`weightedGenFun_ite_apply`: `0` on `A`, the
tree system elsewhere). Here every `μ R` is a probability law. -/
theorem measure_avoidsFrom_zero [Countable V] (hc : MeasurableChildren c) (A : Set V) (R₀ : V) :
    markArrayLaw μ (AvoidsFrom c A 0 R₀) =
      ⨅ n, (weightedGenFun c μ fun R _ => if R ∈ A then 0 else 1)^[n] 1 R₀ := by
  set E : ℕ → Set (Sample P) := fun N =>
    {ω | ∀ m ∈ range N, ∀ u ∈ generation c m R₀ ω, typeAt R₀ u ∉ A} with hE
  have hEm : ∀ N, MeasurableSet (E N) := fun N => by
    have h : E N = ⋂ m ∈ range N, {ω | ∀ u ∈ generation c m R₀ ω, typeAt R₀ u ∉ A} := by
      ext ω; simp [hE]
    rw [h]
    exact MeasurableSet.biInter (Set.to_countable _) fun m _ =>
      measurableSet_forall_mem_generation hc m R₀ _
  have h0 : (AvoidsFrom c A 0 R₀ : Set (Sample P)) = ⋂ N, E N := by
    ext ω
    simp only [AvoidsFrom, zero_le, true_imp_iff, Set.mem_ofPred_eq, Set.mem_iInter, hE, mem_range]
    exact ⟨fun h N m _ => h m, fun h m => h (m + 1) m (Nat.lt_succ_self m)⟩
  have hN : ∀ N, markArrayLaw μ (E N) =
      (weightedGenFun c μ fun R _ => if R ∈ A then 0 else 1)^[N] 1 R₀ := fun N => by
    rw [← lintegral_prod_weight_mul_prod_generation μ hc (fun R => measurable_const) 1 N R₀,
      ← lintegral_indicator_one (hEm N)]
    refine lintegral_congr fun ω => ?_
    simp only [Pi.one_apply, prod_const_one, mul_one, Set.indicator_apply, hE,
      Set.mem_ofPred_eq, ← ite_not (p := typeAt R₀ _ ∈ A), Finset.prod_boole]
  rw [h0, Antitone.measure_iInter (s := E) (fun N M hNM ω
      (hω : ∀ m ∈ range M, ∀ u ∈ generation c m R₀ ω, typeAt R₀ u ∉ A) m hm => hω m (by
      simp only [mem_range] at hm ⊢; omega))
    (fun N => (hEm N).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  simp_rw [hN]

/-- **Avoiding `A` from generation `n` on**: probability `T^n(a)(R₀)`, `T` the tree system and `a R`
the probability that the tree from `R` never meets `A`. Here every `μ R` is a probability law. -/
theorem measure_avoidsFrom [Countable V] (hc : MeasurableChildren c) (A : Set V) (n : ℕ)
    (R₀ : V) :
    markArrayLaw μ (AvoidsFrom c A n R₀) =
      (weightedGenFun c μ 1)^[n] (fun R => markArrayLaw μ (AvoidsFrom c A 0 R)) R₀ := by
  classical
  rw [← lintegral_prod_weight_mul_prod_generation μ hc (w := 1) (fun R => measurable_const) _ n R₀,
    ← lintegral_indicator_one (measurableSet_avoidsFrom hc A n R₀)]
  simp only [Pi.one_apply, prod_const_one, one_mul]
  have h := lintegral_mul_prod_generation_shift μ hc n R₀ (g := fun _ => 1) measurable_const
    (f := fun u => (AvoidsFrom c A 0 (typeAt R₀ u)).indicator 1)
    fun u => measurable_one.indicator (measurableSet_avoidsFrom hc A 0 _)
  simp only [one_mul, lintegral_indicator_one (measurableSet_avoidsFrom hc A 0 _)] at h
  rw [← h, show (AvoidsFrom c A n R₀ : Set (Sample P)) = {ω | ∀ u ∈ generation c n R₀ ω,
    shift u ω ∈ AvoidsFrom c A 0 (typeAt R₀ u)} from Set.ext fun _ => mem_avoidsFrom_iff_shift]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.prod_boole]

/-- **The local-extinction reading**: the tree meets `A` at finitely many generations with
probability `⨆ n, T^n(a)(R₀)`, `a` the avoidance probabilities (`measure_avoidsFrom_zero`). Here `T`
is the tree system and every `μ R` is a probability law. -/
theorem measure_locallyExtinct [Countable V] (hc : MeasurableChildren c) (A : Set V) (R₀ : V) :
    markArrayLaw μ (LocallyExtinct c A R₀) =
      ⨆ n, (weightedGenFun c μ 1)^[n] (fun R => markArrayLaw μ (AvoidsFrom c A 0 R)) R₀ := by
  rw [locallyExtinct_eq_iUnion_avoidsFrom, Monotone.measure_iUnion (avoidsFrom_mono A R₀)]
  exact iSup_congr fun n => measure_avoidsFrom μ hc A n R₀

/-! ### Readings: the generating function of a count over the tree -/

/-- **The generating function of a count over the tree.** For a measurable count `a : ∀ R, P R → ℕ`
on the marks and `t ≤ 1`, the infimum of the iterates from `1` of the weighted tree system at the
weight `t ^ a` is `𝔼[t ^ L]`, `L` the total count over the tree (read as `⨅ n, t ^ L_n` with `L_n`
the count over the generations `< n`; `t ^ ∞ = 0` for `t < 1`). With `c` the children counts killed
at `{o}` and `a` the original number of children of type `o`, `L` is the number of first `o`-nodes
strictly below the root (`MarkedGaltonWatson.encard_entersAt_singleton`). Here every `μ R` is a
probability law. -/
theorem iInf_iterate_weightedGenFun_pow [Countable V] (hc : MeasurableChildren c)
    {a : ∀ R, P R → ℕ} (ha : ∀ R, Measurable (a R)) {t : ℝ≥0∞} (ht : t ≤ 1) (R₀ : V) :
    ⨅ n, (weightedGenFun c μ fun R x => t ^ a R x)^[n] 1 R₀ =
      ∫⁻ ω, ⨅ n, t ^ (∑ m ∈ range n, ∑ u ∈ generation c m R₀ ω,
        a (typeAt R₀ u) (markAt R₀ ω u)) ∂markArrayLaw μ := by
  have hw : ∀ R, Measurable fun x => t ^ a R x := fun R =>
    (measurable_from_nat (f := fun k : ℕ => t ^ k)).comp (ha R)
  simp_rw [← lintegral_prod_weight_mul_prod_generation μ hc hw 1, Pi.one_apply, prod_const_one,
    mul_one, Finset.prod_pow_eq_pow_sum]
  refine (lintegral_iInf (fun n => (measurable_from_nat (f := fun k : ℕ => t ^ k)).comp
    (measurable_sum_range_sum_generation hc ha n R₀)) (fun n m hnm ω => ?_) (by simp)).symm
  exact pow_le_pow_right_of_le_one' ht (Finset.sum_le_sum_of_subset (range_subset_range.2 hnm))

/-- **The count is finite with probability `⨆_{t < 1} ⨅ n, T_t^n(1)(R₀)`**, `T_t` the weighted tree
system at the weight `t ^ a`: the probability that finitely many nodes carry a nonzero count. Here
`a` is a measurable count on the marks and every `μ R` is a probability law. -/
theorem iSup_iInf_iterate_weightedGenFun_pow [Countable V] (hc : MeasurableChildren c)
    {a : ∀ R, P R → ℕ} (ha : ∀ R, Measurable (a R)) (R₀ : V) :
    ⨆ t : Set.Iio (1 : ℝ≥0∞), ⨅ n, (weightedGenFun c μ fun R x => (t : ℝ≥0∞) ^ a R x)^[n] 1 R₀ =
      markArrayLaw μ
        {ω | {u : Address V | IsNode c R₀ ω u ∧ a (typeAt R₀ u) (markAt R₀ ω u) ≠ 0}.Finite} := by
  set L : ℕ → Sample P → ℕ := fun n ω => ∑ m ∈ range n, ∑ u ∈ generation c m R₀ ω,
    a (typeAt R₀ u) (markAt R₀ ω u) with hL
  have hLm : ∀ n, Measurable (L n) := fun n => measurable_sum_range_sum_generation hc ha n R₀
  set E : Set (Sample P) := {ω | ∃ N, ∀ n, L n ω ≤ N} with hE
  have hEm : MeasurableSet E := by
    have h : E = ⋃ N, ⋂ n, L n ⁻¹' Set.Iic N := by ext ω; simp [hE]
    rw [h]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      hLm n (MeasurableSet.of_discrete)
  have hset : {ω | {u : Address V | IsNode c R₀ ω u ∧
      a (typeAt R₀ u) (markAt R₀ ω u) ≠ 0}.Finite} = E := by
    ext ω
    exact finite_setOf_isNode_ne_zero_iff a R₀ ω
  set g : ℝ≥0∞ → Sample P → ℝ≥0∞ := fun t ω => ⨅ n, t ^ L n ω with hg
  have hgm : ∀ t, Measurable (g t) := fun t => Measurable.iInf fun n =>
    (measurable_from_nat (f := fun k : ℕ => t ^ k)).comp (hLm n)
  have hgmono : Monotone g := fun t t' htt' ω => iInf_mono fun n => pow_le_pow_left' htt' _
  have hgE : ∀ t < 1, ∀ ω, g t ω ≤ E.indicator 1 ω := fun t ht ω => by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, Pi.one_apply]
      exact (iInf_le _ 0).trans (by simp [hL])
    · rw [Set.indicator_of_notMem hω]
      refine ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ht) fun k => ?_
      simp only [hE, Set.mem_ofPred_eq, not_exists, not_forall, not_le] at hω
      obtain ⟨n, hn⟩ := hω k
      exact (iInf_le _ n).trans (pow_le_pow_right_of_le_one' ht.le hn.le)
  have hT : ∀ t : Set.Iio (1 : ℝ≥0∞), ⨅ n, (weightedGenFun c μ fun R x =>
      (t : ℝ≥0∞) ^ a R x)^[n] 1 R₀ = ∫⁻ ω, g t ω ∂markArrayLaw μ := fun t =>
    iInf_iterate_weightedGenFun_pow μ hc ha (le_of_lt t.2) R₀
  simp_rw [hT, hset, ← lintegral_indicator_one hEm]
  refine le_antisymm (iSup_le fun t => lintegral_mono (hgE t t.2)) ?_
  obtain ⟨u, hu_mono, hu_mem, hu_tend⟩ :=
    exists_seq_strictMono_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have hsup : ⨆ k, u k = 1 := iSup_eq_of_tendsto hu_mono.monotone hu_tend
  calc ∫⁻ ω, E.indicator 1 ω ∂markArrayLaw μ
      ≤ ∫⁻ ω, ⨆ k, g (u k) ω ∂markArrayLaw μ := lintegral_mono fun ω => by
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          obtain ⟨N, hN⟩ := hω
          calc (1 : ℝ≥0∞) = ⨆ k, u k ^ N := by rw [← ENNReal.iSup_pow, hsup, one_pow]
            _ ≤ ⨆ k, g (u k) ω := iSup_mono fun k => le_iInf fun n =>
                pow_le_pow_right_of_le_one' (hu_mem k).2.le (hN n)
        · simp [Set.indicator_of_notMem hω]
    _ = ⨆ k, ∫⁻ ω, g (u k) ω ∂markArrayLaw μ :=
        lintegral_iSup (fun k => hgm _) fun k l hkl => hgmono (hu_mono.monotone hkl)
    _ ≤ ⨆ t : Set.Iio (1 : ℝ≥0∞), ∫⁻ ω, g t ω ∂markArrayLaw μ :=
        iSup_le fun k => le_iSup_of_le ⟨u k, (hu_mem k).2⟩ le_rfl

end MarkedGaltonWatson
