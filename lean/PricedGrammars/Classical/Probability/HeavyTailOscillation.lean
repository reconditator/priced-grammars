/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import Mathlib.Probability.HasLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.BorelCantelli

/-!
# Two heavy tails along the same draws: each sum outgrows the other

Draw independently from one law and add up two nonnegative functions `f` and `g` of the draws that
are never both positive. When both have tails of the same index `0 < α < 1`, the sums do not settle
in proportion: a single draw with a large `f` outweighs everything drawn before it, and this
happens again and again. Almost surely, for every `K`, the sum of `f` exceeds `K` times the sum of
`g` infinitely often. With the two functions exchanged, the ratio of the sums has limit superior
`∞` and limit inferior `0`.

## Main results

* `ProbabilityTheory.HeavyTail.ae_forall_frequently_mul_sum_le_of_tail` — for independent draws of
  a law `μ` and measurable `f, g ≥ 0` with `f g = 0`, `c T ^ (-α) ≤ μ(f ≥ T) ≤ C T ^ (-α)` and
  `μ(g ≥ T) ≤ C T ^ (-α)` for large `T`, `0 < α < 1`: almost surely, for every `K`,
  `K (∑_{i < n} g + 1) ≤ ∑_{i < n} f` for infinitely many `n`.
* `ProbabilityTheory.HeavyTail.ae_forall_frequently_mul_sum_le` — the same for every `α > 0`, with
  the bound `∫ min(g, T) dμ ≤ C T ^ (1 - α)` on the truncated mean in place of the tail of `g`;
  `ProbabilityTheory.HeavyTail.integral_min_le_of_tail_le` derives that bound from a power tail of
  index below one.
* `ProbabilityTheory.HeavyTail.card_mul_le_measureReal_block` — over one block of draws, the
  probability that the sum of `f` is at least `L` and the sum of `g` at most `T`.
* `ProbabilityTheory.HeavyTail.ae_frequently_of_block` — from a probability bounded below on every
  block of a suitable length to infinitely many `n`, by the second Borel–Cantelli lemma.
* Supporting statements: `ProbabilityTheory.HeavyTail.one_sub_pow_le`,
  `ProbabilityTheory.HeavyTail.disjoint_block`, `ProbabilityTheory.HeavyTail.iIndepSet_of_disjoint`,
  `ProbabilityTheory.HeavyTail.exists_measureReal_lt_le`.

## Modeling decisions

* The draws are a sequence `τ i : Ω → E` of independent measurable maps, each of law `μ`; the
  values `f`, `g` are real and nonnegative.
* The tail of `f` is bounded on both sides by multiples of one power for `T ≥ T₀`, the tail or the
  truncated mean of `g` only from above; regular variation is not assumed.
* The event is read on disjoint blocks of consecutive draws, each long enough to outweigh all the
  draws before it, so the events of the blocks are nearly independent of the past.

## Scope

* No limit law of the sums and no rate of the oscillation is stated.
* The product `f g` is zero at every point; the statement is not made for functions that are both
  positive somewhere.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. II, 2nd ed.,
  Wiley, 1971, chapter VIII, section 8 (truncated moments of a power tail).

## Tags

heavy tail, independent draws, Borel–Cantelli lemma, oscillation, truncated mean
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ProbabilityTheory.HeavyTail

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {μ : Measure E}
  {τ : ℕ → Ω → E} {f g : E → ℝ}

/-- `(1 - a) ^ m ≤ 1 - m a / 2` for `0 ≤ a ≤ 1` and `m a ≤ 1`. -/
theorem one_sub_pow_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m : ℕ} (hm : m * a ≤ 1) :
    (1 - a) ^ m ≤ 1 - m * a / 2 := by
  have h1 : 1 + (m : ℝ) * a ≤ (1 + a) ^ m := one_add_mul_le_pow (by linarith) m
  have h2 : (1 - a) ^ m * (1 + a) ^ m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h0 : 0 ≤ (1 - a) ^ m := pow_nonneg (by linarith) m
  have hma : 0 ≤ (m : ℝ) * a := by positivity
  have h3 : (1 - a) ^ m * (1 + m * a) ≤ 1 := (mul_le_mul_of_nonneg_left h1 h0).trans h2
  have h4 : 1 ≤ (1 - m * a / 2) * (1 + m * a) := by nlinarith
  exact le_of_mul_le_mul_right (h3.trans h4) (by linarith)

/-- **One large term beats a block**: for independent draws `τ i` of a law `μ` and nonnegative
functions `f`, `g` with `f g = 0`, over a finite set `I` of draws with `|I| μ(f ≥ L) ≤ 1` and
`|I| ∫ min(g, T) ≤ T/4`, the event that the `f`-sum over `I` is at least `L` while the `g`-sum is at
most `T` has probability at least `|I| μ(f ≥ L)/4`. Here `T > 0` and `L > 0`. -/
theorem card_mul_le_measureReal_block (hmeas : ∀ i, Measurable (τ i))
    (hlaw : ∀ i, HasLaw (τ i) μ P) (hind : iIndepFun τ P) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x * g x = 0) (I : Finset ℕ)
    {T L : ℝ} (hT : 0 < T) (hL : 0 < L) (h1 : #I * μ.real {x | L ≤ f x} ≤ 1)
    (h2 : #I * ∫ x, min (g x) T ∂μ ≤ T / 4) :
    #I * μ.real {x | L ≤ f x} / 4 ≤
      P.real {ω | L ≤ ∑ i ∈ I, f (τ i ω) ∧ ∑ i ∈ I, g (τ i ω) ≤ T} := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := by
    rw [← (hlaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hmeas 0).aemeasurable
  set a := μ.real {x | L ≤ f x} with ha
  have hSL : MeasurableSet {x | L ≤ f x} := measurableSet_le measurable_const hf
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hAi : ∀ i, P.real (τ i ⁻¹' {x | L ≤ f x}) = a := fun i => by
    rw [ha, ← (hlaw i).map_eq, map_measureReal_apply (hmeas i) hSL]
  set U : Set Ω := ⋃ i ∈ I, τ i ⁻¹' {x | L ≤ f x}
  set h : E → ℝ := fun x => min (g x) T
  have hh : Measurable h := hg.min measurable_const
  have hh0 : ∀ x, 0 ≤ h x := fun x => le_min (hg0 x) hT.le
  have hhT : ∀ x, h x ≤ T := fun x => min_le_right _ _
  have hhi : ∀ i, Integrable (fun ω => h (τ i ω)) P := fun i =>
    Integrable.of_bound (hh.comp (hmeas i)).aestronglyMeasurable T (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hh0 _)]
      exact hhT _)
  have hhint : ∀ i, ∫ ω, h (τ i ω) ∂P = ∫ x, h x ∂μ := fun i => by
    rw [← (hlaw i).map_eq, integral_map (hmeas i).aemeasurable hh.aestronglyMeasurable]
  have hb0 : 0 ≤ ∫ x, h x ∂μ := integral_nonneg hh0
  set B : ℕ → Set Ω := fun i => {ω | T ≤ ∑ j ∈ I.erase i, h (τ j ω)}
  have hBm : ∀ i, MeasurableSet (B i) := fun i => measurableSet_le measurable_const
    (Finset.measurable_sum _ fun j _ => hh.comp (hmeas j))
  have hB : ∀ i, P.real (B i) ≤ 1 / 4 := fun i => by
    have hm := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω => ∑ j ∈ I.erase i, h (τ j ω))
      (ae_of_all _ fun ω => Finset.sum_nonneg fun j _ => hh0 _)
      (integrable_finsetSum _ fun j _ => hhi j) T
    rw [integral_finsetSum _ fun j _ => hhi j] at hm
    simp_rw [hhint, Finset.sum_const, nsmul_eq_mul] at hm
    have hc : ((#(I.erase i) : ℕ) : ℝ) ≤ #I := Nat.cast_le.2 (Finset.card_erase_le)
    have hm2 : T * P.real (B i) ≤ T / 4 :=
      hm.trans ((mul_le_mul_of_nonneg_right hc hb0).trans h2)
    rw [mul_comm] at hm2
    exact le_of_mul_le_mul_right (hm2.trans_eq (by ring)) hT
  have hbad : ∀ i, P.real (τ i ⁻¹' {x | L ≤ f x} ∩ B i) ≤ a * (1 / 4) := fun i => by
    have hI := hind.indepFun_finset {i} (I.erase i)
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase i I)) hmeas
    have hS1 : MeasurableSet {y : (({i} : Finset ℕ)) → E | L ≤ f (y ⟨i, mem_singleton_self i⟩)} :=
      measurableSet_le measurable_const (hf.comp (measurable_pi_apply _))
    have hS2 : MeasurableSet {y : (I.erase i) → E | T ≤ ∑ j, h (y j)} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ => hh.comp (measurable_pi_apply _))
    have hx := hI.measure_inter_preimage_eq_mul _ _ hS1 hS2
    have e2 : (fun ω (j : (I.erase i)) => τ j ω) ⁻¹' {y : (I.erase i) → E | T ≤ ∑ j, h (y j)} =
        B i := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B]
      rw [Finset.sum_coe_sort (I.erase i) fun j => h (τ j ω)]
    rw [e2] at hx
    change P (τ i ⁻¹' {x | L ≤ f x} ∩ B i) = P (τ i ⁻¹' {x | L ≤ f x}) * P (B i) at hx
    rw [measureReal_def, hx, ENNReal.toReal_mul]
    change P.real (τ i ⁻¹' {x | L ≤ f x}) * P.real (B i) ≤ _
    rw [hAi]
    exact mul_le_mul_of_nonneg_left (hB i) ha0
  have hUm : MeasurableSet U := Finset.measurableSet_biUnion _ fun i _ => hmeas i hSL
  have hU : #I * a / 2 ≤ P.real U := by
    have hc : P.real Uᶜ = (1 - a) ^ #I := by
      have hcomp : Uᶜ = ⋂ i ∈ I, τ i ⁻¹' {x | L ≤ f x}ᶜ := by
        simp [U, Set.compl_iUnion]
      rw [hcomp, measureReal_def, hind.measure_inter_preimage_eq_mul I
        (sets := fun _ => {x | L ≤ f x}ᶜ) fun i _ => hSL.compl, ENNReal.toReal_prod,
        ← Finset.prod_const]
      refine Finset.prod_congr rfl fun i _ => ?_
      change P.real (τ i ⁻¹' {x | L ≤ f x})ᶜ = _
      rw [probReal_compl_eq_one_sub (hmeas i hSL), hAi]
    have := probReal_compl_eq_one_sub (μ := P) hUm
    have := one_sub_pow_le ha0 ha1 h1
    linarith
  have hcover : U ⊆ {ω | L ≤ ∑ i ∈ I, f (τ i ω) ∧ ∑ i ∈ I, g (τ i ω) ≤ T} ∪
      ⋃ i ∈ I, τ i ⁻¹' {x | L ≤ f x} ∩ B i := by
    intro ω hω
    obtain ⟨i, hi, hiL⟩ := Set.mem_iUnion₂.1 hω
    have hiL : L ≤ f (τ i ω) := hiL
    have hLs : L ≤ ∑ i ∈ I, f (τ i ω) :=
      hiL.trans (Finset.single_le_sum (f := fun i => f (τ i ω)) (fun j _ => hf0 _) hi)
    rcases le_or_gt (∑ i ∈ I, g (τ i ω)) T with hs | hs
    · exact Or.inl ⟨hLs, hs⟩
    · refine Or.inr (Set.mem_iUnion₂.2 ⟨i, hi, hiL, ?_⟩)
      have hgi : g (τ i ω) = 0 := by
        rcases mul_eq_zero.1 (hfg (τ i ω)) with h | h
        · linarith
        · exact h
      rw [← Finset.add_sum_erase _ _ hi, hgi, zero_add] at hs
      change T ≤ ∑ j ∈ I.erase i, h (τ j ω)
      by_cases hex : ∃ j ∈ I.erase i, T ≤ g (τ j ω)
      · obtain ⟨j, hj, hjT⟩ := hex
        have : h (τ j ω) = T := min_eq_right hjT
        rw [← this]
        exact Finset.single_le_sum (f := fun j => h (τ j ω)) (fun j _ => hh0 _) hj
      · push Not at hex
        rw [Finset.sum_congr rfl fun j hj => min_eq_left (hex j hj).le]
        exact hs.le
  have hle := (measureReal_mono (μ := P) hcover (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hsum : P.real (⋃ i ∈ I, τ i ⁻¹' {x | L ≤ f x} ∩ B i) ≤ #I * (a * (1 / 4)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => hbad i
  linarith

/-- Two blocks of consecutive indices cut at an increasing sequence are disjoint. -/
theorem disjoint_block {N : ℕ → ℕ} (hN : Monotone N) {k l : ℕ} (hkl : k ≠ l) :
    Disjoint (Finset.Ico (N k) (N (k + 1))) (Finset.Ico (N l) (N (l + 1))) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  rw [Finset.mem_Ico] at hi hi'
  rcases lt_or_gt_of_ne hkl with h | h
  · exact absurd (hN (show k + 1 ≤ l from h)) (by omega)
  · exact absurd (hN (show l + 1 ≤ k from h)) (by omega)

/-- Events read on disjoint finite sets of independent draws are independent. -/
theorem iIndepSet_of_disjoint (hmeas : ∀ i, Measurable (τ i)) (hind : iIndepFun τ P)
    {S : ℕ → Finset ℕ} (hS : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    {A : ∀ k, Set (S k → E)} (hA : ∀ k, MeasurableSet (A k)) :
    iIndepSet (fun k => (fun ω (i : S k) => τ i ω) ⁻¹' A k) P := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hr : ∀ k, Measurable fun ω (i : S k) => τ i ω := fun k =>
    measurable_pi_lambda _ fun i => hmeas i
  rw [iIndepSet_iff_meas_biInter fun k => hr k (hA k)]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    classical
    have hd : Disjoint (S k) (s.biUnion S) := (Finset.disjoint_biUnion_right _ _ _).2
      fun l hl => hS k l (by rintro rfl; exact hk hl)
    have hI := hind.indepFun_finset (S k) (s.biUnion S) hd hmeas
    set A' : Set (s.biUnion S → E) := ⋂ l : s, (fun (y : s.biUnion S → E) (i : S l) =>
      y ⟨i, Finset.mem_biUnion.2 ⟨l, l.2, i.2⟩⟩) ⁻¹' A l
    have hA' : MeasurableSet A' := MeasurableSet.iInter fun l =>
      (measurable_pi_lambda _ fun i => measurable_pi_apply _) (hA l)
    have e : (⋂ l ∈ s, (fun ω (i : S l) => τ i ω) ⁻¹' A l) =
        (fun ω (i : s.biUnion S) => τ i ω) ⁻¹' A' := by
      ext ω
      simp [A']
    rw [Finset.set_biInter_insert, Finset.prod_insert hk, ← ih, e]
    exact hI.measure_inter_preimage_eq_mul _ _ (hA k) hA'

/-- A real random variable exceeds a large enough bound with small probability. -/
theorem exists_measureReal_lt_le [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ P.real {ω | M < X ω} ≤ ε := by
  have hanti : Antitone fun n : ℕ => {ω | (n : ℝ) < X ω} := fun m n hmn ω hω => by
    have hω : (n : ℝ) < X ω := hω
    exact lt_of_le_of_lt (Nat.cast_le.2 hmn) hω
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun n : ℕ => (measurableSet_lt (measurable_const (a := (n : ℝ))) hX).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have he : ⋂ n : ℕ, {ω | (n : ℝ) < X ω} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
    exact absurd (Set.mem_iInter.1 hω n) (not_lt.2 hn)
  rw [he, measure_empty] at h
  obtain ⟨n, hn⟩ := (h.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
  exact ⟨n, n.cast_nonneg, ENNReal.toReal_le_of_le_ofReal hε.le hn⟩

/-- **From one block to infinitely many**: let `τ i` be independent draws and `f ≥ 0`. If for some
`p > 0` and every `M ≥ 0` there is a length `m` such that, over every block of `m` consecutive
draws, `K (∑ g + M + 1) ≤ ∑ f` has probability at least `p`, then almost surely
`K (∑_{i < n} g + 1) ≤ ∑_{i < n} f` for infinitely many `n`. Here `K > 0`. -/
theorem ae_frequently_of_block (hmeas : ∀ i, Measurable (τ i)) (hind : iIndepFun τ P)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) {K p : ℝ}
    (hK : 0 < K) (hp : 0 < p)
    (hblock : ∀ M : ℝ, 0 ≤ M → ∃ m : ℕ, ∀ a : ℕ, p ≤ P.real {ω |
      K * (∑ i ∈ Finset.Ico a (a + m), g (τ i ω) + M + 1) ≤
        ∑ i ∈ Finset.Ico a (a + m), f (τ i ω)}) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      K * (∑ i ∈ Finset.range n, g (τ i ω) + 1) ≤ ∑ i ∈ Finset.range n, f (τ i ω) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hS : ∀ (φ : E → ℝ), Measurable φ → ∀ I : Finset ℕ,
      Measurable fun ω => ∑ i ∈ I, φ (τ i ω) := fun φ hφ I =>
    Finset.measurable_sum _ fun i _ => hφ.comp (hmeas i)
  -- the bound on the past and the length of the next block
  have hnext : ∀ N : ℕ, ∃ M : ℝ, ∃ m : ℕ, 1 ≤ m ∧
      P.real {ω | M < ∑ i ∈ Finset.range N, g (τ i ω)} ≤ (1 / 2) ^ N ∧
      ∀ a : ℕ, p ≤ P.real {ω | K * (∑ i ∈ Finset.Ico a (a + m), g (τ i ω) + M + 1) ≤
        ∑ i ∈ Finset.Ico a (a + m), f (τ i ω)} := fun N => by
    obtain ⟨M, hM0, hM⟩ := exists_measureReal_lt_le (P := P) (hS g hg (Finset.range N))
      (ε := (1 / 2) ^ N) (by positivity)
    obtain ⟨m, hm⟩ := hblock M hM0
    refine ⟨M, m, Nat.one_le_iff_ne_zero.2 ?_, hM, hm⟩
    rintro rfl
    have h := hm 0
    have he : {ω | K * (∑ i ∈ Finset.Ico 0 (0 + 0), g (τ i ω) + M + 1) ≤
        ∑ i ∈ Finset.Ico 0 (0 + 0), f (τ i ω)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, Set.mem_ofPred_eq] at hω
      nlinarith
    rw [he, measureReal_empty] at h
    linarith
  choose M m hm1 hM hm using hnext
  set N : ℕ → ℕ := fun k => Nat.rec 0 (fun _ n => n + m n) k
  have hNs : ∀ k, N (k + 1) = N k + m (N k) := fun k => rfl
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun k => by
    rw [hNs]
    have := hm1 (N k)
    omega
  -- the good events of the blocks happen infinitely often
  set A : ∀ k, Set (Finset.Ico (N k) (N (k + 1)) → E) := fun k =>
    {y | K * (∑ i, g (y i) + M (N k) + 1) ≤ ∑ i, f (y i)}
  have hA : ∀ k, MeasurableSet (A k) := fun k => by
    refine measurableSet_le (measurable_const.mul (((Finset.measurable_sum _ fun i _ =>
      hg.comp (measurable_pi_apply i)).add_const _).add_const _))
      (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i))
  set G : ℕ → Set Ω := fun k => (fun ω (i : Finset.Ico (N k) (N (k + 1))) => τ i ω) ⁻¹' A k
  have hGe : ∀ k, G k = {ω | K * (∑ i ∈ Finset.Ico (N k) (N (k + 1)), g (τ i ω) + M (N k) + 1) ≤
      ∑ i ∈ Finset.Ico (N k) (N (k + 1)), f (τ i ω)} := fun k => by
    ext ω
    simp only [G, A, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [Finset.sum_coe_sort (Finset.Ico (N k) (N (k + 1))) fun i => g (τ i ω),
      Finset.sum_coe_sort (Finset.Ico (N k) (N (k + 1))) fun i => f (τ i ω)]
  have hGm : ∀ k, MeasurableSet (G k) := fun k => by
    have hr : Measurable fun ω (i : Finset.Ico (N k) (N (k + 1))) => τ i ω :=
      measurable_pi_lambda _ fun i => hmeas i
    exact hr (hA k)
  have hGi : iIndepSet G P := iIndepSet_of_disjoint hmeas hind
    (fun k l hkl => disjoint_block hNmono.monotone hkl) hA
  have hGp : ∀ k, ENNReal.ofReal p ≤ P (G k) := fun k => by
    rw [← ofReal_measureReal, hGe, hNs]
    exact ENNReal.ofReal_le_ofReal (hm (N k) (N k))
  have hGs : ∑' k, P (G k) = ⊤ := by
    refine top_le_iff.1 (le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum hGp))
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne').symm
  have hG1 := measure_limsup_eq_one hGm hGi hGs
  have hGae : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, ω ∈ G k := by
    have : ∀ᵐ ω ∂P, ω ∈ limsup G atTop :=
      (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hGm).nullMeasurableSet).mpr
        (by rw [hG1, measure_univ])
    exact this.mono fun ω hω => mem_limsup_iff_frequently_mem.mp hω
  -- the past is eventually below its bound
  have hpast : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∑ i ∈ Finset.range (N k), g (τ i ω) ≤ M (N k) := by
    have hsum : ∑' k, P {ω | M (N k) < ∑ i ∈ Finset.range (N k), g (τ i ω)} ≠ ⊤ := by
      have hle : ∀ k, P {ω | M (N k) < ∑ i ∈ Finset.range (N k), g (τ i ω)} ≤
          ENNReal.ofReal ((1 / 2) ^ k) := fun k => by
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal ((hM (N k)).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hNmono.id_le k)))
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem hsum).mono fun ω hω => hω.mono fun k hk => not_lt.1 hk
  filter_upwards [hGae, hpast] with ω h1 h2
  have h3 : ∃ᶠ k in atTop, K * (∑ i ∈ Finset.range (N (k + 1)), g (τ i ω) + 1) ≤
      ∑ i ∈ Finset.range (N (k + 1)), f (τ i ω) := by
    refine (h1.and_eventually h2).mono fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := hk
    rw [hGe] at hk1
    have hle := (hNmono (Nat.lt_succ_self k)).le
    have eg := Finset.sum_range_add_sum_Ico (fun i => g (τ i ω)) hle
    have ef := Finset.sum_range_add_sum_Ico (fun i => f (τ i ω)) hle
    have hf' : 0 ≤ ∑ i ∈ Finset.range (N k), f (τ i ω) := Finset.sum_nonneg fun i _ => hf0 _
    rw [← eg, ← ef]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hK.le) (hk1.trans (le_add_of_nonneg_left hf'))
    linarith
  have ht : Tendsto (fun k => N (k + 1)) atTop atTop :=
    hNmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  exact ht.frequently h3

/-- **Sums with heavy tails of the same index outgrow each other**: let `τ i` be independent
draws of a law `μ` and `f, g ≥ 0` functions with `f g = 0`. Suppose that for some `α > 0`,
`c, C > 0` and all `T ≥ T₀`, `c T ^ (-α) ≤ μ(f ≥ T) ≤ C T ^ (-α)` and
`∫ min(g, T) dμ ≤ C T ^ (1 - α)`. Then almost surely, for every `K`, the partial sums satisfy
`K (∑_{i < n} g + 1) ≤ ∑_{i < n} f` for infinitely many `n`. -/
theorem ae_forall_frequently_mul_sum_le (hmeas : ∀ i, Measurable (τ i))
    (hlaw : ∀ i, HasLaw (τ i) μ P) (hind : iIndepFun τ P) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x * g x = 0) {α c C T₀ : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ T, T₀ ≤ T → c * T ^ (-α) ≤ μ.real {x | T ≤ f x})
    (hup : ∀ T, T₀ ≤ T → μ.real {x | T ≤ f x} ≤ C * T ^ (-α))
    (hgup : ∀ T, T₀ ≤ T → ∫ x, min (g x) T ∂μ ≤ C * T ^ (1 - α)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop,
      K * (∑ i ∈ Finset.range n, g (τ i ω) + 1) ≤ ∑ i ∈ Finset.range n, f (τ i ω) := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop,
      ((k : ℝ) + 1) * (∑ i ∈ Finset.range n, g (τ i ω) + 1) ≤
        ∑ i ∈ Finset.range n, f (τ i ω) := by
    intro k
    set K : ℝ := (k : ℝ) + 1
    have hK1 : 1 ≤ K := by simp [K]
    have hK : 0 < K := by linarith
    set δ : ℝ := 1 / (4 * C) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδC : δ * C = 1 / 4 := by rw [hδ]; field_simp
    refine ae_frequently_of_block hmeas hind hf hg hf0 hK
      (p := δ * c * (2 * K) ^ (-α) / 8) (by positivity) fun M hM => ?_
    obtain ⟨T, hTT, hT1, hTM, hTα⟩ : ∃ T, T₀ ≤ T ∧ 1 ≤ T ∧ M + 1 ≤ T ∧ 2 / δ ≤ T ^ α := by
      have := (tendsto_rpow_atTop hα).eventually_ge_atTop (2 / δ)
      obtain ⟨T, h⟩ := ((eventually_ge_atTop T₀).and ((eventually_ge_atTop 1).and
        ((eventually_ge_atTop (M + 1)).and this))).exists
      exact ⟨T, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    have hT : 0 < T := by linarith
    have hTα0 : 0 < T ^ α := Real.rpow_pos_of_pos hT α
    have hδT : 2 ≤ δ * T ^ α := by
      rw [div_le_iff₀ hδ0] at hTα
      linarith
    set m : ℕ := ⌊δ * T ^ α⌋₊
    have hm1 : (m : ℝ) ≤ δ * T ^ α := Nat.floor_le (by positivity)
    have hm2 : δ * T ^ α / 2 ≤ m := by
      have := (Nat.lt_floor_add_one (δ * T ^ α)).le
      linarith
    have hLT : T ≤ 2 * K * T := by nlinarith
    have hLα : (2 * K * T) ^ (-α) = (2 * K) ^ (-α) * T ^ (-α) :=
      Real.mul_rpow (by positivity) hT.le
    have hTT' : T ^ α * T ^ (-α) = 1 := by
      rw [← Real.rpow_add hT, add_neg_cancel, Real.rpow_zero]
    have hKα : (2 * K) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    refine ⟨m, fun a => ?_⟩
    have hcard : #(Finset.Ico a (a + m)) = m := by simp
    have h := card_mul_le_measureReal_block hmeas hlaw hind hf hg hf0 hg0 hfg
      (Finset.Ico a (a + m)) hT (L := 2 * K * T) (by positivity) (by
        rw [hcard]
        calc (m : ℝ) * μ.real {x | 2 * K * T ≤ f x}
            ≤ (δ * T ^ α) * (C * (1 * T ^ (-α))) := by
              refine mul_le_mul hm1 ((hup _ (hTT.trans hLT)).trans ?_) measureReal_nonneg
                (by positivity)
              rw [hLα]
              gcongr
          _ = (δ * C) * (T ^ α * T ^ (-α)) := by ring
          _ ≤ 1 := by rw [hTT', hδC]; norm_num) (by
        rw [hcard]
        have e : T ^ (1 - α) = T * T ^ (-α) := by
          rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_one]
        calc (m : ℝ) * ∫ x, min (g x) T ∂μ
            ≤ (δ * T ^ α) * (C * T ^ (1 - α)) :=
              mul_le_mul hm1 (hgup T hTT) (integral_nonneg fun x => le_min (hg0 x) hT.le)
                (by positivity)
          _ = (δ * C) * T * (T ^ α * T ^ (-α)) := by rw [e]; ring
          _ ≤ T / 4 := by rw [hTT', hδC]; linarith)
    rw [hcard] at h
    refine le_trans ?_ (h.trans (measureReal_mono ?_ (measure_ne_top_of_subset
      (Set.subset_univ _) (have := hind.isProbabilityMeasure; measure_ne_top P _))))
    · have h1 : δ * T ^ α / 2 * (c * ((2 * K) ^ (-α) * T ^ (-α))) ≤
          m * μ.real {x | 2 * K * T ≤ f x} := by
        rw [← hLα]
        exact mul_le_mul hm2 (hlow _ (hTT.trans hLT)) (by positivity) (by positivity)
      have h2 : δ * T ^ α / 2 * (c * ((2 * K) ^ (-α) * T ^ (-α))) =
          δ * c * (2 * K) ^ (-α) / 2 := by
        linear_combination (δ * c * (2 * K) ^ (-α) / 2) * hTT'
      linarith
    · rintro ω ⟨h1, h2⟩
      refine le_trans ?_ h1
      calc K * (∑ i ∈ Finset.Ico a (a + m), g (τ i ω) + M + 1) ≤ K * (T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) hK.le
        _ = 2 * K * T := by ring
  filter_upwards [ae_all_iff.2 key] with ω hω K
  obtain ⟨k, hk⟩ := exists_nat_ge K
  refine (hω k).mono fun n hn => le_trans (mul_le_mul_of_nonneg_right ?_ ?_) hn
  · linarith
  · have : 0 ≤ ∑ i ∈ Finset.range n, g (τ i ω) := Finset.sum_nonneg fun i _ => hg0 _
    linarith

/-- **The truncated mean under a power tail**: if `μ(g ≥ t) ≤ C t ^ (-α)` for every `t > 0`, with
`α < 1`, then `∫ min(g, T) dμ ≤ C / (1 - α) T ^ (1 - α)` for every `T > 0`. Here `μ` is a
probability law and `g ≥ 0`. -/
theorem integral_min_le_of_tail_le [IsProbabilityMeasure μ] (hg : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) {α C : ℝ} (hα : α < 1)
    (htail : ∀ t, 0 < t → μ.real {x | t ≤ g x} ≤ C * t ^ (-α)) {T : ℝ} (hT : 0 < T) :
    ∫ x, min (g x) T ∂μ ≤ C / (1 - α) * T ^ (1 - α) := by
  have hm : Measurable fun x => min (g x) T := hg.min measurable_const
  have h0 : ∀ x, 0 ≤ min (g x) T := fun x => le_min (hg0 x) hT.le
  have hi : Integrable (fun x => min (g x) T) μ :=
    Integrable.of_bound hm.aestronglyMeasurable T (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (h0 x)]
      exact min_le_right _ _)
  rw [hi.integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ fun x => min_le_right _ _)]
  have hr : IntervalIntegrable (fun t : ℝ => C * t ^ (-α)) volume 0 T :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
  have hr' : IntegrableOn (fun t : ℝ => C * t ^ (-α)) (Set.Ioc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).1 hr
  have hle : ∫ t in Set.Ioc 0 T, μ.real {x | t ≤ min (g x) T} ≤
      ∫ t in Set.Ioc 0 T, C * t ^ (-α) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => measureReal_nonneg) hr' ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (htail t ht.1)
    exact fun x hx => le_trans (show t ≤ min (g x) T from hx) (min_le_left _ _)
  refine hle.trans_eq ?_
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
    show -α + 1 = 1 - α by ring]
  ring

/-- **Two heavy tails of the same index: each sum outgrows the other, infinitely often**: let `τ i`
be independent draws of a law `μ`, and let `f, g ≥ 0` be measurable functions with `f g = 0`.
Suppose that for some `0 < α < 1`, `c, C > 0` and all `T ≥ T₀`,
`c T ^ (-α) ≤ μ(f ≥ T) ≤ C T ^ (-α)` and `μ(g ≥ T) ≤ C T ^ (-α)`. Then almost surely, for every
`K`, `K (∑_{i < n} g + 1) ≤ ∑_{i < n} f` for infinitely many `n`. -/
theorem ae_forall_frequently_mul_sum_le_of_tail (hlaw : ∀ i, HasLaw (τ i) μ P)
    (hind : iIndepFun τ P) (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hfg : ∀ x, f x * g x = 0) {α c C T₀ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ T, T₀ ≤ T → c * T ^ (-α) ≤ μ.real {x | T ≤ f x})
    (hup : ∀ T, T₀ ≤ T → μ.real {x | T ≤ f x} ≤ C * T ^ (-α))
    (hgup : ∀ T, T₀ ≤ T → μ.real {x | T ≤ g x} ≤ C * T ^ (-α)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, ∃ᶠ n in atTop,
      K * (∑ i ∈ Finset.range n, g (τ i ω) + 1) ≤ ∑ i ∈ Finset.range n, f (τ i ω) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hμ : IsProbabilityMeasure μ := by
    rw [← (hlaw 0).map_eq]
    exact Measure.isProbabilityMeasure_map (hlaw 0).aemeasurable
  set T₁ : ℝ := max T₀ 1
  have hT₁ : 1 ≤ T₁ := le_max_right _ _
  set C' : ℝ := C + T₁ ^ α
  have hC' : 0 < C' := by positivity
  have htail : ∀ t, 0 < t → μ.real {x | t ≤ g x} ≤ C' * t ^ (-α) := fun t ht => by
    have ht0 : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht _
    rcases le_total T₁ t with h | h
    · refine (hgup t ((le_max_left _ _).trans h)).trans (mul_le_mul_of_nonneg_right ?_ ht0.le)
      exact le_add_of_nonneg_right (by positivity)
    · refine measureReal_le_one.trans ?_
      have h1 : 1 ≤ T₁ ^ α * t ^ (-α) := by
        rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
        exact Real.rpow_le_rpow ht.le h hα.le
      calc (1 : ℝ) ≤ T₁ ^ α * t ^ (-α) := h1
        _ ≤ C' * t ^ (-α) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) ht0.le
  have h1α : 0 < 1 - α := by linarith
  set C'' : ℝ := C' / (1 - α)
  have hC'' : C' ≤ C'' := by
    rw [le_div_iff₀ h1α]
    nlinarith
  -- measurable versions of the draws
  set σ : ℕ → Ω → E := fun i => (hlaw i).aemeasurable.mk (τ i)
  have hσm : ∀ i, Measurable (σ i) := fun i => (hlaw i).aemeasurable.measurable_mk
  have hσe : ∀ i, τ i =ᵐ[P] σ i := fun i => (hlaw i).aemeasurable.ae_eq_mk
  have hσl : ∀ i, HasLaw (σ i) μ P := fun i =>
    ⟨(hσm i).aemeasurable, by rw [← Measure.map_congr (hσe i), (hlaw i).map_eq]⟩
  have key := ae_forall_frequently_mul_sum_le hσm hσl (hind.congr hσe) hf hg hf0 hg0 hfg
    (T₀ := T₁) hα hc (hC'.trans_le hC'') (fun T hT => hlow T ((le_max_left _ _).trans hT))
    (fun T hT => (hup T ((le_max_left _ _).trans hT)).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (by positivity)).trans hC'')
      (Real.rpow_nonneg (by linarith) _)))
    fun T hT => integral_min_le_of_tail_le hg hg0 hα1 htail (by linarith)
  filter_upwards [key, ae_all_iff.2 hσe] with ω h1 h2
  simpa only [h2] using h1

end ProbabilityTheory.HeavyTail
