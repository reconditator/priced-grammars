/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Classical.PolynomialSystem.LimitZeroProbability
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTail
public import PricedGrammars.DerivationLaw.BranchingProcess.CriticalDepthTailClassBlock
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Classical.PolynomialSystem.PolynomialSystemSizes
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.FixedPoint
import PricedGrammars.Classical.Probability.GaltonWatson.Multitype.HarrisL2

/-!
# Where the limit is zero, at one rate and with zeros in the eigenvector

For a probabilistic polynomial system whose mean matrix has a nonnegative right eigenvector `v` at
`ρ > 1`, this module determines when the limit of `⟨Z_n, v⟩ / ρ ^ n` is positive, also when `v`
vanishes at some rules and the matrix is reducible. The mechanism is that the probabilities of a
zero limit are a fixed point of the system, that two comparable fixed points below one agree, and
that the rules where `v` vanishes can be read as one.

## Main results

* `eq_of_fixedPoint_of_le_of_lt_one` — two comparable fixed points strictly below one agree, with
  `v > 0` and `ρ > 1`.
* `limitZeroProb_lt_one_and_eq_extinctionVector` — with `v > 0` the probability of a zero limit is
  below one and equals the extinction probability.
* `limitZeroProb_eq_extendOne` — with `v ≥ 0` it is one where `v = 0`, and on the rules where
  `v > 0` it is the extinction probability of the system restricted to them.
* `MonotonePolySystem.pos_limitProcess_ae_eq_forall_exists` — almost surely the limit is positive
  exactly when every generation holds a rule with `v > 0`.
* `PricedGrammars.Skeleton.pos_limitProcess_ae_eq_forall_exists` — the same on a grammar, with
  `P_R(W = 0) < 1` exactly when `v R > 0`.

## Modeling decisions

* The restricted system reads every variable outside the set as one, which drops the references to
  those rules; `extendOne` puts the value one at them.

## Scope

* One rate: `v` is an eigenvector at a single `ρ > 1`.

## Tags

multitype branching process, reducible, extinction, martingale limit
-/

@[expose] public section

open PricedGrammars.DepthTail Matrix Filter PricedGrammars MultitypeGaltonWatson MeasureTheory
  MonotonePolySystem
open scoped Topology

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
/-- **Uniqueness of the fixed point below `𝟙`, without irreducibility**: with a strictly positive
right eigenvector at `ρ > 1`, two comparable fixed points strictly below one agree. Here the system
is probabilistic and the smaller point is nonnegative. -/
theorem eq_of_fixedPoint_of_le_of_lt_one (hF : F.IsProbabilistic) {v : V → ℝ} {ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ R, 0 < v R)
    (hvm : F.meanMatrix *ᵥ v = ρ • v) {q s : V → ℝ} (hq0 : ∀ R, 0 ≤ q R) (hqs : ∀ R, q R ≤ s R)
    (hs1 : ∀ R, s R < 1) (hq : F.evalReal q = q) (hs : F.evalReal s = s) : s = q := by
  by_contra hne
  have hq1 : ∀ R, q R < 1 := fun R => (hqs R).trans_lt (hs1 R)
  obtain ⟨R₁, hR₁⟩ := Function.ne_iff.1 hne
  have : Nonempty V := ⟨R₁⟩
  obtain ⟨R₀, hR₀⟩ := Finite.exists_max fun R => (s R - q R) / (1 - q R)
  set t := (s R₀ - q R₀) / (1 - q R₀) with ht
  have hd : ∀ R, 0 < 1 - q R := fun R => sub_pos.2 (hq1 R)
  have ht0 : 0 < t := lt_of_lt_of_le
    (div_pos (sub_pos.2 (lt_of_le_of_ne (hqs R₁) (Ne.symm hR₁))) (hd R₁)) (hR₀ R₁)
  have ht1 : t < 1 := (div_lt_one (hd _)).2 (by linarith [hs1 R₀])
  set c : V → ℝ := fun S => (1 - t) * q S + t with hc
  have hsc : ∀ S, s S ≤ c S := fun S => by
    have := (div_le_iff₀ (hd S)).1 (hR₀ S)
    simp only [hc]; nlinarith
  have hs0 : ∀ S, 0 ≤ s S := fun S => (hq0 S).trans (hqs S)
  have hsum : ∀ R, ∑ k, F.coeff R k = 1 := fun R => by
    simpa [MonotonePolySystem.evalReal] using congrFun hF R
  have hmix : ∀ R k, (∏ S, c S ^ F.exponent R k S ≤ (1 - t) * ∏ S, q S ^ F.exponent R k S + t) ∧
      (2 ≤ ∑ S, F.exponent R k S →
        ∏ S, c S ^ F.exponent R k S < (1 - t) * ∏ S, q S ^ F.exponent R k S + t) := fun R k => by
    have h := Multiset.prod_map_convexCombo_lt hq0 hq1 ht0 ht1
      (∑ S, Multiset.replicate (F.exponent R k S) S)
    have e : ∀ g : V → ℝ, ((∑ S, Multiset.replicate (F.exponent R k S) S).map g).prod =
        ∏ S, g S ^ F.exponent R k S := fun g => by
      rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
      simp
    rw [e, e] at h
    refine ⟨h.2.2.2.1, fun h2 => h.2.2.2.2 ?_⟩
    simpa [Multiset.card_sum] using h2
  -- at a maximiser every monomial of positive coefficient is of degree at most one, at a maximiser
  have hkey : ∀ R, s R = c R → ∀ k, 0 < F.coeff R k → ∑ S, F.exponent R k S ≤ 1 ∧
      ∀ S, F.exponent R k S ≠ 0 → s S = c S := fun R hR k hk => by
    have hle : ∀ j, F.coeff R j * ∏ S, s S ^ F.exponent R j S ≤
        F.coeff R j * ((1 - t) * ∏ S, q S ^ F.exponent R j S + t) := fun j =>
      mul_le_mul_of_nonneg_left ((Finset.prod_le_prod (fun S _ => pow_nonneg (hs0 S) _)
        fun S _ => pow_le_pow_left₀ (hs0 S) (hsc S) _).trans (hmix R j).1) (F.coeff_nonneg R j)
    have htot : ∑ j, F.coeff R j * ∏ S, s S ^ F.exponent R j S =
        ∑ j, F.coeff R j * ((1 - t) * ∏ S, q S ^ F.exponent R j S + t) := by
      have e1 : ∑ j, F.coeff R j * ∏ S, s S ^ F.exponent R j S = s R := congrFun hs R
      have e2 : ∑ j, F.coeff R j * ∏ S, q S ^ F.exponent R j S = q R := congrFun hq R
      rw [e1, hR]
      simp only [hc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum R, one_mul]
      rw [← e2, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have heq := mul_left_cancel₀ hk.ne'
      ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 htot k (Finset.mem_univ k))
    have hsc' : ∏ S, s S ^ F.exponent R k S ≤ ∏ S, c S ^ F.exponent R k S :=
      Finset.prod_le_prod (fun S _ => pow_nonneg (hs0 S) _)
        fun S _ => pow_le_pow_left₀ (hs0 S) (hsc S) _
    have hdeg : ∑ S, F.exponent R k S ≤ 1 := by
      by_contra h
      have := (hmix R k).2 (by omega)
      linarith
    refine ⟨hdeg, fun S hS => ?_⟩
    have h1 : ∀ g : V → ℝ, ∏ T, g T ^ F.exponent R k T = g S := fun g => by
      have hS1 : F.exponent R k S = 1 := by
        have := Finset.single_le_sum (f := F.exponent R k) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ S)
        omega
      rw [Finset.prod_eq_single S, hS1, pow_one]
      · intro T _ hT
        have : F.exponent R k S + F.exponent R k T ≤ ∑ T, F.exponent R k T :=
          Finset.add_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ S) (Finset.mem_univ T)
            (Ne.symm hT)
        rw [show F.exponent R k T = 0 by omega, pow_zero]
      · simp
    have := (hmix R k).1
    rw [h1 s] at heq
    rw [h1 c] at this
    exact le_antisymm (hsc S) (by linarith)
  have hR₀c : s R₀ = c R₀ := by
    have := div_mul_cancel₀ (s R₀ - q R₀) (hd R₀).ne'
    rw [← ht] at this
    simp only [hc]; linarith
  obtain ⟨R, hR, hmax⟩ := (Finset.univ.filter fun S => s S = c S).exists_max_image v
    ⟨R₀, by simpa using hR₀c⟩
  have hRc : s R = c R := by simpa using hR
  have hle : (F.meanMatrix *ᵥ v) R ≤ v R := by
    rw [DepthTail.mulVec_apply_eq, ← one_mul (v R), ← hsum R, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases (F.coeff_nonneg R k).eq_or_lt with h0 | hk
    · simp [← h0]
    · obtain ⟨hdeg, hS⟩ := hkey R hRc k hk
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      calc ∑ S, (F.exponent R k S : ℝ) * v S ≤ ∑ S, (F.exponent R k S : ℝ) * v R :=
            Finset.sum_le_sum fun S _ => by
              by_cases h : F.exponent R k S = 0
              · simp [h]
              · exact mul_le_mul_of_nonneg_left (hmax S (by simpa using hS S h)) (Nat.cast_nonneg _)
        _ = ((∑ S, F.exponent R k S : ℕ) : ℝ) * v R := by rw [Nat.cast_sum, Finset.sum_mul]
        _ ≤ v R := mul_le_of_le_one_left (hv R).le (by exact_mod_cast hdeg)
  rw [hvm, Pi.smul_apply, smul_eq_mul] at hle
  nlinarith [hv R]

/-- With `v > 0`, `M v = ρ v` and `ρ > 1`: the probability of a zero limit is below one at every
rule and equals the extinction probability. Here `M` is the mean matrix of a probabilistic
polynomial system. -/
theorem limitZeroProb_lt_one_and_eq_extinctionVector
    [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {v : V → ℝ}
    {ρ : ℝ} (hρ : 1 < ρ) (hv : ∀ R, 0 < v R) (hvm : F.meanMatrix *ᵥ v = ρ • v) :
    (∀ R, limitZeroProb F v ρ R < 1) ∧ limitZeroProb F v ρ = extinctionVector F.offspringMeasure :=
      by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hM := F.hasMeanMatrix_offspringMeasure
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hv0 : 0 ≤ v := fun R => (hv R).le
  have hfix := genFun_measureReal_limitProcess_eq_zero hM hvm hv0 hρ0
  have hψ1 : ∀ R, limitZeroProb F v ρ R < 1 := fun R => by
    have hW := integral_limitProcess_dotProduct_div_single hM F.lintegral_sq_offspringMeasure_ne_top
      hvm hv hρ R
    refine lt_of_le_of_ne measureReal_le_one fun h1 => (hv R).ne' (hW ▸ ?_)
    set W := (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
      (offspringArrayLaw F.offspringMeasure)
    have hWm : Measurable W := Filtration.stronglyMeasurable_limit_process'.measurable
    have h1' : offspringArrayLaw F.offspringMeasure {ω | W ω = 0} = 1 := by
      rw [← ofReal_measureReal]
      exact (congrArg ENNReal.ofReal h1).trans ENNReal.ofReal_one
    have hae : W =ᵐ[offspringArrayLaw F.offspringMeasure] 0 := by
      rw [EventuallyEq, ae_iff]
      exact (prob_compl_eq_zero_iff (hWm (measurableSet_singleton 0))).2 h1'
    rw [integral_congr_ae hae]
    simp
  have hqI := extinctionVector_mem_Icc (μ := F.offspringMeasure)
  refine ⟨hψ1, eq_of_fixedPoint_of_le_of_lt_one hF hρ hv hvm (fun R => hqI.1 R)
    (fun R => extinctionVector_le_of_genFun_le
    ⟨fun R => measureReal_nonneg, fun R => (hψ1 R).le⟩ hfix.le R) hψ1 ?_
    (evalReal_limitZeroProb hρ0 hv0 hvm)⟩
  rw [← F.genFun_offspringMeasure]; exact genFun_extinctionVector

end MonotonePolySystem

namespace PricedGrammars.DepthTail

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

omit [DecidableEq V] in
open scoped Classical in
/-- On a closed set `U` the iterates at an extension by one of `y` are the extension of the iterates
of the system restricted to a set `Lv` of rules, when no rule of `U` outside `Lv` references a rule
of `Lv`. Here the system is probabilistic. -/
theorem iterate_extendOne_of_closed (hF : F.IsProbabilistic) {U Lv : Set V}
    (hcl : ∀ R ∈ U, ∀ S, S ∉ U → F.meanMatrix R S = 0)
    (h0 : ∀ R ∈ U, R ∉ Lv → ∀ S ∈ Lv, F.meanMatrix R S = 0) (y : Lv → ℝ) (n : ℕ) :
    ∀ R ∈ U, F.evalReal^[n] (DepthTail.extendOne Lv y) R =
      DepthTail.extendOne Lv ((DepthTail.restrictSystem F Lv).evalReal^[n] y) R := by
  induction n with
  | zero => intro R _; rfl
  | succ n ih =>
    intro R hR
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set z := (DepthTail.restrictSystem F Lv).evalReal^[n] y
    rw [F.evalReal_congr_of_meanMatrix_pos (y' := DepthTail.extendOne Lv z) fun S hS => ih S (by
      by_contra hSU
      exact hS.ne' (hcl R hR S hSU))]
    by_cases hRL : R ∈ Lv
    · rw [show R = ((⟨R, hRL⟩ : Lv) : V) from rfl, DepthTail.extendOne_mem,
        DepthTail.restrictSystem_evalReal]
    · rw [DepthTail.extendOne_notMem Lv _ hRL]
      have h1 : ∑ k, F.coeff R k = 1 := by
        simpa [MonotonePolySystem.evalReal] using congrFun hF R
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases (F.coeff_nonneg R k).eq_or_lt with h | hk
      · rw [← h, zero_mul]
      · rw [Finset.prod_eq_one fun S _ => ?_, mul_one]
        by_cases hS : S ∈ Lv
        · have hm : ∑ k, F.coeff R k * (F.exponent R k S : ℝ) = 0 := h0 R hR hRL S hS
          have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
            mul_nonneg (F.coeff_nonneg R j) (Nat.cast_nonneg _)).1 hm k (Finset.mem_univ k)
          have : F.exponent R k S = 0 := by
            exact_mod_cast (mul_eq_zero.1 this).resolve_left hk.ne'
          rw [this, pow_zero]
        · rw [DepthTail.extendOne_notMem Lv _ hS, one_pow]

omit [DecidableEq V] in
open scoped Classical in
/-- If no rule outside `U` refers into `U`, then iterating the system from a point of `U` extended
by one is the extension of the iterate of the restricted system. Here the system is probabilistic.
-/
theorem iterate_extendOne (hF : F.IsProbabilistic) {U : Set V}
    (h0 : ∀ R S, R ∉ U → S ∈ U → F.meanMatrix R S = 0) (y : U → ℝ) (n : ℕ) :
    F.evalReal^[n] (DepthTail.extendOne U y) =
      DepthTail.extendOne U ((DepthTail.restrictSystem F U).evalReal^[n] y) :=
  funext fun R => iterate_extendOne_of_closed hF (U := Set.univ)
    (fun _ _ S hS => absurd (Set.mem_univ S) hS) (fun R _ hR S hS => h0 R S hR hS) y n R trivial

end PricedGrammars.DepthTail

namespace MonotonePolySystem

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open scoped Classical in
/-- **`P(W = 0)` with zeros in `v`**: it is one at a rule with `v = 0`; at a rule with `v > 0` it is
the extinction probability of the system restricted to the rules with `v > 0`, and it is below one.
Here `v ≥ 0` satisfies `M v = ρ v` with `ρ > 1`, `M` the mean matrix of a probabilistic polynomial
system, and `W` is the limit of `⟨Z_n, v⟩ / ρ ^ n` from that rule. -/
theorem limitZeroProb_eq_extendOne [∀ R, IsProbabilityMeasure (F.offspringMeasure R)] {v : V → ℝ}
    {ρ : ℝ}
    (hρ : 1 < ρ) (hv : 0 ≤ v) (hvm : F.meanMatrix *ᵥ v = ρ • v) :
    limitZeroProb F v ρ = DepthTail.extendOne (Function.posSupport v)
        (extinctionVector (DepthTail.restrictSystem F (Function.posSupport v)).offspringMeasure) ∧
      ∀ R, 0 < v R → limitZeroProb F v ρ R < 1 := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set U := Function.posSupport v with hU
  set H := DepthTail.restrictSystem F U with hH
  have hHF : H.IsProbabilistic := DepthTail.restrictSystem_isProbabilistic F U hF
  have hHm : ∀ R, IsProbabilityMeasure (H.offspringMeasure R) :=
    H.isProbabilityMeasure_offspringMeasure hHF
  set v' : U → ℝ := fun R => v R with hv'
  have hv'p : ∀ R, 0 < v' R := fun R => R.2
  have hvm' : H.meanMatrix *ᵥ v' = ρ • v' :=
    DepthTail.restrictSystem_meanMatrix_mulVec_eq_smul
      (fun S hS => le_antisymm (not_lt.1 hS) (hv S)) fun R _ => congrFun hvm R
  obtain ⟨hlt, hq⟩ := limitZeroProb_lt_one_and_eq_extinctionVector (F := H) hρ hv'p hvm'
  have hext : limitZeroProb F v ρ = DepthTail.extendOne U (limitZeroProb H v' ρ) := by
    have h1 : ∀ t : ℝ, 0 ≤ t → (fun R => ∫ ω, Real.exp (-t * (filtration (V := V)).limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw F.offspringMeasure) ω) ∂offspringArrayLaw F.offspringMeasure) =
      DepthTail.extendOne U (fun R => ∫ ω, Real.exp (-t * (filtration (V := U)).limitProcess
        (fun n ω => (fun S => (generationVector (Pi.single R 1) n ω S : ℝ)) ⬝ᵥ v' / ρ ^ n)
        (offspringArrayLaw H.offspringMeasure) ω) ∂offspringArrayLaw H.offspringMeasure) := by
      intro t ht
      have a := tendsto_iterate_genFun_exp_neg_mul_div F.hasMeanMatrix_offspringMeasure
          hvm hv hρ0 ht
      have b := tendsto_iterate_genFun_exp_neg_mul_div H.hasMeanMatrix_offspringMeasure hvm'
        (fun R => (hv'p R).le) hρ0 ht
      rw [funext F.genFun_offspringMeasure] at a
      rw [funext H.genFun_offspringMeasure] at b
      have e : ∀ n : ℕ, (fun S => Real.exp (-t * v S / ρ ^ n)) =
          DepthTail.extendOne U fun S : U => Real.exp (-t * v' S / ρ ^ n) := fun n => by
        funext S
        by_cases hS : S ∈ U
        · exact (DepthTail.extendOne_mem U (fun S : U => Real.exp (-t * v' S / ρ ^ n)) ⟨S, hS⟩).symm
        · rw [DepthTail.extendOne_notMem U _ hS,
            show v S = 0 from le_antisymm (not_lt.1 hS) (hv S)]
          simp
      have e' : ∀ n : ℕ, F.evalReal^[n] (fun S => Real.exp (-t * v S / ρ ^ n)) =
          DepthTail.extendOne U (H.evalReal^[n] fun S : U => Real.exp (-t * v' S / ρ ^ n)) :=
        fun n => by
          rw [e n]
          exact iterate_extendOne hF
            (fun R S hR hS => apply_eq_zero_of_notMem_posSupport hv hvm hR hS) _ n
      funext R
      refine tendsto_nhds_unique (tendsto_pi_nhds.1 a R) ?_
      simp only [e']
      by_cases hR : R ∈ U
      · simpa only [DepthTail.extendOne, dif_pos hR] using tendsto_pi_nhds.1 b ⟨R, hR⟩
      · simp only [DepthTail.extendOne, dif_neg hR]
        exact tendsto_const_nhds
    funext R
    have a := tendsto_integral_exp_neg_mul_limitProcess_atTop F.hasMeanMatrix_offspringMeasure hvm
      hv hρ0 (Pi.single R 1)
    refine tendsto_nhds_unique a ?_
    by_cases hR : R ∈ U
    · have b := tendsto_integral_exp_neg_mul_limitProcess_atTop H.hasMeanMatrix_offspringMeasure
        hvm' (fun R => (hv'p R).le) hρ0 (Pi.single ⟨R, hR⟩ 1)
      rw [DepthTail.extendOne, dif_pos hR]
      refine b.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := congrFun (h1 t ht) R
      rw [DepthTail.extendOne, dif_pos hR] at this
      exact this.symm
    · rw [DepthTail.extendOne, dif_neg hR]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := congrFun (h1 t ht) R
      rw [DepthTail.extendOne, dif_neg hR] at this
      exact this.symm
  refine ⟨by rw [hext, hq], fun R hR => ?_⟩
  rw [hext, DepthTail.extendOne, dif_pos (show R ∈ U from hR)]
  exact hlt _

omit [DecidableEq V] in
open scoped Classical in
/-- **Supercritical growth when `v` may vanish**: almost surely the limit of `⟨Z_n, v⟩ / ρ ^ n` is
positive exactly when every generation holds a rule with `v > 0`. Here `v ≥ 0`, `M v = ρ v` and
`ρ > 1`, `M` the mean matrix of a probabilistic polynomial system. -/
theorem pos_limitProcess_ae_eq_forall_exists [∀ R, IsProbabilityMeasure (F.offspringMeasure R)]
    {v : V → ℝ} {ρ : ℝ}
    (hρ : 1 < ρ) (hv : 0 ≤ v) (hvm : F.meanMatrix *ᵥ v = ρ • v) (z₀ : V → ℕ) :
    {ω | 0 < (filtration (V := V)).limitProcess
        (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n)
        (offspringArrayLaw F.offspringMeasure) ω} =ᵐ[offspringArrayLaw F.offspringMeasure]
      {ω | ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0} := by
  have hF : F.IsProbabilistic :=
    (MonotonePolySystem.isProbabilityMeasure_offspringMeasure_iff F).1 inferInstance
  have hM := F.hasMeanMatrix_offspringMeasure
  have hρ0 : 0 < ρ := one_pos.trans hρ
  set P := offspringArrayLaw F.offspringMeasure with hP
  set W := (filtration (V := V)).limitProcess
    (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
  set H := DepthTail.restrictSystem F (Function.posSupport v) with hH
  have hHm : ∀ R, IsProbabilityMeasure (H.offspringMeasure R) :=
    H.isProbabilityMeasure_offspringMeasure (DepthTail.restrictSystem_isProbabilistic F _ hF)
  have hW0 : ∀ᵐ ω ∂P, 0 ≤ W ω := ae_nonneg_limitProcess_dotProduct_div hM hvm hv hρ0 z₀
  have hlim : ∀ᵐ ω ∂P, Tendsto
      (fun n => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) atTop (𝓝 (W ω)) :=
    ae_tendsto_dotProduct_div hM z₀ hvm hv hρ0
  -- the rules of weight zero have no child of positive weight
  have hcl : ∀ᵐ ω ∂P, ∀ (n : ℕ) (R S : V) (i : ℕ), R ∉ Function.posSupport v →
    S ∈ Function.posSupport v → ω n (R, i) S = 0 := by
    simp only [ae_all_iff]
    intro n R S i hR hS
    refine ae_of_ae_map (f := fun ω : ℕ → V × ℕ → V → ℕ => ω n (R, i))
      (p := fun x : V → ℕ => x S = 0)
      (Measurable.aemeasurable (by fun_prop)) ?_
    rw [map_offspring]
    have h := hM.lintegral_eq R S
    rw [apply_eq_zero_of_notMem_posSupport hv hvm hR hS, ENNReal.ofReal_zero,
      lintegral_eq_zero_iff Measurable.of_discrete] at h
    filter_upwards [h] with x hx
    have hx' : ((x S : ℕ) : ENNReal) = 0 := hx
    exact_mod_cast hx'
  set D : ℕ → Set (ℕ → V × ℕ → V → ℕ) := fun n =>
    {ω | ∀ S, 0 < v S → generationVector z₀ n ω S = 0} with hD
  have hDm : ∀ n, MeasurableSet (D n) := fun n =>
    measurable_generationVector z₀ n
      (MeasurableSet.of_discrete (s := {x : V → ℕ | ∀ S, 0 < v S → x S = 0}))
  have hsub : (⋃ n, D n) ≤ᵐ[P] {ω | W ω = 0} := by
    filter_upwards [hlim, hcl] with ω hω hc hex
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hex
    have hall : ∀ k, n ≤ k → ω ∈ D k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact hn
      | succ k _ ih =>
        intro S hS
        rw [generationVector_succ]
        refine Finset.sum_eq_zero fun R _ => ?_
        by_cases hR : R ∈ Function.posSupport v
        · rw [ih R hR]; simp
        · exact Finset.sum_eq_zero fun i _ => hc k R S i hR hS
    refine tendsto_nhds_unique hω (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with k hk
    have : (fun S => (generationVector z₀ k ω S : ℝ)) ⬝ᵥ v = 0 :=
      Finset.sum_eq_zero fun S _ => by
        by_cases hS : 0 < v S
        · simp [hall k hk S hS]
        · simp [show v S = 0 from le_antisymm (not_lt.1 hS) (hv S)]
    rw [this, zero_div]
  have hPD : ∀ n, P.real (D n) =
      ∏ R, (F.evalReal^[n] (DepthTail.extendOne (Function.posSupport v) 0)) R ^ z₀ R := fun n => by
    have hs : DepthTail.extendOne (Function.posSupport v) 0 ∈ Set.Icc (0 : V → ℝ) 1 :=
      ⟨fun R => by unfold DepthTail.extendOne; split <;> simp,
        fun R => by unfold DepthTail.extendOne; split <;> simp⟩
    rw [← funext F.genFun_offspringMeasure, ← integral_prod_pow_generationVector _ z₀ hs n,
      ← integral_indicator_one (hDm n)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ D n
    · rw [Set.indicator_of_mem h]
      refine (Finset.prod_eq_one fun S _ => ?_).symm
      by_cases hS : S ∈ Function.posSupport v
      · rw [h S hS, pow_zero]
      · rw [DepthTail.extendOne_notMem _ _ hS, one_pow]
    · rw [Set.indicator_of_notMem h]
      simp only [D, Set.mem_ofPred_eq, not_forall] at h
      obtain ⟨S, hS, hne⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ S) ?_).symm
      rw [show DepthTail.extendOne (Function.posSupport v) 0 S = 0 by
        rw [DepthTail.extendOne, dif_pos (show S ∈ Function.posSupport v from hS)]; rfl,
          zero_pow hne]
  have hT : Tendsto (fun n => P.real (D n)) atTop (𝓝 (P.real {ω | W ω = 0})) := by
    rw [measureReal_limitProcess_eq_zero_eq_prod hM hvm hv hρ0 z₀]
    simp only [hPD]
    refine tendsto_finsetProd _ fun R _ => Tendsto.pow ?_ _
    change Tendsto _ _ (𝓝 (limitZeroProb F v ρ R))
    rw [(limitZeroProb_eq_extendOne hρ hv hvm).1]
    simp only
      [iterate_extendOne hF (fun R S hR hS => apply_eq_zero_of_notMem_posSupport hv hvm hR hS)]
    by_cases hR : R ∈ Function.posSupport v
    · simp only [DepthTail.extendOne, dif_pos hR, extinctionVector_apply]
      rw [← hH, ← funext H.genFun_offspringMeasure]
      refine tendsto_atTop_ciSup (f := fun n => (genFun H.offspringMeasure)^[n] 0 ⟨R, hR⟩)
        (fun a b hab => monotone_iterate_genFun_zero hab _) ⟨1, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (iterate_genFun_mem_Icc ⟨le_rfl, zero_le_one⟩ n).2 _
    · simp only [DepthTail.extendOne, dif_neg hR]
      exact tendsto_const_nhds
  have hle : P {ω | W ω = 0} ≤ P (⋃ n, D n) := by
    rw [← ofReal_measureReal, ← ofReal_measureReal (s := ⋃ n, D n)]
    exact ENNReal.ofReal_le_ofReal (le_of_tendsto' hT fun n =>
      measureReal_mono (Set.subset_iUnion D n))
  have heq := ae_eq_of_ae_subset_of_measure_ge hsub hle
    (MeasurableSet.iUnion hDm).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [heq, hW0] with ω h1 h2
  have h1' : (∃ n, ∀ S, 0 < v S → generationVector z₀ n ω S = 0) ↔ W ω = 0 :=
    ⟨fun h => (Iff.of_eq h1).1 (Set.mem_iUnion.2 h),
      fun h => Set.mem_iUnion.1 ((Iff.of_eq h1).2 h)⟩
  refine propext ⟨fun hpos n => ?_, fun hall => ?_⟩
  · by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact (ne_of_gt (show 0 < W ω from hpos)) (h1'.1 ⟨n, hcon⟩)
  · refine lt_of_le_of_ne h2 fun h0 => ?_
    obtain ⟨n, hn⟩ := h1'.2 h0.symm
    obtain ⟨S, hS, hne⟩ := hall n
    exact hne (hn S hS)

end MonotonePolySystem

namespace PricedGrammars.Skeleton

variable {V : Type*} [Fintype V] [DecidableEq V] {F : MonotonePolySystem V}

open Skeleton in
/-- **On a grammar**: at a proper law with `v ≥ 0`, `M_Q v = ρ v` and `ρ > 1`, almost surely the
limit of `⟨Z_n, v⟩ / ρ ^ n` is positive exactly when every generation holds a rule with `v > 0`;
and `P_R(W = 0) < 1` exactly at the rules with `v > 0`. -/
theorem pos_limitProcess_ae_eq_forall_exists {G : Skeleton V} (Q : G.ProdFun) (hQ : G.IsProperLaw Q)
    {ρ : ℝ} (hρ : 1 < ρ) {v : V → ℝ} (hv : 0 ≤ v) (hvm : G.meanMatrix Q *ᵥ v = ρ • v) :
    let P := offspringArrayLaw (G.offspringSystem Q hQ.1).offspringMeasure
    let W : (V → ℕ) → (ℕ → V × ℕ → V → ℕ) → ℝ := fun z₀ => (filtration (V := V)).limitProcess
      (fun n ω => (fun S => (generationVector z₀ n ω S : ℝ)) ⬝ᵥ v / ρ ^ n) P
    (∀ z₀, {ω | 0 < W z₀ ω} =ᵐ[P] {ω | ∀ n, ∃ S, 0 < v S ∧ generationVector z₀ n ω S ≠ 0}) ∧
    ∀ R, P.real {ω | W (Pi.single R 1) ω = 0} < 1 ↔ 0 < v R := by
  classical
  intro P W
  have : ∀ R, IsProbabilityMeasure ((G.offspringSystem Q hQ.1).offspringMeasure R) :=
    MonotonePolySystem.isProbabilityMeasure_offspringMeasure _ (isProbabilistic_offspringSystem hQ)
  refine ⟨fun z₀ => MonotonePolySystem.pos_limitProcess_ae_eq_forall_exists
    (F := G.offspringSystem Q hQ.1) hρ hv hvm z₀, fun R => ?_⟩
  have h := limitZeroProb_eq_extendOne (F := G.offspringSystem Q hQ.1) hρ hv hvm
  refine ⟨fun hlt => ?_, h.2 R⟩
  by_contra hR
  have : limitZeroProb (G.offspringSystem Q hQ.1) v ρ R = 1 := by
    rw [h.1, DepthTail.extendOne_notMem (Function.posSupport v) _
      (show R ∉ Function.posSupport v from hR)]
  exact absurd hlt (not_lt.2 this.ge)

end PricedGrammars.Skeleton
