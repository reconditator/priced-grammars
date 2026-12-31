/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Law
public import PricedGrammars.Countable.LawRates
import Mathlib.Algebra.Order.Ring.Star
import PricedGrammars.Classical.NonnegKernel.FiniteSubkernelPotential
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.SafeLawClosure

/-!
# Safe laws converging row by row to a law of local rate at most one, with a terminal production
at every rule

On a countable skeleton where every rule has a terminal production (a production with no
references), every law whose local rate is at most one at every rule is a row-by-row limit of safe
laws (strictly positive laws of finite expected size). With the reverse inclusion
(`CountableSkeleton.localRate_le_one_of_tendsto_rows_of_isSafeLaw`), the closure of the safe laws
in the product topology is exactly `{ρ_loc ≤ 1}` on such skeletons.

The approaching safe laws are existence witnesses: for a finite set `F` of rules, finite sets of
productions `P(R)` and `η ∈ (0, 1/4]`, there is a safe law that gives each production `p ∈ P(R)`
of a rule `R ∈ F` a probability between `(1 − η)·Q(p|R)` and
`Q(p|R) + η + (1 − (1 − η)·Q(P(R)|R))`. Its finite expected size is read off a vector `h` with
`1 + M h ≤ h`: on `F`, a potential of the finite part of the mean matrix of `Q` scaled by `1 − η`
(finite because that part has spectral radius at most one,
`NonnegKernel.potential_smul_ne_top_of_le_restrict`); off `F`, the constant `2`. The terminal
production carries the mass that the other productions leave.

## Main results

* `CountableSkeleton.exists_isSafeLaw_rows_mem_Icc` — terminal production at every rule, local
  rate at most one at every rule: for every finite `F`, finite `P` and `η ∈ (0, 1/4]`, a safe law
  with the two-sided bound above on `P(R)`, `R ∈ F`.
* `CountableSkeleton.exists_tendsto_rows_isSafeLaw` — on a countable rule type, terminal
  production at every rule, local rate at most one at every rule: there exist safe laws `Q_n`
  converging to `Q` row by row.
* `CountableSkeleton.exists_tendsto_rows_isSafeLaw_iff` — on such skeletons, a law is a
  row-by-row limit of safe laws iff its local rate is at most one at every rule.

## Modeling decisions

* "A row-by-row limit of safe laws" is a sequence `Q_n` of safe laws with `Q_n(p|R) → Q(p|R)` for
  every rule and production; the rule type is countable, so the product topology is metrizable
  and sequences suffice.
* No irreducibility or positivity of `Q` is used; a law with an infinite mean between two rules
  enters as well, through finite sets of productions.
* The approaching laws are witnesses of a statement about the law `Q`: nothing is installed.

## Scope

* The terminal production at every rule cannot be dropped: on the climb of
  `PricedGrammars.CountableSkeleton.ForcedReturnWitness`, with no terminal production above its
  first rule, a strictly positive law with irreducible mean matrix and local rate at most one is not
  a row-by-row limit of safe laws
  (`PricedGrammars.CountableSkeleton.ForcedReturnWitness.not_eventually_isSafeLaw`).
* Which skeletons without a terminal production at every rule have `{ρ_loc ≤ 1}` as the closure
  is not settled here.

## Tags

countable skeleton, safe law, product topology, closure, local rate, terminal production
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-- **A test vector on a finite set of rules at local rate at most one**: for finite entries `Q`
with `ρ_loc(Q) ≤ 1` at every rule, a finite set `F` of rules, finite sets `P(R)` of productions
and `0 < η ≤ 1/3`, there is a finite vector `h`, equal to `2` off `F`, with
`1 + η + (1 − η) Σ_{p ∈ P(S)} Q(p|S) Σ_U c_p(U) h(U) ≤ h(S)` at every `S ∈ F`. -/
private theorem exists_testVector_of_localRate_le_one (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hQtop : ∀ R p, Q R p ≠ ⊤) (hρ : ∀ R, G.localRate Q R ≤ 1) (F : Finset V)
    (P : ∀ R, Finset (G.Production R)) {η : ℝ≥0∞} (hη0 : η ≠ 0) (hη : η ≤ 3⁻¹) :
    ∃ h : V → ℝ≥0∞, (∀ S, h S ≠ ⊤) ∧ (∀ S ∉ F, h S = 2) ∧ ∀ S ∈ F,
      1 + η + (1 - η) * ∑ p ∈ P S, Q S p *
        ∑ U ∈ (G.mult S p).support, (G.mult S p U : ℝ≥0∞) * h U ≤ h S := by
  classical
  have hη1 : η < 1 := hη.trans_lt (by norm_num)
  have hηtop : η ≠ ⊤ := ne_top_of_lt hη1
  have hc0 : (1 : ℝ≥0∞) - η ≠ 0 := (tsub_pos_of_lt hη1).ne'
  have hc1 : (1 : ℝ≥0∞) - η < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη0
  -- the finite part of the mean matrix on `F`
  let B : NonnegKernel F := fun R S => ∑ p ∈ P R, Q R p * (G.mult R p S : ℝ≥0∞)
  let d : F → ℝ≥0∞ := fun R => 2 + 2 * ∑ p ∈ P R, Q R p * (G.refCount p : ℝ≥0∞)
  have hBle : ∀ R S : F, B R S ≤ G.meanMatrix Q R S := fun R S => by
    rw [meanMatrix_apply]
    exact ENNReal.sum_le_tsum _
  have hBfin : ∀ R S : F, B R S ≠ ⊤ := fun R S =>
    ENNReal.sum_ne_top.2 fun p _ => ENNReal.mul_ne_top (hQtop _ _) (ENNReal.natCast_ne_top _)
  have hd0 : ∀ R, d R ≠ 0 := fun R => by simp [d]
  have hdtop : ∀ R, d R ≠ ⊤ := fun R => ENNReal.add_ne_top.2 ⟨by norm_num,
    ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.2 fun p _ =>
      ENNReal.mul_ne_top (hQtop _ _) (ENNReal.natCast_ne_top _))⟩
  set g := ((1 - η) • B).potential ((1 - η) • d) with hg_def
  have hgtop : ∀ R, g R ≠ ⊤ :=
    NonnegKernel.potential_smul_ne_top_of_le_restrict (G.meanMatrix Q) B hBle hBfin
      (fun R _ => by rw [← localRate_eq]; exact hρ R) hc0 hc1 hd0 hdtop
  have hgeq : g = (1 - η) • d + ((1 - η) • B) • g := NonnegKernel.potential_eq _ _
  -- the test vector
  let h : V → ℝ≥0∞ := fun S => if hS : S ∈ F then g ⟨S, hS⟩ else 2
  have hhtop : ∀ S, h S ≠ ⊤ := fun S => by
    by_cases hS : S ∈ F
    · simp only [h, dif_pos hS]; exact hgtop _
    · simp only [h, dif_neg hS]; norm_num
  refine ⟨h, hhtop, fun S hS => dif_neg hS, fun S hS => ?_⟩
  let bm : ∀ R, G.Production R → ℝ≥0∞ := fun R p =>
    ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S
  have hkey : 1 + η ≤ (1 - η) * 2 := by
    have hηr : η.toReal ≤ 1 / 3 := by
      have := ENNReal.toReal_mono (by norm_num) hη
      simpa using this
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add
      (by norm_num) hηtop, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hη1.le ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  have hbm : ∀ p, bm S p ≤ (∑' U : F, (G.mult S p U : ℝ≥0∞) * g U) +
      2 * (G.refCount p : ℝ≥0∞) := by
    intro p
    let gF : V → ℝ≥0∞ := fun U => if hU : U ∈ F then g ⟨U, hU⟩ else 0
    have hle : ∀ U, h U ≤ gF U + 2 := fun U => by
      by_cases hU : U ∈ F
      · simp [h, gF, hU]
      · simp [h, gF, hU]
    calc bm S p ≤ ∑ U ∈ (G.mult S p).support, ((G.mult S p U : ℝ≥0∞) * gF U +
          (G.mult S p U : ℝ≥0∞) * 2) :=
          Finset.sum_le_sum fun U _ => by rw [← mul_add]; gcongr; exact hle U
      _ = (∑' U : F, (G.mult S p U : ℝ≥0∞) * g U) + 2 * (G.refCount p : ℝ≥0∞) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · have hts : ∑' U, (G.mult S p U : ℝ≥0∞) * gF U =
                ∑ U ∈ (G.mult S p).support, (G.mult S p U : ℝ≥0∞) * gF U :=
              tsum_eq_sum fun U hU => by simp [Finsupp.notMem_support_iff.1 hU]
            rw [← hts]
            rw [← tsum_subtype_eq_of_support_subset (s := (F : Set V)) (fun U hU => by
              by_contra hUF
              exact hU (by simp [gF, show U ∉ F from hUF]))]
            exact tsum_congr fun U => by simp [gF]
          · rw [← Finset.sum_mul, mul_comm]
            congr 1
            change _ = (((G.mult S p).support.sum fun i => G.mult S p i : ℕ) : ℝ≥0∞)
            rw [Nat.cast_sum]
  have hgS : g ⟨S, hS⟩ = (1 - η) * d ⟨S, hS⟩ + (1 - η) * (B • g) ⟨S, hS⟩ := by
    conv_lhs => rw [hgeq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, NonnegKernel.smul_apply]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun U => by
      change (1 - η) * B ⟨S, hS⟩ U * g U = _
      rw [mul_assoc]
  have hBg : ∑ p ∈ P S, Q S p * (∑' U : F, (G.mult S p U : ℝ≥0∞) * g U) =
      (B • g) ⟨S, hS⟩ := by
    rw [NonnegKernel.smul_apply]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact tsum_congr fun U => by
      change _ = (∑ p ∈ P S, Q S p * (G.mult S p U : ℝ≥0∞)) * g U
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by rw [mul_assoc]
  have hsum : ∑ p ∈ P S, Q S p * bm S p ≤ (B • g) ⟨S, hS⟩ +
      2 * ∑ p ∈ P S, Q S p * (G.refCount p : ℝ≥0∞) := by
    rw [← hBg, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    calc Q S p * bm S p ≤ Q S p * ((∑' U : F, (G.mult S p U : ℝ≥0∞) * g U) +
          2 * (G.refCount p : ℝ≥0∞)) := by gcongr; exact hbm p
      _ = _ := by ring
  change 1 + η + (1 - η) * ∑ p ∈ P S, Q S p * bm S p ≤ h S
  simp only [h, dif_pos hS]
  rw [hgS]
  calc 1 + η + (1 - η) * ∑ p ∈ P S, Q S p * bm S p
      ≤ 1 + η + (1 - η) * ((B • g) ⟨S, hS⟩ +
          2 * ∑ p ∈ P S, Q S p * (G.refCount p : ℝ≥0∞)) := by gcongr
    _ = (1 + η) + ((1 - η) * (2 * ∑ p ∈ P S, Q S p * (G.refCount p : ℝ≥0∞)) +
          (1 - η) * (B • g) ⟨S, hS⟩) := by ring
    _ ≤ (1 - η) * 2 + ((1 - η) * (2 * ∑ p ∈ P S, Q S p * (G.refCount p : ℝ≥0∞)) +
          (1 - η) * (B • g) ⟨S, hS⟩) := by gcongr
    _ = (1 - η) * d ⟨S, hS⟩ + (1 - η) * (B • g) ⟨S, hS⟩ := by simp only [d]; ring

/-- **One safe law near a law of local rate at most one**: with a terminal production at every
rule and `ρ_loc(Q) ≤ 1` at every rule, for every finite set `F` of rules, finite sets `P(R)` of
productions and `η ∈ (0, 1/4]`, there is a safe law `Q'` with
`(1 − η)·Q(p|R) ≤ Q'(p|R) ≤ Q(p|R) + η + (1 − (1 − η)·Q(P(R)|R))` at `R ∈ F`, `p ∈ P(R)`. -/
theorem exists_isSafeLaw_rows_mem_Icc (hterm : ∀ R, ∃ p : G.Production R, G.IsTerminal p)
    (Q : G.ProperLaw) (hρ : ∀ R, G.localRate Q.rows R ≤ 1) (F : Finset V)
    (P : ∀ R, Finset (G.Production R)) {η : ℝ≥0∞} (hη0 : η ≠ 0) (hη : η ≤ 4⁻¹) :
    ∃ Q' : G.ProperLaw, G.IsSafeLaw Q' ∧ ∀ R ∈ F, ∀ p ∈ P R,
      (1 - η) * Q.rows R p ≤ Q'.rows R p ∧
        Q'.rows R p ≤ Q.rows R p + η + (1 - (1 - η) * ∑ q ∈ P R, Q.rows R q) := by
  classical
  choose t ht using hterm
  have hη1 : η < 1 := hη.trans_lt (by norm_num)
  -- the test vector
  obtain ⟨h, hhtop, hoff, hon⟩ := exists_testVector_of_localRate_le_one Q.rows
    (fun R p => (Q.productionLaw R).apply_ne_top p) hρ F P hη0
    (hη.trans (ENNReal.inv_le_inv.2 (by norm_num)))
  let bm : ∀ R, G.Production R → ℝ≥0∞ := fun R p =>
    ∑ S ∈ (G.mult R p).support, (G.mult R p S : ℝ≥0∞) * h S
  have hbmtop : ∀ R p, bm R p ≠ ⊤ := fun R p =>
    ENNReal.sum_ne_top.2 fun S _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hhtop S)
  have hbmt : ∀ R, bm R (t R) = 0 := fun R => by simp [bm, show G.mult R (t R) = 0 from ht R]
  -- small positive weights
  have hw := fun R => ENNReal.exists_pos_tsum_mul_lt_of_countable (ε := 1) one_ne_zero
    (fun p => 1 + bm R p) fun p => ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hbmtop R p⟩
  choose δ hδpos hδsum using hw
  let w : ∀ R, G.Production R → ℝ≥0∞ := fun R p => δ R p
  have hwsum : ∀ R, ∑' p, w R p ≤ 1 := fun R =>
    (ENNReal.tsum_le_tsum fun p => le_mul_of_one_le_left bot_le le_self_add).trans (hδsum R).le
  have hwbmsum : ∀ R, ∑' p, w R p * bm R p ≤ 1 := fun R =>
    (ENNReal.tsum_le_tsum fun p => (mul_comm _ _).trans_le (by gcongr; exact le_add_self)).trans
      (hδsum R).le
  have hwpos : ∀ R p, w R p ≠ 0 := fun R p => (ENNReal.coe_pos.2 (hδpos R p)).ne'
  -- the rows
  let A : ∀ R, G.Production R → ℝ≥0∞ := fun R p =>
    if R ∈ F ∧ p ∈ P R then (1 - η) * Q.rows R p else 0
  let a : ∀ R, G.Production R → ℝ≥0∞ := fun R p => A R p + η * w R p
  have hAsum : ∀ R, ∑' p, A R p ≤ (1 - η) * ∑ q ∈ P R, Q.rows R q := fun R => by
    by_cases hR : R ∈ F
    · rw [tsum_eq_sum (s := P R) (fun p hp => by simp [A, hp])]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => by simp [A, hR, hp]
    · simp [A, hR]
  have hPQ : ∀ R, ∑ q ∈ P R, Q.rows R q ≤ 1 := fun R =>
    (ENNReal.sum_le_tsum _).trans (Q.productionLaw R).tsum_coe.le
  have hasum : ∀ R, ∑' p, a R p ≤ 1 := fun R => by
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    calc ∑' p, A R p + η * ∑' p, w R p ≤ (1 - η) * 1 + η * 1 :=
          add_le_add ((hAsum R).trans (by gcongr; exact hPQ R)) (by gcongr; exact hwsum R)
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hη1.le]
  let row : ∀ R, G.Production R → ℝ≥0∞ := fun R p =>
    a R p + if p = t R then 1 - ∑' q, a R q else 0
  have hrow : ∀ R, ∑' p, row R p = 1 := fun R => by
    rw [ENNReal.tsum_add, tsum_ite_eq, add_tsub_cancel_of_le (hasum R)]
  let Q' : G.ProperLaw := ⟨fun R => ⟨row R, ENNReal.summable.hasSum_iff.2 (hrow R)⟩⟩
  have hQ' : ∀ R p, Q'.rows R p = row R p := fun R p => rfl
  have hrowbm : ∀ S p, row S p * bm S p = A S p * bm S p + η * (w S p * bm S p) := by
    intro S p
    by_cases hp : p = t S
    · subst hp; simp [hbmt]
    · simp only [row, a, hp, if_false, add_zero, add_mul, mul_assoc]
  have hsup : ∀ S, 1 + (G.meanMatrix Q'.rows • h) S ≤ h S := by
    intro S
    have hM : (G.meanMatrix Q'.rows • h) S ≤ ∑' p, A S p * bm S p + η := by
      rw [meanMatrix_smul_apply]
      change ∑' p, row S p * bm S p ≤ _
      simp_rw [hrowbm]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      exact add_le_add le_rfl (mul_le_of_le_one_right bot_le (hwbmsum S))
    by_cases hS : S ∈ F
    · -- on `F`: the test vector
      have hA : ∑' p, A S p * bm S p = (1 - η) * ∑ p ∈ P S, Q.rows S p * bm S p := by
        rw [tsum_eq_sum (s := P S) (fun p hp => by simp [A, hp]), Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [A, hS, hp, mul_assoc]
      calc 1 + (G.meanMatrix Q'.rows • h) S
          ≤ 1 + ((1 - η) * ∑ p ∈ P S, Q.rows S p * bm S p + η) := by
            gcongr
            exact hM.trans (by rw [hA])
        _ = 1 + η + (1 - η) * ∑ p ∈ P S, Q.rows S p * bm S p := by ring
        _ ≤ h S := hon S hS
    · -- off `F`: the constant `2`
      have hA : ∑' p, A S p * bm S p = 0 := by simp [A, hS]
      rw [hoff S hS]
      calc 1 + (G.meanMatrix Q'.rows • h) S ≤ 1 + (0 + η) := by gcongr; rwa [← hA]
        _ ≤ 1 + 1 := by gcongr; simpa using hη1.le
        _ = 2 := one_add_one_eq_two
  refine ⟨Q', ⟨fun R p => ?_, fun R => ?_⟩, fun R hR p hp => ⟨?_, ?_⟩⟩
  · -- strictly positive
    change 0 < row R p
    exact lt_of_lt_of_le (ENNReal.mul_pos hη0 (hwpos R p)) (le_add_self.trans le_self_add)
  · -- finite expected size, through the test vector `h`
    refine ne_top_of_le_ne_top (hhtop R) ?_
    exact NonnegKernel.potential_le_of_le _ (fun S => hsup S) R
  · rw [hQ']
    refine le_trans ?_ (le_add_right (le_add_right le_rfl))
    simp [A, hR, hp]
  · rw [hQ']
    have hAp : A R p = (1 - η) * Q.rows R p := by simp [A, hR, hp]
    change A R p + η * w R p + (if p = t R then 1 - ∑' q, a R q else 0) ≤ _
    rw [hAp]
    refine add_le_add (add_le_add (mul_le_of_le_one_left bot_le tsub_le_self) ?_) ?_
    · exact mul_le_of_le_one_right bot_le
        ((ENNReal.le_tsum p).trans (hwsum R))
    · split_ifs
      · refine tsub_le_tsub_left ?_ _
        calc (1 - η) * ∑ q ∈ P R, Q.rows R q = ∑' q, A R q := by
              rw [tsum_eq_sum (s := P R) (fun q hq => by simp [A, hq]), Finset.mul_sum]
              exact Finset.sum_congr rfl fun q hq => by simp [A, hR, hq]
          _ ≤ ∑' q, a R q := ENNReal.tsum_le_tsum fun q => le_self_add
      · exact bot_le

/-- **Safe laws converge row by row to every law of local rate at most one**, on a countable rule
type with a terminal production at every rule: there exist safe laws `Q_n` with
`Q_n(p|R) → Q(p|R)` for every rule `R` and production `p`. -/
theorem exists_tendsto_rows_isSafeLaw [Countable V]
    (hterm : ∀ R, ∃ p : G.Production R, G.IsTerminal p) (Q : G.ProperLaw)
    (hρ : ∀ R, G.localRate Q.rows R ≤ 1) :
    ∃ Qn : ℕ → G.ProperLaw, (∀ n, G.IsSafeLaw (Qn n)) ∧
      ∀ R p, Tendsto (fun n => (Qn n).rows R p) atTop (𝓝 (Q.rows R p)) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  choose eP heP using fun R => Countable.exists_injective_nat (G.Production R)
  let F : ℕ → Finset V := fun n => ((Set.finite_lt_nat n).preimage he.injOn).toFinset
  let P : ℕ → ∀ R, Finset (G.Production R) := fun n R =>
    ((Set.finite_lt_nat n).preimage (heP R).injOn).toFinset
  have hF : ∀ n R, R ∈ F n ↔ e R < n := fun n R => by simp [F]
  have hPm : ∀ n R p, p ∈ P n R ↔ eP R p < n := fun n R p => by simp [P]
  let η : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 4)⁻¹
  have hη0 : ∀ n, η n ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (by simp)
  have hη4 : ∀ n, η n ≤ 4⁻¹ := fun n => ENNReal.inv_le_inv.2 le_add_self
  have hηlim : Tendsto η atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le)
      (fun n => ENNReal.inv_le_inv.2 le_self_add)
  choose Qn hsafe hbd using fun n =>
    exists_isSafeLaw_rows_mem_Icc hterm Q hρ (F n) (P n) (hη0 n) (hη4 n)
  refine ⟨Qn, hsafe, fun R p => ?_⟩
  have hQtop : Q.rows R p ≠ ⊤ := (Q.productionLaw R).apply_ne_top p
  have hmono : Monotone fun n => ∑ q ∈ P n R, Q.rows R q := fun n m hnm =>
    Finset.sum_le_sum_of_subset fun q hq =>
      (hPm m R q).2 (lt_of_lt_of_le ((hPm n R q).1 hq) hnm)
  have hsup : ⨆ n, ∑ q ∈ P n R, Q.rows R q = 1 := by
    refine le_antisymm (iSup_le fun n => (ENNReal.sum_le_tsum _).trans
      (Q.productionLaw R).tsum_coe.le) ?_
    rw [← (Q.productionLaw R).tsum_coe, ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun s => le_iSup_of_le (s.sup (eP R) + 1)
      (Finset.sum_le_sum_of_subset fun q hq =>
        (hPm _ R q).2 (Nat.lt_succ_of_le (Finset.le_sup (f := eP R) hq)))
  have hS : Tendsto (fun n => ∑ q ∈ P n R, Q.rows R q) atTop (𝓝 1) :=
    hsup ▸ tendsto_atTop_iSup hmono
  have h1η : Tendsto (fun n => 1 - η n) atTop (𝓝 1) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hηlim (Or.inl ENNReal.one_ne_top)
  have hlow : Tendsto (fun n => (1 - η n) * Q.rows R p) atTop (𝓝 (Q.rows R p)) := by
    simpa using ENNReal.Tendsto.mul_const h1η (Or.inr hQtop)
  have hrest : Tendsto (fun n => 1 - (1 - η n) * ∑ q ∈ P n R, Q.rows R q) atTop (𝓝 0) := by
    have hm := ENNReal.Tendsto.mul h1η (Or.inr ENNReal.one_ne_top) hS
      (Or.inr ENNReal.one_ne_top)
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hm (Or.inl ENNReal.one_ne_top)
  have hup : Tendsto (fun n => Q.rows R p + η n + (1 - (1 - η n) * ∑ q ∈ P n R, Q.rows R q))
      atTop (𝓝 (Q.rows R p)) := by
    simpa using (tendsto_const_nhds.add hηlim).add hrest
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_ <;>
  · filter_upwards [eventually_gt_atTop (e R), eventually_gt_atTop (eP R p)] with n h1 h2
    first
    | exact (hbd n R ((hF n R).2 h1) p ((hPm n R p).2 h2)).1
    | exact (hbd n R ((hF n R).2 h1) p ((hPm n R p).2 h2)).2

/-- **The closure of the safe laws is `{ρ_loc ≤ 1}` with a terminal production at every rule**:
on a countable rule type where every rule has a terminal production, a law is a row-by-row limit
of safe laws iff its local rate is at most one at every rule. -/
theorem exists_tendsto_rows_isSafeLaw_iff [Countable V]
    (hterm : ∀ R, ∃ p : G.Production R, G.IsTerminal p) (Q : G.ProperLaw) :
    (∃ Qn : ℕ → G.ProperLaw, (∀ n, G.IsSafeLaw (Qn n)) ∧
      ∀ R p, Tendsto (fun n => (Qn n).rows R p) atTop (𝓝 (Q.rows R p))) ↔
        ∀ R, G.localRate Q.rows R ≤ 1 :=
  ⟨fun ⟨_, hs, ht⟩ R => localRate_le_one_of_tendsto_rows_of_isSafeLaw ht
    (Eventually.of_forall hs) R, exists_tendsto_rows_isSafeLaw hterm Q⟩

end CountableSkeleton

end PricedGrammars

end
