/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Chart
public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.SetRestriction
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.Countable.CorpusCountSystemFinite
import PricedGrammars.Countable.CorpusUnseen
import PricedGrammars.Countable.CorpusUnseenShare
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.FiniteRuleChart
import PricedGrammars.Countable.FiniteRuleFloor
import PricedGrammars.Countable.PooledEqPlugIn
import PricedGrammars.Countable.SolvedChargeUniqueness

/-!
# The fitted shares of a finite corpus price the corpus's own frequencies

The shares fitted from a finite corpus of derivations, at any positive charge, price a law that is
the relative frequencies of the corpus at every rule the corpus visits, and that law finishes from
every such rule with the solution of the corpus's count system as its expected charge.

## Main definitions

* `CountableSkeleton.Corpus.usedSkeleton`, `CountableSkeleton.Corpus.usedLaw` — the rules and the
  productions a corpus uses, and its frequencies as a law on them.

## Main results

* `CountableSkeleton.Corpus.plugInEstimate_prices` — at a positive charge, the solved charge, the
  pricing output, the finishing and the expected charge at the visited rules.
* `CountableSkeleton.Corpus.extinctionVector_eq_one_and_expectedCharge_eq_of_rows_eq_countFreq` —
  a law with the corpus's frequencies at the visited rules finishes from them, with the solution of
  the count system as its expected charge, at every charge.
* `CountableSkeleton.Corpus.countSystemSolution_start` — where the total weight of the corpus is not
  zero, the solution of the count system at the start is the weighted mean charge of the
  derivations, at every charge.

## Modeling decisions

* The base shares at the rules the corpus does not visit are arbitrary; no visited rule reads them.
* The corpus is finite, so its counts have finite support; no charge floor is needed.

## Scope

Any countable skeleton and any positive charge, with no floor. Nothing is said at the rules the
corpus does not visit.

## References

* A. Corazza, G. Satta, Cross-entropy and estimation of probabilistic context-free grammars,
  HLT-NAACL 2006: relative frequencies of finished derivations on finite grammars.

## Tags

countable skeleton, corpus, relative frequency, plug-in shares, count system
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

namespace Corpus

variable {s : V} (c : G.Corpus s)

/-- **The skeleton a corpus uses**: the rules it visits, with the productions it uses. -/
def usedSkeleton : CountableSkeleton {R | c.ruleCount R ≠ 0} :=
  G.setRestriction {R | c.ruleCount R ≠ 0} (fun R => {p | c.count R p ≠ 0})
    fun _ hR => c.exists_count_ne_zero hR

/-- A production the corpus uses, at any rule, references visited rules only. -/
theorem used_closed (R : V) : ∀ p ∈ {p | c.count R p ≠ 0}, ∀ S,
    G.mult R p S ≠ 0 → S ∈ {R | c.ruleCount R ≠ 0} := fun _ hp _ hS =>
  c.ruleCount_ne_zero_of_count_ne_zero hp hS

/-- **The frequencies of a corpus as a law** on the skeleton it uses. -/
def usedLaw : c.usedSkeleton.ProperLaw where
  productionLaw R := ⟨fun p => G.countFreq c.count R.1 p.1, by
    rw [ENNReal.summable.hasSum_iff]
    refine (tsum_subtype_eq_of_support_subset (s := {p | c.count R.1 p ≠ 0})
      (f := G.countFreq c.count R.1) fun p hp h0 => hp ?_).trans
      (tsum_countFreq R.2 (c.ruleCount_ne_top R.1))
    rw [countFreq_apply, h0, ENNReal.zero_div]⟩

theorem usedLaw_rows (R : {R | c.ruleCount R ≠ 0}) (p : c.usedSkeleton.Production R) :
    c.usedLaw.rows R p = G.countFreq c.count R.1 p.1 := rfl

/-- **The plug-in shares on the skeleton a corpus uses**: at a positive charge `γ`, on that
skeleton the charge has a floor at every rule and the law of the corpus's frequencies has finite
expected charge; the plug-in shares of the corpus are the read-off of the frequencies and form a
closed share profile; and the solution of the count system is a solved charge at the plug-in shares,
and is the least solution there. -/
private theorem usedSkeleton_plugIn_eq_chartInv {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    let γ' : ∀ R, c.usedSkeleton.Production R → ℝ≥0 := fun R p => γ R.1 p.1
    let m' : ∀ R, c.usedSkeleton.Production R → ℝ≥0∞ := fun R p =>
      c.plugInEstimate γ m0 R.1 p.1
    let x' : {R | c.ruleCount R ≠ 0} → ℝ≥0∞ := fun R => G.countSystemSolution γ c.count R.1
    c.usedSkeleton.HasPerRuleChargeFloor γ' ∧
      c.usedSkeleton.HasFiniteExpectedCharge γ' c.usedLaw.rows ∧
      m' = c.usedSkeleton.chartInv γ' c.usedLaw ∧
      c.usedSkeleton.IsClosedShareProfile m' ∧
      c.usedSkeleton.IsSolvedCharge γ' m' x' ∧
      c.usedSkeleton.chargedLfp γ' m' = x' := by
  intro γ' m' x'
  classical
  let _ : Finite {R | c.ruleCount R ≠ 0} := c.finite_ruleCount_ne_zero
  let _ : ∀ R, Finite (c.usedSkeleton.Production R) := fun R => c.finite_count_ne_zero R.1
  set x := G.countSystemSolution γ c.count with hx
  set m := c.plugInEstimate γ m0 with hm
  have hγ' : c.usedSkeleton.IsPositiveCharge γ' := fun R p => hγ R.1 p.1
  have hfl : c.usedSkeleton.HasPerRuleChargeFloor γ' := fun R => by
    obtain ⟨p, hp⟩ := Finite.exists_min (γ' R)
    exact ⟨γ' R p, hγ' R p, hp⟩
  have hxtop : ∀ R, x' R ≠ ⊤ := fun R => c.countSystemSolution_ne_top γ R.2
  have hpc : ∀ (R) (p : c.usedSkeleton.Production R),
      c.usedSkeleton.prodCharge γ' x' p = G.prodCharge γ x p.1 := fun R p =>
    prodCharge_setRestriction (fun R _ => c.used_closed R) γ x p
  -- the count system on the used skeleton
  have hsys : ∀ R, x R = ∑' p, G.countFreq c.count R p * G.prodCharge γ x p :=
    expectedCharge_eq_tsum_rows_mul_prodCharge γ (G.countFreq c.count)
  have hx' : x' = c.usedSkeleton.chargePerNode γ' c.usedLaw.rows +
      c.usedSkeleton.meanMatrix c.usedLaw.rows • x' := by
    funext R
    rw [chargePerNode_add_meanMatrix_smul_apply]
    simp_rw [hpc, usedLaw_rows]
    refine (hsys R.1).trans (tsum_subtype_eq_of_support_subset (s := {p | c.count R.1 p ≠ 0})
      (f := fun p => G.countFreq c.count R.1 p * G.prodCharge γ x p) fun p hp h0 => hp ?_).symm
    simp [c.countFreq_eq_zero h0]
  have hEle : c.usedSkeleton.expectedCharge γ' c.usedLaw.rows ≤ x' :=
    NonnegKernel.potential_le_of_le _ hx'.ge
  have hE : c.usedSkeleton.HasFiniteExpectedCharge γ' c.usedLaw.rows := fun R =>
    ne_top_of_le_ne_top (hxtop R) (hEle R)
  have hEx : x' = c.usedSkeleton.expectedCharge γ' c.usedLaw.rows := by
    have h1 := NonnegKernel.potential_add_harmonicPart hx'
    have h2 : (c.usedSkeleton.meanMatrix c.usedLaw.rows).harmonicPart x' = 0 :=
      eq_zero_of_isHarmonic_meanMatrix_of_finite hγ' hE
        (NonnegKernel.isHarmonic_harmonicPart (le_add_self.trans hx'.ge) fun R =>
          ne_top_of_le_ne_top (hxtop R) ((le_add_self.trans hx'.ge) R)) fun R =>
          ne_top_of_le_ne_top (hxtop R) (by rw [← congrFun h1 R]; exact le_add_self)
    rw [h2, add_zero] at h1
    exact h1.symm
  -- the fitted shares are the read-off of the frequencies
  have hm' : m' = c.usedSkeleton.chartInv γ' c.usedLaw := by
    funext R p
    rw [chartInv_apply]
    change m R.1 p.1 = c.usedLaw.rows R p * c.usedSkeleton.prodCharge γ' _ p / _
    rw [← hEx, hpc, usedLaw_rows, hm]
    change (if G.ruleMass c.count R.1 = 0 then _ else _) = _
    have h0 : G.ruleMass c.count R.1 ≠ 0 := R.2
    refine (if_neg h0).trans ?_
    rw [countFreq_apply]
    have ht : G.ruleMass c.count R.1 ≠ ⊤ := c.ruleCount_ne_top R.1
    have h1 : ∑' q, c.count R.1 q * G.prodCharge γ x q = G.ruleMass c.count R.1 * x R.1 := by
      rw [hsys R.1, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [← mul_assoc, ruleMass_mul_countFreq ht]
    rw [h1]
    change _ = c.count R.1 p.1 / G.ruleMass c.count R.1 * G.prodCharge γ x p.1 / x R.1
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl h0) (Or.inl ht), ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul]
    ring
  have hcl : c.usedSkeleton.IsClosedShareProfile m' := by
    rw [hm']
    exact isClosedShareProfile_chartInv hγ' hE
  have hpf : c.usedSkeleton.HasPositiveRuleFloor γ' m' := fun R => by
    let _ := Fintype.ofFinite (c.usedSkeleton.Production R)
    rw [tsum_fintype]
    refine ENNReal.sum_ne_top.2 fun p _ => ENNReal.div_ne_top (ne_top_of_le_ne_top
      ENNReal.one_ne_top ((ENNReal.le_tsum p).trans (hcl R).le)) ?_
    exact (ENNReal.coe_pos.2 (hγ' R p)).ne'
  have hsol : c.usedSkeleton.IsSolvedCharge γ' m' x' := by
    rw [hm']
    exact (isSolvedCharge_chartInv_iff_of_finite hγ' hE).2 hEx
  have hlfp : c.usedSkeleton.chargedLfp γ' m' = x' := by
    have h1 := (isSolvedCharge_chartInv_iff_of_finite hγ' hE
      (y := c.usedSkeleton.chargedLfp γ' m')).1 (by
        rw [← hm']
        exact isSolvedCharge_chargedLfp_of_isSolvedCharge hpf hsol)
    rw [h1, ← hEx]
  exact ⟨hfl, hE, hm', hcl, hsol, hlfp⟩

/-- **The frequencies on the used skeleton**: at every charge, the law of the corpus's frequencies
finishes there, and the solution of the count system is at most its expected charge there. -/
private theorem usedLaw_isFinishing_and_countSystemSolution_le
    (γ : ∀ R, G.Production R → ℝ≥0) :
    c.usedSkeleton.IsFinishing c.usedLaw.rows ∧
      ∀ R : {R | c.ruleCount R ≠ 0}, G.countSystemSolution γ c.count R.1 ≤
        c.usedSkeleton.expectedCharge (fun R p => γ R.1 p.1) c.usedLaw.rows R := by
  classical
  constructor
  · let _ : Finite {R | c.ruleCount R ≠ 0} := c.finite_ruleCount_ne_zero
    have h1 : G.IsPositiveCharge (fun _ _ => 1) := fun _ _ => one_pos
    obtain ⟨hfl, hE, hm', hcl, -, -⟩ := c.usedSkeleton_plugIn_eq_chartInv h1 fun _ _ => 0
    exact isFinishing_of_hasFiniteExpectedSize _ (hasFiniteExpectedSize_of_chart_eq
      hfl.hasChargeFloor_of_finite (fun R => (hcl R).le)
      (by rw [hm']; exact chart_chartInv_of_finite hfl hE))
  · set e := c.usedSkeleton.expectedCharge (fun R p => γ R.1 p.1) c.usedLaw.rows with he
    set y : V → ℝ≥0∞ := fun S => if h : c.ruleCount S ≠ 0 then e ⟨S, h⟩ else 0 with hy
    have hye : (fun S : {R | c.ruleCount R ≠ 0} => y S.1) = e := by
      funext S
      simp only [hy]
      exact dif_pos S.2
    have h : G.countSystemSolution γ c.count ≤ y := by
      refine expectedCharge_le_of_le fun S => ?_
      rw [chargePerNode_add_meanMatrix_smul_apply]
      by_cases hS : c.ruleCount S = 0
      · refine (ENNReal.tsum_eq_zero.2 fun p => ?_).le.trans zero_le
        rw [countFreq_eq_zero_of_ruleMass (Or.inl hS), zero_mul]
      · rw [show y S = e ⟨S, hS⟩ from congrFun hye ⟨S, hS⟩, he,
          expectedCharge_eq_tsum_rows_mul_prodCharge, ← he]
        refine le_of_eq ((tsum_subtype_eq_of_support_subset (s := {p | c.count S p ≠ 0})
          (f := fun p => G.countFreq c.count S p * G.prodCharge γ y p) fun p hp h0 => hp (by
            simp [c.countFreq_eq_zero h0])).symm.trans (tsum_congr fun p => ?_))
        refine congrArg (G.countFreq c.count S p.1 * ·) ?_
        rw [← hye]
        exact (prodCharge_setRestriction (fun R _ => c.used_closed R) γ y
          (R := ⟨S, hS⟩) p).symm
    exact fun R => (h R.1).trans (congrFun hye R).le

/-- **A law that has a corpus's frequencies at the visited rules.** Let the rows of `Q` be the
relative frequencies of the corpus at every rule it visits. Then `Q` finishes from every visited
rule, and its expected charge there is the solution of the count system, at every charge. -/
theorem extinctionVector_eq_one_and_expectedCharge_eq_of_rows_eq_countFreq
    {γ : ∀ R, G.Production R → ℝ≥0} (Q : ∀ R, G.Production R → ℝ≥0∞)
    (hrow : ∀ R, c.ruleCount R ≠ 0 → ∀ p, Q R p = G.countFreq c.count R p)
    (R : V) (hR : c.ruleCount R ≠ 0) :
    G.extinctionVector Q R = 1 ∧ G.expectedCharge γ Q R = G.countSystemSolution γ c.count R := by
  classical
  obtain ⟨hfin, hEx⟩ := c.usedLaw_isFinishing_and_countSystemSolution_le γ
  set x := G.countSystemSolution γ c.count with hx
  let γ' : ∀ R, c.usedSkeleton.Production R → ℝ≥0 := fun R p => γ R.1 p.1
  have hsys : ∀ R, x R = ∑' p, G.countFreq c.count R p * G.prodCharge γ x p :=
    expectedCharge_eq_tsum_rows_mul_prodCharge γ (G.countFreq c.count)
  have hQ0 : ∀ R ∈ {R | c.ruleCount R ≠ 0}, ∀ p ∉ {p | c.count R p ≠ 0}, Q R p = 0 :=
    fun R hR p hp => (hrow R hR p).trans (c.countFreq_eq_zero (not_not.1 hp))
  have hQ : (fun (R : {R | c.ruleCount R ≠ 0}) (p : c.usedSkeleton.Production R) =>
      Q R.1 p.1) = c.usedLaw.rows := by
    funext R p
    exact hrow R.1 R.2 p.1
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · -- one at the visited rules, infinite elsewhere, is a super-solution of the tree system
    have h1 : G.extinctionVector Q ≤ fun S => if c.ruleCount S = 0 then ⊤ else 1 := by
      refine extinctionVector_le_of_generatingMap_le fun S => ?_
      dsimp only
      split_ifs with hS
      · exact le_top
      · rw [generatingMap_apply]
        refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
          (tsum_countFreq hS (c.ruleCount_ne_top S)).le
        rw [hrow S hS p]
        by_cases hp : c.count S p = 0
        · rw [c.countFreq_eq_zero hp, zero_mul]
        · refine le_of_eq_of_le (congrArg _ (Finset.prod_eq_one fun T hT => ?_)) (mul_one _).le
          dsimp only
          rw [if_neg (c.used_closed S p hp T (Finsupp.mem_support_iff.1 hT)), one_pow]
    exact (h1 R).trans (by dsimp only; rw [if_neg hR])
  · have h1 : c.usedSkeleton.extinctionVector c.usedLaw.rows ≤
        fun S => G.extinctionVector Q S.1 := by
      refine extinctionVector_le_of_generatingMap_le fun S => le_of_eq ?_
      rw [← hQ]
      refine (generatingMap_setRestriction (fun R _ => c.used_closed R) hQ0 _ S).trans ?_
      exact congrFun (generatingMap_extinctionVector _) S.1
    exact (congrFun hfin ⟨R, hR⟩).ge.trans (h1 ⟨R, hR⟩)
  · -- the solution of the count system, infinite elsewhere, is a super-solution
    have h1 : G.expectedCharge γ Q ≤ fun S => if c.ruleCount S = 0 then ⊤ else x S := by
      refine NonnegKernel.potential_le_of_le _ fun S => ?_
      dsimp only
      split_ifs with hS
      · exact le_top
      · rw [chargePerNode_add_meanMatrix_smul_apply, hsys S]
        refine ENNReal.tsum_le_tsum fun p => ?_
        rw [hrow S hS p]
        by_cases hp : c.count S p = 0
        · rw [c.countFreq_eq_zero hp, zero_mul, zero_mul]
        · refine le_of_eq (congrArg _ ?_)
          rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
          congr 1
          refine tsum_congr fun T => ?_
          by_cases hT : G.mult S p T = 0
          · simp [hT]
          · rw [if_neg (c.used_closed S p hp T hT)]
    exact (h1 R).trans (by dsimp only; rw [if_neg hR])
  · have h1 : c.usedSkeleton.expectedCharge γ' c.usedLaw.rows ≤
        fun S => G.expectedCharge γ Q S.1 := by
      refine NonnegKernel.potential_le_of_le _ fun S => ?_
      rw [chargePerNode_add_meanMatrix_smul_apply]
      refine le_of_eq (Eq.trans ?_
        (expectedCharge_eq_tsum_rows_mul_prodCharge γ Q S.1).symm)
      refine Eq.trans (tsum_congr fun p => ?_) (tsum_subtype_eq_of_support_subset
        (s := {p | c.count S.1 p ≠ 0}) (f := fun p => Q S.1 p *
          G.prodCharge γ (G.expectedCharge γ Q) p) fun p hp h0 => hp (by
            simp [hQ0 S.1 S.2 p (not_not.2 h0)]))
      exact congrArg₂ (· * ·) (hrow S.1 S.2 p.1).symm
        (prodCharge_setRestriction (fun R _ => c.used_closed R) γ
          (G.expectedCharge γ Q) p)
    exact (hEx ⟨R, hR⟩).trans (h1 ⟨R, hR⟩)

/-- **A finite corpus is priced by its fitted shares.** Let `γ` be a positive charge on a countable
skeleton and `c` a finite corpus of finished derivations. At the plug-in shares of the corpus,
whatever the base shares at the rules it does not visit, the least solution of the pricing equation
is at every visited rule the solution of the count system, finite and positive there; the priced row
is the row of relative frequencies of the corpus; and the priced law finishes from every visited
rule, and its expected charge there is the solution of the count system. -/
theorem plugInEstimate_prices {γ : ∀ R, G.Production R → ℝ≥0} (hγ : G.IsPositiveCharge γ)
    (m0 : ∀ R, G.Production R → ℝ≥0∞) :
    (∀ R, c.ruleCount R ≠ 0 →
      G.chargedLfp γ (c.plugInEstimate γ m0) R = G.countSystemSolution γ c.count R ∧
        0 < G.countSystemSolution γ c.count R ∧ G.countSystemSolution γ c.count R ≠ ⊤) ∧
      (∀ R, c.ruleCount R ≠ 0 → ∀ p,
        G.chart γ (c.plugInEstimate γ m0) R p = G.countFreq c.count R p) ∧
      ∀ R, c.ruleCount R ≠ 0 →
        G.extinctionVector (G.chart γ (c.plugInEstimate γ m0)) R = 1 ∧
          G.expectedCharge γ (G.chart γ (c.plugInEstimate γ m0)) R =
            G.countSystemSolution γ c.count R := by
  classical
  let _ : Finite {R | c.ruleCount R ≠ 0} := c.finite_ruleCount_ne_zero
  let _ : ∀ R, Finite (c.usedSkeleton.Production R) := fun R => c.finite_count_ne_zero R.1
  set x := G.countSystemSolution γ c.count with hx
  set m := c.plugInEstimate γ m0 with hm
  let γ' : ∀ R, c.usedSkeleton.Production R → ℝ≥0 := fun R p => γ R.1 p.1
  let m' : ∀ R, c.usedSkeleton.Production R → ℝ≥0∞ := fun R p => m R.1 p.1
  let x' : {R | c.ruleCount R ≠ 0} → ℝ≥0∞ := fun R => x R.1
  have hxtop : ∀ R, x' R ≠ ⊤ := fun R => c.countSystemSolution_ne_top γ R.2
  have hpc : ∀ (R) (p : c.usedSkeleton.Production R),
      c.usedSkeleton.prodCharge γ' x' p = G.prodCharge γ x p.1 := fun R p =>
    prodCharge_setRestriction (fun R _ => c.used_closed R) γ x p
  obtain ⟨hfl, hE, hm', hcl, hsol, hlfp⟩ :
      c.usedSkeleton.HasPerRuleChargeFloor γ' ∧
        c.usedSkeleton.HasFiniteExpectedCharge γ' c.usedLaw.rows ∧
        m' = c.usedSkeleton.chartInv γ' c.usedLaw ∧
        c.usedSkeleton.IsClosedShareProfile m' ∧
        c.usedSkeleton.IsSolvedCharge γ' m' x' ∧
        c.usedSkeleton.chargedLfp γ' m' = x' :=
    c.usedSkeleton_plugIn_eq_chartInv hγ m0
  have hm0 : ∀ R ∈ {R | c.ruleCount R ≠ 0}, ∀ p ∉ {p | c.count R p ≠ 0}, m R p = 0 := by
    intro R hR p hp
    exact (c.plugInEstimate_eq_zero_and_pooledEstimate_eq_zero γ m0 hR (not_not.1 hp)).1
  have hres := chargedLfp_setRestriction (hA := fun _ hR => c.exists_count_ne_zero hR)
    (fun R _ => c.used_closed R) γ m (fun R hR p hp => by rw [hm0 R hR p hp, ENNReal.zero_div])
    fun y _ R hR p hp => by rw [hm0 R hR p hp, ENNReal.zero_div]
  have hval : ∀ R (hR : c.ruleCount R ≠ 0), G.chargedLfp γ m R = x R := fun R hR =>
    (congrFun hres ⟨R, hR⟩).symm.trans (congrFun hlfp ⟨R, hR⟩)
  have hrow : ∀ R, c.ruleCount R ≠ 0 → ∀ p, G.chart γ m R p = G.countFreq c.count R p := by
    intro R hR p
    rw [chart_apply, pricingOutput_apply, hval R hR]
    by_cases hp : c.count R p = 0
    · rw [hm0 R hR p (not_not.2 hp), c.countFreq_eq_zero hp, zero_mul, ENNReal.zero_div]
    · have h1 := congrFun (congrFun (chart_chartInv_of_finite hfl hE) ⟨R, hR⟩) ⟨p, hp⟩
      rw [← hm'] at h1
      have h2 : m R p * c.usedSkeleton.chargedLfp γ' m' ⟨R, hR⟩ /
          c.usedSkeleton.prodCharge γ' (c.usedSkeleton.chargedLfp γ' m')
            (⟨p, hp⟩ : c.usedSkeleton.Production ⟨R, hR⟩) = G.countFreq c.count R p := h1
      have h4 := hpc ⟨R, hR⟩ ⟨p, hp⟩
      rw [hlfp, h4] at h2
      rw [← h2]
      change _ = m R p * x R / G.prodCharge γ x p
      have h3 : G.prodCharge γ (G.chargedLfp γ m) p = G.prodCharge γ x p := by
        rw [prodCharge_eq_tsum, prodCharge_eq_tsum]
        congr 1
        refine tsum_congr fun S => ?_
        by_cases hS : G.mult R p S = 0
        · simp [hS]
        · rw [hval S (c.used_closed R p hp S hS)]
      rw [h3]
  refine ⟨fun R hR => ⟨hval R hR, hsol.pos ⟨R, hR⟩, hxtop ⟨R, hR⟩⟩, hrow, fun R hR =>
    c.extinctionVector_eq_one_and_expectedCharge_eq_of_rows_eq_countFreq _ hrow R hR⟩

/-- **The solution of the count system at the start is the mean charge of the corpus**: at every
charge, and where the total weight of the corpus is not zero, it is the weighted mean, over the
derivations of the corpus, of the total charge of a derivation. -/
theorem countSystemSolution_start (hW : c.totalWeight ≠ 0) (γ : ∀ R, G.Production R → ℝ≥0) :
    G.countSystemSolution γ c.count s =
      (∑ i, (c.weight i : ℝ≥0∞) *
        (c.tree i).statisticSum fun R p => (γ R p : ℝ≥0∞)) / c.totalWeight := by
  classical
  set x := G.countSystemSolution γ c.count with hx
  have hsys : x = G.chargePerNode γ (G.countFreq c.count) + G.countKernel c.count • x :=
    expectedCharge_eq γ (G.countFreq c.count)
  have hflow := c.conservesFlow
  have hin : ∀ S, G.countInflow c.count S ≤ c.ruleCount S := fun S => by
    change _ ≤ G.ruleMass c.count S
    rw [hflow S]
    exact le_add_self
  have hfin : ∑' S, G.countInflow c.count S * x S ≠ ⊤ := by
    refine ne_top_of_le_ne_top (c.tsum_ruleCount_mul_ne_top (x := x) fun R hR =>
      c.countSystemSolution_ne_top γ hR) (ENNReal.tsum_le_tsum fun S =>
        mul_le_mul_left (hin S) _)
  have h1 : ∑' R, c.ruleCount R * x R = c.totalWeight * x s +
      ∑' S, G.countInflow c.count S * x S := by
    have h2 : ∀ R, c.ruleCount R * x R = c.rootMass R * x R + G.countInflow c.count R * x R :=
      fun R => by rw [← add_mul, ← hflow R]; rfl
    simp_rw [h2]
    rw [ENNReal.tsum_add]
    congr 1
    rw [tsum_eq_single s fun R hR => by rw [rootMass, if_neg (Ne.symm hR), zero_mul], rootMass,
      if_pos rfl]
  have h3 : ∑' R, c.ruleCount R * x R = (∑' R, ∑' p, c.count R p * (γ R p : ℝ≥0∞)) +
      ∑' S, G.countInflow c.count S * x S := by
    rw [← tsum_ruleMass_mul_countKernel_smul c.ruleCount_ne_top, ← ENNReal.tsum_add]
    refine tsum_congr fun R => ?_
    conv_lhs => rw [hsys]
    rw [Pi.add_apply, mul_add]
    congr 1
    rw [chargePerNode_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [← mul_assoc]
    congr 1
    exact ruleMass_mul_countFreq (c.ruleCount_ne_top R) p
  rw [h1, ENNReal.add_left_inj hfin] at h3
  have h4 : ∑' R, ∑' p, c.count R p * (γ R p : ℝ≥0∞) = ∑ i, (c.weight i : ℝ≥0∞) *
      (c.tree i).statisticSum fun R p => (γ R p : ℝ≥0∞) := by
    simp_rw [← Derivation.tsum_tsum_useCount_mul, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun R => ?_
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun p => ?_
    rw [count_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
  rw [← h4, ← h3, mul_comm, ENNReal.mul_div_cancel_right hW c.totalWeight_ne_top]

end Corpus

end CountableSkeleton

end PricedGrammars
