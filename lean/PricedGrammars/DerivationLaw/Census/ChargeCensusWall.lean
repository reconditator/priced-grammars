/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.AdmissibleGrammar
public import PricedGrammars.Classical.InformationTheory.CountableGibbsMean
public import PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.DerivationLaw.Census.CensusShapeTheory
import PricedGrammars.DerivationLaw.Census.ChargeGradedPressureBounds
import PricedGrammars.DerivationLaw.Census.SizeTiltAtWall
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.Estimation.CorpusCounts
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The abscissa of convergence of the charge census

At an admissible grammar (`Skeleton.IsAdmissibleGrammar s γ`: every rule reachable
from the start `s`, every rule productive, the charge `γ` positive on every production) the charge
census `Z^γ_θ(R) = Σ_τ e^{−θΓ_γ(τ)}` and its abscissa of convergence `θ_γ` (both defined in
`PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero`) are read as follows.

* Above the abscissa the census is finite at every rule (and nonzero there, as on every productive
  grammar: `Skeleton.chargeCensus_ne_zero`), and it is the exponential sum
  `InformationTheory.expSum` of the accumulated charge over the derivations; the maximum-entropy
  rows give a derivation the likelihood `e^{−θΓ}/Z`, and their expected charge is the
  mean `InformationTheory.expMean` of the exponential family.
* The abscissa is a nonnegative real number when the derivations from `s` are infinitely many (on
  finitely many it is `⊥`: `Skeleton.chargeCensusWall_eq_bot_of_finite`, in
  `PricedGrammars.DerivationLaw.Census.ChargeCensusOrderZero`).
* At a real abscissa `t` the weights `e^{−tγ}` have size-series radius of convergence exactly one,
  so the theory of the size tilt at the radius of convergence applies at size variable one: where
  the census is still finite at `t`, the maximum-entropy law at `t` is proper with mean matrix of
  spectral radius one, of total mass one from every rule, with infinite expected charge,
  and no pricing output and no cut law of a cut pricing gives the derivations masses proportional to
  `e^{−tΓ}`.
* On an infinite derivation set the abscissa is zero exactly when every cyclic component reachable
  from `s` is rigid.

## Main results

* `Skeleton.pathStat_nonneg_of_pos`, `Skeleton.pathStat_pos` — at a positive charge the accumulated
  charge of a derivation is nonnegative, and positive.
* `Skeleton.toReal_chargeCensus` — the census read in `ℝ` is the exponential sum of the
  accumulated charge.
* `Skeleton.chargeCensus_ne_top_of_wall_lt`, `Skeleton.exists_lt_summable_of_wall_lt`
  — above the abscissa the census is finite at every rule, with a summable margin below `θ`.
* `Skeleton.prob_maxEntropyRows_eq_expSum`, `Skeleton.tsum_prob_maxEntropyRows_mul`
  — the likelihood and the expected charge of the maximum-entropy rows above the
  abscissa.
* `Skeleton.exists_chargeCensusWall_eq_of_infinite` — infinitely many derivations: the abscissa
  is a nonnegative real number.
* `Skeleton.sizeWall_expCharge_eq_one` — at a real abscissa `t` the weights `e^{−tγ}` have
  size-series radius of convergence one.
* `Skeleton.maxEntropyRows_wall_critical`, `Skeleton.tsum_prob_maxEntropyRows_eq_one`,
  `Skeleton.tsum_prob_mul_pathStat_maxEntropyRows_eq_top`,
  `Skeleton.not_exists_pricingOutput_prob_eq_mul_exp_of_chargeCensusWall_eq`,
  `Skeleton.not_exists_drawnRows_prob_eq_mul_exp_of_chargeCensusWall_eq` — the law at a real
  abscissa where the census is finite: critical, mass one, infinite expected charge, and
  refused by every pricing output and every cut pricing.
* `Skeleton.chargeCensusWall_eq_zero_iff` — on an infinite derivation set the abscissa is zero
  exactly when every reachable cyclic component is rigid.

## Modeling decisions

* **Admissibility is the hypothesis bundle.** Every grammar-level statement carries
  `G.IsAdmissibleGrammar s γ` (or the parts of it it needs); the positivity of `γ` on every
  production is `IsAdmissibleGrammar.charge_pos`.
* **The accumulated charge is compared with the size.** With `a > 0` at most every charge
  (`IsPositiveCharge.exists_floor`) and the greatest charge `maxCharge γ` above them, `a·|τ| ≤
  Γ_γ(τ) ≤ maxCharge γ·|τ|`; this comparison is what carries the size-series radius of convergence
  of the weights `e^{−tγ}` to the abscissa of the charge census.
* **The refusal is read on derivation masses**, as in
  `not_exists_pricingOutput_prob_eq_mul_pow_mul_prob_of_sizeWall_eq`: no rows at junk values are
  read.

## Scope

The statements on the maximum-entropy law and the radius of convergence are from the start `s` of an
admissible grammar; their reach-local variant (without `IsPreconditioned s`) is not stated. At a
real abscissa where the census is infinite the radius of convergence and the two refusals still
hold; nothing is claimed about the maximum-entropy law there.

## Tags

charge census, abscissa of convergence, radius of convergence, critical law, rigid component,
maximum entropy
-/

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter

namespace PricedGrammars

open DerivationLaw

namespace Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### The census read in `ℝ` -/

/-- **The census read in `ℝ` is the exponential sum** of the accumulated charge over the
derivations. -/
theorem toReal_chargeCensus (γ : G.ProdFun) (θ : ℝ) (R : V) :
    (G.chargeCensus γ θ R).toReal =
      InformationTheory.expSum (fun τ : G.Derivation R => τ.pathStat γ) θ := by
  rw [chargeCensus_eq, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    InformationTheory.expSum]
  exact tsum_congr fun τ => ENNReal.toReal_ofReal (Real.exp_pos _).le

/-! ### Comparing the accumulated charge with the size -/

/-- At a positive charge the accumulated charge is nonnegative. -/
theorem pathStat_nonneg_of_pos {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p) {R : V}
    (τ : G.Derivation R) : 0 ≤ τ.pathStat γ :=
  ChargeStatistic.pathStat_nonneg (fun T q => (hγ T q).le) τ

/-- The accumulated charge of a derivation is positive at a positive charge. -/
theorem pathStat_pos {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p)
    {R : V} (τ : G.Derivation R) :
    0 < τ.pathStat γ := by
  cases τ with
  | node p ch =>
    rw [Derivation.pathStat_node]
    exact add_pos_of_pos_of_nonneg (hγ _ p) (Finset.sum_nonneg fun c _ =>
      pathStat_nonneg_of_pos hγ (ch c.1 c.2))

/-! ### Above the abscissa -/

/-- At an admissible grammar a census finite at the start is finite at every rule. -/
theorem chargeCensus_ne_top_of_start {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensus γ θ s ≠ ⊤) (R : V) : G.chargeCensus γ θ R ≠ ⊤ := by
  rw [← sizeTransform_expCharge] at h ⊢
  exact sizeTransform_ne_top_of_start hadm.productive hadm.preconditioned
    (fun _ _ => Real.exp_pos _) one_pos h R

/-- **Above the abscissa the census is finite at every rule**, at an admissible grammar. -/
theorem chargeCensus_ne_top_of_wall_lt {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensusWall γ s < (θ : EReal)) (R : V) : G.chargeCensus γ θ R ≠ ⊤ := by
  obtain ⟨θ₀, hlt, h₀⟩ := exists_lt_chargeCensus_ne_top h
  refine chargeCensus_ne_top_of_start hadm (ne_top_of_le_ne_top h₀ ?_) R
  exact antitone_chargeCensus G (fun T q => (hadm.charge_pos T q).le) s hlt.le

/-- **Above the abscissa, at every rule, with a margin**: some `θ₀ < θ` has a summable exponential
family of the accumulated charge from every rule. Here the grammar is admissible from the start at
the charge `γ`. -/
theorem exists_lt_summable_of_wall_lt {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensusWall γ s < (θ : EReal)) :
    ∃ θ₀ : ℝ, θ₀ < θ ∧ ∀ R : V,
      Summable fun τ : G.Derivation R => Real.exp (-(θ₀ * τ.pathStat γ)) := by
  obtain ⟨θ₀, hlt, h₀⟩ := exists_lt_chargeCensus_ne_top h
  exact ⟨θ₀, hlt, fun R => summable_of_chargeCensus_ne_top (chargeCensus_ne_top_of_start hadm h₀ R)⟩

/-- **The likelihood of the maximum-entropy rows** at an admissible grammar and a finite census from
the start: a derivation from `R` has likelihood `e^{−θΓ}/Z(θ)`, `Z` the exponential sum over the
derivations from `R`. -/
theorem prob_maxEntropyRows_eq_expSum {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensus γ θ s ≠ ⊤) {R : V} (τ : G.Derivation R) :
    τ.prob (G.maxEntropyRows γ θ) = Real.exp (-(θ * τ.pathStat γ)) /
      InformationTheory.expSum (fun σ : G.Derivation R => σ.pathStat γ) θ := by
  rw [prob_maxEntropyRows G (chargeCensus_ne_top_of_start hadm h)
    (chargeCensus_ne_zero hadm.productive γ θ) τ, toReal_chargeCensus]

/-- **The expected charge of the maximum-entropy rows** from `R` is the mean of the exponential
family, at an admissible grammar and a finite census from the start. -/
theorem tsum_prob_maxEntropyRows_mul {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {θ : ℝ} (h : G.chargeCensus γ θ s ≠ ⊤) (R : V) :
    ∑' τ : G.Derivation R, τ.prob (G.maxEntropyRows γ θ) * τ.pathStat γ =
      InformationTheory.expMean (fun σ : G.Derivation R => σ.pathStat γ) θ := by
  rw [InformationTheory.expMean]
  exact tsum_congr fun τ => by rw [prob_maxEntropyRows_eq_expSum hadm h]

/-! ### The value of the abscissa -/

/-- At a positive charge, for every rule `s` some real `θ ≥ 0` gives a finite census from `s`. -/
theorem exists_chargeCensus_ne_top {γ : G.ProdFun} (hγ : ∀ R (p : G.Production R), 0 < γ R p)
    (s : V) : ∃ θ : ℝ, 0 ≤ θ ∧ G.chargeCensus γ θ s ≠ ⊤ := by
  obtain ⟨a, ha, hle⟩ := IsPositiveCharge.exists_floor hγ
  obtain ⟨r, -, hr1, hr2⟩ :=
    ENNReal.lt_iff_exists_real_btwn.1 (sizeWall_unitCharge_pos (G := G) s)
  have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr1
  set θ := max 0 (-Real.log r / a) with hθ
  have hθ0 : 0 ≤ θ := le_max_left _ _
  have hx : Real.exp (-(θ * a)) ≤ r := by
    rw [← Real.exp_log hrpos, Real.exp_le_exp]
    have : -Real.log r / a ≤ θ := le_max_right _ _
    rw [div_le_iff₀ ha] at this
    linarith
  refine ⟨θ, hθ0, ne_top_of_le_ne_top (sizeTransform_ne_top_of_lt_sizeWall
    ((ENNReal.ofReal_le_ofReal hx).trans_lt hr2)) ?_⟩
  rw [chargeCensus_eq, BranchingGap.sizeTransform_unitCharge]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := Derivation.mul_nodeCount_le_pathStat τ fun u _ => hle u.1 u.2
  nlinarith

/-- **Infinitely many derivations: the abscissa is a nonnegative real number at a positive charge.**
-/
theorem exists_chargeCensusWall_eq_of_infinite {s : V} {γ : G.ProdFun}
    (hγ : ∀ R (p : G.Production R), 0 < γ R p) (hinf : Infinite (G.Derivation s)) :
    ∃ t : ℝ, 0 ≤ t ∧ G.chargeCensusWall γ s = (t : EReal) := by
  obtain ⟨θ, -, hθ⟩ := exists_chargeCensus_ne_top hγ s
  have hle := chargeCensusWall_le_of_ne_top hθ
  have hge : (0 : EReal) ≤ G.chargeCensusWall γ s := by
    rw [chargeCensusWall_eq]
    refine le_sInf ?_
    rintro _ ⟨θ', hθ', rfl⟩
    by_contra hlt
    exact hθ' (chargeCensus_eq_top_of_nonpos (fun T q => (hγ T q).le) hinf
      (EReal.coe_le_coe_iff.1 (not_le.1 hlt).le))
  have hbot : G.chargeCensusWall γ s ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hge
  have htop : G.chargeCensusWall γ s ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top θ) hle
  refine ⟨(G.chargeCensusWall γ s).toReal, ?_, (EReal.coe_toReal htop hbot).symm⟩
  exact EReal.toReal_nonneg hge

/-! ### At a real abscissa -/

/-- The size transform of the weights `e^{−tγ}` at a positive size variable `x`, termwise. -/
theorem sizeTransform_expCharge_eq (γ : G.ProdFun) (t : ℝ) {x : ℝ} (hx : 0 < x) (R : V) :
    BranchingGap.sizeTransform G (fun T q => Real.exp (-(t * γ T q))) x R =
      ∑' τ : G.Derivation R,
        ENNReal.ofReal (Real.exp ((nodeCount τ : ℝ) * Real.log x - t * τ.pathStat γ)) := by
  unfold BranchingGap.sizeTransform
  refine tsum_congr fun τ => ?_
  rw [prob_expCharge, ← ENNReal.ofReal_pow hx.le,
    ← ENNReal.ofReal_mul (pow_nonneg hx.le _)]
  congr 1
  rw [← Real.exp_log hx, ← Real.exp_nat_mul, Real.log_exp, ← Real.exp_add]
  ring_nf

/-- **At a real abscissa `t` the weights `e^{−tγ}` have size-series radius of convergence one**, at
an admissible grammar: the two-sided comparison of the accumulated charge with the size carries a
size variable `x` into a shift `ln x/maxCharge` of the charge parameter. -/
theorem sizeWall_expCharge_eq_one {s : V} {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ)
    {t : ℝ} (hW : G.chargeCensusWall γ s = (t : EReal)) :
    G.sizeWall (fun T q => Real.exp (-(t * γ T q))) s = ENNReal.ofReal 1 := by
  set b := max (G.maxCharge γ) 1 with hb
  have hb0 : 0 < b := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hΓb : ∀ τ : G.Derivation s, τ.pathStat γ ≤ b * (nodeCount τ : ℝ) := fun τ =>
    (Derivation.pathStat_le_mul_nodeCount τ fun u _ => G.le_maxCharge γ u.1 u.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  have hΓ0 : ∀ τ : G.Derivation s, 0 ≤ τ.pathStat γ := pathStat_nonneg_of_pos hadm.charge_pos
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => iSup_le fun hfin => ?_
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hx1 => ?_)
    set δ := Real.log x / b with hδ
    have hδ0 : 0 < δ := div_pos (Real.log_pos hx1) hb0
    have hle : G.chargeCensus γ (t - δ) s ≤
        BranchingGap.sizeTransform G (fun T q => Real.exp (-(t * γ T q))) x s := by
      rw [sizeTransform_expCharge_eq γ t hx, chargeCensus_eq]
      refine ENNReal.tsum_le_tsum fun τ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : δ * τ.pathStat γ ≤ (nodeCount τ : ℝ) * Real.log x := by
        have hδb : δ * b = Real.log x := by rw [hδ]; field_simp
        calc δ * τ.pathStat γ ≤ δ * (b * (nodeCount τ : ℝ)) :=
              mul_le_mul_of_nonneg_left (hΓb τ) hδ0.le
          _ = (nodeCount τ : ℝ) * Real.log x := by rw [← hδb]; ring
      nlinarith
    have hwall := chargeCensusWall_le_of_ne_top (ne_top_of_le_ne_top hfin hle)
    rw [hW, EReal.coe_le_coe_iff] at hwall
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hr0 : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hr1)
    have hr1' : r < 1 := (ENNReal.ofReal_lt_ofReal_iff one_pos).1 hr2
    set δ := -Real.log r / b with hδ
    have hδ0 : 0 < δ := div_pos (neg_pos.2 (Real.log_neg hr0 hr1')) hb0
    have hfin : G.chargeCensus γ (t + δ) s ≠ ⊤ :=
      chargeCensus_ne_top_of_wall_lt hadm (by rw [hW]; exact EReal.coe_lt_coe_iff.2 (by linarith)) s
    have hle : BranchingGap.sizeTransform G (fun T q => Real.exp (-(t * γ T q))) r s ≤
        G.chargeCensus γ (t + δ) s := by
      rw [sizeTransform_expCharge_eq γ t hr0, chargeCensus_eq]
      refine ENNReal.tsum_le_tsum fun τ => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have h1 : δ * τ.pathStat γ ≤ (nodeCount τ : ℝ) * -Real.log r := by
        have hδb : δ * b = -Real.log r := by rw [hδ]; field_simp
        calc δ * τ.pathStat γ ≤ δ * (b * (nodeCount τ : ℝ)) :=
              mul_le_mul_of_nonneg_left (hΓb τ) hδ0.le
          _ = (nodeCount τ : ℝ) * -Real.log r := by rw [← hδb]; ring
      nlinarith
    exact absurd (ofReal_le_sizeWall hr0 (ne_top_of_le_ne_top hfin hle)) (not_le.2 hr1)

/-- **The maximum-entropy law at a real abscissa where the census is finite is critical**, at an
admissible grammar: it is proper and its mean matrix has spectral radius exactly one. -/
theorem maxEntropyRows_wall_critical [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ} (hΓ : G.chargeCensusWall γ s = (t : EReal))
    (hZ : G.chargeCensus γ t s ≠ ⊤) :
    ∃ _hP : G.IsProperLaw (G.maxEntropyRows γ t),
      spectralRadius ℂ ((G.meanMatrix (G.maxEntropyRows γ t)).map Complex.ofReal) = 1 := by
  have hG := hadm.productive
  have hpre := hadm.preconditioned
  set Q : G.ProdFun := fun T q => Real.exp (-(t * γ T q)) with hQdef
  have hQ : G.IsPositiveLaw Q := fun _ _ => Real.exp_pos _
  have hΓ1 := sizeWall_expCharge_eq_one hadm hΓ
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_start hadm hZ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ t S
  have hrows : G.maxEntropyRows γ t = G.sizeTiltRows Q 1 := rfl
  rw [hrows]
  exact spectralRadius_sizeTiltRows_eq_one_of_sizeWall_eq hG hpre hQ one_pos hΓ1 (hfin s)

/-- **The maximum-entropy law at a real parameter where the census is finite has total mass one**
from every rule, at an admissible grammar. -/
theorem tsum_prob_maxEntropyRows_eq_one {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ}
    (hZ : G.chargeCensus γ t s ≠ ⊤) (R : V) :
    ∑' τ : G.Derivation R,
      ENNReal.ofReal (Skeleton.Derivation.prob (G.maxEntropyRows γ t) τ) = 1 := by
  classical
  have hG := hadm.productive
  have hpre := hadm.preconditioned
  set Q : G.ProdFun := fun T q => Real.exp (-(t * γ T q)) with hQdef
  have hQ : G.IsPositiveLaw Q := fun _ _ => Real.exp_pos _
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_start hadm hZ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ t S
  have hrows : G.maxEntropyRows γ t = G.sizeTiltRows Q 1 := rfl
  rw [hrows]
  exact tsum_ofReal_prob_sizeTiltRows zero_le_one hfin hne R

/-- **The maximum-entropy law at a real abscissa where the census is finite has infinite expected
charge** from `s`, at an admissible grammar. -/
theorem tsum_prob_mul_pathStat_maxEntropyRows_eq_top {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ} (hΓ : G.chargeCensusWall γ s = (t : EReal))
    (hZ : G.chargeCensus γ t s ≠ ⊤) :
    ∑' τ : G.Derivation s, ENNReal.ofReal (τ.prob (G.maxEntropyRows γ t)) *
      ENNReal.ofReal (τ.pathStat γ) = ⊤ := by
  classical
  have hG := hadm.productive
  have hpre := hadm.preconditioned
  set Q : G.ProdFun := fun T q => Real.exp (-(t * γ T q)) with hQdef
  have hQ : G.IsPositiveLaw Q := fun _ _ => Real.exp_pos _
  have hΓ1 := sizeWall_expCharge_eq_one hadm hΓ
  have hfin : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ ⊤ := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_top_of_start hadm hZ S
  have hne : ∀ S, BranchingGap.sizeTransform G Q 1 S ≠ 0 := fun S => by
    rw [hQdef, sizeTransform_expCharge]; exact chargeCensus_ne_zero hG γ t S
  have hrows : G.maxEntropyRows γ t = G.sizeTiltRows Q 1 := rfl
  obtain ⟨a, ha, hle⟩ := IsPositiveCharge.exists_floor (fun R p => hadm.charge_pos R p)
  have hE := sizeTiltExpectedSize_eq_top_of_sizeWall_eq hG hpre hQ one_pos hΓ1 (hfin s)
  rw [sizeTiltExpectedSize_eq_tsum zero_le_one hfin hne s, ← hrows] at hE
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ENNReal.ofReal a * ∑' τ : G.Derivation s,
        (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob (G.maxEntropyRows γ t)) := by
        rw [hE, ENNReal.mul_top (ENNReal.ofReal_pos.2 ha).ne']
    _ ≤ _ := by
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun τ => ?_
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _)]
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ha.le]
        exact ENNReal.ofReal_le_ofReal
          (Derivation.mul_nodeCount_le_pathStat τ fun u _ => hle u.1 u.2)

/-- **No pricing output carries the maximum-entropy masses at a real abscissa.** At an admissible
grammar with the abscissa of its charge census at a real `t`, no pricing output at a positive
charge, a share vector and a fixed point gives the derivations from `s` masses proportional to
`e^{−tΓ}`. -/
theorem not_exists_pricingOutput_prob_eq_mul_exp_of_chargeCensusWall_eq {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ}
    (hΓ : G.chargeCensusWall γ s = (t : EReal))
    {γ' m : G.ProdFun} (hγ' : G.IsPositiveCharge γ') (hm : G.IsShareVector m) {Γ : V → ℝ}
    (hfix : G.IsNonnegFixedPoint γ' m Γ) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ τ : G.Derivation s,
      τ.prob (G.pricingOutput γ' m Γ) = a * Real.exp (-(t * τ.pathStat γ)) := by
  classical
  have hG := hadm.productive
  have hpre := hadm.preconditioned
  set Q : G.ProdFun := fun T q => Real.exp (-(t * γ T q)) with hQdef
  have hQ : G.IsPositiveLaw Q := fun _ _ => Real.exp_pos _
  have hΓ1 := sizeWall_expCharge_eq_one hadm hΓ
  rintro ⟨a, ha, hprob⟩
  exact not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq hG hpre hQ one_pos hΓ1
    (UnnormalizedSharePricing.isProperLaw_pricingOutput hγ' hm.1 hfix)
    (UnnormalizedSharePricing.isSubcriticalLaw_pricingOutput hγ' hm.1
      (fun R => (hm.2 R).le) hfix)
    ⟨a, ha, fun τ => by rw [hprob τ, one_pow, mul_one, hQdef, prob_expCharge]⟩

/-- **No cut pricing draws the maximum-entropy masses at a real abscissa.** At an admissible grammar
with the abscissa of its charge census at a real `t`, the drawn rows of no cut pricing give the
derivations from `s` masses proportional to `e^{−tΓ}`. -/
theorem not_exists_drawnRows_prob_eq_mul_exp_of_chargeCensusWall_eq [DecidableEq V] {s : V}
    {γ : G.ProdFun} (hadm : G.IsAdmissibleGrammar s γ) {t : ℝ}
    (hΓ : G.chargeCensusWall γ s = (t : EReal))
    (cp : G.CutPricing) :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ τ : G.Derivation s,
      τ.prob cp.drawnRows = a * Real.exp (-(t * τ.pathStat γ)) := by
  have hG := hadm.productive
  have hpre := hadm.preconditioned
  set Q : G.ProdFun := fun T q => Real.exp (-(t * γ T q)) with hQdef
  have hQ : G.IsPositiveLaw Q := fun _ _ => Real.exp_pos _
  have hΓ1 := sizeWall_expCharge_eq_one hadm hΓ
  rintro ⟨a, ha, hprob⟩
  exact not_exists_prob_eq_mul_pow_mul_prob_of_sizeWall_eq hG hpre hQ one_pos hΓ1
    cp.drawnRows_isProperLaw (cp.isSubcriticalLaw_drawnRows)
    ⟨a, ha, fun τ => by rw [hprob τ, one_pow, mul_one, hQdef, prob_expCharge]⟩

/-- **The abscissa is zero exactly on a rigid reach**: at an admissible grammar with infinitely many
derivations from `s`, the abscissa of the charge census is `0` exactly when every cyclic component
reachable from `s` is rigid (the sign of the charge-graded pressure is that of the census
growth). -/
theorem chargeCensusWall_eq_zero_iff [DecidableEq V] {s : V} {γ : G.ProdFun}
    (hadm : G.IsAdmissibleGrammar s γ) (hinf : Infinite (G.Derivation s)) :
    G.chargeCensusWall γ s = 0 ↔ ∀ C ∈ Condensation.cycComponents G,
      (∃ R ∈ C, R ∈ Condensation.downClosure G s) → Condensation.IsRigid G C := by
  have hG := hadm.productive
  obtain ⟨hP, hpos, hsub⟩ := ChargedChartBijection.chart_mem hG (γ := G.unitCharge)
    (fun _ _ => one_pos) isShareVector_equalShares
  have hQ := isDrawnRows_of_laws hP hpos hsub
  have hcomp := (chargeGradedPressure_pos_iff_and_neg_iff hQ s
    (B := γ) (fun R p => hadm.charge_pos R p) 0).1
  have hmod := CensusShapeTheory.zero_lt_censusGrowth_iff hG
    (G.chart G.unitCharge G.equalShares) s
  rw [censusGrowth_eq] at hmod
  rw [← chargeCensusWall_eq_chargeGradedPressure] at hcomp
  obtain ⟨t, ht0, hWt⟩ := exists_chargeCensusWall_eq_of_infinite hadm.charge_pos hinf
  have hzero : G.chargeCensusWall γ s = 0 ↔ ¬ 0 < G.chargeCensusWall γ s := by
    rw [hWt]
    constructor
    · intro h; rw [h]; exact lt_irrefl _
    · intro h
      have : t ≤ 0 := by
        by_contra h'
        exact h (EReal.coe_pos.2 (not_le.1 h'))
      rw [le_antisymm this ht0]; rfl
  rw [hzero, hcomp, hmod]
  simp only [not_exists, not_and, not_not]

end Skeleton

end PricedGrammars
