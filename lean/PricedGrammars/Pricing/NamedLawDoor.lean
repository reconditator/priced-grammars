/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.Pricing.DoubleStayExitWitness
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Divergence.TreeTotalJacobian
import PricedGrammars.DerivationLaw.Enumeration.BoltzmannSizeLaw
import PricedGrammars.DerivationLaw.Enumeration.SingleChildDerivation
import PricedGrammars.DerivationLaw.Moments.SizeExponentialMoment
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.CutSkeletonChartRadius
import PricedGrammars.Pricing.UnnormalizedSharePricing

/-!
# The installable named law

A *weight table* is a real value `ω(p) ≥ 0` at every production of a grammar. Its *tree total* is
`Z_ω(R) = Σ_τ Π_{u∈τ} ω(p_u)` over the derivations from a rule `R`, and where the tree total is
finite and positive at every rule the table *names* a law, its *named law* (the normalised law of
the weighted grammar): the rows `ω(p)·Π_S Z_ω(S)^{c_p(S)} / Z_ω(R)` (`Skeleton.namedRows`), which
give a derivation from `R` the mass `Π ω / Z_ω(R)`. This module proves when such a named law is
reached by the chart: on a productive grammar, under strictly positive weights and a finite
size-weighted total `Σ_τ |τ|·Π ω` from every rule, the named law is proper, strictly positive and
subcritical, and at every positive charge exactly one share vector prices to it — on the grammar and
on its cut skeleton. Finite size has four equivalent readings, and on a grammar preconditioned at a
start it is read at the start alone. A one-rule witness shows that a finite tree total is not
enough.

## Main definitions

* `NamedLaw.treeTotal` — the tree total `Z_ω(R)` of the weights, in `[0, ∞]`.
* `NamedLaw.sizeTotal` — the size-weighted total `Σ_τ |τ|·Π ω` from a rule, in `[0, ∞]`.

## Main results

* `NamedLaw.normalizable` — nonnegative weights with a finite, nonzero tree total at every
  rule of a grammar: the named law is proper, positive wherever the weight is, gives
  a derivation the mass `Π ω / Z_ω(R)`, and these masses sum to one from every rule.
* `NamedLaw.door` — **the chart reaches the named law.** On a productive grammar, at
  strictly positive weights whose size-weighted total is finite from every rule: the tree total
  is finite and positive, the named law is proper, strictly positive and subcritical, and at every
  positive charge exactly one share vector prices to it, both in the chart of the grammar and in the
  chart of its cut skeleton.
* `NamedLaw.sizeTotal_ne_top_tfae` — on a productive grammar, at strictly positive
  weights with a finite tree total at every rule, four statements are equivalent: the
  size-weighted total is finite from every rule; the named law is subcritical; for some `x > 1`
  the tree total of `x·ω` is finite at every rule; for some `x > 1` the tree system at
  `x·ω` has a nonnegative real supersolution.
* `NamedLaw.sizeTotal_ne_top_iff_isSubcriticalLaw` — the first two readings of the above.
* `NamedLaw.door_of_start` — on a productive grammar, preconditioned at `s`, at
  strictly positive weights: a size-weighted total finite from `s` is finite from every rule.
* `NamedLaw.doubleStayExitGraph_witness` — on `R → ⟨R⟩⟨R⟩ | ε` at the weights `(1/2, 1/2)`:
  the tree total is `1` and the named law is `(1/2, 1/2)`, proper and strictly positive, but
  critical (spectral radius one); the size-weighted total is infinite, the tree total of `x·ω`
  is infinite at every `x > 1`, and no share vector at any positive charge prices to the law.

## Modeling decisions

* **Weights, not rows.** A weight table is a real production function (`ProdFun`); it is read in
  `[0, ∞]` through `ENNReal.ofReal`, and its tree total is `TreeSystem.treeTotal` of that
  reading.
  The named law is `Skeleton.namedRows ω`, the size tilt of `ω` at the parameter `x = 1`; the
  tree total equals `BranchingGap.sizeTransform G ω 1` (`NamedLaw.treeTotal_eq_sizeTransform`).
* **What is installed.** The weights only name the target law. What the chart delivers is the
  share vector at a positive charge whose chart output is the named law; no statement here sets a
  row of a law.
* **Size.** `|τ|` is `DerivationLaw.nodeCount τ`, the number of production applications of the
  derivation. The size-weighted total is the literal series `Σ_τ |τ|·Π ω` in `[0, ∞]`; dividing by
  the tree total it is the expected size under the named law
  (`NamedLaw.tsum_nodeCount_namedRows`).
* **Productive.** A grammar every rule of which derives a finite derivation is
  `Skeleton.Productive`; it is a hypothesis wherever positivity
  of the tree total or properness of the rows is needed. `NamedLaw.normalizable` does not need
  it, since the positivity of the tree total is assumed there.
* **Supersolutions.** The real tree operator at `x·ω` is `DerivationLaw.weightedTreeOp`, read at
  the coefficients `x * ω T p`.
* **The cut skeleton.** The chart of `Condensation.cutGraph G` at a positive charge on the cut
  skeleton is read through the bijection `Skeleton.bijOn_chart_cutGraph`; the two skeletons
  have the same productions, so the named law of `G` is an assignment on both.

## Scope

* The chart theorem needs strictly positive weights. Zero weights (the law positive exactly on the
  support, read on the support skeleton) are not treated in this module.
* The equivalence of the four readings assumes strictly positive weights and a finite tree
  total at every rule; without the latter `Skeleton.namedRows ω` is not the
  named law of the weights.
* `NamedLaw.door_of_start` needs the grammar preconditioned at the start; it reads finiteness of
  the size-weighted total only, and the rest of the chart theorem follows from `NamedLaw.door`.
* The witness is one concrete grammar; it shows that a finite tree total (hence
  `NamedLaw.normalizable`) does not give the chart theorem's conclusion, and nothing more.

## Tags

witness
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NamedLaw

open DerivationLaw BranchingGap Skeleton

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- The **tree total** `Z_ω(R)` of a weight table `ω`: the sum over the derivations from `R` of the
product of the weights of their productions, in `[0, ∞]`. A negative weight is read as `0`. -/
noncomputable def treeTotal (ω : G.ProdFun) (R : V) : ℝ≥0∞ :=
  TreeSystem.treeTotal (fun T p => ENNReal.ofReal (ω T p)) R

/-- The **size-weighted total** `Σ_τ |τ|·Π ω` over the derivations `τ` from `R`, in `[0, ∞]`. A
negative product of weights is read as `0`. -/
noncomputable def sizeTotal (ω : G.ProdFun) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob ω)

/-- The tree total is the size transform of the weights at `x = 1`, at nonnegative weights. -/
theorem treeTotal_eq_sizeTransform (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (R : V) : treeTotal ω R = sizeTransform G ω 1 R :=
  (TreeSystem.sizeTransform_one_eq_treeTotal ω hω R).symm

/-- The tree total of the scaled weights `x·ω` is the size transform of `ω` at `x`. -/
theorem treeTotal_mul_eq_sizeTransform (ω : G.ProdFun) (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    {x : ℝ} (hx : 0 ≤ x) (R : V) :
    treeTotal (fun T p => x * ω T p) R = sizeTransform G ω x R :=
  (TreeSystem.sizeTransform_eq_treeTotal ω hω hx R).symm

/-- On a grammar, a finite size-weighted total makes the tree total finite, at nonnegative weights.
-/
theorem treeTotal_ne_top_of_sizeTotal {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) {R : V}
    (h : sizeTotal ω R ≠ ⊤) : treeTotal ω R ≠ ⊤ := by
  refine ne_top_of_le_ne_top h ?_
  rw [treeTotal, ← TreeSystem.tsum_ofReal_prob_eq_treeTotal ω hω R, sizeTotal]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  have h1 : (1 : ℝ≥0∞) ≤ (nodeCount τ : ℝ≥0∞) := by
    exact_mod_cast Skeleton.one_le_nodeCount τ
  calc ENNReal.ofReal (τ.prob ω) = 1 * ENNReal.ofReal (τ.prob ω) := (one_mul _).symm
    _ ≤ _ := by gcongr

/-- A finite size transform at a parameter `x > 1` bounds the size-weighted total:
`Σ_τ |τ|·Π ω ≤ (x − 1)⁻¹ · Σ_τ x^{|τ|}·Π ω`. -/
theorem sizeTotal_le_sizeTransform (ω : G.ProdFun) {x : ℝ} (hx : 1 < x) (R : V) :
    sizeTotal ω R ≤ ENNReal.ofReal (1 / (x - 1)) * sizeTransform G ω x R := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx.le
  have hd : 0 < x - 1 := sub_pos.2 hx
  have h2 : sizeTransform G ω x R = ∑' τ : G.Derivation R,
      ENNReal.ofReal x ^ nodeCount τ * ENNReal.ofReal (τ.prob ω) := rfl
  rw [sizeTotal, h2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun τ => ?_
  rw [← mul_assoc]
  gcongr
  have hb : (nodeCount τ : ℝ) * (x - 1) ≤ x ^ nodeCount τ := by
    have := one_add_mul_le_pow (a := x - 1) (by linarith) (nodeCount τ)
    rw [add_sub_cancel] at this
    linarith
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hx0,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hd]
  exact hb

/-- At nonnegative weights, where the tree total is finite and nonzero at every rule, the expected
size `Σ_τ |τ|·Q_ω(τ)` under the named law is the size-weighted total over the tree total. -/
theorem tsum_nodeCount_namedRows {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (hfin : ∀ R, treeTotal ω R ≠ ⊤) (hne : ∀ R, treeTotal ω R ≠ 0) (R : V) :
    ∑' τ : G.Derivation R, (nodeCount τ : ℝ≥0∞) * ENNReal.ofReal (τ.prob (G.namedRows ω))
      = sizeTotal ω R / treeTotal ω R := by
  have hf : ∀ S, sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω]; exact hfin S
  have hn : ∀ S, sizeTransform G ω 1 S ≠ 0 := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω]; exact hne S
  have h := sizeTiltExpectedSize_eq_tsum (Q := ω) zero_le_one hf hn R
  rw [← namedRows] at h
  rw [← h, sizeTiltExpectedSize, treeTotal_eq_sizeTransform ω hω, sizeTotal]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]

/-- **Tier one: normalizable.** On a grammar, nonnegative weights with a finite,
nonzero tree total at every rule name a proper law, positive wherever the weight is, which
gives every derivation from `R` the mass `Π ω / Z_ω(R)`; these masses sum to one from every
rule. -/
theorem normalizable {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 ≤ ω T p)
    (hfin : ∀ R, treeTotal ω R ≠ ⊤) (hne : ∀ R, treeTotal ω R ≠ 0) :
    G.IsProperLaw (G.namedRows ω) ∧
    (∀ R (p : G.Production R), 0 < ω R p → 0 < G.namedRows ω R p) ∧
    (∀ R, ∑' τ : G.Derivation R, ENNReal.ofReal (τ.prob (G.namedRows ω)) = 1) ∧
    ∀ {R : V} (τ : G.Derivation R),
      τ.prob (G.namedRows ω) = τ.prob ω / (treeTotal ω R).toReal := by
  have hf : ∀ S, sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω]; exact hfin S
  have hn : ∀ S, sizeTransform G ω 1 S ≠ 0 := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω]; exact hne S
  refine ⟨isProperLaw_sizeTiltRows hω zero_le_one hf hn, fun R p hp => ?_,
    tsum_ofReal_prob_sizeTiltRows zero_le_one hf hn, fun τ => ?_⟩
  · have hZ : ∀ S, 0 < (sizeTransform G ω 1 S).toReal := fun S =>
      ENNReal.toReal_pos (hn S) (hf S)
    rw [namedRows_apply]
    exact div_pos (mul_pos hp (Finset.prod_pos fun S _ => pow_pos (hZ S) _)) (hZ R)
  · rw [treeTotal_eq_sizeTransform ω hω]; exact prob_namedRows hf hn τ

/-- **A finite size-weighted total makes the named law subcritical**, at nonnegative weights with
a finite, nonzero tree total at every rule of a grammar. -/
theorem isSubcriticalLaw_of_sizeTotal [DecidableEq V] {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 ≤ ω T p) (hfin : ∀ R, treeTotal ω R ≠ ⊤)
    (hne : ∀ R, treeTotal ω R ≠ 0) (hsize : ∀ R, sizeTotal ω R ≠ ⊤) :
    G.IsSubcriticalLaw (G.namedRows ω) := by
  obtain ⟨hP, -, hmass, -⟩ := normalizable hω hfin hne
  refine isSubcriticalLaw_of_forall_tsum_nodeCount_ne_top hP hmass fun T => ?_
  rw [tsum_nodeCount_namedRows hω hfin hne T]
  exact ENNReal.div_ne_top (hsize T) (hne T)

/-- At strictly positive weights on a productive grammar the tree total is positive. -/
theorem treeTotal_pos (hG : G.Productive) {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 < ω T p)
    (R : V) : 0 < treeTotal ω R := by
  rw [treeTotal_eq_sizeTransform ω fun T p => (hω T p).le]
  exact sizeTransform_pos hG hω one_pos R

/-- **Finite expected size, four ways.** On a productive grammar, at strictly
positive weights with a finite tree total at every rule, these are equivalent: the
size-weighted total is finite from every rule; the named law is subcritical; for some `x > 1` the
tree total of `x·ω` is finite at every rule; for some `x > 1` the real tree system at `x·ω`
has a nonnegative supersolution. -/
theorem sizeTotal_ne_top_tfae [DecidableEq V] (hG : G.Productive)
    {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 < ω T p) (hfin : ∀ R, treeTotal ω R ≠ ⊤) :
    List.TFAE
      [∀ R, sizeTotal ω R ≠ ⊤,
       G.IsSubcriticalLaw (G.namedRows ω),
       ∃ x : ℝ, 1 < x ∧ ∀ R, treeTotal (fun T p => x * ω T p) R ≠ ⊤,
       ∃ x : ℝ, 1 < x ∧ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
         ∀ R, DerivationLaw.weightedTreeOp G (fun T p => x * ω T p) b R ≤ b R] := by
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p => (hω T p).le
  have hne : ∀ R, treeTotal ω R ≠ 0 := fun R => (treeTotal_pos hG hω R).ne'
  have hf : ∀ S, sizeTransform G ω 1 S ≠ ⊤ := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω0]; exact hfin S
  have hn : ∀ S, sizeTransform G ω 1 S ≠ 0 := fun S => by
    rw [← treeTotal_eq_sizeTransform ω hω0]; exact hne S
  tfae_have 1 → 2 := isSubcriticalLaw_of_sizeTotal hω0 hfin hne
  tfae_have 2 → 3 := by
    intro hsub
    have hP := (normalizable hω0 hfin hne).1
    obtain ⟨z, hz, hmgf⟩ := exists_mgf_rowsLaw_ne_top hP hsub
    refine ⟨z, hz, fun R => ?_⟩
    have hZ : sizeTransform G (G.namedRows ω) z R ≠ ⊤ := by
      rw [sizeTransform_eq_mgf G _ hP]
      exact hmgf R
    rw [namedRows, sizeTransform_sizeTiltRows zero_le_one hf hn R, one_mul] at hZ
    rw [treeTotal_mul_eq_sizeTransform ω hω0 (zero_le_one.trans hz.le)]
    intro htop
    rw [htop] at hZ
    exact hZ (ENNReal.div_eq_top.2 (Or.inr ⟨rfl, hf R⟩))
  tfae_have 3 → 1 := by
    rintro ⟨x, hx, hZ⟩ R
    refine ne_top_of_le_ne_top ?_ (sizeTotal_le_sizeTransform ω hx R)
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [← treeTotal_mul_eq_sizeTransform ω hω0 (zero_le_one.trans hx.le)]
    exact hZ R
  tfae_have 3 ↔ 4 := by
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have hx0 : 0 ≤ x := zero_le_one.trans hx.le
    have hw : (fun T (p : G.Production T) => (ENNReal.ofReal (x * ω T p)).toReal)
        = fun T p => x * ω T p := by
      funext T p
      exact ENNReal.toReal_ofReal (mul_nonneg hx0 (hω0 T p))
    have h := TreeSystem.forall_treeTotal_ne_top_iff
      (fun T (p : G.Production T) => ENNReal.ofReal (x * ω T p)) fun _ _ => ENNReal.ofReal_ne_top
    rw [hw] at h
    exact h
  tfae_finish

/-- **Finite expected size is subcriticality.** On a productive grammar, at strictly
positive weights with a finite tree total at every rule, the size-weighted total is finite
from every rule iff the named law is subcritical. -/
theorem sizeTotal_ne_top_iff_isSubcriticalLaw [DecidableEq V]
    (hG : G.Productive) {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 < ω T p)
    (hfin : ∀ R, treeTotal ω R ≠ ⊤) :
    (∀ R, sizeTotal ω R ≠ ⊤) ↔ G.IsSubcriticalLaw (G.namedRows ω) :=
  (sizeTotal_ne_top_tfae hG hω hfin).out 0 1

/-- **The chart reaches the named law.** On a productive grammar, at strictly positive
weights `ω` whose size-weighted total is finite from every rule: the tree total is finite and
positive at every rule; the named law gives each derivation the mass `Π ω / Z_ω(R)`, and is proper,
strictly positive and subcritical; at every positive charge exactly one share vector prices to it;
and at every positive charge on the cut skeleton exactly one share vector of the cut skeleton prices
to it. -/
theorem door [DecidableEq V] (hG : G.Productive) {ω : G.ProdFun}
    (hω : ∀ T (p : G.Production T), 0 < ω T p) (hsize : ∀ R, sizeTotal ω R ≠ ⊤) :
    (∀ R, 0 < treeTotal ω R ∧ treeTotal ω R ≠ ⊤) ∧
    (∀ {R : V} (τ : G.Derivation R),
        τ.prob (G.namedRows ω) = τ.prob ω / (treeTotal ω R).toReal) ∧
    G.IsProperLaw (G.namedRows ω) ∧ G.IsPositiveLaw (G.namedRows ω) ∧
    G.IsSubcriticalLaw (G.namedRows ω) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ∃! m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = G.namedRows ω) ∧
    ∀ γ : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsPositiveCharge γ →
      ∃! m : (Condensation.cutGraph G).ProdFun, (Condensation.cutGraph G).IsShareVector m ∧
        (Condensation.cutGraph G).chart γ m = G.namedRows ω := by
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p => (hω T p).le
  have hfin : ∀ R, treeTotal ω R ≠ ⊤ := fun R => treeTotal_ne_top_of_sizeTotal hω0 (hsize R)
  have hne : ∀ R, treeTotal ω R ≠ 0 := fun R => (treeTotal_pos hG hω R).ne'
  obtain ⟨hP, hpos', -, hprob⟩ := normalizable hω0 hfin hne
  have hpos : G.IsPositiveLaw (G.namedRows ω) := fun R p => hpos' R p (hω R p)
  have hsub := isSubcriticalLaw_of_sizeTotal hω0 hfin hne hsize
  refine ⟨fun R => ⟨treeTotal_pos hG hω R, hfin R⟩, hprob, hP, hpos, hsub, fun γ hγ =>
    existsUnique_chart_eq_of_isSubcriticalLaw hG hP hpos hsub hγ, fun γ hγ => ?_⟩
  have hbij := bijOn_chart_cutGraph G hG hγ
  obtain ⟨m, hm, hmQ⟩ := hbij.surjOn (show G.namedRows ω ∈
    {Q | G.IsProperLaw Q ∧ G.IsPositiveLaw Q ∧ G.IsSubcriticalLaw Q} from ⟨hP, hpos, hsub⟩)
  exact ⟨m, ⟨hm, hmQ⟩, fun m' hm' => hbij.injOn hm'.1 hm (hm'.2.trans hmQ.symm)⟩

/-- **Finite size is read at the start.** On a productive grammar, preconditioned at `s`, at
strictly positive weights: a size-weighted total finite from `s` is finite from every rule, so the
hypothesis of the chart theorem (`NamedLaw.door`) is read at the start alone. -/
theorem door_of_start (hG : G.Productive) {s : V}
    (hpre : G.IsPreconditioned s) {ω : G.ProdFun} (hω : ∀ T (p : G.Production T), 0 < ω T p)
    (hsize : sizeTotal ω s ≠ ⊤) : ∀ R, sizeTotal ω R ≠ ⊤ := by
  classical
  have hω0 : ∀ T (p : G.Production T), 0 ≤ ω T p := fun T p => (hω T p).le
  have hs : sizeTransform G ω 1 s ≠ ⊤ := by
    rw [← treeTotal_eq_sizeTransform ω hω0]
    exact treeTotal_ne_top_of_sizeTotal hω0 hsize
  have hfin : ∀ R, treeTotal ω R ≠ ⊤ := fun R => by
    rw [treeTotal_eq_sizeTransform ω hω0]
    exact sizeTransform_ne_top_of_start hG hpre hω one_pos hs R
  have hne : ∀ R, treeTotal ω R ≠ 0 := fun R => (treeTotal_pos hG hω R).ne'
  obtain ⟨hP, hpos', hmass, -⟩ := normalizable hω0 hfin hne
  have hsub : G.IsSubcriticalLaw (G.namedRows ω) := by
    refine isSubcriticalLaw_of_tsum_ofReal_prob_eq_one hpre hP (fun R p => hpos' R p (hω R p))
      hmass ?_
    rw [tsum_nodeCount_namedRows hω0 hfin hne s]
    exact ENNReal.div_ne_top hsize (hne s)
  exact (sizeTotal_ne_top_iff_isSubcriticalLaw hG hω hfin).2 hsub

/-! ### The witness: a finite tree total is not enough -/

open DiversityDivergence

/-- **Witness (a finite tree total is not enough).** On `R → ⟨R⟩⟨R⟩ | ε`
(`DiversityDivergence.doubleStayExitGraph`) at the weights `(1/2, 1/2)`: the tree total is `1`
at every rule and the named law is `(1/2, 1/2)`, proper and strictly positive; its mean matrix has
spectral radius `1`, so it is not subcritical; the size-weighted total is infinite; the tree
total of `x·ω` is infinite at every `x > 1`; and no share vector at any positive charge prices to
it, neither through the chart nor at any fixed point of the pricing. -/
theorem doubleStayExitGraph_witness :
    (∀ R, treeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) R = 1) ∧
    doubleStayExitGraph.namedRows (fun _ _ => 1 / 2) = (fun _ _ => 1 / 2) ∧
    doubleStayExitGraph.IsProperLaw (fun _ _ => 1 / 2) ∧
    doubleStayExitGraph.IsPositiveLaw (fun _ _ => 1 / 2) ∧
    spectralRadius ℂ ((doubleStayExitGraph.meanMatrix (fun _ _ => 1 / 2)).map Complex.ofReal) = 1 ∧
    ¬ doubleStayExitGraph.IsSubcriticalLaw (doubleStayExitGraph.namedRows (fun _ _ => 1 / 2)) ∧
    (∀ R, sizeTotal (G := doubleStayExitGraph) (fun _ _ => 1 / 2) R = ⊤) ∧
    (∀ x : ℝ, 1 < x → ∀ R, treeTotal (G := doubleStayExitGraph) (fun _ _ => x * (1 / 2)) R = ⊤) ∧
    (∀ γ m : doubleStayExitGraph.ProdFun, doubleStayExitGraph.IsPositiveCharge γ →
      doubleStayExitGraph.IsShareVector m →
      doubleStayExitGraph.chart γ m ≠ doubleStayExitGraph.namedRows (fun _ _ => 1 / 2)) ∧
    ∀ γ m : doubleStayExitGraph.ProdFun, doubleStayExitGraph.IsPositiveCharge γ →
      doubleStayExitGraph.IsShareVector m → ∀ Γ : Fin 1 → ℝ,
      doubleStayExitGraph.IsNonnegFixedPoint γ m Γ →
      doubleStayExitGraph.pricingOutput γ m Γ ≠
        doubleStayExitGraph.namedRows (fun _ _ => 1 / 2) := by
  set ω : doubleStayExitGraph.ProdFun := fun _ _ => 1 / 2 with hωdef
  have hω : ∀ T (p : doubleStayExitGraph.Production T), 0 < ω T p := fun _ _ => by norm_num [hωdef]
  have hZ : ∀ R, treeTotal ω R = 1 := fun R => by
    have h : (fun T (p : doubleStayExitGraph.Production T) => ENNReal.ofReal (ω T p))
        = fun _ _ => 1 / 2 := by
      funext T p
      rw [hωdef, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [treeTotal, h]
    exact TreeSystem.treeTotal_doubleStayExitGraph_half R
  have hfin : ∀ R, treeTotal ω R ≠ ⊤ := fun R => by rw [hZ R]; exact ENNReal.one_ne_top
  have hrows : doubleStayExitGraph.namedRows ω = ω := by
    funext R p
    have h1 : ∀ S, (sizeTransform doubleStayExitGraph ω 1 S).toReal = 1 := fun S => by
      rw [← treeTotal_eq_sizeTransform ω fun T p => (hω T p).le, hZ S, ENNReal.toReal_one]
    rw [namedRows_apply]
    simp only [h1, one_pow, Finset.prod_const_one, mul_one, div_one]
  have hP : doubleStayExitGraph.IsProperLaw ω :=
    ⟨fun T p => (hω T p).le, fun R => by simp [hωdef]⟩
  have hrad : spectralRadius ℂ ((doubleStayExitGraph.meanMatrix ω).map Complex.ofReal) = 1 := by
    have hM : ∀ i j, doubleStayExitGraph.meanMatrix ω i j = 1 := by
      intro i j
      simp [meanMatrix_apply, hωdef]
    rw [Matrix.spectralRadius_fin_one fun i j => (hM i j).symm ▸ zero_le_one, hM,
      ENNReal.ofReal_one]
  have hcrit : ¬ doubleStayExitGraph.IsSubcriticalLaw (doubleStayExitGraph.namedRows ω) := by
    rw [hrows, IsSubcriticalLaw]
    exact fun h => (lt_irrefl _) (hrad ▸ h : (1 : ℝ≥0∞) < 1)
  have htfae := sizeTotal_ne_top_tfae doubleStayExitGraph_productive
    hω hfin
  refine ⟨hZ, hrows, hP, hω, hrad, hcrit, fun R => ?_, fun x hx R => ?_, fun γ m hγ hm => ?_,
    fun γ m hγ hm Γ hΓ => ?_⟩
  · by_contra h
    exact hcrit ((htfae.out 0 1).1 fun S => by rwa [Subsingleton.elim S R])
  · by_contra h
    have h3 : ∃ y : ℝ, 1 < y ∧ ∀ S, treeTotal (fun T p => y * ω T p) S ≠ ⊤ :=
      ⟨x, hx, fun S => by rwa [Subsingleton.elim S R]⟩
    exact hcrit ((htfae.out 2 1).1 h3)
  · intro h
    exact hcrit (h ▸ (ChargedChartBijection.chart_mem
      doubleStayExitGraph_productive hγ hm).2.2)
  · exact ImportedLaw.pricingOutput_ne_of_not_isSubcriticalLaw hγ hm
      hΓ hcrit

end NamedLaw

end PricedGrammars
