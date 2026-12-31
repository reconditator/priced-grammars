/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalSystem
public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.Pricing.DoubleStayExitWitness
public import PricedGrammars.Pricing.EscortRows
public import PricedGrammars.StructureChange.SharePolicy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import PricedGrammars.Classical.Calculus.RpowSums
import PricedGrammars.Classical.NonnegMatrix.SpectralContinuity
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalReal
import PricedGrammars.DerivationLaw.Census.TreeTotalPoweredInstances
import PricedGrammars.DerivationLaw.Collision.PoweredEscort
import PricedGrammars.DerivationLaw.Collision.PoweredRowsLikelihood
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Estimation.CountDivergenceProjection
import PricedGrammars.Pricing.ChargedChartBijection
import PricedGrammars.Pricing.NamedLawInstancesBase
import PricedGrammars.Skeleton.DownClosureSize
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# The admission certificate of an escort order

At a priced law `Q` (the pricing output of a priced grammar, or the drawn rows of a cut pricing) the
escort of order `β` gives each derivation `τ` the mass `Q(τ)^β / Y_β`, where `Y_β` is the powered
sum. This module gives a one-epoch check that admits an order `β`: a margin `x > 1`, a table
`w ≥ x·Q^β`, and a nonnegative real vector `b` with `T_w(b) ≤ b` for the real tree operator
`T_w(b)(R) = Σ_p w(p)·Π_S b(S)^{c_p(S)}`. The check bounds the powered sum by `b`, makes the escort
a proper, strictly positive, subcritical law that exactly one share vector prices to at every
positive charge, and certifies that a positive order lies above the discovery exponent. On a
productive skeleton preconditioned at the start, a certificate exists at every order above the
discovery exponent, and the square-root order is the special case.

## Main results

* `Skeleton.escort_certificate` — on a productive skeleton, at a priced law and
  an order `β ≥ 0`, a certificate (margin `x > 1`, table `w ≥ x·Q^β`, `b ≥ 0`, `T_w(b) ≤ b`)
  gives `Y_β ≤ b` at every rule; the escort rows are proper, strictly positive and subcritical;
  at every positive charge the law-keeping share vector prices to them and is the only share
  vector that does; and `0 < β` implies that the discovery exponent from any start is below `β`.
  No preconditioning is assumed.
* `Skeleton.poweredSum_ne_top_and_lawShares_escortRows_of_lt_or_finite` — preconditioned at the
  start, drawn rows, and `θ` above the discovery exponent or `θ ≥ 0` with finitely many
  derivations: the powered sum is finite and the escort rows are the chart at exactly one share
  vector at every positive charge.
* `Skeleton.exists_escort_certificate` — on a productive skeleton,
  preconditioned at `s`, every order above the discovery exponent from `s` has a certificate at
  the weights `x·Q^β` themselves.
* `Skeleton.escort_certificate_half_iff` — with the same hypotheses, a certificate at order
  `1/2` exists exactly when the discovery exponent is below `1/2`, and, at every positive charge,
  exactly when some share vector prices to the escort of order `1/2`.
* `Skeleton.escort_certificate_order_zero` — on a skeleton, preconditioned at
  `s`, with an acyclic reach from `s`: the discovery exponent is `0` and the weights `2·Q^0` have
  a certificate; so a certificate at order `0` does not certify an order above the exponent.
* `EscortMarginWitness.escort_margin_witness` — on the branching grammar `A → ⟨A⟩⟨A⟩ | a` at the law
  `((2 − √3)/4, (2 + √3)/4)` the discovery exponent is `1/2`, the powered sum at `1/2` is finite
  and the weights `P^{1/2}` have a supersolution at margin one, yet the escort of order `1/2` is
  the critical law `(1/2, 1/2)`, priced by no share vector at any positive charge.
* `Skeleton.poweredSum_le_ofReal_of_le_postfixed`,
  `Skeleton.treeTotal_ofReal_le_ofReal_of_le_postfixed`,
  `Skeleton.weightedTreeOp_rpow_toReal_poweredSum` — the comparison and fixed-point facts
  behind the certificate.

## Modeling decisions

* **Priced laws.** `Q` ranges over `Skeleton.IsDrawnRows`, the laws the pricing produces;
  such a law is strictly positive on a skeleton, so the powered weights `Q^β` are
  strictly positive at every real order.
* **The certificate is real and one-sided.** The tree operator is
  `DerivationLaw.weightedTreeOp`, read at a real table `w` lying above `x·Q^β`; any upward rounding
  of the powers is such a table. The bound `Y_β ≤ b` holds at every rule, because the
  supersolution inequality is read at every rule.
* **What is installed.** The escort rows are `Skeleton.escortRows`, the output of the
  powered weights normalised by the powered sum; they are identified with the named law
  `Skeleton.namedRows` of the weights `Q^β`, and the object installed is the
  law-keeping share vector `Skeleton.lawShares` at a positive charge.
* **The witness grammar.** The branching grammar is `DiversityDivergence.doubleStayExitGraph`, with
  its law written as the literal row; it is a witness grammar, showing that the margin `x > 1`
  cannot be dropped.

## Scope

* The certificate needs a margin `x > 1`: the witness exhibits a supersolution at margin one at
  an order where the escort is critical, not subcritical.
* The bound on the discovery exponent needs `β > 0`: at order `0` an acyclic reach has a
  certificate and exponent `0` (`Skeleton.escort_certificate_order_zero`).
* The converse and the square-root equivalence assume the skeleton preconditioned at the start:
  the certificate is read at every rule, and off the reach of the start the powered sum may be
  infinite.
* Only priced laws are treated; an arbitrary positive table is not covered here.

## Tags

witness
-/

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators

namespace PricedGrammars

namespace Skeleton

open ProbabilityTheory.Occupancy

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A nonnegative table lying below a table whose real tree operator has a nonnegative postfixed
point `b` has its tree total bounded by `b` at every rule. -/
theorem treeTotal_ofReal_le_ofReal_of_le_postfixed {c w : G.ProdFun} (hc : ∀ T p, 0 ≤ c T p)
    (hcw : ∀ T p, c T p ≤ w T p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) (R : V) :
    TreeSystem.treeTotal (fun T p => ENNReal.ofReal (c T p)) R ≤ ENNReal.ofReal (b R) :=
  (TreeSystem.treeTotal_mono (fun T p => ENNReal.ofReal_le_ofReal (hcw T p)) R).trans
    (TreeSystem.treeTotal_ofReal_le_ofReal_of_postfixed w (fun T p => (hc T p).trans (hcw T p)) hb
      hTb R)

/-- A powered table `Q^k` (`Q ≥ 0`, `k ≥ 0`) lying below a table whose real tree operator has a
nonnegative postfixed point `b` has its powered sum bounded by `b` at every rule. -/
theorem poweredSum_le_ofReal_of_le_postfixed {Q w : G.ProdFun} (hQ : ∀ T p, 0 ≤ Q T p)
    {k : ℝ} (hk : 0 ≤ k) (hQw : ∀ T p, Q T p ^ k ≤ w T p) {b : V → ℝ} (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) (R : V) :
    G.poweredSum Q k R ≤ ENNReal.ofReal (b R) := by
  rw [TreeSystem.poweredSum_eq_treeTotal Q hQ k R]
  have h : (fun T (p : G.Production T) => ENNReal.ofReal (Q T p) ^ k) =
      fun T p => ENNReal.ofReal (Q T p ^ k) := by
    funext T p
    exact ENNReal.ofReal_rpow_of_nonneg (hQ T p) hk
  rw [h]
  exact treeTotal_ofReal_le_ofReal_of_le_postfixed (fun T p => Real.rpow_nonneg (hQ T p) k) hQw hb
    hTb R

/-- Where the powered sum of `Q ≥ 0` at order `k` is finite at every rule, its real reading is a
fixed point of the real tree operator at the powered table `Q^k`. -/
theorem weightedTreeOp_rpow_toReal_poweredSum {Q : G.ProdFun} (hQ : ∀ T p, 0 ≤ Q T p) {k : ℝ}
    (hk : 0 ≤ k) (hfin : ∀ S, G.poweredSum Q k S ≠ ⊤) (R : V) :
    DerivationLaw.weightedTreeOp G (fun T p => Q T p ^ k)
        (fun S => (G.poweredSum Q k S).toReal) R = (G.poweredSum Q k R).toReal := by
  have hw : ∀ T (p : G.Production T), ENNReal.ofReal (Q T p) ^ k ≠ ⊤ := fun T p =>
    ENNReal.rpow_ne_top_of_nonneg hk ENNReal.ofReal_ne_top
  have h := TreeSystem.weightedTreeOp_toReal_treeTotal (fun T p => ENNReal.ofReal (Q T p) ^ k) hw
    (fun S => by rw [← TreeSystem.poweredSum_eq_treeTotal Q hQ k S]; exact hfin S) R
  simp only [ENNReal.toReal_ofReal_rpow (hQ _ _), ← TreeSystem.poweredSum_eq_treeTotal Q hQ k] at h
  exact h

variable [DecidableEq V]

/-- **The admission certificate.** At a priced law `Q` on a productive skeleton, at an order
`β ≥ 0`: if some table `w` lies above the weights `x·Q^β` for a margin `x > 1`, and the real tree
operator of `w` maps some `b ≥ 0` below itself, then the powered sum `Y_β` is at most `b` at every
rule; the escort rows of order `β` are proper, strictly positive and subcritical; at every positive
charge the law-keeping share vector is a share vector, prices to the escort, and is the only share
vector that does; and, when `β > 0`, the discovery exponent from any rule `s` is below `β`. -/
theorem escort_certificate (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (β : ℝ) (hβ : 0 ≤ β) (x : ℝ) (hx : 1 < x) (w : G.ProdFun)
    (hw : ∀ R (p : G.Production R), x * Q R p ^ β ≤ w R p) (b : V → ℝ) (hb : ∀ S, 0 ≤ b S)
    (hTb : ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) :
    (∀ R, G.poweredSum Q β R ≤ ENNReal.ofReal (b R)) ∧
    G.IsProperLaw (escortRows G Q β) ∧ G.IsPositiveLaw (escortRows G Q β) ∧
    G.IsSubcriticalLaw (escortRows G Q β) ∧
    (∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      G.IsShareVector (G.lawShares γ (escortRows G Q β)) ∧
      G.chart γ (G.lawShares γ (escortRows G Q β)) = escortRows G Q β ∧
      ∀ m : G.ProdFun, G.IsShareVector m → G.chart γ m = escortRows G Q β →
        m = G.lawShares γ (escortRows G Q β)) ∧
    (0 < β → G.discoveryExponent Q s < β) := by
  have hQpos : ∀ R (p : G.Production R), 0 < Q R p := Skeleton.isPositiveLaw_of_isDrawnRows hQ
  have hQnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p => (hQpos R p).le
  have hωpos : ∀ R (p : G.Production R), 0 < Q R p ^ β := fun R p => Real.rpow_pos_of_pos (hQpos R
      p) β
  have hxω : ∀ R (p : G.Production R), 0 ≤ x * Q R p ^ β := fun R p =>
    mul_nonneg (zero_le_one.trans hx.le) (hωpos R p).le
  have hωw : ∀ R (p : G.Production R), Q R p ^ β ≤ w R p := fun R p =>
    (le_mul_of_one_le_left (hωpos R p).le hx.le).trans (hw R p)
  have hpart : ∀ R, NamedLaw.treeTotal (fun T p => Q T p ^ β) R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (treeTotal_ofReal_le_ofReal_of_le_postfixed (fun T p => (hωpos T p).le) hωw hb hTb R)
  have hpartx : ∀ R, NamedLaw.treeTotal (fun T p => x * Q T p ^ β) R ≠ ⊤ := fun R =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (treeTotal_ofReal_le_ofReal_of_le_postfixed hxω hw hb hTb R)
  have htfae := NamedLaw.sizeTotal_ne_top_tfae hprod hωpos hpart
  have h02 := htfae.out 0 2
  have hsize : ∀ R, NamedLaw.sizeTotal (fun T p => Q T p ^ β) R ≠ ⊤ :=
    h02.mpr ⟨x, hx, hpartx⟩
  obtain ⟨-, -, hP, hPos, hSub, -⟩ := NamedLaw.door hprod hωpos hsize
  have hrows : escortRows G Q β = G.namedRows fun T p => Q T p ^ β := by
    rw [escortRows_def]
    exact tiltProb_rpow_poweredSum_eq_namedRows hQnn hβ
  rw [hrows]
  refine ⟨poweredSum_le_ofReal_of_le_postfixed hQnn hβ hωw hb hTb, hP, hPos, hSub,
    fun γ hγ => ⟨isShareVector_lawShares hprod hγ hP hPos hSub,
      chart_lawShares hprod hγ hP hPos hSub,
      fun _ hm hc => ImportedLaw.eq_chartInv_of_chart_eq hprod hγ hm hc⟩,
    fun hβpos => ?_⟩
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < β ∧ ∀ R (p : G.Production R), Q R p ^ (-δ) < x := by
    refine (gt_mem_nhds hβpos).and (eventually_all.2 fun R => eventually_all.2 fun p => ?_)
    have hc : ContinuousAt (fun δ : ℝ => Q R p ^ (-δ)) 0 :=
      (Real.continuousAt_const_rpow (hQpos R p).ne').comp continuousAt_neg
    have h0 : Q R p ^ (-(0 : ℝ)) < x := by rwa [neg_zero, Real.rpow_zero]
    exact hc.eventually (gt_mem_nhds h0)
  have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (δ < β ∧ ∀ R (p : G.Production R), Q R p ^ (-δ) < x) ∧ δ ∈ Set.Ioi 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδβ, hδx⟩, hδ0⟩ := hev'.exists
  have hδ0' : 0 < δ := hδ0
  have hle : ∀ R (p : G.Production R), Q R p ^ (β - δ) ≤ w R p := fun R p => by
    rw [sub_eq_add_neg, Real.rpow_add (hQpos R p), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hδx R p).le (hωpos R p).le).trans (hw R p)
  have hfin : G.poweredSum Q (β - δ) s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (poweredSum_le_ofReal_of_le_postfixed hQnn (by linarith) hle hb hTb s)
  have hle' : G.discoveryExponent Q s ≤ β - δ := by
    by_contra h
    exact hfin (poweredSum_eq_top_of_lt_discoveryExponent (by linarith) (not_le.mp h))
  linarith

/-- **Every order above the discovery exponent has a certificate.** At a priced law `Q` on a
productive skeleton, preconditioned at `s`, at every order `β` above the discovery
exponent from `s`, some margin `x > 1` and some `b ≥ 0` on the rules satisfy
`T_{x·Q^β}(b) ≤ b` at every rule. -/
theorem exists_escort_certificate (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    ∀ β : ℝ, G.discoveryExponent Q s < β →
      ∃ x : ℝ, 1 < x ∧ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
        ∀ R, DerivationLaw.weightedTreeOp G (fun T p => x * Q T p ^ β) b R ≤ b R := by
  intro β hβ
  obtain ⟨hpos, -, -, hsize⟩ := NamedLaw.escortLaw_door hprod Q hQ s hpre β hβ
  have hpart := fun R => ((NamedLaw.door hprod hpos hsize).1 R).2
  have h03 := (NamedLaw.sizeTotal_ne_top_tfae hprod hpos hpart).out 0 3
  exact h03.mp hsize

/-- **The square-root order is admitted exactly when a certificate exists.** At a priced law `Q` on
a productive skeleton, preconditioned at `s`: a certificate at order `1/2` (a margin
`x > 1`, a table `w ≥ x·Q^{1/2}`, and `b ≥ 0` with `T_w(b) ≤ b`) exists exactly when the discovery
exponent from `s` is below `1/2`, and, at every positive charge, exactly when some share vector
prices to the escort rows of order `1/2`. -/
theorem escort_certificate_half_iff (G : Skeleton V)
    (hprod : G.Productive) (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) :
    ((∃ x : ℝ, 1 < x ∧ ∃ w : G.ProdFun, (∀ R (p : G.Production R), x * Q R p ^ (1 / 2 : ℝ) ≤ w R p)
        ∧
        ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) ↔
      G.discoveryExponent Q s < 1 / 2) ∧
    ∀ γ : G.ProdFun, G.IsPositiveCharge γ →
      ((∃ m : G.ProdFun, G.IsShareVector m ∧ G.chart γ m = escortRows G Q (1 / 2)) ↔
        ∃ x : ℝ, 1 < x ∧ ∃ w : G.ProdFun,
          (∀ R (p : G.Production R), x * Q R p ^ (1 / 2 : ℝ) ≤ w R p) ∧
          ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) := by
  have key : (∃ x : ℝ, 1 < x ∧ ∃ w : G.ProdFun,
      (∀ R (p : G.Production R), x * Q R p ^ (1 / 2 : ℝ) ≤ w R p) ∧
        ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R, DerivationLaw.weightedTreeOp G w b R ≤ b R) ↔
      G.discoveryExponent Q s < 1 / 2 := by
    constructor
    · rintro ⟨x, hx, w, hw, b, hb, hTb⟩
      exact (escort_certificate G hprod Q hQ s (1 / 2) (by norm_num) x hx w hw b hb
        hTb).2.2.2.2.2 (by norm_num)
    · intro h
      obtain ⟨x, hx, b, hb, hTb⟩ := exists_escort_certificate G hprod Q hQ s hpre (1 / 2) h
      exact ⟨x, hx, fun T p => x * Q T p ^ (1 / 2 : ℝ), fun _ _ => le_rfl, b, hb, hTb⟩
  exact ⟨key, fun γ hγ => (exists_chart_eq_escortRows_half_iff hprod hQ hpre hγ).trans
    key.symm⟩

/-- **A certificate at order zero certifies nothing.** At a priced law `Q` on a skeleton,
preconditioned at `s`, with an acyclic reach from `s`: the discovery exponent from `s` is `0`, and
at some margin `x > 1` the weights `x·Q^0` have a nonnegative real supersolution. -/
theorem escort_certificate_order_zero (G : Skeleton V)
    (Q : G.ProdFun) (hQ : Skeleton.IsDrawnRows G Q) (s : V)
    (hpre : G.IsPreconditioned s) (hacyc : Condensation.IsAcyclicBelow G s) :
    G.discoveryExponent Q s = 0 ∧
    ∃ x : ℝ, 1 < x ∧ ∃ b : V → ℝ, (∀ S, 0 ≤ b S) ∧
      ∀ R, DerivationLaw.weightedTreeOp G (fun T p => x * Q T p ^ (0 : ℝ)) b R ≤ b R := by
  have hQnn : ∀ R (p : G.Production R), 0 ≤ Q R p := fun R p =>
    (Skeleton.isPositiveLaw_of_isDrawnRows hQ R p).le
  have hcomp : ∀ S, Condensation.IsAcyclicComponent G S := fun S =>
    hacyc S ((Condensation.mem_downClosure G s S).2 ((G.reach_iff_eq_or_reach).1 (hpre S)))
  have hconst : ∀ z : ℝ≥0∞, z ≠ ⊤ → ∀ R, TreeSystem.treeTotal (G := G) (fun _ _ => z) R ≠ ⊤ := by
    intro z hz R
    have : Finite (G.Derivation R) :=
      DerivationCount.finite_derivation_of_forall_reach_isAcyclicComponent fun S _ => hcomp S
    have := Fintype.ofFinite (G.Derivation R)
    rw [TreeSystem.treeTotal, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun τ _ => by
      rw [ScoreTransform.derivFactor_const]
      exact ENNReal.pow_ne_top hz
  have h0 : G.poweredSum Q 0 s ≠ ⊤ := by
    rw [TreeSystem.poweredSum_eq_treeTotal Q hQnn 0 s]
    simpa only [ENNReal.rpow_zero] using hconst 1 ENNReal.one_ne_top s
  have hexp : G.discoveryExponent Q s = 0 := by
    rw [discoveryExponent_eq]
    exact IsLeast.csInf_eq ⟨⟨le_rfl, h0⟩, fun β hβ => hβ.1⟩
  obtain ⟨b, hb, hTb⟩ := (TreeSystem.forall_treeTotal_ne_top_iff (G := G)
    (fun _ _ => ENNReal.ofReal 2) (fun _ _ => ENNReal.ofReal_ne_top)).1
    (hconst _ ENNReal.ofReal_ne_top)
  refine ⟨hexp, 2, one_lt_two, b, hb, fun R => ?_⟩
  have h : (fun T (p : G.Production T) => (2 : ℝ) * Q T p ^ (0 : ℝ)) =
      fun _ _ => (ENNReal.ofReal 2).toReal := by
    funext T p
    rw [Real.rpow_zero, mul_one, ENNReal.toReal_ofReal zero_le_two]
  rw [h]
  exact hTb R

/-- Let `H` be preconditioned at `r` with drawn rows `Q`, and let `θ` be above the
discovery exponent of `Q` at `r`, or `θ ≥ 0` with finitely many derivations from `r`. Then
the powered sum of order `θ` at `r` is finite, and at every positive charge the escort rows of
order `θ` are the chart at exactly one share vector. -/
theorem poweredSum_ne_top_and_lawShares_escortRows_of_lt_or_finite {W : Type*}
    [Fintype W] [DecidableEq W] {H : Skeleton W} {Q : H.ProdFun} {r : W}
    (hpre : H.IsPreconditioned r) (hQ : H.IsDrawnRows Q) {θ : ℝ}
    (hθ : H.discoveryExponent Q r < θ ∨ (Finite (H.Derivation r) ∧ 0 ≤ θ)) :
    H.poweredSum Q θ r ≠ ⊤ ∧
      ∀ γ' : H.ProdFun, H.IsPositiveCharge γ' →
        let X := H.escortRows Q θ
        H.IsShareVector (H.lawShares γ' X) ∧
          H.chart γ' (H.lawShares γ' X) = X ∧
          ∀ m' : H.ProdFun, H.IsShareVector m' → H.chart γ' m' = X → m' = H.lawShares γ' X := by
  have hprod : H.Productive := ImportedLaw.productive_of_importable (γ := H.unitCharge)
    (fun _ _ => one_pos) (isProperLaw_of_isDrawnRows hQ) (isPositiveLaw_of_isDrawnRows hQ)
    (isSubcriticalLaw_of_isDrawnRows hQ)
  have hcase : H.discoveryExponent Q r < θ ∨ (θ = 0 ∧ Condensation.IsAcyclicBelow H r) := by
    rcases hθ with h | ⟨hfin, hθ0⟩
    · exact Or.inl h
    · have hacyc := (Condensation.isAcyclicBelow_iff_forall_isAcyclicComponent _ _).2
        ((DerivationCount.finite_derivation_iff_acyclicBelow
          ((absorbing_iff_productive _).2 hprod) _).1 hfin)
      rcases eq_or_lt_of_le hθ0 with h0 | hpos
      · exact Or.inr ⟨h0.symm, hacyc⟩
      · refine Or.inl ?_
        rw [(escort_certificate_order_zero _ _ hQ _ hpre hacyc).1]
        exact hpos
  rcases hcase with h | ⟨rfl, hacyc⟩
  · exact ⟨poweredSum_ne_top_of_discoveryExponent_lt (isProperLaw_of_isDrawnRows hQ) h,
      fun γ' hγ' => lawShares_escortRows _ hprod hQ hpre h hγ'⟩
  · obtain ⟨x, hx, b, hb, hTb⟩ := (escort_certificate_order_zero _ _ hQ _ hpre hacyc).2
    have hc := escort_certificate _ hprod _ hQ r 0 le_rfl x hx _ (fun _ _ => le_rfl) b hb hTb
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc.1 _), hc.2.2.2.2.1⟩

end Skeleton


namespace EscortMarginWitness

open Skeleton ProbabilityTheory.Occupancy DiversityDivergence

/-- On the branching grammar `A → ⟨A⟩⟨A⟩ | a` the real tree operator at a table `c` and a value `Z`
is `c(stay)·Z² + c(exit)`. -/
theorem weightedTreeOp_doubleStayExitGraph (c : DiversityDivergence.doubleStayExitGraph.ProdFun)
    (Z : Fin 1 → ℝ) (R : Fin 1) :
    DerivationLaw.weightedTreeOp DiversityDivergence.doubleStayExitGraph c Z R =
      c R 0 * Z 0 ^ 2 + c R 1 := by
  have hR : R = 0 := Subsingleton.elim R 0
  subst hR
  simp [DerivationLaw.weightedTreeOp, Fin.sum_univ_two]

/-- **The margin cannot be dropped.** On the branching grammar `A → ⟨A⟩⟨A⟩ | a` at the law
`P = ((2 − √3)/4, (2 + √3)/4)`: `P` is a priced law, the discovery exponent is `1/2`, the powered
sum of order `1/2` is finite, and the weights `P^{1/2}` have a nonnegative real supersolution at
margin one; yet the escort of order `1/2` is the critical law `(1/2, 1/2)`, which is not
subcritical and is the pricing output of no share vector at any positive charge. -/
theorem escort_margin_witness :
    Skeleton.IsDrawnRows DiversityDivergence.doubleStayExitGraph
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) ∧
    DiversityDivergence.doubleStayExitGraph.discoveryExponent
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) 0 = 1 / 2 ∧
    DiversityDivergence.doubleStayExitGraph.poweredSum
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4)
        (1 / 2) 0 ≠ ⊤ ∧
    (∃ b : Fin 1 → ℝ, (∀ S, 0 ≤ b S) ∧ ∀ R,
      DerivationLaw.weightedTreeOp DiversityDivergence.doubleStayExitGraph
        (fun _ p => (if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) ^ (1 / 2 : ℝ))
        b R ≤ b R) ∧
    escortRows DiversityDivergence.doubleStayExitGraph
        (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2) =
      (fun _ _ => 1 / 2) ∧
    ¬ DiversityDivergence.doubleStayExitGraph.IsSubcriticalLaw
        (escortRows DiversityDivergence.doubleStayExitGraph
          (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2)) ∧
    ∀ γ m : DiversityDivergence.doubleStayExitGraph.ProdFun,
      DiversityDivergence.doubleStayExitGraph.IsPositiveCharge γ →
      DiversityDivergence.doubleStayExitGraph.IsShareVector m →
      DiversityDivergence.doubleStayExitGraph.chart γ m ≠
        escortRows DiversityDivergence.doubleStayExitGraph
          (fun _ p => if p = 0 then (2 - Real.sqrt 3) / 4 else (2 + Real.sqrt 3) / 4) (1 / 2) := by
  set a : ℝ := (2 - Real.sqrt 3) / 4 with ha
  set c : ℝ := (2 + Real.sqrt 3) / 4 with hc
  set P : doubleStayExitGraph.ProdFun := fun _ p => if p = 0 then a else c with hP
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3lt : Real.sqrt 3 < 2 := by nlinarith [Real.sqrt_nonneg 3]
  have ha0 : 0 < a := by rw [ha]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith [Real.sqrt_nonneg 3]
  have hac : a * c = 1 / 16 := by rw [ha, hc]; nlinarith
  have hP0 : ∀ R, P R 0 = a := fun R => rfl
  have hP1 : ∀ R, P R 1 = c := fun R => rfl
  have hPnn : ∀ R (p : doubleStayExitGraph.Production R), 0 ≤ P R p := fun R p => by
    fin_cases p
    · exact ha0.le
    · exact hc0.le
  have hPpos : doubleStayExitGraph.IsPositiveLaw P := fun R p => by
    fin_cases p
    · exact ha0
    · exact hc0
  have hPprop : doubleStayExitGraph.IsProperLaw P := ⟨hPnn, fun R => by
    rw [Fin.sum_univ_two, hP0, hP1, ha, hc]; ring⟩
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hPsub : doubleStayExitGraph.IsSubcriticalLaw P := by
    have hM : doubleStayExitGraph.meanMatrix P 0 0 = 2 * a := by
      rw [meanMatrix_apply, Fin.sum_univ_two]
      simp [hP]
      ring
    unfold IsSubcriticalLaw
    rw [Matrix.spectralRadius_fin_one fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hM]; linarith, hM, ENNReal.ofReal_lt_one]
    rw [ha]; linarith
  have hQd : Skeleton.IsDrawnRows doubleStayExitGraph P := isDrawnRows_of_laws hPprop hPpos hPsub
  have hfix : ∀ β : ℝ, 0 ≤ β → doubleStayExitGraph.poweredSum P β 0 ≠ ⊤ →
      a ^ β * (doubleStayExitGraph.poweredSum P β 0).toReal ^ 2 + c ^ β =
        (doubleStayExitGraph.poweredSum P β 0).toReal := by
    intro β hβ hfin
    have h := weightedTreeOp_rpow_toReal_poweredSum hPnn hβ
      (fun S => by rw [Subsingleton.elim S 0]; exact hfin) 0
    rw [weightedTreeOp_doubleStayExitGraph] at h
    simpa only [hP0, hP1] using h
  have h16 : ((1 : ℝ) / 16) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [← Real.sqrt_eq_rpow, show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlow : ∀ β : ℝ, 0 ≤ β → doubleStayExitGraph.poweredSum P β 0 ≠ ⊤ → 1 / 2 ≤ β := by
    intro β hβ hfin
    have hY := hfix β hβ hfin
    set Y := (doubleStayExitGraph.poweredSum P β 0).toReal
    have hapos : 0 < a ^ β := Real.rpow_pos_of_pos ha0 β
    have hdisc : 4 * (a ^ β * c ^ β) ≤ 1 := by
      nlinarith [sq_nonneg (2 * a ^ β * Y - 1)]
    rw [← Real.mul_rpow ha0.le hc0.le, hac] at hdisc
    have h' : ((1 : ℝ) / 16) ^ β ≤ ((1 : ℝ) / 16) ^ (1 / 2 : ℝ) := by rw [h16]; linarith
    exact (Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)).1 h'
  set s0 : ℝ := a ^ (1 / 2 : ℝ) with hs0def
  set t0 : ℝ := c ^ (1 / 2 : ℝ) with ht0def
  have hs0 : 0 < s0 := Real.rpow_pos_of_pos ha0 _
  have hst : s0 * t0 = 1 / 4 := by rw [hs0def, ht0def, ← Real.mul_rpow ha0.le hc0.le, hac, h16]
  set b0 : ℝ := 1 / (2 * s0) with hb0def
  have hb0 : 0 ≤ b0 := by positivity
  have hTb0 : ∀ R, DerivationLaw.weightedTreeOp doubleStayExitGraph
      (fun T p => P T p ^ (1 / 2 : ℝ)) (fun _ => b0) R ≤ b0 := by
    intro R
    rw [weightedTreeOp_doubleStayExitGraph]
    simp only [hP0, hP1]
    rw [← hs0def, ← ht0def]
    have ht0 : t0 = 1 / (4 * s0) := by field_simp; linarith
    rw [ht0, hb0def]
    field_simp
    norm_num
  have hfinh : doubleStayExitGraph.poweredSum P (1 / 2) 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (poweredSum_le_ofReal_of_le_postfixed hPnn
      (by norm_num) (fun _ _ => le_rfl) (fun _ => hb0) hTb0 0)
  have hexp : doubleStayExitGraph.discoveryExponent P 0 = 1 / 2 := by
    rw [discoveryExponent_eq]
    exact IsLeast.csInf_eq ⟨⟨by norm_num, hfinh⟩, fun β hβ => hlow β hβ.1 hβ.2⟩
  have hY := hfix (1 / 2) (by norm_num) hfinh
  set Y := (doubleStayExitGraph.poweredSum P (1 / 2) 0).toReal with hYdef
  have hsq : (2 * s0 * Y - 1) ^ 2 = 0 := by linear_combination (4 * s0) * hY - 4 * hst
  have hY1 : 2 * s0 * Y = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    linarith
  have hesc : escortRows doubleStayExitGraph P (1 / 2) = fun _ _ => 1 / 2 := by
    funext R p
    fin_cases R
    have hYne : Y ≠ 0 := by rintro h; rw [h, mul_zero] at hY1; exact zero_ne_one hY1
    fin_cases p
    · rw [escortRows_apply, Fin.prod_univ_one]
      change s0 * Y ^ 2 / Y = 1 / 2
      rw [div_eq_iff hYne]
      linear_combination (Y / 2) * hY1
    · rw [escortRows_apply, Fin.prod_univ_one]
      change t0 * Y ^ 0 / Y = 1 / 2
      rw [div_eq_iff hYne]
      linear_combination (2 * Y) * hst - t0 * hY1
  have hW := NamedLaw.doubleStayExitGraph_witness
  have hnot : ¬ doubleStayExitGraph.IsSubcriticalLaw
      (escortRows doubleStayExitGraph P (1 / 2)) := by
    rw [hesc]
    have h := hW.2.2.2.2.2.1
    rwa [hW.2.1] at h
  exact ⟨hQd, hexp, hfinh, ⟨fun _ => b0, fun _ => hb0, hTb0⟩, hesc, hnot,
    fun γ m hγ hm h => hnot (h ▸ (ChargedChartBijection.chart_mem
      doubleStayExitGraph_productive hγ hm).2.2)⟩

end EscortMarginWitness

end PricedGrammars
