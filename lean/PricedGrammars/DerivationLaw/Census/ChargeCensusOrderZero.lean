/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.ChargedCensus
public import PricedGrammars.DerivationLaw.Census.SizeTilt
import Mathlib.Algebra.Order.Star.Real

/-!
# The charge census at order zero, the cheapest derivations, and the maximum-entropy rows

A charge `γ` on the productions gives every complete derivation `τ` from a rule `R` the
accumulated charge `Γ_γ(τ) = Σ_{u ∈ τ} γ(p_u)` (the path total `Derivation.pathStat γ`).
This file names the objects that read the charge alone, and no law:

* the **charge census** `Z^γ_θ(R) = Σ_{τ ∈ Der(R)} e^{−θ Γ_γ(τ)}` in `[0, ∞]`, for every real
  `θ` — the charged powered sum at order zero, which does not read its rows;
* its **abscissa of convergence** `θ_γ = inf {θ : Z^γ_θ(s) < ∞}` (the identifier
  `chargeCensusWall` keeps the image of a wall), the charge-graded pressure at order zero;
* the **least accumulated charge** `Γ_min(R) = inf_{τ ∈ Der(R)} Γ_γ(τ)`;
* the **cheapest productions**: `p` at `R` is cheapest when
  `Γ_min(R) = γ(p) + Σ_S c_p(S)·Γ_min(S)`, and the **mask of the cheapest derivations** keeps
  the cheapest productions of every rule;
* the **maximum-entropy rows** at `θ`, `Q_θ(p|R) = e^{−θγ(p)}·Π_S Z^γ_θ(S)^{c_p(S)} / Z^γ_θ(R)`:
  the rows of the named law of the weights `e^{−θγ}`.

## Main definitions

* `Skeleton.chargeCensus` — `Z^γ_θ(R)`.
* `Skeleton.chargeCensusWall` — `θ_γ`, in `EReal`.
* `Skeleton.minDerivationCharge` — `Γ_min(R)`, in `ℝ`.
* `Skeleton.IsCheapestProduction` — the cheapest-production predicate.
* `Skeleton.cheapestMask` — the mask keeping the cheapest productions of every rule.
* `Skeleton.maxEntropyRows` — the rows `Q_θ(p|R)`.

## Main results

* `Skeleton.chargeCensus_eq_chargedPoweredSum` — the charge census is the charged
  powered sum at order zero, at every rows `Q`.
* `Skeleton.chargeCensusWall_eq_chargeGradedPressure` — the abscissa is the charge-graded pressure
  at order zero, at every rows `Q`.
* `Skeleton.antitone_chargeCensus` — at a nonnegative function `γ` in place of the charge the
  charge census is nonincreasing in `θ`.
* `Skeleton.minDerivationCharge_le` — at a nonnegative function `γ` in place of the charge the
  least accumulated charge is at most the charge of every derivation.
* `Skeleton.mem_cheapestMask` — the mask keeps exactly the cheapest productions.
* `Skeleton.prob_expCharge` — the product of the weights `e^{−θγ}` along a derivation is
  `e^{−θ Γ_γ(τ)}`.
* `Skeleton.sizeTransform_expCharge` — the weighted series of the weights `e^{−θγ}` is the
  charge census.
* `Skeleton.prob_maxEntropyRows` — where the charge census is finite and nonzero at every
  rule, the rows give a derivation from `R` the likelihood `e^{−θ Γ_γ(τ)}/Z^γ_θ(R)`.
* `Skeleton.summable_of_chargeCensus_ne_top`, `Skeleton.chargeCensus_ne_top_of_summable`
  — the census is finite exactly when the family `e^{−θ Γ_γ(τ)}` is summable in `ℝ`.
* `Skeleton.chargeCensus_ne_zero` — on a productive grammar the census is nonzero at every
  rule.
* `Skeleton.chargeCensusWall_le_of_ne_top`, `Skeleton.exists_lt_chargeCensus_ne_top`,
  `Skeleton.chargeCensusWall_lt_iff` — a finite census at `θ` puts the abscissa at most `θ`, and
  the abscissa lies strictly below `θ` exactly when some `θ₀ < θ` has a finite census.
* `Skeleton.chargeCensusWall_eq_bot_of_finite` — finitely many derivations from `s`: the
  abscissa is `⊥`.
* `Skeleton.chargeCensus_eq_top_of_nonpos` — at a nonnegative function `γ` in place of the charge
  and `θ ≤ 0`, the census from a rule with infinitely many derivations is infinite.

## Modeling decisions

* **No law is read or edited.** The charge census, its abscissa, the least charge, the cheapest
  productions and the mask read the charge `γ` and the skeleton only. The maximum-entropy rows are
  computed from the weights `e^{−θγ(p)}` (weights in the weighted-grammar sense, multiplying along
  a derivation) by the `namedRows`; they are a law named by a property of the charge,
  not an edit of any law, and their share vector at a charge is the one the chart reads off them.
* **The charge census is the sum over derivations**, `ℝ≥0∞`-valued, like the `chargedPoweredSum`; it
  is defined directly (no rows argument) and proved equal to the charged
  powered sum at order zero for every rows. That it solves the production-level system is not
  proved here.
* **The abscissa is `EReal`-valued**: the infimum of the real `θ` with a finite census from `s`.
  VALUE `⊥` when every real `θ` gives a finite census (for instance on finitely many derivations),
  `⊤` when none does.
* **The least accumulated charge** is the real infimum `⨅ τ, Γ_γ(τ)` over the derivations from
  `R`. At a nonnegative function `γ` in place of the charge it is the true infimum; JUNK VALUE `0`
  when `R` has no derivation (never on a productive grammar) or when the accumulated charges are
  unbounded below. That the infimum is attained at a positive charge is not proved here.
* **The cheapest-production predicate** is the equation `Γ_min(R) = γ(p) + Σ_S c_p(S)·Γ_min(S)`
  in `ℝ`, with the multiplicities `c_p(S) = G.mult R p S` cast to `ℝ`. The mask is the `Finset` of
  the cheapest productions of each rule (classical decidability), the form masks take in this
  library.
* **The maximum-entropy rows** are defined at every real `θ`. Their name is earned elsewhere: at an
  admissible grammar and `θ` above the abscissa, their law has the greatest entropy among the laws
  on the derivations from the start with the same expected charge
  (`Skeleton.maxEntropy_existsUnique`, in `ChargeMaxEntropy`). They inherit the JUNK
  VALUE of `namedRows` (`0` at a rule whose census is infinite); `maxEntropyRows_eq` unfolds
  them.

## Scope

Objects, their unfolding, the identities with the charged powered sum and charge-graded
pressure at order zero, the antitonicity of the census in `θ`, the upper bound on the least
accumulated charge, the membership of the mask, and the reading of the maximum-entropy rows and
their derivation likelihood through the census; the finiteness of the census read as summability,
its nonvanishing on a productive grammar, its infiniteness at `θ ≤ 0` on infinitely many
derivations at a nonnegative function `γ` in place of the charge, and the elementary reading of the
abscissa (a finite census at `θ` bounds it by `θ`, with a margin below `θ` exactly when it lies
below; `⊥` on finitely many derivations). Nothing here proves that the census is the least
solution of its system, that the
abscissa is a real number, its sign or when it vanishes on infinitely many derivations, that the
least accumulated charge is attained or satisfies its recursion, that every rule has a
cheapest production, that the maximum-entropy rows are proper, positive or subcritical, that
their law has greatest entropy at its expected charge, or anything about their expected charge;
at an admissible grammar above the abscissa those are proved in `ChargeMaxEntropy`
(`Skeleton.isProperLaw_maxEntropyRows`, `Skeleton.isSubcriticalLaw_maxEntropyRows`,
`Skeleton.maxEntropy_existsUnique`).

## Tags

charge census, partition function, abscissa of convergence, cheapest derivation, mask, maximum
entropy
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace Skeleton

variable {V : Type*} [Fintype V] (G : Skeleton V)

/-! ### The charge census and its abscissa -/

/-- **The charge census** at a charge `γ` and a real `θ`, from a rule `R`:
`Z^γ_θ(R) = Σ_{τ} e^{−θ Γ_γ(τ)}` over all derivations from `R`, in `[0, ∞]`, with
`Γ_γ(τ) = τ.pathStat γ` the accumulated charge. It reads no law. -/
noncomputable def chargeCensus (γ : G.ProdFun) (θ : ℝ) (R : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation R, ENNReal.ofReal (Real.exp (-(θ * τ.pathStat γ)))

/-- Unfolding the charge census. -/
lemma chargeCensus_eq (γ : G.ProdFun) (θ : ℝ) (R : V) :
    G.chargeCensus γ θ R
      = ∑' τ : G.Derivation R, ENNReal.ofReal (Real.exp (-(θ * τ.pathStat γ))) := rfl

/-- **The charge census is the charged powered sum at order zero**, at every rows `Q`: the order
zero erases the law. -/
theorem chargeCensus_eq_chargedPoweredSum (Q γ : G.ProdFun) (θ : ℝ) (R : V) :
    G.chargeCensus γ θ R = G.chargedPoweredSum Q γ 0 θ R := by
  simp [chargeCensus_eq, chargedPoweredSum_eq]

/-- **The abscissa of convergence of the charge census** `θ_γ = inf {θ ∈ ℝ : Z^γ_θ(s) < ∞}` in
`EReal`. VALUE `⊥` when every real `θ` gives a finite census, `⊤` when none does. -/
noncomputable def chargeCensusWall (γ : G.ProdFun) (s : V) : EReal :=
  sInf ((fun θ : ℝ => (θ : EReal)) '' {θ : ℝ | G.chargeCensus γ θ s ≠ ⊤})

/-- Unfolding the abscissa. -/
lemma chargeCensusWall_eq (γ : G.ProdFun) (s : V) :
    G.chargeCensusWall γ s
      = sInf ((fun θ : ℝ => (θ : EReal)) '' {θ : ℝ | G.chargeCensus γ θ s ≠ ⊤}) := rfl

/-- **The abscissa is the charge-graded pressure at order zero**, at every rows `Q`. -/
theorem chargeCensusWall_eq_chargeGradedPressure (Q γ : G.ProdFun) (s : V) :
    G.chargeCensusWall γ s = G.chargeGradedPressure Q γ s 0 := by
  simp only [chargeCensusWall_eq, chargeGradedPressure_eq, chargeCensus_eq_chargedPoweredSum G Q]

/-- **The charge census is nonincreasing in `θ`** at a nonnegative function in place of the
charge. -/
theorem antitone_chargeCensus {γ : G.ProdFun} (hγ : ∀ (T : V) (q : G.Production T), 0 ≤ γ T q)
    (R : V) : Antitone fun θ => G.chargeCensus γ θ R := by
  intro θ θ' h
  simp only [chargeCensus_eq_chargedPoweredSum G 0]
  exact antitone_chargedPoweredSum hγ 0 0 R h

/-! ### The cheapest derivations -/

/-- **The least accumulated charge** `Γ_min(R) = inf_τ Γ_γ(τ)` over the derivations from `R`, in
`ℝ`. JUNK VALUE `0` when `R` has no derivation or the accumulated charges are unbounded below. -/
noncomputable def minDerivationCharge (γ : G.ProdFun) (R : V) : ℝ :=
  ⨅ τ : G.Derivation R, τ.pathStat γ

/-- Unfolding the least accumulated charge. -/
lemma minDerivationCharge_eq (γ : G.ProdFun) (R : V) :
    G.minDerivationCharge γ R = ⨅ τ : G.Derivation R, τ.pathStat γ := rfl

/-- At a nonnegative function in place of the charge the least accumulated charge is at most the
accumulated charge of every derivation. -/
lemma minDerivationCharge_le {γ : G.ProdFun} (hγ : ∀ (T : V) (q : G.Production T), 0 ≤ γ T q)
    {R : V} (τ : G.Derivation R) : G.minDerivationCharge γ R ≤ τ.pathStat γ :=
  ciInf_le ⟨0, by rintro _ ⟨σ, rfl⟩; exact ChargeStatistic.pathStat_nonneg hγ σ⟩ τ

/-- **A cheapest production** `p` of `R` at a charge `γ`: the least accumulated charge from `R` is
`γ(p)` plus the least accumulated charges of the references of `p`, with multiplicity,
`Γ_min(R) = γ(p) + Σ_S c_p(S)·Γ_min(S)`. -/
def IsCheapestProduction (γ : G.ProdFun) (R : V) (p : G.Production R) : Prop :=
  G.minDerivationCharge γ R = γ R p + ∑ S, (G.mult R p S : ℝ) * G.minDerivationCharge γ S

open scoped Classical in
/-- **The mask of the cheapest derivations** at a charge `γ`: at every rule it keeps the cheapest
productions. -/
noncomputable def cheapestMask (γ : G.ProdFun) : (R : V) → Finset (G.Production R) :=
  fun R => Finset.univ.filter fun p => G.IsCheapestProduction γ R p

/-- The mask of the cheapest derivations keeps exactly the cheapest productions. -/
@[simp]
lemma mem_cheapestMask (γ : G.ProdFun) {R : V} (p : G.Production R) :
    p ∈ G.cheapestMask γ R ↔ G.IsCheapestProduction γ R p := by
  classical
  simp [cheapestMask]

/-! ### The maximum-entropy rows -/

/-- **The product of the weights `e^{−θγ}` along a derivation** is `e^{−θ Γ_γ(τ)}`. -/
theorem prob_expCharge (γ : G.ProdFun) (θ : ℝ) {R : V} (τ : G.Derivation R) :
    τ.prob (fun T q => Real.exp (-(θ * γ T q))) = Real.exp (-(θ * τ.pathStat γ)) := by
  rw [Derivation.prob_eq, Derivation.pathStat_eq]
  induction τ.uses using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, ← Real.exp_add]
    ring_nf

/-- **The weighted series of the weights `e^{−θγ}` is the charge census.** -/
theorem sizeTransform_expCharge (γ : G.ProdFun) (θ : ℝ) (R : V) :
    BranchingGap.sizeTransform G (fun T q => Real.exp (-(θ * γ T q))) 1 R
      = G.chargeCensus γ θ R := by
  rw [BranchingGap.sizeTransform_one, chargeCensus_eq]
  simp only [prob_expCharge]

/-- **The maximum-entropy rows** at a charge `γ` and a real `θ`:
`Q_θ(p|R) = e^{−θγ(p)}·Π_S Z^γ_θ(S)^{c_p(S)} / Z^γ_θ(R)`, the rows of the named law of the weights
`e^{−θγ}`. They are the rows of the law of greatest entropy at its expected charge at an admissible
grammar when `θ` lies above the abscissa (not proved here). JUNK VALUE `0` at a rule whose census is
infinite. -/
noncomputable def maxEntropyRows (γ : G.ProdFun) (θ : ℝ) : G.ProdFun :=
  G.namedRows fun T q => Real.exp (-(θ * γ T q))

/-- Unfolding the maximum-entropy rows. -/
lemma maxEntropyRows_eq (γ : G.ProdFun) (θ : ℝ) :
    G.maxEntropyRows γ θ = G.namedRows fun T q => Real.exp (-(θ * γ T q)) := rfl

/-- **The derivation likelihood of the maximum-entropy rows** is `e^{−θ Γ_γ(τ)}/Z^γ_θ(R)`, where
the charge census is finite and nonzero at every rule. -/
theorem prob_maxEntropyRows {γ : G.ProdFun} {θ : ℝ} (hfin : ∀ S, G.chargeCensus γ θ S ≠ ⊤)
    (hne : ∀ S, G.chargeCensus γ θ S ≠ 0) {R : V} (τ : G.Derivation R) :
    τ.prob (G.maxEntropyRows γ θ)
      = Real.exp (-(θ * τ.pathStat γ)) / (G.chargeCensus γ θ R).toReal := by
  have hfin' : ∀ S, BranchingGap.sizeTransform G (fun T q => Real.exp (-(θ * γ T q))) 1 S ≠ ⊤ :=
    fun S => (sizeTransform_expCharge G γ θ S).symm ▸ hfin S
  have hne' : ∀ S, BranchingGap.sizeTransform G (fun T q => Real.exp (-(θ * γ T q))) 1 S ≠ 0 :=
    fun S => (sizeTransform_expCharge G γ θ S).symm ▸ hne S
  rw [maxEntropyRows_eq, prob_namedRows hfin' hne', prob_expCharge, sizeTransform_expCharge]

end Skeleton

namespace Skeleton

open Filter PricedGrammars.DerivationLaw
open scoped Topology

section

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- A finite census is a summable exponential family. -/
theorem summable_of_chargeCensus_ne_top {γ : G.ProdFun} {θ : ℝ} {R : V}
    (h : G.chargeCensus γ θ R ≠ ⊤) :
    Summable fun τ : G.Derivation R => Real.exp (-(θ * τ.pathStat γ)) := by
  have := ENNReal.summable_toReal h
  exact this.congr fun τ => ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- A summable exponential family is a finite census. -/
theorem chargeCensus_ne_top_of_summable {γ : G.ProdFun} {θ : ℝ} {R : V}
    (h : Summable fun τ : G.Derivation R => Real.exp (-(θ * τ.pathStat γ))) :
    G.chargeCensus γ θ R ≠ ⊤ := by
  rw [chargeCensus_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) h]
  exact ENNReal.ofReal_ne_top

end

/-- On a productive grammar the census is nonzero at every rule. -/
theorem chargeCensus_ne_zero {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V}
    (hG : G.Productive) (γ : G.ProdFun) (θ : ℝ) (R : V) : G.chargeCensus γ θ R ≠ (0 : ENNReal) := by
  obtain ⟨τ⟩ := G.nonempty_derivation_of_isProductive (hG R)
  rw [chargeCensus_eq]
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _))
    (ENNReal.le_tsum (f := fun τ : G.Derivation R => ENNReal.ofReal
      (Real.exp (-(θ * τ.pathStat γ)))) τ)).ne'

/-- **A finite census at `θ` bounds the abscissa: it is at most `θ`.** -/
theorem chargeCensusWall_le_of_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} {s : V} {θ : ℝ}
    (h : G.chargeCensus γ θ s ≠ ⊤) : G.chargeCensusWall γ s ≤ (↑θ : EReal) :=
  sInf_le ⟨θ, h, rfl⟩

/-- **Above the abscissa there is a margin**: some `θ₀ < θ` has a finite census from `s`. -/
theorem exists_lt_chargeCensus_ne_top {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} {s : V} {θ : ℝ}
    (h : G.chargeCensusWall γ s < (↑θ : EReal)) : ∃ θ₀ < θ, G.chargeCensus γ θ₀ s ≠ ⊤ := by
  rw [chargeCensusWall_eq] at h
  obtain ⟨b, ⟨θ₀, hθ₀, rfl⟩, hlt⟩ := sInf_lt_iff.1 h
  exact ⟨θ₀, EReal.coe_lt_coe_iff.1 hlt, hθ₀⟩

/-- The abscissa lies strictly below `θ` exactly when some `θ₀ < θ` has a finite census from `s`. -/
theorem chargeCensusWall_lt_iff {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun} {s : V} {θ : ℝ} :
    G.chargeCensusWall γ s < (↑θ : EReal) ↔ ∃ θ₀ < θ, G.chargeCensus γ θ₀ s ≠ ⊤ :=
  ⟨exists_lt_chargeCensus_ne_top, fun ⟨_, hlt, h⟩ =>
    (chargeCensusWall_le_of_ne_top h).trans_lt (EReal.coe_lt_coe_iff.2 hlt)⟩

/-- **Finitely many derivations: the abscissa is `⊥`**, every real `θ` giving a finite census. -/
theorem chargeCensusWall_eq_bot_of_finite {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} (γ : G.ProdFun) {s : V}
    (hfin : Finite (G.Derivation s)) : G.chargeCensusWall γ s = ⊥ := by
  have := Fintype.ofFinite (G.Derivation s)
  have hne : ∀ θ : ℝ, G.chargeCensus γ θ s ≠ ⊤ := fun θ => by
    rw [chargeCensus_eq, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
  exact (chargeCensusWall_le_of_ne_top (hne (y - 1))).trans_lt
    (EReal.coe_lt_coe_iff.2 (by linarith))

/-- At a nonnegative function in place of the charge and `θ ≤ 0`, the census from a rule with
infinitely many derivations is infinite. -/
theorem chargeCensus_eq_top_of_nonpos {V : Type*} [Fintype V]
    {G : PricedGrammars.Skeleton V} {γ : G.ProdFun}
    (hγ : ∀ (R : V) (p : G.Production R), (0 : ℝ) ≤ γ R p) {s : V} (hinf : Infinite (G.Derivation
        s))
    {θ : ℝ} (hθ : θ ≤ (0 : ℝ)) : G.chargeCensus γ θ s = ⊤ := by
  rw [chargeCensus_eq]
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : G.Derivation s, (1 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun τ => by
        rw [← ENNReal.ofReal_one]
        have := ChargeStatistic.pathStat_nonneg hγ τ
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))

end Skeleton

end PricedGrammars
