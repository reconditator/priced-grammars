/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Pricing.NamedLawDoor
public import PricedGrammars.Pricing.ShareSoftmax
import PricedGrammars.Classical.Convex.LogSumExpConvex
import PricedGrammars.DerivationLaw.BranchingProcess.TreeTotalInstancesBase

/-!
# The natural domain of a grammar in log-weights

A *log-weight table* `θ` is a real value at every production; its weight table is `ω = e^θ`, a
strictly positive weight table, and every strictly positive weight table arises so, from
`θ = log ω`. A derivation `τ` scores `⟨θ, N(τ)⟩ = Σ_{u ∈ τ} θ(p_u)`, `N(τ)` its production-count
vector, so its weight is `e^{⟨θ, N(τ)⟩}`, and the *tree total* from a rule `s` is
`Z_s(θ) = Σ_{τ ∈ Der(s)} e^{⟨θ, N(τ)⟩}` in `[0, ∞]`, the tree total of `e^θ`. The *natural domain*
`D_s = {θ | Z_s(θ) < ∞}` is convex and `log Z_s` is convex on it. A rule potential `c` shifts a
table by `θ(p) + c(R) − Σ_S c_p(S)·c(S)` at a production `p` of `R`, where `c_p(S)` is the number of
occurrences of `S` in `p`; along a derivation from `s` the shift telescopes to `c(s)`, so it
multiplies the tree total by `e^{c(s)}` and leaves the named law unchanged. The statements are made
on an arbitrary grammar (`Skeleton`) and start; the hypotheses of each are listed below.

## Main definitions

* `NaturalDomain.expTable` — the weight table `e^θ` of a log-weight table; its inverse on strictly
  positive tables is the shipped logits map `Skeleton.shareLogits` (`log` entry by entry).
* `NaturalDomain.treeTotal` — the tree total `Z_s(θ) = Σ_τ e^{⟨θ, N(τ)⟩}` in `[0, ∞]`.
* `NaturalDomain.natDomain` — the natural domain `D_s = {θ | Z_s(θ) < ∞}`.
* `NaturalDomain.logTreeTotal` — the log tree total `log Z_s(θ)`, read in `ℝ`.
* `NaturalDomain.potentialShift` — the action of a rule potential on a log-weight table.
* `NaturalDomain.DifferByPotential` — two log-weight tables differ by a rule potential.
* `NaturalDomain.logLinearLaw` — the law `τ ↦ e^{⟨θ, N(τ)⟩} / Z_s(θ)` on the derivations
  from `s`.

## Main results

* `NaturalDomain.prob_expTable` — the weight of a derivation under `e^θ` is
  `e^{⟨θ, N(τ)⟩}`, with `⟨θ, N(τ)⟩` the path statistic `Skeleton.Derivation.pathStat`.
* `NaturalDomain.treeTotal_eq_treeTotal_expTable` — the tree total at the log-weight table `θ` is
  the tree total `NamedLaw.treeTotal` of the weight table `e^θ`;
  `NaturalDomain.treeTotal_eq_treeTotal_shareLogits` reads the tree total of a strictly positive
  weight table at its log-weight table.
* `NaturalDomain.convex_natDomain` — the natural domain is convex.
* `NaturalDomain.convexOn_logTreeTotal` — the log tree total is convex on the natural domain.
* `NaturalDomain.setOf_treeTotal_exp_ne_top_eq_natDomain` — the tables at which the tree
  total of `e^θ` from `s` is finite are the natural domain.
* `NaturalDomain.treeTotal_exp_convex` — the convexity read directly on `NamedLaw.treeTotal` of
  `e^θ`: the finite set is convex, `ln Z_s` is convex on it, and along every line `θ₀ + t v` the
  parameters `t` with a finite value form a convex set.
* `NaturalDomain.pathStat_smul` — the score is homogeneous in the table:
  `⟨c·θ, N(τ)⟩ = c·⟨θ, N(τ)⟩` at every real `c`.
* `NaturalDomain.pathStat_potentialShift` — for a rule potential, the shifted score of every
  derivation from `R` is the score plus `c(R)`.
* `NaturalDomain.treeTotal_potentialShift` — a rule potential gives
  `Z_s(θ′) = e^{c(s)}·Z_s(θ)`; `NaturalDomain.potentialShift_mem_natDomain_iff` and
  `NaturalDomain.logTreeTotal_potentialShift` are its readings on the domain and the log.
* `NaturalDomain.logLinearLaw_eq_prob_namedRows` — on a grammar, where the
  tree total of `e^θ` is finite and nonzero at every rule, the law of `θ` is the
  derivation law of the named law `Skeleton.namedRows (expTable θ)`.
* `NaturalDomain.hasSum_logLinearLaw` — on the natural domain, with a derivation from `s`,
  the law sums to `1`.
* `NaturalDomain.DifferByPotential.logLinearLaw_eq`,
  `NaturalDomain.DifferByPotential.namedRows_eq` — two tables that differ by a rule
  potential name one law from every start, and one family of named rows.

## Modeling decisions

* **Coordinates.** A log-weight table is a value of `Skeleton.ProdFun`, the real functions on the
  productions; this is `ℝ^{productions}` with its pointwise vector-space structure, in which
  convexity is read. The weight table is `NaturalDomain.expTable θ`, a strictly positive value
  of the same type, and the bridge back is `Skeleton.shareLogits`.
* **Scores.** The score `⟨θ, N(τ)⟩` is `τ.pathStat θ`; it equals
  `Σ_q useCount q τ · θ(q)` by `Skeleton.pathStat_eq_sum_useCount`, the pairing of `θ` with the
  production-count vector `Skeleton.Derivation.useCount`.
* **The tree total** is the literal series in `[0, ∞]`; its value `⊤` marks divergence, and the
  domain is the set where it is finite. The log tree total reads it through `toReal`, so it is
  meaningful on the domain only (`Real.log 0 = 0` off it and on a rule with no derivation).
* **Laws, not moves.** The law of `θ` is the named law of the weight table `e^θ`, a destination
  read here; nothing in this module sets a row of a law or steps a table.

## Scope

* Convexity is stated for the domain and for `log Z_s` on it; strict convexity modulo the
  gauge is not proved.
* Only the "if" direction of the gauge is proved here: tables differing by a rule potential name one
  law. The converse (`NaturalDomain.differByPotential_of_logLinearLaw_eq`), the dimension of the
  quotient, the interior of the domain and its boundary are not treated here; a line through the
  domain is read only through the convexity of its finite part
  (`NaturalDomain.treeTotal_exp_convex`).
* `NaturalDomain.logLinearLaw_eq_prob_namedRows` needs a finite, nonzero
  tree total at every rule; finiteness at the start alone is not enough there.
* `NaturalDomain.logTreeTotal_potentialShift` needs the table in the domain and a derivation
  from the start.

## Tags

natural domain, log-weights, partition function, Hölder inequality, gauge, rule potential
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace PricedGrammars

namespace NaturalDomain

open Skeleton DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-! ### Log-weight tables and their weight tables -/

/-- The **weight table of a log-weight table** `θ`: the strictly positive weights
`ω(p) = e^{θ(p)}`. -/
noncomputable def expTable (θ : G.ProdFun) : G.ProdFun := fun R p => Real.exp (θ R p)

theorem expTable_apply (θ : G.ProdFun) (R : V) (p : G.Production R) :
    expTable θ R p = Real.exp (θ R p) := rfl

theorem expTable_pos (θ : G.ProdFun) (R : V) (p : G.Production R) : 0 < expTable θ R p :=
  Real.exp_pos _

@[simp]
theorem shareLogits_expTable (θ : G.ProdFun) : G.shareLogits (expTable θ) = θ := by
  funext R p
  exact Real.log_exp _

theorem expTable_shareLogits {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R p) :
    expTable (G.shareLogits ω) = ω := by
  funext R p
  exact Real.exp_log (hω R p)

/-- **The weight of a derivation is the exponential of its score**: under the weight table
`e^θ` a derivation weighs `e^{⟨θ, N(τ)⟩}`. -/
theorem prob_expTable (θ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.prob (expTable θ) = Real.exp (τ.pathStat θ) := by
  rw [Derivation.prob_eq_exp_pathStat (expTable_pos θ) τ]
  exact congrArg (fun f => Real.exp (τ.pathStat f)) (shareLogits_expTable θ)

/-- The score of a derivation is linear in the log-weight table. -/
theorem pathStat_smul_add_smul (θ θ' : G.ProdFun) (a b : ℝ) {R : V} (τ : G.Derivation R) :
    τ.pathStat (a • θ + b • θ') = a * τ.pathStat θ + b * τ.pathStat θ' := by
  simp only [pathStat_eq_sum_useCount, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### The tree total -/

/-- The **tree total** of a log-weight table `θ` from `s`:
`Z_s(θ) = Σ_{τ ∈ Der(s)} e^{⟨θ, N(τ)⟩}`, in `[0, ∞]`. -/
noncomputable def treeTotal (θ : G.ProdFun) (s : V) : ℝ≥0∞ :=
  ∑' τ : G.Derivation s, ENNReal.ofReal (Real.exp (τ.pathStat θ))

/-- **The tree total at `θ` is the tree total of the weight table** `e^θ`. -/
theorem treeTotal_eq_treeTotal_expTable (θ : G.ProdFun) (s : V) :
    treeTotal θ s = NamedLaw.treeTotal (expTable θ) s := by
  rw [NamedLaw.treeTotal,
    ← TreeSystem.tsum_ofReal_prob_eq_treeTotal _ (fun R p => (expTable_pos θ R p).le) s]
  simp only [treeTotal, prob_expTable]

/-- The tree total of a strictly positive weight table is the tree total at its
log-weight table. -/
theorem treeTotal_eq_treeTotal_shareLogits {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R
    p)
    (s : V) : NamedLaw.treeTotal ω s = treeTotal (G.shareLogits ω) s := by
  rw [treeTotal_eq_treeTotal_expTable, expTable_shareLogits hω]

theorem treeTotal_ne_top_iff_summable (θ : G.ProdFun) (s : V) :
    treeTotal θ s ≠ ⊤ ↔ Summable fun τ : G.Derivation s => Real.exp (τ.pathStat θ) := by
  refine ⟨fun h => ?_, fun h => h.tsum_ofReal_ne_top⟩
  exact (ENNReal.summable_toReal h).congr fun τ => ENNReal.toReal_ofReal (Real.exp_pos _).le

theorem toReal_treeTotal (θ : G.ProdFun) (s : V) :
    (treeTotal θ s).toReal = ∑' τ : G.Derivation s, Real.exp (τ.pathStat θ) := by
  rw [treeTotal, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun τ => ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- The tree total vanishes exactly when the rule has no derivation. -/
theorem treeTotal_eq_zero_iff (θ : G.ProdFun) (s : V) :
    treeTotal θ s = 0 ↔ IsEmpty (G.Derivation s) := by
  simp only [treeTotal, ENNReal.tsum_eq_zero, ENNReal.ofReal_eq_zero, not_le.2 (Real.exp_pos _),
    isEmpty_iff]

/-! ### The natural domain -/

/-- The **natural domain** from `s`: the log-weight tables whose tree total from `s` is
finite, `D_s = {θ | Z_s(θ) < ∞}`. -/
def natDomain (s : V) : Set G.ProdFun := {θ | treeTotal θ s ≠ ⊤}

/-- The **log tree total** `log Z_s(θ)`, read in `ℝ` (meaningful on the natural domain). JUNK
VALUES: `0` where `Z_s(θ)` is infinite, and `0` at a rule with no derivation (`Z_s(θ) = 0`). -/
noncomputable def logTreeTotal (θ : G.ProdFun) (s : V) : ℝ := Real.log (treeTotal θ s).toReal

theorem mem_natDomain {θ : G.ProdFun} {s : V} : θ ∈ natDomain s ↔ treeTotal θ s ≠ ⊤ := Iff.rfl

/-- A strictly positive weight table lies, in log coordinates, in the natural domain exactly
when its tree total from `s` is finite. -/
theorem shareLogits_mem_natDomain_iff {ω : G.ProdFun} (hω : ∀ R (p : G.Production R), 0 < ω R p)
    (s : V) : G.shareLogits ω ∈ natDomain s ↔ NamedLaw.treeTotal ω s ≠ ⊤ := by
  rw [mem_natDomain, treeTotal_eq_treeTotal_shareLogits hω]

theorem logTreeTotal_eq (θ : G.ProdFun) (s : V) :
    logTreeTotal θ s = Real.log (∑' τ : G.Derivation s, Real.exp (τ.pathStat θ)) := by
  rw [logTreeTotal, toReal_treeTotal]

/-- **Hölder on the tree total**: for `θ, θ'` in the natural domain and `a, b ≥ 0`,
`a + b = 1`, the series at `aθ + bθ'` converges and is at most `Z_s(θ)^a · Z_s(θ')^b`. -/
theorem summable_and_tsum_le_of_mem_natDomain {s : V} {θ θ' : G.ProdFun}
    (hθ : θ ∈ natDomain s) (hθ' : θ' ∈ natDomain s) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (Summable fun τ : G.Derivation s => Real.exp (τ.pathStat (a • θ + b • θ'))) ∧
      ∑' τ : G.Derivation s, Real.exp (τ.pathStat (a • θ + b • θ'))
        ≤ (∑' τ : G.Derivation s, Real.exp (τ.pathStat θ)) ^ a
          * (∑' τ : G.Derivation s, Real.exp (τ.pathStat θ')) ^ b := by
  simp only [pathStat_smul_add_smul]
  exact Real.summable_and_tsum_exp_add_mul_le ha hb hab
    ((treeTotal_ne_top_iff_summable θ s).1 hθ) ((treeTotal_ne_top_iff_summable θ' s).1 hθ')

/-- **The natural domain is convex.** -/
theorem convex_natDomain (s : V) : Convex ℝ (natDomain (G := G) s) := by
  intro θ hθ θ' hθ' a b ha hb hab
  exact (treeTotal_ne_top_iff_summable _ s).2
    (summable_and_tsum_le_of_mem_natDomain hθ hθ' ha hb hab).1

/-- **The log tree total is convex on the natural domain.** -/
theorem convexOn_logTreeTotal (s : V) :
    ConvexOn ℝ (natDomain (G := G) s) fun θ => logTreeTotal θ s := by
  refine ⟨convex_natDomain s, fun θ hθ θ' hθ' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, logTreeTotal_eq]
  obtain ⟨hsum, hle⟩ := summable_and_tsum_le_of_mem_natDomain hθ hθ' ha hb hab
  rcases isEmpty_or_nonempty (G.Derivation s) with he | hne
  · simp only [tsum_empty, Real.log_zero, mul_zero, add_zero, le_refl]
  obtain ⟨τ₀⟩ := hne
  have hpos : ∀ η : G.ProdFun, Summable (fun τ : G.Derivation s => Real.exp (τ.pathStat η)) →
      0 < ∑' τ : G.Derivation s, Real.exp (τ.pathStat η) := fun η h =>
    h.tsum_pos (fun _ => (Real.exp_pos _).le) τ₀ (Real.exp_pos _)
  have h1 := hpos θ ((treeTotal_ne_top_iff_summable θ s).1 hθ)
  have h2 := hpos θ' ((treeTotal_ne_top_iff_summable θ' s).1 hθ')
  calc Real.log (∑' τ : G.Derivation s, Real.exp (τ.pathStat (a • θ + b • θ')))
      ≤ Real.log ((∑' τ : G.Derivation s, Real.exp (τ.pathStat θ)) ^ a
          * (∑' τ : G.Derivation s, Real.exp (τ.pathStat θ')) ^ b) :=
        Real.log_le_log (hpos _ hsum) hle
    _ = _ := by
        rw [Real.log_mul (Real.rpow_pos_of_pos h1 a).ne' (Real.rpow_pos_of_pos h2 b).ne',
          Real.log_rpow h1, Real.log_rpow h2]

/-! ### The gauge of rule potentials -/

/-- The **action of a rule potential** `c` on a log-weight table:
`θ′(p) = θ(p) + c(R) − Σ_S c_p(S)·c(S)` at a production `p` of `R`, where `c_p(S)` is the number of
occurrences of `S` in `p`. -/
def potentialShift (c : V → ℝ) (θ : G.ProdFun) : G.ProdFun :=
  fun R p => θ R p + c R - ∑ S, (G.mult R p S : ℝ) * c S

/-- **Two log-weight tables differ by a rule potential**: `θ′ = θ + c(R) − Σ_S c_p(S)·c(S)` for some
potential `c`, at every production `p` of every rule `R`, where `c_p(S)` is the number of
occurrences of `S` in `p`. -/
def DifferByPotential (θ θ' : G.ProdFun) : Prop :=
  ∃ c : V → ℝ, θ' = potentialShift c θ

/-- **The shift telescopes along a derivation**: for a rule potential `c`, the shifted score of a
derivation from `R` is its score plus `c(R)`. -/
theorem pathStat_potentialShift {c : V → ℝ}
    (θ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    τ.pathStat (potentialShift c θ) = τ.pathStat θ + c R := by
  induction τ with
  | @node R p ch ih =>
    rw [Derivation.pathStat_node, Derivation.pathStat_node]
    simp only [ih, Finset.sum_add_distrib]
    have hsum : ∑ x : Σ S : V, Fin (G.mult R p S), c x.1 = ∑ S, (G.mult R p S : ℝ) * c S := by
      rw [Fintype.sum_sigma]
      simp
    rw [hsum, potentialShift]
    ring

/-- **A rule potential `c` rescales the tree total**: `Z_s(θ′) = e^{c(s)} · Z_s(θ)` at the shifted
table `θ′`. -/
theorem treeTotal_potentialShift {c : V → ℝ}
    (θ : G.ProdFun) (s : V) :
    treeTotal (potentialShift c θ) s = ENNReal.ofReal (Real.exp (c s)) * treeTotal θ s := by
  simp only [treeTotal, pathStat_potentialShift, Real.exp_add]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun τ => ?_
  rw [mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- A rule potential keeps a table in, or out of, the natural domain. -/
theorem potentialShift_mem_natDomain_iff {c : V → ℝ}
    {θ : G.ProdFun} {s : V} : potentialShift c θ ∈ natDomain s ↔ θ ∈ natDomain s := by
  rw [mem_natDomain, mem_natDomain, treeTotal_potentialShift]
  exact ⟨fun h ht => h (by rw [ht, ENNReal.mul_top (by simp [Real.exp_pos])]),
    fun h => ENNReal.mul_ne_top ENNReal.ofReal_ne_top h⟩

/-- On the natural domain, with a derivation from `s`, a rule potential `c` adds `c(s)` to the log
tree total. -/
theorem logTreeTotal_potentialShift {c : V → ℝ}
    {θ : G.ProdFun} {s : V} (hθ : θ ∈ natDomain s) [Nonempty (G.Derivation s)] :
    logTreeTotal (potentialShift c θ) s = logTreeTotal θ s + c s := by
  have h0 : (treeTotal θ s).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨fun h => not_isEmpty_of_nonempty (G.Derivation s)
      ((treeTotal_eq_zero_iff θ s).1 h), hθ⟩
  rw [logTreeTotal, logTreeTotal, treeTotal_potentialShift, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_mul (Real.exp_pos _).ne' h0,
    Real.log_exp, add_comm]

/-! ### The law of a log-weight table -/

/-- The **law of a log-weight table** `θ` from `s`: the mass `e^{⟨θ, N(τ)⟩} / Z_s(θ)` of a
derivation `τ` from `s` (a law on the natural domain, when `s` has a derivation). JUNK VALUE: `0` at
every derivation when `Z_s(θ)` is infinite. -/
noncomputable def logLinearLaw (θ : G.ProdFun) (s : V) (τ : G.Derivation s) : ℝ :=
  Real.exp (τ.pathStat θ) / (treeTotal θ s).toReal

/-- On the natural domain, with a derivation from `s`, the law of a log-weight table `θ` sums to
`1`. -/
theorem hasSum_logLinearLaw {θ : G.ProdFun} {s : V} (hθ : θ ∈ natDomain s)
    [Nonempty (G.Derivation s)] : HasSum (logLinearLaw θ s) 1 := by
  have hsum := (treeTotal_ne_top_iff_summable θ s).1 hθ
  have h0 : (treeTotal θ s).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨fun h => not_isEmpty_of_nonempty (G.Derivation s)
      ((treeTotal_eq_zero_iff θ s).1 h), hθ⟩
  have h := hsum.hasSum.div_const (treeTotal θ s).toReal
  rwa [← toReal_treeTotal, div_self h0] at h

/-- **The law of `θ` is the named law of `e^θ`**: on a grammar, where the
tree total of `e^θ` is finite and nonzero at every rule, the law of `θ` gives every
derivation the probability it has under the rows of the named law of `e^θ`. -/
theorem logLinearLaw_eq_prob_namedRows {θ : G.ProdFun}
    (hfin : ∀ R, NamedLaw.treeTotal (expTable θ) R ≠ ⊤)
    (hne : ∀ R, NamedLaw.treeTotal (expTable θ) R ≠ 0) {s : V} (τ : G.Derivation s) :
    logLinearLaw θ s τ = τ.prob (G.namedRows (expTable θ)) := by
  rw [(NamedLaw.normalizable (fun R p => (expTable_pos θ R p).le) hfin hne).2.2.2 τ,
    prob_expTable, logLinearLaw, treeTotal_eq_treeTotal_expTable]

/-- **A rule potential leaves the law of a log-weight table unchanged**, at every start. -/
theorem logLinearLaw_potentialShift {c : V → ℝ}
    (θ : G.ProdFun) (s : V) : logLinearLaw (potentialShift c θ) s = logLinearLaw θ s := by
  funext τ
  rw [logLinearLaw, logLinearLaw, pathStat_potentialShift, treeTotal_potentialShift,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_add,
    mul_comm (Real.exp (τ.pathStat θ)), mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **A rule potential leaves the named rows of `e^θ` unchanged.** -/
theorem namedRows_expTable_potentialShift {c : V → ℝ}
    (θ : G.ProdFun) : G.namedRows (expTable (potentialShift c θ)) =
      G.namedRows (expTable θ) := by
  have hZ : ∀ η : G.ProdFun, ∀ S, (BranchingGap.sizeTransform G (expTable η) 1 S).toReal
      = (treeTotal η S).toReal := fun η S => by
    rw [← NamedLaw.treeTotal_eq_sizeTransform _ (fun R p => (expTable_pos η R p).le),
      treeTotal_eq_treeTotal_expTable]
  have hT : ∀ S, (treeTotal (potentialShift c θ) S).toReal
      = Real.exp (c S) * (treeTotal θ S).toReal := fun S => by
    rw [treeTotal_potentialShift, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  funext R p
  rw [namedRows_apply, namedRows_apply]
  simp only [hZ, hT, mul_pow, Finset.prod_mul_distrib, expTable_apply, potentialShift]
  have hprod : ∏ S, Real.exp (c S) ^ G.mult R p S
      = Real.exp (∑ S, (G.mult R p S : ℝ) * c S) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun S _ => by rw [← Real.exp_nat_mul]
  rw [hprod, Real.exp_sub, Real.exp_add]
  have e1 := Real.exp_pos (c R)
  have e2 := Real.exp_pos (∑ S, (G.mult R p S : ℝ) * c S)
  field_simp

/-- **Tables that differ by a rule potential name one law** from every start. -/
theorem DifferByPotential.logLinearLaw_eq {θ θ' : G.ProdFun} (h : DifferByPotential θ θ')
    (s : V) : logLinearLaw θ' s = logLinearLaw θ s := by
  obtain ⟨c, rfl⟩ := h
  exact logLinearLaw_potentialShift θ s

/-- **Tables that differ by a rule potential have one family of named rows.** -/
theorem DifferByPotential.namedRows_eq {θ θ' : G.ProdFun} (h : DifferByPotential θ θ') :
    G.namedRows (expTable θ') = G.namedRows (expTable θ) := by
  obtain ⟨c, rfl⟩ := h
  exact namedRows_expTable_potentialShift θ

open Filter Topology PricedGrammars.BranchingGap in
/-- The score of a derivation is linear in the log-weight table: scaling. -/
theorem pathStat_smul {V : Type*} [Fintype V] {G : PricedGrammars.Skeleton V} (c : ℝ)
    (θ : G.ProdFun) {R : V} (τ : G.Derivation R) :
    PricedGrammars.Skeleton.Derivation.pathStat (c • θ) τ =
      c * PricedGrammars.Skeleton.Derivation.pathStat θ τ := by
  simpa using pathStat_smul_add_smul θ 0 c 0 τ

section

variable {V : Type*} [Fintype V]

/-- The log-weight tables with a finite tree total of the weights `e^θ` from `s` are the
natural domain. -/
theorem setOf_treeTotal_exp_ne_top_eq_natDomain (G : Skeleton V) (s : V) :
    {θ : G.ProdFun | NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s ≠ ⊤} = natDomain s := by
  ext θ
  rw [Set.mem_ofPred_eq, mem_natDomain, treeTotal_eq_treeTotal_expTable]
  rfl

/-- **Straight in log-weights**: in log-weights `θ`, the tree total `Z_s(θ)` of the weights `e^θ`
has a convex domain `{θ : Z_s(θ) < ∞}`, `ln Z_s` is convex on it, and along every line
`θ₀ + t v` the parameters with a finite tree total form a convex set of `t`. Every skeleton and
start; no admissibility and no charge. -/
theorem treeTotal_exp_convex (G : Skeleton V) (s : V) :
    Convex ℝ {θ : G.ProdFun | NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s ≠ ⊤} ∧
    ConvexOn ℝ {θ : G.ProdFun | NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s ≠ ⊤}
      (fun θ => Real.log (NamedLaw.treeTotal (fun R p => Real.exp (θ R p)) s).toReal) ∧
    ∀ θ₀ v : G.ProdFun, Convex ℝ {t : ℝ |
      NamedLaw.treeTotal (fun R p => Real.exp (θ₀ R p + t * v R p)) s ≠ ⊤} := by
  rw [setOf_treeTotal_exp_ne_top_eq_natDomain]
  refine ⟨convex_natDomain s, (convexOn_logTreeTotal s).congr fun θ _ => ?_, fun θ₀ v => ?_⟩
  · simp only [logTreeTotal, treeTotal_eq_treeTotal_expTable]
    rfl
  · intro t₁ h₁ t₂ h₂ a b ha hb hab
    have hm : ∀ t : ℝ, NamedLaw.treeTotal (fun R p => Real.exp (θ₀ R p + t * v R p)) s ≠ ⊤ ↔
        (fun R p => θ₀ R p + t * v R p) ∈ natDomain (G := G) s := fun t => by
      rw [← setOf_treeTotal_exp_ne_top_eq_natDomain]
      rfl
    have hc := convex_natDomain (G := G) s ((hm t₁).1 h₁) ((hm t₂).1 h₂) ha hb hab
    refine (hm _).2 ?_
    convert hc using 1
    funext R p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (θ₀ R p) * hab.symm

end

end NaturalDomain

end PricedGrammars
