/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Census.SizeTilt
public import PricedGrammars.DerivationLaw.Enumeration.ComponentReturnSpan
import PricedGrammars.Classical.Combinatorics.MultiplicativeOnSemigroup
import PricedGrammars.DerivationLaw.Census.ReturnGraftSupermul
import PricedGrammars.DerivationLaw.Enumeration.ComponentCycleSpan
import PricedGrammars.DerivationLaw.Enumeration.DerivationCountAcyclic
import PricedGrammars.Skeleton.ComponentShape
import PricedGrammars.Skeleton.ReachAcyclicDerivations

/-!
# Likelihood ratios that depend on the size alone: propagation and return rates

Two row assignments `P` and `Q` on a grammar *agree within every size* from a rule `R` when the
likelihood ratio `Q(τ)/P(τ)` of a complete derivation `τ` from `R` depends on its size `|τ|`
alone (`Skeleton.AgreeWithinSizes`). This file shows three things about that agreement.

First, it propagates down the dependency graph: agreement from a start gives agreement from every
rule the start reaches. A derivation from the start passing through the rule is cut there; two
completions of the one context have likelihoods that are the context's factor times the
completions' own, so the context's factor cancels in their ratio and the completions' ratio
depends on their sizes only.

Second, along the returns of a rule the size factor is geometric. A completed return of size `m`
spliced into a derivation multiplies its likelihood by the return's own factor, the same for every
derivation it is spliced into; so the size factor `f` satisfies `f(n + m) = h(m)·f(n)` with `h`
multiplicative on the additive semigroup of return sizes, hence `h(m) = x^m` for one `x > 0`.

Third, two rules of cyclic components one of which reaches the other carry the same rate: a return
of the second rule, spliced below a context from the first, realises a size step that a multiple of
a return of the first realises too.

## Main definitions

* `Skeleton.IsRatioReturnRate G P Q R x` — `x` carries the likelihood ratio `Q/P` of the
  derivations from `R` geometrically along the completed returns of `R`.

## Main results

* `Skeleton.agreeWithinSizes_of_reach` — **agreement within sizes propagates** to every rule
  the start reaches.
* `Skeleton.exists_isRatioReturnRate` — agreement within sizes from a rule gives a return
  rate there.
* `Skeleton.IsRatioReturnRate.eq_of_reach` — the positive return rates of two cyclic rules one of
  which reaches the other are equal.
* `Skeleton.exists_isRatioReturnRate_of_reach`,
  `Skeleton.IsRatioReturnRate.eq_of_mem_cycComponents`,
  `Skeleton.IsRatioReturnRate.eq_of_reach_of_not_isAcyclicComponent`,
  `Skeleton.exists_isRatioReturnRate_forall_of_chain` — the rates exist at every reached
  rule, are one per cyclic component, are shared along reachability between cyclic rules, and are
  one rate when the reached cyclic components lie on one chain.

## Modeling decisions

* **Laws are read, not formed.** Every statement reads the likelihoods of two fixed row
  assignments at complete derivations; nothing forms, tilts or normalises a law. The rows are
  typically the output of a pricing and the rows of a base; which pricing produces them plays no
  role.
* **Returns stay inside all rules.** The return sizes are those of the completed returns inside
  `Finset.univ`; the degenerate return of size `0` is among them and is harmless (`x^0 = 1`).
* **A productive grammar throughout.** Every statement takes the grammar productive, so that the
  completions spliced into a context exist.
* **Positivity is the only hypothesis on the rows.** Strict positivity of the assignments makes
  every likelihood ratio defined and nonzero; properness and subcriticality are not used.

## Scope

Nothing here says that the rate at a rule of an acyclic component is unique, and nothing computes a
rate. Whether a given law with a size factor is the output of a pricing, and the repeat-penalised
projection, are treated elsewhere.

## Tags

likelihood ratio, size factor, completed return, splicing, geometric rate, cyclic component
-/

@[expose] public section

namespace PricedGrammars

namespace Skeleton

open BlockLift Condensation DerivationLaw

variable {V : Type*} [Fintype V] {G : Skeleton V}

/-- **A return rate of the likelihood ratio of `Q` against `P` at the rule `R`**: for every size `m`
of a completed return of `R` (inside all rules) and every two complete derivations from `R` whose
sizes differ by `m`, the likelihood ratios `Q/P` differ by the factor `x^m`. A ratio reads `0` where
`P` gives the derivation likelihood `0`. -/
def IsRatioReturnRate (G : Skeleton V) (P Q : G.ProdFun) (R : V) (x : ℝ) : Prop :=
  ∀ m ∈ G.returnSizes Finset.univ R, ∀ τ τ' : G.Derivation R,
    nodeCount τ' = nodeCount τ + m → τ'.prob Q / τ'.prob P = x ^ m * (τ.prob Q / τ.prob P)

/-! ### Runs and returns inside all rules -/

/-! ### A multiplicative function on a semigroup of sizes is geometric -/

/-! ### Agreement within sizes propagates down the reach -/

/-- **Agreement within sizes propagates to every rule the start reaches**: a context from the start
to the rule multiplies the likelihood of every completion by its own factor, which cancels in the
ratio of two completions. Only productivity and strict positivity of `Q` are used. -/
theorem agreeWithinSizes_of_reach (hG : G.Productive) {P Q : G.ProdFun}
    (hQ : G.IsPositiveLaw Q) {s R : V} (hQP : G.AgreeWithinSizes P Q s) (h : G.Reach s R) :
    G.AgreeWithinSizes P Q R := by
  obtain ⟨l⟩ := nonempty_completedRun_univ_of_reach hG h
  obtain ⟨f, hf⟩ := hQP
  have hl : l.toFragment.nodeProd Q ≠ 0 := (Fragment.nodeProd_pos hQ _).ne'
  refine ⟨fun n => f (l.size + n) * l.toFragment.nodeProd P / l.toFragment.nodeProd Q,
    fun σ => ?_⟩
  have e := hf (l.splice σ)
  rw [CompletedRun.prob_splice, CompletedRun.prob_splice, CompletedRun.nodeCount_splice] at e
  field_simp
  linear_combination e

/-! ### Return rates -/

/-- **Agreement within sizes from a rule gives a return rate there**: the size factor moves along a
return of size `m` by the return's own likelihood ratio, which depends on `m` only and is
multiplicative in it, hence `x^m`. Here `G` is productive and `P` and `Q` strictly positive. -/
theorem exists_isRatioReturnRate (hG : G.Productive) {P Q : G.ProdFun} (hP : G.IsPositiveLaw P)
    (hQ : G.IsPositiveLaw Q) {R : V} (hQP : G.AgreeWithinSizes P Q R) :
    ∃ x : ℝ, 0 < x ∧ IsRatioReturnRate G P Q R x := by
  classical
  obtain ⟨f, hf⟩ := hQP
  have hPt : ∀ τ : G.Derivation R, 0 < τ.prob P := fun τ => RootConditioning.prob_pos hP τ
  have hQt : ∀ τ : G.Derivation R, 0 < τ.prob Q := fun τ => RootConditioning.prob_pos hQ τ
  have hratio : ∀ τ : G.Derivation R, τ.prob Q / τ.prob P = f (nodeCount τ) := fun τ => by
    rw [hf τ, mul_div_assoc, div_self (hPt τ).ne', mul_one]
  have hfpos : ∀ τ : G.Derivation R, 0 < f (nodeCount τ) := fun τ => by
    rw [← hratio τ]
    exact div_pos (hQt τ) (hPt τ)
  -- the return's own ratio carries the factor along it
  have key : ∀ (ρ : G.CompletedReturn Finset.univ R) (σ : G.Derivation R),
      f (ρ.size + nodeCount σ) * ρ.toFragment.nodeProd P =
        ρ.toFragment.nodeProd Q * f (nodeCount σ) := by
    intro ρ σ
    have e := hf (ρ.splice σ)
    rw [CompletedReturn.prob_splice, CompletedReturn.prob_splice,
      CompletedReturn.nodeCount_splice, hf σ] at e
    have hp := hPt σ
    have : (f (ρ.size + nodeCount σ) * ρ.toFragment.nodeProd P -
        ρ.toFragment.nodeProd Q * f (nodeCount σ)) * σ.prob P = 0 := by
      linear_combination -e
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hp.ne'
  let σ₀ : G.Derivation R := (G.nonempty_derivation_of_isProductive (hG R)).some
  set n₀ := nodeCount σ₀ with hn₀
  have hf₀ : 0 < f n₀ := hfpos σ₀
  have hstep : ∀ (ρ : G.CompletedReturn Finset.univ R) (σ : G.Derivation R),
      f (ρ.size + nodeCount σ) * f n₀ = f (n₀ + ρ.size) * f (nodeCount σ) := by
    intro ρ σ
    have hPρ : 0 < ρ.toFragment.nodeProd P := Fragment.nodeProd_pos hP _
    have k1 := key ρ σ
    have k0 := key ρ σ₀
    rw [← hn₀, add_comm ρ.size] at k0
    have : (f (ρ.size + nodeCount σ) * f n₀ - f (n₀ + ρ.size) * f (nodeCount σ)) *
        ρ.toFragment.nodeProd P = 0 := by
      linear_combination f n₀ * k1 - f (nodeCount σ) * k0
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hPρ.ne'
  set S := G.returnSizes Finset.univ R with hS
  have hS0 : 0 ∈ S := zero_mem_returnSizes (Finset.mem_univ R)
  have hSadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := fun a ha b hb => add_mem_returnSizes ha hb
  have hpos : ∀ m ∈ S, 0 < f (n₀ + m) / f n₀ := by
    intro m hm
    obtain ⟨ρ, rfl⟩ := mem_returnSizes.1 hm
    have := hfpos (ρ.splice σ₀)
    rw [CompletedReturn.nodeCount_splice, ← hn₀, add_comm] at this
    exact div_pos this hf₀
  have hmul : ∀ a ∈ S, ∀ b ∈ S,
      f (n₀ + (a + b)) / f n₀ = f (n₀ + a) / f n₀ * (f (n₀ + b) / f n₀) := by
    intro a ha b hb
    obtain ⟨ρa, rfl⟩ := mem_returnSizes.1 ha
    obtain ⟨ρb, rfl⟩ := mem_returnSizes.1 hb
    have e := hstep ρa (ρb.splice σ₀)
    rw [CompletedReturn.nodeCount_splice, ← hn₀,
      show ρa.size + (ρb.size + n₀) = n₀ + (ρa.size + ρb.size) by ring,
      show ρb.size + n₀ = n₀ + ρb.size by ring] at e
    field_simp
    linear_combination e
  obtain ⟨x, hx, hxS⟩ := Nat.exists_pow_eq_of_mul_on_addClosed (h := fun m => f (n₀ + m) / f n₀)
    hS0 hSadd hpos hmul
  refine ⟨x, hx, fun m hm τ τ' hsize => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_returnSizes.1 hm
  have e := hstep ρ τ
  have hx' : f (n₀ + ρ.size) = x ^ ρ.size * f n₀ := by
    have := hxS _ hm
    field_simp at this
    linear_combination this
  rw [hratio τ', hratio τ, hsize, add_comm]
  rw [hx'] at e
  have : (f (ρ.size + nodeCount τ) - x ^ ρ.size * f (nodeCount τ)) * f n₀ = 0 := by
    linear_combination e
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · exact absurd h1 hf₀.ne'

/-- **Two return rates at cyclic rules, the first reaching the second, are equal.** A return of the
second rule of size `M`, `M` also a return size of the first (a common multiple of two positive
return sizes), spliced below a context from the first, moves the likelihood ratio of a derivation
from the first by `x'^M` and, by the first rule's rate, by `x^M`. Here `G` is productive, `P` and
`Q` are strictly positive, and the rates `x` and `x'` are positive. -/
theorem IsRatioReturnRate.eq_of_reach (hG : G.Productive) {P Q : G.ProdFun}
    (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) {R R' : V}
    (hR : Condensation.ReachByStep G R R)
    (hR' : Condensation.ReachByStep G R' R') (hRR' : G.Reach R R') {x x' : ℝ} (hx : 0 < x)
    (hx' : 0 < x') (h : IsRatioReturnRate G P Q R x) (h' : IsRatioReturnRate G P Q R' x') :
    x = x' := by
  obtain ⟨ρ, hρ⟩ := exists_pos_size_completedReturn_univ hG hR
  obtain ⟨ρ', hρ'⟩ := exists_pos_size_completedReturn_univ hG hR'
  set M := ρ'.size * ρ.size with hM
  have hMR : M ∈ G.returnSizes Finset.univ R :=
    mul_mem_returnSizes_univ (size_mem_returnSizes ρ) ρ'.size
  have hMR' : M ∈ G.returnSizes Finset.univ R' := by
    rw [hM, mul_comm]
    exact mul_mem_returnSizes_univ (size_mem_returnSizes ρ') ρ.size
  have hMpos : M ≠ 0 := (Nat.mul_pos hρ' hρ).ne'
  obtain ⟨l⟩ := nonempty_completedRun_univ_of_reach hG hRR'
  obtain ⟨κ, hκ⟩ := mem_returnSizes.1 hMR'
  let σ₀ : G.Derivation R' := (G.nonempty_derivation_of_isProductive (hG R')).some
  have e1 := h M hMR (l.splice σ₀) (l.splice (κ.splice σ₀)) (by
    rw [CompletedRun.nodeCount_splice, CompletedRun.nodeCount_splice,
      CompletedReturn.nodeCount_splice, hκ]
    ring)
  have e2 := h' M hMR' σ₀ (κ.splice σ₀) (by rw [CompletedReturn.nodeCount_splice, hκ, add_comm])
  rw [CompletedRun.prob_splice, CompletedRun.prob_splice, CompletedRun.prob_splice,
    CompletedRun.prob_splice, mul_div_mul_comm, mul_div_mul_comm, e2] at e1
  have hc : 0 < l.toFragment.nodeProd Q / l.toFragment.nodeProd P :=
    div_pos (Fragment.nodeProd_pos hQ _) (Fragment.nodeProd_pos hP _)
  have hr : 0 < σ₀.prob Q / σ₀.prob P :=
    div_pos (RootConditioning.prob_pos hQ σ₀) (RootConditioning.prob_pos hP σ₀)
  have hpow : x' ^ M = x ^ M := by
    have := mul_pos hc hr
    have e3 : (x' ^ M - x ^ M) * ((l.toFragment.nodeProd Q / l.toFragment.nodeProd P) *
        (σ₀.prob Q / σ₀.prob P)) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e3 with h1 | h1
    · linarith
    · exact absurd h1 this.ne'
  exact ((pow_left_inj₀ hx'.le hx.le hMpos).1 hpow).symm

/-! ### The rates of a grammar -/

section Theory

variable [DecidableEq V]

omit [DecidableEq V] in
/-- **Return rates exist at every reached rule.** For strictly positive rows `P`, `Q` agreeing
within every size from the start, on a productive grammar, every rule the start reaches has a
return rate `x > 0` of `Q` against `P`. -/
theorem exists_isRatioReturnRate_of_reach (s : V) (hG : G.Productive) {P Q : G.ProdFun}
    (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) (hQP : G.AgreeWithinSizes P Q s) {R : V}
    (h : G.Reach s R) : ∃ x : ℝ, 0 < x ∧ IsRatioReturnRate G P Q R x :=
  exists_isRatioReturnRate hG hP hQ (agreeWithinSizes_of_reach hG hQ hQP h)

/-- **Return rates of a cyclic rule and of a cyclic rule it reaches are equal.** For strictly
positive rows `P`, `Q` on a productive grammar, two positive return rates at rules of cyclic
components, the first reaching the second, are equal. -/
theorem IsRatioReturnRate.eq_of_reach_of_not_isAcyclicComponent (hG : G.Productive)
    {P Q : G.ProdFun} (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) {R R' : V}
    (hR : ¬ Condensation.IsAcyclicComponent G R) (hR' : ¬ Condensation.IsAcyclicComponent G R')
    (hRR' : G.Reach R R') {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x')
    (h : IsRatioReturnRate G P Q R x) (h' : IsRatioReturnRate G P Q R' x') : x = x' := by
  have hcyc : ∀ R : V, ¬ Condensation.IsAcyclicComponent G R → Condensation.ReachByStep G R R :=
    fun R hR => not_not.1 fun h => hR ((isAcyclicComponent_iff_not_reach_self G R).2 h)
  exact h.eq_of_reach hG hP hQ (hcyc R hR) (hcyc R' hR') hRR' hx hx' h'

/-- **Return rates are one per cyclic component.** For strictly positive rows `P`, `Q` on a
productive grammar, any two positive return rates at two rules of one cyclic component are equal. -/
theorem IsRatioReturnRate.eq_of_mem_cycComponents (hG : G.Productive) {P Q : G.ProdFun}
    (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) {C : Finset V}
    (hC : C ∈ Condensation.cycComponents G) {R R' : V} (hR : R ∈ C) (hR' : R' ∈ C)
    {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (h : IsRatioReturnRate G P Q R x)
    (h' : IsRatioReturnRate G P Q R' x') : x = x' :=
  h.eq_of_reach hG hP hQ (PoweredComponent.reach_of_mem_cycComponents hC hR hR)
    (PoweredComponent.reach_of_mem_cycComponents hC hR' hR')
    ((reach_iff_eq_or_reach G).2 (Or.inr (PoweredComponent.reach_of_mem_cycComponents hC hR hR')))
    hx hx' h'

/-- **One rate along a chain of cyclic components.** For strictly positive rows `P`, `Q` agreeing
within every size from the start, on a productive grammar: when of any two rules of cyclic
components reached from the start one reaches the other, one `x > 0` is a return rate at every such
rule. -/
theorem exists_isRatioReturnRate_forall_of_chain (s : V) (hG : G.Productive) {P Q : G.ProdFun}
    (hP : G.IsPositiveLaw P) (hQ : G.IsPositiveLaw Q) (hQP : G.AgreeWithinSizes P Q s)
    (hchain : ∀ R R' : V, ¬ Condensation.IsAcyclicComponent G R →
      ¬ Condensation.IsAcyclicComponent G R' → G.Reach s R → G.Reach s R' →
        G.Reach R R' ∨ G.Reach R' R) :
    ∃ x : ℝ, 0 < x ∧ ∀ R : V, ¬ Condensation.IsAcyclicComponent G R → G.Reach s R →
      IsRatioReturnRate G P Q R x := by
  by_cases hex : ∃ R₀ : V, ¬ Condensation.IsAcyclicComponent G R₀ ∧ G.Reach s R₀
  · obtain ⟨R₀, hR₀, hsR₀⟩ := hex
    obtain ⟨x, hx, hxR₀⟩ := exists_isRatioReturnRate_of_reach s hG hP hQ hQP hsR₀
    refine ⟨x, hx, fun R hR hsR => ?_⟩
    obtain ⟨y, hy, hyR⟩ := exists_isRatioReturnRate_of_reach s hG hP hQ hQP hsR
    rcases hchain R₀ R hR₀ hR hsR₀ hsR with h | h
    · rwa [IsRatioReturnRate.eq_of_reach_of_not_isAcyclicComponent hG hP hQ hR₀ hR h hx hy hxR₀
        hyR]
    · rwa [← IsRatioReturnRate.eq_of_reach_of_not_isAcyclicComponent hG hP hQ hR hR₀ h hy hx hyR
        hxR₀]
  · push Not at hex
    exact ⟨1, one_pos, fun R hR hsR => absurd (hex R hR) (not_not.2 hsR)⟩

end Theory

end Skeleton

end PricedGrammars
