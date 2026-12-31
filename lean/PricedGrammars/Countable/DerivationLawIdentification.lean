/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Countable.Corpus
public import PricedGrammars.Countable.ReadOff
import PricedGrammars.Countable.Finishing
import PricedGrammars.Countable.PositiveChargeOutput
import PricedGrammars.Countable.SpineRootChoice

/-!
# What a derivation law identifies on a countable skeleton

The data of estimation are finished derivations. This module proves what their law fixes. For laws
`Q`, `Q'` on a countable skeleton, `Q` finishing from `s`, the masses of the finished derivations
from `s` agree under `Q` and `Q'` exactly when the rows of `Q` and `Q'` agree at every rule `Q`
visits from `s`. Agreeing rows on the visited rules fix the tree-law visitation, the expected charge
and the exact read-off of the law there; and, at a positive charge, two closed share profiles, each
exact at a solved charge, whose priced laws have the same derivation law from `s`, the first
finishing from `s`, agree on the visited rules. The harmonic part, which separates the profiles of
one fibre of the chart, leaves no trace in the derivation law (the fibre itself is
`CountableSkeleton.bijOn_chart_harmonicPart`).

## Main results

* `CountableSkeleton.derivMass_eq_iff_rows_eq_on_visited` — the derivation law from `s` fixes the
  rows exactly on the rules visited from `s`; `Q` finishing from `s`.
* `CountableSkeleton.derivMass_eq_of_treeLawVisitation_ne_zero` — the masses then agree from every
  visited rule, and both laws finish there.
* `CountableSkeleton.expectedCharge_eq_of_rows_eq_on_visited`,
  `CountableSkeleton.chartInv_eq_of_rows_eq_on_visited` — the expected charge and the exact
  read-off are fixed on the visited rules; `Q` finishing from `s` (the tree-law visitation is fixed
  by `CountableSkeleton.treeLawVisitation_eq_of_forall_treeLawVisitation_ne_zero`).
* `CountableSkeleton.identifies_of_derivMass_eq` — the packaged reading: one derivation law fixes
  the tree-law visitation, and on the visited rules the rows, expected uses, expected charge and
  exact read-off; `Q` finishing from `s`.
* `CountableSkeleton.eq_of_isExactAt_of_derivMass_eq` — profiles exact at solved charges whose
  priced laws have one derivation law agree on the visited rules; closed share profiles, a charge
  positive on every production, the first law finishing from `s`.
* `CountableSkeleton.tsum_derivMass_mul_subtreeCharge` — the expected accumulated subtree charge
  at `S` is `Gr_Q(s, S)·Γ̄^γ_Q(S)` for a law finishing from `s`.
* `CountableSkeleton.treeLawVisitation_ne_top_of_expectedCharge_ne_top`,
  `CountableSkeleton.expectedCharge_ne_top_of_treeLawVisitation_ne_zero` — finite expected
  charge at `s` (charge positive on every production for the first) gives finite tree-law visitation
  and finite expected charge at every visited rule.
* `CountableSkeleton.treeLawVisitation_ne_zero_of_meanMatrix_ne_zero` — a rule reached from a
  visited rule through the mean matrix is visited.

## Modeling decisions

* **Visited** means `Gr_Q(s, R) ≠ 0` for the tree-law visitation `Gr_Q(s, ·)` from `s` (the sum of
  the powers of the mean matrix); for a law finishing from `s` this is the expected number of
  `R`-nodes, nonzero iff some finished derivation of positive mass visits `R`.
* **The derivation law** is the family of masses of the finished derivations from `s`
  (`CountableSkeleton.derivPMF` where they sum to one); "the same law" is equality of masses.

## Scope

* The first law finishes from `s`. That this cannot be dropped, on a grammar of three rules, is
  `CountableSkeleton.BranchingPairWitness.derivMass_eq_and_rows_ne`. The expected visits may be
  infinite.
* That an inexact profile and its read-off of the priced law are distinct profiles with one priced
  law is `CountableSkeleton.IsSolvedCharge.readOffPricedLaw_eq_iff_isExactAt` and the chart
  module; it is not restated here.

## Tags

identifiability, derivation law, visited rules, exact read-off, harmonic part
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace PricedGrammars

namespace CountableSkeleton

variable {V : Type*} {G : CountableSkeleton V}

/-! ### The visited rules -/

/-- **The visited rules are closed under the references of positive probability**: if `Q` visits
`T` from `s`, `Q(p|T) ≠ 0` and `p` references `S`, then `Q` visits `S` from `s`. -/
theorem treeLawVisitation_ne_zero_of_mem_support {Q : ∀ R, G.Production R → ℝ≥0∞} {s T : V}
    (hT : G.treeLawVisitation Q s T ≠ 0) {p : G.Production T} (hp : Q T p ≠ 0) {S : V}
    (hS : G.mult T p S ≠ 0) : G.treeLawVisitation Q s S ≠ 0 := by
  rw [treeLawVisitation_apply] at hT ⊢
  have hK : G.meanMatrix Q T S ≠ 0 := (meanMatrix_ne_zero_iff Q T S).mpr ⟨p, hp, hS⟩
  have hle : (G.meanMatrix Q).green s T * G.meanMatrix Q T S ≤ (G.meanMatrix Q).green s S := by
    conv_rhs => rw [NonnegKernel.green_eq_one_add_green_mul]
    exact le_add_left (ENNReal.le_tsum (f := fun U =>
      (G.meanMatrix Q).green s U * G.meanMatrix Q U S) T)
  exact fun h0 => mul_ne_zero hT hK (le_antisymm (h0 ▸ hle) bot_le)

/-- **The start is visited**: `Gr_Q(s, s) ≠ 0`. -/
theorem treeLawVisitation_self_ne_zero (Q : ∀ R, G.Production R → ℝ≥0∞) (s : V) :
    G.treeLawVisitation Q s s ≠ 0 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (ENNReal.le_tsum 0))
  rw [pow_zero, NonnegKernel.one_apply_self]
  exact one_pos

/-- **Finite expected charge gives finite visits**: for a law of finite expected charge at `s`
under a charge positive on every production, the tree-law visitation from `s` is finite at every
rule. -/
theorem treeLawVisitation_ne_top_of_expectedCharge_ne_top {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) (Q : G.ProperLaw) {s : V}
    (hy : G.expectedCharge γ Q.rows s ≠ ⊤) (R : V) : G.treeLawVisitation Q.rows s R ≠ ⊤ := by
  intro htop
  have h := treeLawVisitation_mul_chargePerNode_le_expectedCharge γ Q.rows s R
  rw [← treeLawVisitation_apply, htop, ENNReal.top_mul (chargePerNode_pos hγ Q R).ne'] at h
  exact hy (top_le_iff.mp h)

/-- **Finite expected charge at the start gives finite expected charge at every visited rule**:
for any row function, `Γ̄^γ_Q(s) < ∞` and `Gr_Q(s, R) ≠ 0` give `Γ̄^γ_Q(R) < ∞`. -/
theorem expectedCharge_ne_top_of_treeLawVisitation_ne_zero (γ : ∀ R, G.Production R → ℝ≥0)
    (Q : ∀ R, G.Production R → ℝ≥0∞) {s R : V} (hy : G.expectedCharge γ Q s ≠ ⊤)
    (hR : G.treeLawVisitation Q s R ≠ 0) : G.expectedCharge γ Q R ≠ ⊤ := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply] at hR
  obtain ⟨n, hn⟩ : ∃ n, (G.meanMatrix Q ^ n) s R ≠ 0 :=
    not_forall.mp fun h => hR (ENNReal.tsum_eq_zero.2 h)
  have hle : (G.meanMatrix Q ^ n) s R * G.expectedCharge γ Q R ≤
      G.expectedCharge γ Q s := by
    have hsup : G.meanMatrix Q ^ n • G.expectedCharge γ Q ≤ G.expectedCharge γ Q := by
      have hexc : (G.meanMatrix Q).IsExcessive (G.expectedCharge γ Q) :=
        NonnegKernel.isExcessive_of_eq (expectedCharge_eq γ Q)
      intro T
      have := hexc.antitone_pow_smul (Nat.zero_le n) T
      simpa using this
    refine le_trans ?_ (hsup s)
    rw [NonnegKernel.smul_apply]
    exact ENNReal.le_tsum (f := fun T => (G.meanMatrix Q ^ n) s T * G.expectedCharge γ Q T) R
  intro htop
  rw [htop, ENNReal.mul_top hn] at hle
  exact hy (top_le_iff.mp hle)

/-! ### The expected accumulated subtree charge -/

/-- **The expected accumulated subtree charge at a rule**: for a law finishing from `s`,
`Σ_τ Q(τ)·Σ_{S-nodes u} X^γ(τ_u) = Gr_Q(s, S)·Γ̄^γ_Q(S)` over the finished derivations from `s`. -/
theorem tsum_derivMass_mul_subtreeCharge (γ : ∀ R, G.Production R → ℝ≥0) (Q : G.ProperLaw)
    {s : V} (hs : G.extinctionVector Q.rows s = 1) (S : V) :
    ∑' τ : G.Derivation s, G.derivMass Q.rows τ * Derivation.subtreeCharge γ S τ =
      G.treeLawVisitation Q.rows s S * G.expectedCharge γ Q.rows S := by
  classical
  simp only [Derivation.subtreeCharge]
  rw [tsum_derivMass_mul_nodeSum_eq Q _ hs, potential_eq_tsum_treeLawVisitation_mul,
    tsum_eq_single S fun T hT => by simp [hT]]
  simp only [if_true]
  by_cases hg : G.treeLawVisitation Q.rows s S = 0
  · rw [hg, zero_mul, zero_mul]
  rw [tsum_derivMass_mul_accumulatedCharge_eq γ Q
    (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hg)]

/-! ### Identification -/

/-- **Masses agree where rows agree on a closed set**: if two row functions agree at every rule of
a set `C` closed under the references of productions of nonzero row value, the masses of the
derivations from every rule of `C` agree. -/
theorem derivMass_eq_of_eqOn {Q Q' : ∀ R, G.Production R → ℝ≥0∞} {C : Set V}
    (hC : ∀ T ∈ C, ∀ p : G.Production T, Q T p ≠ 0 → ∀ S, G.mult T p S ≠ 0 → S ∈ C)
    (hQ : ∀ T ∈ C, Q T = Q' T) {R : V} (hR : R ∈ C) (σ : G.Derivation R) :
    G.derivMass Q σ = G.derivMass Q' σ := by
  induction σ with
  | @node U p ch ih =>
    rw [derivMass_node, derivMass_node, ← congrFun (hQ U hR) p]
    by_cases hp : Q U p = 0
    · rw [hp, zero_mul, zero_mul]
    · congr 1
      exact Finset.prod_congr rfl fun S hS => Finset.prod_congr rfl fun i _ =>
        ih S i (hC U hR p hp S (Finsupp.mem_support_iff.mp hS))

/-- Where the rows of `Q'` agree with those of `Q` at every rule `Q` visits from `s`, the masses of
the derivations from every visited rule agree. -/
theorem derivMass_eq_of_rows_eq_on_visited {Q Q' : G.ProperLaw} {s : V}
    (hrows : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Q.rows R = Q'.rows R) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) (σ : G.Derivation R) :
    G.derivMass Q.rows σ = G.derivMass Q'.rows σ :=
  derivMass_eq_of_eqOn (C := {R | G.treeLawVisitation Q.rows s R ≠ 0})
    (fun _ hT _ hp _ hS => treeLawVisitation_ne_zero_of_mem_support hT hp hS) hrows hR σ

/-- **Finishing passes to the references**: a law that finishes from `T` finishes from every rule
that a production of `T` of positive probability references. -/
theorem extinctionVector_eq_one_of_mult_ne_zero (Q : G.ProperLaw) {T : V}
    (hT : G.extinctionVector Q.rows T = 1) {p : G.Production T} (hp : Q.rows T p ≠ 0) {S : V}
    (hS : G.mult T p S ≠ 0) : G.extinctionVector Q.rows S = 1 :=
  extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hT
    (treeLawVisitation_ne_zero_of_mem_support (treeLawVisitation_self_ne_zero _ T) hp hS)

/-- **One step of the identification**: if two laws that finish from `T` give the derivations from
`T` the same masses, then at every production of `T` that the first uses with positive probability
the two row values agree, and the masses of the derivations from every rule it references agree. -/
theorem rows_eq_and_derivMass_eq_of_mult_ne_zero (Q Q' : G.ProperLaw) {T : V}
    (h : ∀ τ : G.Derivation T, G.derivMass Q.rows τ = G.derivMass Q'.rows τ)
    (hT : G.extinctionVector Q.rows T = 1) (hT' : G.extinctionVector Q'.rows T = 1)
    {p : G.Production T} (hp : Q.rows T p ≠ 0) :
    Q.rows T p = Q'.rows T p ∧ ∀ S, G.mult T p S ≠ 0 →
      ∀ σ : G.Derivation S, G.derivMass Q.rows σ = G.derivMass Q'.rows σ := by
  classical
  have hrt : Q.rows T p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum p).trans_eq (Q.tsum_rows T))
  have hmt : ∀ {R : V} (σ : G.Derivation R), G.derivMass Q.rows σ ≠ ⊤ := fun {R} σ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum σ).trans (tsum_derivMass_le_one Q R))
  have hex : ∀ x : (S : (G.mult T p).support) × Fin (G.mult T p S),
      ∃ σ : G.Derivation x.1, G.derivMass Q.rows σ ≠ 0 := by
    intro x
    by_contra hne
    push Not at hne
    have h1 := extinctionVector_eq_one_of_mult_ne_zero Q hT hp (Finsupp.mem_support_iff.mp x.1.2)
    rw [← tsum_derivMass, ENNReal.tsum_eq_zero.2 hne] at h1
    exact zero_ne_one h1
  choose c₀ hc₀ using hex
  have hnode : ∀ c : (∀ x : (S : (G.mult T p).support) × Fin (G.mult T p S), G.Derivation x.1),
      Q.rows T p * ∏ x, G.derivMass Q.rows (c x) =
      Q'.rows T p * ∏ x, G.derivMass Q'.rows (c x) := by
    intro c
    have := h (.node p ((G.childrenEquiv p).symm c))
    rwa [derivMass_node_eq_prod_ref, derivMass_node_eq_prod_ref, Equiv.apply_symm_apply] at this
  have hp' : Q'.rows T p ≠ 0 := by
    intro h0
    have := hnode c₀
    rw [h0, zero_mul] at this
    exact mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun x _ => hc₀ x) this
  have key : ∀ x₀ : (S : (G.mult T p).support) × Fin (G.mult T p S),
      ∀ σ : G.Derivation x₀.1, G.derivMass Q.rows σ = G.derivMass Q'.rows σ := by
    intro x₀
    set K := Q.rows T p * ∏ x ∈ Finset.univ.erase x₀, G.derivMass Q.rows (c₀ x) with hK
    set K' := Q'.rows T p * ∏ x ∈ Finset.univ.erase x₀, G.derivMass Q'.rows (c₀ x) with hK'
    have hsplit : ∀ P : ∀ R, G.Production R → ℝ≥0∞, ∀ σ : G.Derivation x₀.1,
        ∏ x, G.derivMass P (Function.update c₀ x₀ σ x) =
          G.derivMass P σ * ∏ x ∈ Finset.univ.erase x₀, G.derivMass P (c₀ x) := by
      intro P σ
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀), Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hσ : ∀ σ : G.Derivation x₀.1, G.derivMass Q.rows σ * K = G.derivMass Q'.rows σ * K' := by
      intro σ
      have := hnode (Function.update c₀ x₀ σ)
      rw [hsplit, hsplit] at this
      rw [hK, hK', mul_left_comm, this, mul_left_comm]
    have hS := Finsupp.mem_support_iff.mp x₀.1.2
    have hKK : K = K' := by
      have : ∑' σ, G.derivMass Q.rows σ * K = ∑' σ, G.derivMass Q'.rows σ * K' := tsum_congr hσ
      rwa [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_derivMass, tsum_derivMass,
        extinctionVector_eq_one_of_mult_ne_zero Q hT hp hS,
        extinctionVector_eq_one_of_mult_ne_zero Q' hT' hp' hS, one_mul, one_mul] at this
    have hK0 : K ≠ 0 := mul_ne_zero hp (Finset.prod_ne_zero_iff.mpr fun x _ => hc₀ x)
    have hKt : K ≠ ⊤ := ENNReal.mul_ne_top hrt (ENNReal.prod_ne_top fun x _ => hmt _)
    intro σ
    have := hσ σ
    rw [← hKK] at this
    exact (ENNReal.mul_left_inj hK0 hKt).mp this
  refine ⟨?_, fun S hS σ => key ⟨⟨S, Finsupp.mem_support_iff.mpr hS⟩,
    ⟨0, Nat.pos_of_ne_zero hS⟩⟩ σ⟩
  have h0 := hnode c₀
  rw [← Finset.prod_congr rfl fun x _ => key x (c₀ x)] at h0
  exact (ENNReal.mul_left_inj (Finset.prod_ne_zero_iff.mpr fun x _ => hc₀ x)
    (ENNReal.prod_ne_top fun x _ => hmt _)).mp h0

/-- **One derivation law from the start gives one at every visited rule**: if `Q` finishes from `s`
and the derivations from `s` have the same masses under `Q` and `Q'`, then at every rule `Q` visits
from `s` the masses of the derivations agree and both laws finish. -/
theorem derivMass_eq_of_treeLawVisitation_ne_zero (Q Q' : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1)
    (h : ∀ τ : G.Derivation s, G.derivMass Q.rows τ = G.derivMass Q'.rows τ) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    (∀ τ : G.Derivation R, G.derivMass Q.rows τ = G.derivMass Q'.rows τ) ∧
      G.extinctionVector Q.rows R = 1 ∧ G.extinctionVector Q'.rows R = 1 := by
  rw [treeLawVisitation_apply, NonnegKernel.green_apply] at hR
  obtain ⟨n, hn⟩ : ∃ n, (G.meanMatrix Q.rows ^ n) s R ≠ 0 :=
    not_forall.mp fun h => hR (ENNReal.tsum_eq_zero.2 h)
  clear hR
  induction n generalizing R with
  | zero =>
    have hsR : s = R := by
      by_contra hne
      exact hn (by rw [pow_zero, NonnegKernel.one_apply_of_ne hne])
    subst hsR
    exact ⟨h, hs, by rw [← tsum_derivMass, ← tsum_congr h, tsum_derivMass, hs]⟩
  | succ n ih =>
    rw [pow_succ, NonnegKernel.mul_apply] at hn
    obtain ⟨T, hT⟩ : ∃ T, (G.meanMatrix Q.rows ^ n) s T * G.meanMatrix Q.rows T R ≠ 0 :=
      not_forall.mp fun h => hn (ENNReal.tsum_eq_zero.2 h)
    obtain ⟨hm, e, e'⟩ := ih (left_ne_zero_of_mul hT)
    obtain ⟨p, hp, hb⟩ := (meanMatrix_ne_zero_iff Q.rows T R).1 (right_ne_zero_of_mul hT)
    obtain ⟨hrow, hch⟩ := rows_eq_and_derivMass_eq_of_mult_ne_zero Q Q' hm e e' hp
    exact ⟨hch R hb, extinctionVector_eq_one_of_mult_ne_zero Q e hp hb,
      extinctionVector_eq_one_of_mult_ne_zero Q' e' (hrow ▸ hp) hb⟩

/-- **A derivation law fixes its rows at every rule it visits, and only there**: for laws `Q`,
`Q'`, `Q` finishing from `s`, the finished derivations from `s` have the same masses under `Q` and
`Q'` iff the rows of `Q` and `Q'` agree at every rule `Q` visits from `s`. The expected visits may
be infinite. -/
theorem derivMass_eq_iff_rows_eq_on_visited (Q Q' : G.ProperLaw) {s : V}
    (hs : G.extinctionVector Q.rows s = 1) :
    (∀ τ : G.Derivation s, G.derivMass Q.rows τ = G.derivMass Q'.rows τ) ↔
      ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Q.rows R = Q'.rows R := by
  refine ⟨fun h R hR => ?_, fun h τ =>
    derivMass_eq_of_rows_eq_on_visited h (treeLawVisitation_self_ne_zero _ s) τ⟩
  obtain ⟨hm, e, e'⟩ := derivMass_eq_of_treeLawVisitation_ne_zero Q Q' hs h hR
  funext p
  by_cases hp : Q.rows R p = 0
  · by_cases hp' : Q'.rows R p = 0
    · rw [hp, hp']
    · exact (rows_eq_and_derivMass_eq_of_mult_ne_zero Q' Q (fun τ => (hm τ).symm) e' e hp').1.symm
  · exact (rows_eq_and_derivMass_eq_of_mult_ne_zero Q Q' hm e e' hp).1

/-- A rule reached from a visited rule through the mean matrix is visited. -/
theorem treeLawVisitation_ne_zero_of_meanMatrix_ne_zero {V : Type*} {G : CountableSkeleton V}
    {Q : ∀ R, G.Production R → ℝ≥0∞} {s T S : V} (hT : G.treeLawVisitation Q s T ≠ 0)
    (hK : G.meanMatrix Q T S ≠ 0) : G.treeLawVisitation Q s S ≠ 0 := by
  obtain ⟨p, hp, hb⟩ := (meanMatrix_ne_zero_iff Q T S).1 hK
  exact treeLawVisitation_ne_zero_of_mem_support hT hp hb

section Consequences

variable {Q Q' : G.ProperLaw} {s : V} (hs : G.extinctionVector Q.rows s = 1)
  (hrows : ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Q.rows R = Q'.rows R)
include hs hrows

/-- For a law `Q` finishing from `s` and a law `Q'` with the rows of `Q` at every rule `Q` visits
from `s`, `Q'` finishes from every rule `Q` visits from `s`. -/
theorem extinctionVector_eq_one_of_rows_eq_on_visited {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) : G.extinctionVector Q'.rows R = 1 := by
  rw [← tsum_derivMass, ← tsum_congr (derivMass_eq_of_rows_eq_on_visited hrows hR),
    tsum_derivMass, extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hR]

/-- **The data fix the expected charge on the visited rules**: for a law `Q` finishing from `s` and
a law `Q'` with the rows of `Q` at every rule `Q` visits from `s`, the two expected charges agree at
every rule `Q` visits from `s`, at every charge. -/
theorem expectedCharge_eq_of_rows_eq_on_visited (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) :
    G.expectedCharge γ Q'.rows R = G.expectedCharge γ Q.rows R := by
  rw [← tsum_derivMass_mul_accumulatedCharge_eq γ Q
    (extinctionVector_eq_one_of_treeLawVisitation_ne_zero Q hs hR),
    ← tsum_derivMass_mul_accumulatedCharge_eq γ Q'
    (extinctionVector_eq_one_of_rows_eq_on_visited hs hrows hR)]
  exact tsum_congr fun σ => by rw [derivMass_eq_of_rows_eq_on_visited hrows hR σ]

/-- **The data fix the exact read-off on the visited rules**: for a law `Q` finishing from `s` and a
law `Q'` with the rows of `Q` at every rule `Q` visits from `s`, the exact read-offs of `Q` and `Q'`
agree at every rule `Q` visits from `s`. -/
theorem chartInv_eq_of_rows_eq_on_visited (γ : ∀ R, G.Production R → ℝ≥0) {R : V}
    (hR : G.treeLawVisitation Q.rows s R ≠ 0) : G.chartInv γ Q' R = G.chartInv γ Q R := by
  funext p
  rw [chartInv_apply, chartInv_apply, expectedCharge_eq_of_rows_eq_on_visited hs hrows γ hR]
  have hQp : Q'.productionLaw R p = Q.productionLaw R p :=
    (congrFun (hrows R hR) p).symm
  rw [hQp]
  by_cases hp : Q.rows R p = 0
  · rw [ProperLaw.rows_apply] at hp
    rw [hp, zero_mul, zero_mul]
  congr 2
  rw [prodChargeAtExpected_apply, prodChargeAtExpected_apply, prodCharge, prodCharge]
  congr 1
  exact Finset.sum_congr rfl fun S hS => by
    rw [expectedCharge_eq_of_rows_eq_on_visited hs hrows γ
      (treeLawVisitation_ne_zero_of_mem_support hR hp (Finsupp.mem_support_iff.mp hS))]

end Consequences

/-- **The data identify a profile exactly when it is exact**: two closed share profiles, each exact
at a solved charge, whose priced laws give the finished derivations from `s` the same masses (the
first finishing from `s`) agree at every rule their law visits. Here `γ` is a positive charge. -/
theorem eq_of_isExactAt_of_derivMass_eq {γ : ∀ R, G.Production R → ℝ≥0}
    (hγ : G.IsPositiveCharge γ) {m m' : ∀ R, G.Production R → ℝ≥0∞} {x x' : V → ℝ≥0∞}
    (hm : G.IsClosedShareProfile m) (hm' : G.IsClosedShareProfile m')
    (hx : G.IsSolvedCharge γ m x) (hx' : G.IsSolvedCharge γ m' x')
    (hex : G.IsExactAt γ m x) (hex' : G.IsExactAt γ m' x') {s : V}
    (hs : G.extinctionVector hx.pricedLaw.rows s = 1)
    (hmass : ∀ τ : G.Derivation s,
      G.derivMass hx.pricedLaw.rows τ = G.derivMass hx'.pricedLaw.rows τ)
    {R : V} (hR : G.treeLawVisitation hx.pricedLaw.rows s R ≠ 0) : m R = m' R := by
  have hrows := (derivMass_eq_iff_rows_eq_on_visited _ _ hs).mp hmass
  rw [← hx.readOffPricedLaw_eq_of_isExactAt hγ hm hex,
    ← hx'.readOffPricedLaw_eq_of_isExactAt hγ hm' hex', IsSolvedCharge.readOffPricedLaw,
    IsSolvedCharge.readOffPricedLaw, chartInv_eq_of_rows_eq_on_visited hs hrows γ hR]

/-- **What a derivation law identifies** (packaged): for laws `Q`, `Q'` giving the finished
derivations from `s` the same masses, `Q` finishing from `s`, the tree-law visitations from `s`
agree, and at every rule `Q` visits from `s` the rows, the expected uses, the expected charge and
the exact read-off of `Q'` are those of `Q`. -/
theorem identifies_of_derivMass_eq (γ : ∀ R, G.Production R → ℝ≥0) {Q Q' : G.ProperLaw} {s : V}
    (hs : G.extinctionVector Q.rows s = 1)
    (hmass : ∀ τ : G.Derivation s, G.derivMass Q.rows τ = G.derivMass Q'.rows τ) :
    G.treeLawVisitation Q'.rows s = G.treeLawVisitation Q.rows s ∧
      ∀ R, G.treeLawVisitation Q.rows s R ≠ 0 → Q'.rows R = Q.rows R ∧
        (∀ p, G.treeLawExpectedUses Q'.rows s R p = G.treeLawExpectedUses Q.rows s R p) ∧
        G.expectedCharge γ Q'.rows R = G.expectedCharge γ Q.rows R ∧
        G.chartInv γ Q' R = G.chartInv γ Q R := by
  have hrows := (derivMass_eq_iff_rows_eq_on_visited Q Q' hs).mp hmass
  have hv : G.treeLawVisitation Q'.rows s = G.treeLawVisitation Q.rows s :=
    (treeLawVisitation_eq_of_forall_treeLawVisitation_ne_zero hrows).symm
  refine ⟨hv, fun R hR => ⟨(hrows R hR).symm, fun p => ?_,
    expectedCharge_eq_of_rows_eq_on_visited hs hrows γ hR,
    chartInv_eq_of_rows_eq_on_visited hs hrows γ hR⟩⟩
  rw [treeLawExpectedUses_apply, treeLawExpectedUses_apply, hv, hrows R hR]

end CountableSkeleton

end PricedGrammars
