/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.DerivationLaw.Collision.WeightedTreeSystem
public import PricedGrammars.DerivationLaw.Entropy.DiversityLedger
public import PricedGrammars.Pricing.ChargedCertificate
public import PricedGrammars.Skeleton.ComponentStructure
import PricedGrammars.Charge.ComponentSupplied.DiversityExits
import PricedGrammars.Skeleton.DownClosureSize

/-!
# The walk count against the diversity, where no rule returns to its component

On a productive grammar, at a strictly positive field `e` read as the charges of the charged base,
this module compares a rule's diversity under the base law with the rule's walk count, and proves
that, at a field equal to its own base law's diversity, they coincide wherever nothing below the
rule can return to its own component.

**The master identity.** A production's own share times the base solved charge through it is the
rule's equal share, so the logarithms of the two add to minus the logarithm of the rule's walk
count at every production; averaging under the rule's own law turns the logarithm of the walk
count into the row entropy less the row's mean log of the base solved charge through a production.
The identity is exact and has no hypothesis on the reference structure.

**The acyclic coincidence.** At a rule all of whose productions leave their component, the
base solved charge through a production is its charge, and at a field equal to its own base law's
diversity the rule's diversity is exactly its walk count: both are the total over the
productions of the diversities behind them, so the base law prices each production in
proportion to what it carries. Run down a closure in which every component is acyclic, the
coincidence holds at every rule of the closure.

## Main results

* `PricedGrammars.DerivationLaw.logDiversity_eq_add_sum_log_prod` — under spectral
  subcriticality, a rule's log-diversity is its row entropy plus the row-weighted mean of the
  logarithms of the products of the diversities behind its productions.
* `PricedGrammars.DerivationLaw.log_walkCount_eq_ruleEntropy_sub` — **the
  master identity**: the logarithm of a rule's walk count is its own row entropy
  less the row's mean log of the base solved charge through a production.
* `PricedGrammars.DerivationLaw.diversity_eq_walkCount_of_forall_isExit_of_eq_below`,
  `PricedGrammars.DerivationLaw.diversity_eq_walkCount_of_forall_isExit`,
  `PricedGrammars.DerivationLaw.diversity_eq_sum_prod_pow_of_forall_isExit` — at a rule
  all of whose productions are exits, the diversity is the walk count (given that the
  diversity products equal what stands below, or that the field is its own base law's diversity),
  and satisfies the recursion over the productions.
* `PricedGrammars.DerivationLaw.baseAssign_mul_diversity_eq_prod_pow_of_forall_isExit`
  — at that field, at a rule whose productions are all exits, the base law prices a
  production in proportion to what it carries.
* `PricedGrammars.DerivationLaw.diversity_eq_walkCount_of_acyclicBelow` —
  **the acyclic coincidence**: at a field equal to its own base law's diversity, where
  every component in the rule's down-closure is acyclic, the diversity is the walk count
  throughout that closure, and it satisfies the recursion over the productions.
* `PricedGrammars.DerivationLaw.diversity_eq_walkCount_of_forall_mult_eq_zero`
  — at a rule that references nothing both are the number of its productions, at every field.

## Modeling decisions

* **Objects.** A grammar is a `Skeleton` over a finite `V` that
  is productive (`hG`). A field is a strictly positive `e : V → ℝ`, read as the charges of the
  charged base; the law at a field is the base's pricing output `Condensation.baseAssign G e`.
* **Layers.** The fields and the diversity are over `ℝ`.

## Scope

The walk count coincidence has four routes, each on a productive grammar at a
strictly positive field: `diversity_eq_walkCount_of_forall_isExit_of_eq_below` needs every
production of the rule to be an exit and each production's diversity product to equal what
stands below it; `diversity_eq_walkCount_of_forall_isExit` needs every production of the rule
to be an exit and the field equal to its own base law's diversity;
`diversity_eq_walkCount_of_forall_mult_eq_zero` needs only a rule that references nothing;
`diversity_eq_walkCount_of_acyclicBelow` needs the field hypothesis and every component in the
rule's down-closure acyclic, and then holds throughout that closure. Nothing is stated at a rule
with a staying production: neither an equality nor an inequality between the walk count and
the diversity there. No field equal to its own base law's diversity is constructed here; it is a
hypothesis.

## Implementation notes

The layer conventions and the standing hypotheses are fixed in
`PricedGrammars.DerivationLaw.Entropy.DiversityLedger` and are followed here without
restatement. Everything is declared in the algebraic layer's namespace.

**The coincidence is proved through the base solved charge, not through an entropy
comparison.** The base solved charge through a production is its charge plus its in-component
continuation; averaging the identity `P(p|R) · baseProdCharge(p|R) = Γ̄(R)/n(R)` under the rule's
own law turns the logarithm of the rule's walk count into its row entropy less the row's mean
log of the base solved charge through a production, exactly. At an exit the base solved charge
through the production is the charge and the identity closes. No maximality argument and no
derivation-level entropy enters.

**What the field hypothesis is.** The acyclic coincidence is stated against a field equal at
every rule to the diversity of the law its own charged base induces — an equation in the
field's own terms. The exit case of the split of what stands below a production is
`below_eq_prod_of_isExit`, declared in
`PricedGrammars.Charge.ComponentSupplied.DiversityExits`.

## Tags

branching process, walk count, diversity, acyclic coincidence, witness
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace PricedGrammars

namespace DerivationLaw

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton
open PricedGrammars.Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The log-diversity vector read through the products -/

/-- The logarithm of the product of the diversities behind a production is the
multiplicity-weighted total of their log-diversities. -/
theorem log_prod_pow_diversity (G : Skeleton V) (Q : ∀ T : V, G.Production T → ℝ)
    (R : V) (p : G.Production R) :
    Real.log (∏ S : V, diversity G Q S ^ G.mult R p S)
      = ∑ S : V, (G.mult R p S : ℝ) * logDiversity G Q S := by
  rw [Real.log_prod (fun S _ => (pow_pos (diversity_pos G Q S) (G.mult R p S)).ne')]
  exact Finset.sum_congr rfl fun S _ => by
    rw [Real.log_pow, diversity, Real.log_exp]

/-- **The log-diversity, read multiplicatively.** Under subcriticality a rule's
log-diversity is its own row entropy plus the row-weighted mean of the logarithms of
the products of the diversities behind its productions. This is the mean-matrix
form of the log-diversity equation with
the matrix entry expanded back into the productions that make it. -/
theorem logDiversity_eq_add_sum_log_prod (G : Skeleton V)
    (Q : ∀ T : V, G.Production T → ℝ)
    (hrho : spectralRadius ℂ ((G.meanMatrix Q).map Complex.ofReal) < 1) (R : V) :
    logDiversity G Q R
      = ruleEntropy G Q R
        + ∑ p : G.Production R, Q R p * Real.log (∏ S : V, diversity G Q S ^ G.mult R p S) := by
  have h1 : ∀ p : G.Production R,
      Q R p * Real.log (∏ S : V, diversity G Q S ^ G.mult R p S)
        = ∑ S : V, Q R p * ((G.mult R p S : ℝ) * logDiversity G Q S) := fun p => by
    rw [log_prod_pow_diversity G Q R p, Finset.mul_sum]
  have h2 : ∑ p : G.Production R, Q R p * Real.log (∏ S : V, diversity G Q S ^ G.mult R p S)
      = ∑ S : V, G.meanMatrix Q R S * logDiversity G Q S := by
    rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Skeleton.meanMatrix_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [logDiversity_apply_eq_add_sum G Q hrho R, h2]

/-- **THE MASTER IDENTITY.** A rule's walk count is the exponential of its own
row entropy less the row-weighted mean of the logarithms of the base solved charges through its
productions.

The identity is exact and has no hypothesis on the reference structure. It comes
from one equation: a production's own share times the base solved charge through it is the rule's
equal share, so the logarithms of the two add to minus the logarithm of the rule's
walk count, at every production; averaging under the rule's own law turns the
first summand into the row entropy and the second into the mean log of the base solved charge
through a production.

Everything the module proves about the walk count is this identity read against the base solved
charge through a production at an exit, where it equals the charge. Here `G` is productive and the
field `e` is strictly positive. -/
theorem log_walkCount_eq_ruleEntropy_sub (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive) (R : V) :
    Real.log (Condensation.walkCount G (Condensation.baseChargedLfp G e) R)
      = ruleEntropy G (Condensation.baseAssign G e) R
        - ∑ p : G.Production R, Condensation.baseAssign G e R p
            * Real.log (Condensation.baseProdCharge G e (Condensation.baseChargedLfp G
                e) R p) := by
  have hWn : ∀ S : V, 0 ≤ Condensation.baseChargedLfp G e S := fun S =>
    (Condensation.baseChargedLfp_pos G e he hG S).le
  have hkey : ∀ p : G.Production R,
      Condensation.baseAssign G e R p
          * (Real.log (Condensation.baseAssign G e R p)
            + Real.log (Condensation.baseProdCharge G e
                (Condensation.baseChargedLfp G e) R p))
        = Condensation.baseAssign G e R p
            * -Real.log (Condensation.walkCount G (Condensation.baseChargedLfp G e) R) := by
    intro p
    have hwpos := Condensation.baseProdCharge_pos G e he hWn R p
    have hprod : Condensation.baseAssign G e R p
        * Condensation.baseProdCharge G e (Condensation.baseChargedLfp G e) R p
          = Condensation.baseChargedLfp G e R / (G.n R : ℝ) :=
      div_mul_cancel₀ _ hwpos.ne'
    have hlog : Real.log (Condensation.baseAssign G e R p)
          + Real.log (Condensation.baseProdCharge G e
              (Condensation.baseChargedLfp G e) R p)
        = -Real.log (Condensation.walkCount G (Condensation.baseChargedLfp G e) R) := by
      rw [← Real.log_mul (Condensation.baseAssign_pos G e he hG R p).ne' hwpos.ne', hprod,
        Condensation.walkCount, ← Real.log_inv, inv_div]
    rw [hlog]
  have hsum : ∑ p : G.Production R, Condensation.baseAssign G e R p
        * (Real.log (Condensation.baseAssign G e R p)
          + Real.log (Condensation.baseProdCharge G e
              (Condensation.baseChargedLfp G e) R p))
      = -Real.log (Condensation.walkCount G (Condensation.baseChargedLfp G e) R) := by
    rw [Finset.sum_congr rfl fun p _ => hkey p, ← Finset.sum_mul,
      Condensation.sum_baseAssign G e he hG R, one_mul]
  have hsplit : ∑ p : G.Production R, Condensation.baseAssign G e R p
        * (Real.log (Condensation.baseAssign G e R p)
          + Real.log (Condensation.baseProdCharge G e
              (Condensation.baseChargedLfp G e) R p))
      = (∑ p : G.Production R, Condensation.baseAssign G e R p
            * Real.log (Condensation.baseAssign G e R p))
        + ∑ p : G.Production R, Condensation.baseAssign G e R p
            * Real.log (Condensation.baseProdCharge G e (Condensation.baseChargedLfp G
                e) R p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hent : ruleEntropy G (Condensation.baseAssign G e) R
      = -∑ p : G.Production R, Condensation.baseAssign G e R p
          * Real.log (Condensation.baseAssign G e R p) := by
    rw [ruleEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.negMulLog]
    ring
  rw [hsplit] at hsum
  rw [hent]
  linear_combination hsum

/-! ### The acyclic coincidence -/

/-- At a field which is its own base law's diversity, the product of the
diversities behind an exit is what the charged base prices that exit at. -/
theorem prod_pow_diversity_eq_below_of_isExit (G : Skeleton V) (e : V → ℝ)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    {p : G.Production R} (hp : Condensation.IsExit G R p) :
    (∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S)
      = Condensation.below G e R p := by
  have hEq : diversity G (Condensation.baseAssign G e) = e := funext fun S => (hfe S).symm
  rw [← below_eq_prod_of_isExit G (diversity G (Condensation.baseAssign G e)) hp, hEq]

end DerivationLaw

namespace Condensation

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton
open PricedGrammars.Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The master identity at an all-exit rule.** Every base solved charge through a production there
is the production's charge, whose logarithm is minus the logarithm of what stands below it, so the
subtraction turns into an addition and the identity reads entirely in terms of the charged base's
own pricing. Here `G` is productive and the field `e` is strictly positive. -/
theorem log_walkCount_eq_add_sum_log_below_of_forall_isExit (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive) {R : V}
    (hR : ∀ p : G.Production R, Condensation.IsExit G R p) :
    Real.log (Condensation.walkCount G (Condensation.baseChargedLfp G e) R)
      = ruleEntropy G (Condensation.baseAssign G e) R
        + ∑ p : G.Production R, Condensation.baseAssign G e R p
            * Real.log (Condensation.below G e R p) := by
  have h : ∀ p : G.Production R,
      Condensation.baseAssign G e R p
          * Real.log (Condensation.baseProdCharge G e
              (Condensation.baseChargedLfp G e) R p)
        = -(Condensation.baseAssign G e R p * Real.log (Condensation.below G e R p)) := by
    intro p
    rw [Condensation.baseProdCharge_exit_eq_charge G e (hR p),
        Condensation.charge, Real.log_inv]
    ring
  rw [log_walkCount_eq_ruleEntropy_sub G e he hG R,
    Finset.sum_congr rfl fun p _ => h p, Finset.sum_neg_distrib]
  ring

/-- A rule's walk count is strictly positive. Here `G` is productive and the field `e` is strictly
positive. -/
theorem walkCount_pos (G : Skeleton V) (e : V → ℝ) (he : ∀ S : V, 0 < e S)
    (hG : G.Productive) (R : V) :
    0 < Condensation.walkCount G (Condensation.baseChargedLfp G e) R :=
  div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ((fun S => G.n_ne_zero S) R)))
    (Condensation.baseChargedLfp_pos G e he hG R)

end Condensation

namespace DerivationLaw

open PricedGrammars.DerivationLaw PricedGrammars.Skeleton
open PricedGrammars.Condensation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The coincidence, in the form the proof actually needs.** At a rule all of whose productions
leave their component, and at which the diversities behind each production multiply to exactly what
the charged base prices it at, the rule's diversity is its walk count. The two sides are the same
master identity. Here `G` is productive and the field `e` is strictly positive. -/
theorem diversity_eq_walkCount_of_forall_isExit_of_eq_below (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive) {R : V}
    (hR : ∀ p : G.Production R, Condensation.IsExit G R p)
    (hbelow : ∀ p : G.Production R,
      (∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S)
        = Condensation.below G e R p) :
    diversity G (Condensation.baseAssign G e) R
      = Condensation.walkCount G (Condensation.baseChargedLfp G e) R := by
  have : Nonempty V := ⟨R⟩
  have hrho := Condensation.chargedBase_rho_lt_one G e he hG
  have hy := logDiversity_eq_add_sum_log_prod G (Condensation.baseAssign G e) hrho R
  have hsum : ∑ p : G.Production R, Condensation.baseAssign G e R p
        * Real.log (∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S)
      = ∑ p : G.Production R, Condensation.baseAssign G e R p
        * Real.log (Condensation.below G e R p) :=
    Finset.sum_congr rfl fun p _ => by rw [hbelow p]
  rw [hsum] at hy
  rw [diversity, hy, ← log_walkCount_eq_add_sum_log_below_of_forall_isExit G e he hG hR,
    Real.exp_log (walkCount_pos G e he hG R)]

/-- **At an all-exit rule the diversity is the rule's walk count**, at a field which is its own base
law's diversity. Here `G` is productive and the field `e` is strictly positive. -/
theorem diversity_eq_walkCount_of_forall_isExit (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    (hR : ∀ p : G.Production R, Condensation.IsExit G R p) :
    diversity G (Condensation.baseAssign G e) R
      = Condensation.walkCount G (Condensation.baseChargedLfp G e) R :=
  diversity_eq_walkCount_of_forall_isExit_of_eq_below G e he hG hR fun p =>
    prod_pow_diversity_eq_below_of_isExit G e hfe (hR p)

/-- **And it satisfies the recursion over the productions**: the rule's diversity is the total, over
its productions, of the products of the diversities behind them. Here `G` is productive, every
production of `R` is an exit, and the field `e` is strictly positive and equal at every rule to the
diversity of its own base law. -/
theorem diversity_eq_sum_prod_pow_of_forall_isExit (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    (hR : ∀ p : G.Production R, Condensation.IsExit G R p) :
    diversity G (Condensation.baseAssign G e) R
      = ∑ p : G.Production R,
          ∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S := by
  have hcount := (Condensation.chargedBase_acyclic_eq_count G e he
    (Condensation.basePhi_baseChargedLfp G e he hG) hR).2
  rw [diversity_eq_walkCount_of_forall_isExit G e he hG hfe hR, hcount]
  exact (Finset.sum_congr rfl fun p _ =>
    prod_pow_diversity_eq_below_of_isExit G e hfe (hR p)).symm

/-- **The base law prices a production in proportion to what it carries.** At an all-exit rule a
production's share of the rule, multiplied by the rule's own diversity, is exactly the product of
the diversities behind that production. This is what "uniform over the derivations" says at the
level of one row: the shares stand in the ratios of what the productions carry, with the rule's
diversity as the common total. Here `G` is productive and the field `e` is strictly positive and
equal at every rule to the diversity of its own base law. -/
theorem baseAssign_mul_diversity_eq_prod_pow_of_forall_isExit (G : Skeleton V)
    (e : V → ℝ) (he : ∀ S : V, 0 < e S)
    (hG : G.Productive) (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S)
    {R : V} (hR : ∀ p : G.Production R, Condensation.IsExit G R p) (p : G.Production R) :
    Condensation.baseAssign G e R p * diversity G (Condensation.baseAssign G e) R
      = ∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S := by
  have : Nonempty (G.Production R) := G.nonempty _
  have hB : 0 < ∑ q : G.Production R, Condensation.below G e R q :=
    Finset.sum_pos (fun q _ => Condensation.below_pos G e he R q) Finset.univ_nonempty
  have hcount := Condensation.chargedBase_acyclic_eq_count G e he
    (Condensation.basePhi_baseChargedLfp G e he hG) hR
  have hD : diversity G (Condensation.baseAssign G e) R
      = ∑ q : G.Production R, Condensation.below G e R q := by
    rw [diversity_eq_walkCount_of_forall_isExit G e he hG hfe hR, hcount.2]
  have hoa : Condensation.baseAssign G e R p
      = Condensation.baseP G e (Condensation.baseChargedLfp G e) R p := rfl
  rw [prod_pow_diversity_eq_below_of_isExit G e hfe (hR p), hD, hoa, hcount.1 p]
  exact div_mul_cancel₀ _ hB.ne'

/-- **THE ACYCLIC COINCIDENCE.** On a productive grammar, at a positive
field equal at every rule to its own base law's diversity: if every rule in a rule's own
down-closure has a singleton component and does not reference itself — so that nothing
reachable from the rule can return to its own component — then at every rule of that
closure the diversity is the rule's walk count, and it satisfies the recursion over
the productions.

The hypothesis is **transitive** by construction: it is a condition on the whole
down-closure, not on the rule alone, and the conclusion is likewise stated at every
rule of that closure. That is what makes the recursion determine the values there,
rather than merely relate them at one rule. -/
theorem diversity_eq_walkCount_of_acyclicBelow (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive)
    (hfe : ∀ S : V, e S = diversity G (Condensation.baseAssign G e) S) {R : V}
    (hacyc : ∀ T ∈ downClosure G {R}, Condensation.IsAcyclicComponent G T) {T : V}
    (hT : T ∈ downClosure G {R}) :
    diversity G (Condensation.baseAssign G e) T
        = Condensation.walkCount G (Condensation.baseChargedLfp G e) T ∧
      diversity G (Condensation.baseAssign G e) T
        = ∑ p : G.Production T,
            ∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult T p S := by
  have hexit : ∀ p : G.Production T, Condensation.IsExit G T p :=
    isExit_of_isAcyclicComponent G (hacyc T hT)
  exact ⟨diversity_eq_walkCount_of_forall_isExit G e he hG hfe hexit,
    diversity_eq_sum_prod_pow_of_forall_isExit G e he hG hfe hexit⟩

/-- **At a rule that references nothing, both are the number of its productions.** Nothing stands
below any of them, so the base law is the equal share, the row entropy is the logarithm of the
out-degree, and the log-diversity has nothing further to add. This needs no fixed-point hypothesis
at all: at such a rule the two sides of the coincidence are one whatever the field is. Here `G` is
productive and the field `e` is strictly positive. -/
theorem diversity_eq_walkCount_of_forall_mult_eq_zero (G : Skeleton V) (e : V → ℝ)
    (he : ∀ S : V, 0 < e S) (hG : G.Productive) {R : V}
    (hz : ∀ (p : G.Production R) (S : V), G.mult R p S = 0) :
    diversity G (Condensation.baseAssign G e) R
        = Condensation.walkCount G (Condensation.baseChargedLfp G e) R ∧
      diversity G (Condensation.baseAssign G e) R = (G.n R : ℝ) := by
  have hR : ∀ p : G.Production R, Condensation.IsExit G R p := fun p =>
    isExit_of_forall_mult_eq_zero G (hz p)
  have hb : ∀ p : G.Production R, Condensation.below G e R p = 1 := fun p =>
    Finset.prod_eq_one fun S _ => by rw [hz p S, pow_zero]
  have hbelow : ∀ p : G.Production R,
      (∏ S : V, diversity G (Condensation.baseAssign G e) S ^ G.mult R p S)
        = Condensation.below G e R p := fun p => by
    rw [hb p]
    exact Finset.prod_eq_one fun S _ => by rw [hz p S, pow_zero]
  have heq := diversity_eq_walkCount_of_forall_isExit_of_eq_below G e he hG hR hbelow
  refine ⟨heq, ?_⟩
  have hcount := (Condensation.chargedBase_acyclic_eq_count G e he
    (Condensation.basePhi_baseChargedLfp G e he hG) hR).2
  have hones : ∑ p : G.Production R, Condensation.below G e R p
      = ∑ _p : G.Production R, (1 : ℝ) := Finset.sum_congr rfl fun p _ => hb p
  rw [heq, hcount, hones, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Skeleton.n]

end DerivationLaw

end PricedGrammars
