/-
Copyright (c) 2026 Matthew T. Reynolds. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew T. Reynolds
-/
module

public import PricedGrammars.Charge.ExportCharge
public import PricedGrammars.ChargedOperator.Convergence
import Mathlib.Algebra.Order.Star.Real
import PricedGrammars.ChargedOperator.Productivity

/-!
# The charged base of a skeleton

The **charged base** prices the productions of a rule so that the probability
of an exit stands in the ratio of what the space behind it exports. This module
builds the object and identifies it, on the nose, with the charge-general
equal-share solve of `ProductionCharge` run on a cut skeleton.

## The construction

Fix a strictly positive **export vector** `pool : V → ℝ`: `pool S` is what the
rule `S` exports upward, a measure of how much lies behind it. Each rule `R`
carries
its strongly connected component `component G R` in the *dependency graph* `Refs G`
(`R` references `S` when some production of `R` has `S` among its
references); a production is a **stay** when it references its own component and
an **exit** otherwise. A production's off-component references are collapsed into
one scalar,

* `below G pool R p` — the product of `pool S ^ c_p(S)` over `S ∉ component G R`;
* `charge G pool R p` — its reciprocal;

so a production is charged the reciprocal of what its references export. The base
production charge, operator and assignment are

* `baseProdCharge G pool x R p = charge G pool R p + Σ_{S ∈ component G R} c_p(S)·x S`;
* `basePhi G pool x R = n_R / Σ_p (baseProdCharge G pool x R p)⁻¹`;
* `baseP G pool Γ R p = (Γ R / n_R) / baseProdCharge G pool Γ R p`;
* `walkCount G x R = n_R / x R`, the count the base reads at `R`: at a fixed point and a
  rule all of whose productions are exits it is `Σ_p below G pool R p`
  (`chargedBase_acyclic_eq_count`).

## Main definitions

The dependency graph `Condensation.Refs`, its components `Condensation.component`, stays and exits
(`Condensation.IsStay`, `Condensation.IsExit`, `Condensation.HasExit`), the stay multiplicity
`Condensation.stayMult`, the count below a production `Condensation.below` and the cut skeleton
`Condensation.cutGraph` are in `PricedGrammars.Skeleton.ReferenceComponents`; the
charge `Condensation.charge` is in `PricedGrammars.Charge.ExportCharge`.

* `baseProdCharge` — the base production charge at a state: its charge
  plus the in-component part of the state.
* `basePhi` — the base operator: the harmonic mean of the base production charges over a
  rule's productions.
* `baseP` — the base assignment induced by a state, priced in inverse base
  production charge.
* `walkCount` — the count a rule reads at a state, `n_R / x R`.
* `costGraph` — the cost-channel skeleton: the cut skeleton whose traversal
  cost carries the charge divided by an admissible scale.
* `cmin` — the least charge over all productions, the admissible scale the
  base from-zero solve is defined at.
* `baseChargedLfp` — the base from-zero solve: the cut skeleton's charged fixed point.

## Main results

* `chargedBase_eq_cutSolve` (with `baseProdCharge_eq_prodCharge`,
  `basePhi_eq_chargedPhi`, `baseP_eq_chargedP`) — the base objects **are** the
  charge-general objects of `ProductionCharge` on `cutGraph G` at the
  charge `charge G pool`. Everything proved there and in
  `ChargedWellPosed` applies verbatim.
* `chargedBase_acyclic_eq_count` — at a strictly positive export vector and a fixed point of the
  base operator, at a rule all of whose productions are exits the assignment is the normalized
  `below` vector and the rule's walk count is `Σ_p below G pool R p`.
* `isChargedFixedPoint_cut_baseChargedLfp`, `basePhi_baseChargedLfp`,
  `baseChargedLfp_pos`, `baseChargedLfp_eq_of_fixedPoint` — on a productive skeleton
  with a strictly positive export vector, the base solved-charge vector is a fixed point of the
  base operator (a charged fixed point of the cut); it is strictly positive and,
  on a nonempty skeleton, every nonnegative fixed point equals it.
* `baseP_exit_eq`, `baseProdCharge_exit_eq_charge` — an exit is priced at its charge,
  so exit probabilities stand in the ratios of the counts behind them.

## Modeling decisions

* **`component G R` is a component of the dependency graph, taken as a `Finset`.**
  `R` is always a member (`Condensation.mem_component_self`), so a rule on no cycle and with no
  self-reference has the singleton component `{R}` and every one of its
  productions is an exit; the acyclic case is then the empty in-component sum of
  `baseProdCharge`, not a separate law.
* **The cut skeleton deletes the off-component references instead of redirecting
  them.** `cutGraph G` keeps `G`'s productions and out-degrees and zeroes the
  multiplicity of every off-component reference; the state enters the base production charge only
  through the in-component sum of `baseProdCharge`. Out-degrees are what the harmonic mean
  is taken over, and they are untouched.
* **The charge is carried across from `G` by fiat**, not recomputed on the
  cut: `charge G pool` is defined from `G.mult` and `pool`, and `cutGraph G` is
  used here as the carrier of the equal-share solve.
* **`G.cost` is ignored by the construction.** The charge replaces the step
  charge outright, which is exactly what `prodCharge` does; `cutGraph G`
  therefore carries `cost = 0`.
* **The cost channel is a computation strategy, not part of the object.**
  `costGraph G pool c` is the cut skeleton whose step charge is `charge / c`
  (`costGraph_stepCharge`), so that the stock harmonic theory — `stepChargedLfp`, its
  fixed-point equation, convergence from `0`, fair schedules — transports
  through `chargedPhi_cut_eq_smul_Phi_costGraph`. Its `cost` field is written
  with a `max 0` so that the skeleton is defined for every `c`; under
  `0 < c ≤ charge` the `max` is inert. `baseChargedLfp G pool` is defined at the
  particular admissible value `cmin G pool`, but is characterized by
  `baseChargedLfp_eq_of_fixedPoint` without reference to it.
* **`pool` is a free strictly positive export vector.** Only its values *off* a
  rule's component are
  ever read, through `below`. Whether `pool` is consistent with the solve is a
  global question about the whole skeleton and is not a hypothesis of anything
  here.
* **Equal shares.** `baseP` prices every production of a rule at an equal share, `Γ R / n_R`
  divided by the production's base production charge: the base is the pricing at the flat share
  vector and the charge `charge G pool`.

## Scope

Existence and uniqueness (`basePhi_baseChargedLfp`, `baseChargedLfp_eq_of_fixedPoint`)
need a strictly positive export vector and productivity of every rule, uniqueness also a
nonempty skeleton; no convergence of an iteration is proved here. The acyclic count
(`chargedBase_acyclic_eq_count`) needs a positive export vector and a fixed
point; the exit identities (`baseP_exit_eq`, `baseProdCharge_exit_eq_charge`) hold at every
state with no hypothesis on `pool`. Only the flat share vector is treated, and only the charge
read off `pool`: the skeleton's own traversal cost plays no part. This module does not itself prove
that the base assignment rows sum to one or that the base law is subcritical;
`chargedBase_eq_cutSolve` transfers what the charged layer (`ProductionCharge`,
`ChargedWellPosed`) proves. Whether `pool` agrees with the counts the solve produces is not
addressed.
-/

@[expose] public section

open scoped BigOperators Topology

open Filter

namespace PricedGrammars

namespace Condensation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Skeleton V)
variable (pool : V → ℝ)

/-! ### The base production charge, operator, assignment and walk count -/

/-- The **base production charge** of a production at a state: its charge `charge G pool` plus the
continuation over its in-component references. -/
noncomputable def baseProdCharge (x : V → ℝ) (R : V) (p : G.Production R) : ℝ :=
  charge G pool R p + ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S

/-- The **base operator**: the harmonic mean of the base production charges over a
rule's productions. JUNK VALUE: a production with base charge `0` enters the sum as `0`, not `⊤`. -/
noncomputable def basePhi (x : V → ℝ) (R : V) : ℝ :=
  (G.n R : ℝ) / ∑ p : G.Production R, (baseProdCharge G pool x R p)⁻¹

/-- The **base assignment** induced by a state: probability priced in inverse
proportion to the base production charge, at equal shares `Γ R / n_R`. JUNK VALUE: `0` where the
base production charge is `0`. -/
noncomputable def baseP (Γ : V → ℝ) (R : V) (p : G.Production R) : ℝ :=
  (Γ R / (G.n R : ℝ)) / baseProdCharge G pool Γ R p

/-- The **walk count** a rule reads at a state: `n_R / x R`, at any state `x`. At the solve of the
Diversity base on a productive skeleton, at a rule with no cycle below, it is the number of complete
derivations from the rule (`PricedGrammars.Skeleton.diversityExportVector_acyclicBelow_count`); no
such reading is claimed at another state or at a rule that reaches a cycle. JUNK VALUE: `0` where
`x R = 0`. -/
noncomputable def walkCount (x : V → ℝ) (R : V) : ℝ := (G.n R : ℝ) / x R

/-! ### The cut identities

The base objects are the charge-general objects of `ProductionCharge` on
`cutGraph G`, at the charge `charge G pool`. -/

/-- The base production charge is the charged production charge of the cut skeleton at the charge
`charge G pool`. -/
theorem baseProdCharge_eq_prodCharge (x : V → ℝ) (R : V) (p : G.Production R) :
    baseProdCharge G pool x R p = (cutGraph G).prodCharge (charge G pool) x p := by
  change charge G pool R p + ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S
      = charge G pool R p + ∑ S, ((cutGraph G).mult R p S : ℝ) * x S
  congr 1
  rw [← Finset.filter_univ_mem (component G R), Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : S ∈ component G R
  · rw [if_pos h, cutGraph_mult_of_mem G p h]
  · rw [if_neg h, cutGraph_mult_of_not_mem G p h, Nat.cast_zero, zero_mul]

/-- The base operator is the charged operator of the cut skeleton at the charge `charge G pool`. -/
theorem basePhi_eq_chargedPhi (x : V → ℝ) (R : V) :
    basePhi G pool x R = (cutGraph G).chargedPhi (charge G pool) x R := by
  have h2 : (cutGraph G).chargedPhi (charge G pool) x R
      = (G.n R : ℝ)
          / ∑ p : G.Production R, ((cutGraph G).prodCharge (charge G pool) x p)⁻¹ :=
    Skeleton.chargedPhi_apply
  rw [basePhi, h2]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by rw [baseProdCharge_eq_prodCharge]

/-- The base assignment is the charged assignment of the cut skeleton at the charge `charge G pool`.
-/
theorem baseP_eq_chargedP (Γ : V → ℝ) (R : V) (p : G.Production R) :
    baseP G pool Γ R p = (cutGraph G).chargedP (charge G pool) Γ p := by
  change (Γ R / (G.n R : ℝ)) / baseProdCharge G pool Γ R p
      = Γ R / ((G.n R : ℝ) * (cutGraph G).prodCharge (charge G pool) Γ p)
  rw [baseProdCharge_eq_prodCharge, div_div]

/-- **The charged base is one charged equal-share solve.** The base operator
and the base assignment are the charge-general operator and assignment of
`ProductionCharge`, run on the cut skeleton at the charge carried across
from `G`. Every result of the charged layer therefore applies to the charged
base verbatim. -/
theorem chargedBase_eq_cutSolve :
    (∀ (x : V → ℝ) (R : V),
        basePhi G pool x R = (cutGraph G).chargedPhi (charge G pool) x R) ∧
      ∀ (x : V → ℝ) (R : V) (p : G.Production R),
        baseP G pool x R p = (cutGraph G).chargedP (charge G pool) x p :=
  ⟨basePhi_eq_chargedPhi G pool, baseP_eq_chargedP G pool⟩

/-- The base production charge is positive at a nonnegative state. Here the export vector is
strictly positive. -/
lemma baseProdCharge_pos (hpool : ∀ S, 0 < pool S) {x : V → ℝ} (hx : ∀ S, 0 ≤ x S)
    (R : V) (p : G.Production R) : 0 < baseProdCharge G pool x R p := by
  have h : 0 ≤ ∑ S ∈ component G R, (G.mult R p S : ℝ) * x S :=
    Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (hx S)
  have hc := charge_pos G pool hpool R p
  simp only [baseProdCharge]
  linarith

/-! ### The cost channel

The cut skeleton solved at the charge is the stock harmonic system of a skeleton
whose step charge is `charge / c`, rescaled by `c`. This is the transport
through which the harmonic theory — `stepChargedLfp`, its fixed-point equation,
convergence from `0`, fair schedules — reaches the charged base. -/

/-- The **cost-channel skeleton**: the cut skeleton carrying the traversal cost that makes its step
charge `charge / c`. The `max 0` keeps the definition total in `c`; at a strictly positive export
vector it is inert exactly when `0 < c ≤ charge` everywhere, which is the only regime in which the
skeleton is used. -/
noncomputable def costGraph (c : ℝ) : Skeleton V :=
  { cutGraph G with
    cost := fun R p => max 0 (charge G pool R p / c - 1)
    cost_nonneg := fun _ _ => le_max_left _ _ }

/-- **The cost channel carries the charge.** At an admissible scale, positive and at most every
charge `charge G pool`, the step charge of the cost-channel skeleton is the charge divided by that
scale. -/
theorem costGraph_stepCharge {c : ℝ} (hc : 0 < c)
    (hle : ∀ (R : V) (p : G.Production R), c ≤ charge G pool R p) (R : V)
    (p : G.Production R) :
    (costGraph G pool c).stepCharge R p = charge G pool R p / c := by
  have h1 : (1 : ℝ) ≤ charge G pool R p / c := by
    rw [le_div_iff₀ hc]
    simpa using hle R p
  change 1 + max 0 (charge G pool R p / c - 1) = charge G pool R p / c
  rw [max_eq_right (by linarith)]
  ring

/-- **The cost-channel transport.** The charged operator of the cut skeleton at the charge
`charge G pool`, read at a state scaled by an admissible `c` (positive and at most every such
charge), is `c` times the plain operator `Φ` of the cost-channel skeleton. The whole harmonic theory
transports across this identity. -/
theorem chargedPhi_cut_eq_smul_Phi_costGraph {c : ℝ} (hc : 0 < c)
    (hle : ∀ (R : V) (p : G.Production R), c ≤ charge G pool R p) (x : V → ℝ)
    (R : V) :
    (cutGraph G).chargedPhi (charge G pool) (fun S => c * x S) R
      = c * (costGraph G pool c).Φ x R := by
  have hstep : (fun (T : V) (q : (costGraph G pool c).Production T) =>
      c * (costGraph G pool c).stepCharge T q) = charge G pool := by
    funext T q
    rw [costGraph_stepCharge G pool hc hle T q]
    field_simp
  have h := Skeleton.chargedPhi_smul (G := costGraph G pool c)
    (costGraph G pool c).stepCharge x hc R
  rw [hstep] at h
  exact h

/-- **The cost-channel skeleton is productive whenever `G` is.** -/
lemma costGraph_productive (hG : G.Productive) (c : ℝ) :
    (costGraph G pool c).Productive :=
  fun R => isProductive_of_productionMap G (H := costGraph G pool c) (fun _ p => p)
    (fun R p S hS => by
      by_cases h : S ∈ component G R
      · rwa [show (costGraph G pool c).mult R p S = G.mult R p S from
          cutGraph_mult_of_mem G p h] at hS
      · exact absurd (show (costGraph G pool c).mult R p S = 0 from
          cutGraph_mult_of_not_mem G p h) hS)
    (hG R)

/-- The **least charge** of the skeleton: an admissible scale for the cost
channel, chosen once. Which admissible scale is used is a computation
strategy — every statement about the charged base is proved at an arbitrary
admissible scale — so the value `1` taken on a skeleton with no productions at
all is a junk value and is never read. -/
noncomputable def cmin : ℝ :=
  if h : (Finset.univ : Finset (Σ R : V, G.Production R)).Nonempty then
    Finset.univ.inf' h (fun q => charge G pool q.1 q.2)
  else 1

/-- The least charge is a lower bound for every charge. -/
lemma cmin_le_charge (R : V) (p : G.Production R) : cmin G pool ≤ charge G pool R p := by
  have hne : (Finset.univ : Finset (Σ T : V, G.Production T)).Nonempty :=
    ⟨⟨R, p⟩, Finset.mem_univ _⟩
  have h1 : cmin G pool
      = Finset.univ.inf' hne
          (fun q : Σ T : V, G.Production T => charge G pool q.1 q.2) := dif_pos hne
  have h2 : Finset.univ.inf' hne
      (fun q : Σ T : V, G.Production T => charge G pool q.1 q.2)
      ≤ charge G pool R p :=
    Finset.inf'_le _ (Finset.mem_univ (⟨R, p⟩ : Σ T : V, G.Production T))
  exact h1.trans_le h2

/-- The least charge is positive when the exports are. -/
lemma cmin_pos (hpool : ∀ S, 0 < pool S) : 0 < cmin G pool := by
  rw [cmin]
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    exact fun q _ => charge_pos G pool hpool q.1 q.2
  · exact one_pos

/-- **The base from-zero solve.** The cut skeleton's from-zero solve, obtained through the cost
channel at the least charge. On a productive skeleton with a strictly positive export vector it is a
fixed point of the base operator (`basePhi_baseChargedLfp`), and on a nonempty one
`baseChargedLfp_eq_of_fixedPoint` characterizes it without reference to that choice. -/
noncomputable def baseChargedLfp : V → ℝ :=
  fun S => cmin G pool * (costGraph G pool (cmin G pool)).stepChargedLfp S

/-! ### The operator: monotonicity and strict subhomogeneity -/

/-- The cut skeleton's charged production charge at the charge `charge G pool` is positive at a
nonnegative state. Here the export vector is strictly positive. -/
lemma prodCharge_cut_pos (hpool : ∀ S, 0 < pool S) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (R : V) (p : G.Production R) :
    0 < (cutGraph G).prodCharge (charge G pool) x p := by
  have h := baseProdCharge_eq_prodCharge G pool x R p
  have hp := baseProdCharge_pos G pool hpool hx R p
  linarith

/-- The base operator is positive at every rule and nonnegative state. Here the export vector is
strictly positive. -/
lemma basePhi_pos (hpool : ∀ S, 0 < pool S)
    {x : V → ℝ} (hx : ∀ S, 0 ≤ x S) (R : V) : 0 < basePhi G pool x R := by
  have h := Skeleton.chargedPhi_pos (G := cutGraph G) (γ := charge G pool)
    (x := x)
    (prodCharge_cut_pos G pool hpool hx R)
  have e := basePhi_eq_chargedPhi G pool x R
  linarith

/-! ### Existence and uniqueness -/

/-- **The base solved-charge vector is a charged fixed point of the cut skeleton** — the form the
results of the charged layer take as hypothesis. Here `G` is productive and `pool` is strictly
positive. -/
theorem isChargedFixedPoint_cut_baseChargedLfp (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) :
    (cutGraph G).IsChargedFixedPoint (charge G pool) (baseChargedLfp G pool) := by
  intro R
  have hc := cmin_pos G pool hpool
  have hle := cmin_le_charge G pool
  have h := chargedPhi_cut_eq_smul_Phi_costGraph G pool hc hle
    (costGraph G pool (cmin G pool)).stepChargedLfp R
  have hfix := (costGraph G pool (cmin G pool)).isFixedPoint_stepChargedLfp
    (costGraph_productive G pool hG (cmin G pool)) R
  change (cutGraph G).chargedPhi (charge G pool)
      (fun S => cmin G pool * (costGraph G pool (cmin G pool)).stepChargedLfp S) R
    = cmin G pool * (costGraph G pool (cmin G pool)).stepChargedLfp R
  rw [h, hfix]

/-- The base solved-charge vector is a fixed point of the base operator. Here `G` is productive and
`pool` is strictly positive. -/
theorem basePhi_baseChargedLfp (hpool : ∀ S, 0 < pool S) (hG : G.Productive) (R : V) :
    basePhi G pool (baseChargedLfp G pool) R = baseChargedLfp G pool R := by
  have h := isChargedFixedPoint_cut_baseChargedLfp G pool hpool hG R
  have e := basePhi_eq_chargedPhi G pool (baseChargedLfp G pool) R
  linarith

/-- **The base solved-charge vector is strictly positive.** Here `G` is productive and `pool` is
strictly positive. -/
theorem baseChargedLfp_pos (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) (R : V) : 0 < baseChargedLfp G pool R := by
  have hc := cmin_pos G pool hpool
  have h1 : (1 : ℝ) ≤ (costGraph G pool (cmin G pool)).stepChargedLfp R :=
    (costGraph G pool (cmin G pool)).one_le_stepChargedLfp_of_productive
      (costGraph_productive G pool hG (cmin G pool))
  change 0 < cmin G pool * (costGraph G pool (cmin G pool)).stepChargedLfp R
  nlinarith

/-- **Uniqueness.** Every nonnegative fixed point of the base operator is the base solved-charge
vector. Here `G` is productive and `pool` is strictly positive. -/
theorem baseChargedLfp_eq_of_fixedPoint [Nonempty V] (hpool : ∀ S, 0 < pool S)
    (hG : G.Productive) {x : V → ℝ}
    (hx : ∀ S, 0 ≤ x S) (hfix : ∀ R, basePhi G pool x R = x R) :
    baseChargedLfp G pool = x := by
  have hxpos : ∀ S, 0 < x S := by
    intro S
    have h := basePhi_pos G pool hpool hx S
    have := hfix S
    linarith
  have hxfix : (cutGraph G).IsChargedFixedPoint (charge G pool) x := by
    intro R
    have e := basePhi_eq_chargedPhi G pool x R
    have := hfix R
    linarith
  have hreach : ∀ R, (cutGraph G).ReachesCharged (charge G pool) R := fun R =>
    Skeleton.IsProductive.reachesCharged (G := cutGraph G)
      (charge_nonneg G pool hpool)
      (noFreeDerivation_charge G pool hpool) (cutGraph_productive G hG R)
  exact Skeleton.chargedFixedPoint_unique (G := cutGraph G)
    (charge_nonneg G pool hpool) hreach
    (baseChargedLfp_pos G pool hpool hG) hxpos
    (prodCharge_cut_pos G pool hpool
      (fun S => (baseChargedLfp_pos G pool hpool hG S).le))
    (prodCharge_cut_pos G pool hpool (fun S => (hxpos S).le))
    (isChargedFixedPoint_cut_baseChargedLfp G pool hpool hG) hxfix

/-! ### Exits: what the base prices them at -/

/-- **An exit is priced at its charge.** An exit references nothing in its own
component, so its in-component sum is empty and its base production charge is its charge — at
every state. -/
theorem baseProdCharge_exit_eq_charge {R : V} {p : G.Production R} (hp : IsExit G R p)
    (x : V → ℝ) : baseProdCharge G pool x R p = charge G pool R p := by
  have h : ∀ S ∈ component G R, (G.mult R p S : ℝ) * x S = 0 := by
    intro S hS
    have hz : G.mult R p S = 0 := by
      by_contra hne
      exact hp ⟨S, hS, hne⟩
    simp [hz]
  simp only [baseProdCharge, Finset.sum_eq_zero h, add_zero]

/-- **Exit probabilities stand in the ratios of the counts behind them, at equal shares**: an exit's
base probability is `below G pool R p` times `x R / n_R`, at every state. -/
theorem baseP_exit_eq (x : V → ℝ) {R : V} {p : G.Production R} (hp : IsExit G R p) :
    baseP G pool x R p = below G pool R p * (x R / (G.n R : ℝ)) := by
  have h : baseP G pool x R p = (x R / (G.n R : ℝ)) / charge G pool R p := by
    rw [baseP, baseProdCharge_exit_eq_charge G pool hp]
  rw [h, charge, div_eq_mul_inv, inv_inv]
  ring

/-- **The acyclic case is the degenerate instance of the same law.** At a rule all of whose
productions are exits — in particular at a rule whose component is `{R}` and which does not
reference itself — on a skeleton, any fixed point of the base operator makes the base assignment the
normalized vector of counts, and the rule's walk count is their sum. Nothing here is a separate
treatment of the acyclic layer: it is what the equal-share law does when the in-component sum is
empty. Here the export vector is strictly positive. -/
theorem chargedBase_acyclic_eq_count (hpool : ∀ S, 0 < pool S)
    {Γ : V → ℝ}
    (hfix : ∀ T, basePhi G pool Γ T = Γ T) {R : V}
    (hR : ∀ p : G.Production R, IsExit G R p) :
    (∀ p : G.Production R,
        baseP G pool Γ R p
          = below G pool R p / ∑ p' : G.Production R, below G pool R p')
      ∧ walkCount G Γ R = ∑ p : G.Production R, below G pool R p := by
  have : Nonempty (G.Production R) := G.nonempty _
  have hnpos : (0 : ℝ) < (G.n R : ℝ) := by
    have h : 0 < G.n R := Fintype.card_pos
    exact_mod_cast h
  have hbpos : 0 < ∑ p : G.Production R, below G pool R p :=
    Finset.sum_pos (fun p _ => below_pos G pool hpool R p) Finset.univ_nonempty
  have hsum : ∑ p : G.Production R, (baseProdCharge G pool Γ R p)⁻¹
      = ∑ p : G.Production R, below G pool R p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [baseProdCharge_exit_eq_charge G pool (hR p), charge, inv_inv]
  have hphi : basePhi G pool Γ R
      = (G.n R : ℝ) / ∑ p : G.Production R, (baseProdCharge G pool Γ R p)⁻¹ :=
    rfl
  have hΓR : Γ R = (G.n R : ℝ) / ∑ p : G.Production R, below G pool R p := by
    rw [← hfix R, hphi, hsum]
  refine ⟨fun p => ?_, ?_⟩
  · rw [baseP_exit_eq G pool Γ (hR p), hΓR]
    field_simp
  · rw [walkCount, hΓR]
    field_simp

end Condensation

end PricedGrammars
